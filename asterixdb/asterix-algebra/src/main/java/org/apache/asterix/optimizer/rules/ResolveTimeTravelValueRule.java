/*
 * Licensed to the Apache Software Foundation (ASF) under one
 * or more contributor license agreements.  See the NOTICE file
 * distributed with this work for additional information
 * regarding copyright ownership.  The ASF licenses this file
 * to you under the Apache License, Version 2.0 (the
 * "License"); you may not use this file except in compliance
 * with the License.  You may obtain a copy of the License at
 *
 *   http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing,
 * software distributed under the License is distributed on an
 * "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY
 * KIND, either express or implied.  See the License for the
 * specific language governing permissions and limitations
 * under the License.
 */
package org.apache.asterix.optimizer.rules;

import java.time.ZoneOffset;
import java.time.zone.ZoneRules;
import java.util.List;

import org.apache.asterix.common.dataflow.ICcApplicationContext;
import org.apache.asterix.common.exceptions.CompilationException;
import org.apache.asterix.common.exceptions.ErrorCode;
import org.apache.asterix.lang.common.util.CommonFunctionMapUtil;
import org.apache.asterix.om.base.ADate;
import org.apache.asterix.om.base.ADateTime;
import org.apache.asterix.om.base.ATime;
import org.apache.asterix.om.base.IAObject;
import org.apache.asterix.om.constants.AsterixConstantValue;
import org.apache.asterix.om.functions.BuiltinFunctions;
import org.apache.asterix.om.typecomputer.impl.TypeComputeUtils;
import org.apache.asterix.om.types.ATypeTag;
import org.apache.asterix.om.types.IAType;
import org.apache.asterix.optimizer.rules.visitor.ConstantFoldingVisitor;
import org.apache.asterix.runtime.evaluators.functions.temporal.CurrentTemporalValueUtil;
import org.apache.commons.lang3.mutable.Mutable;
import org.apache.hyracks.algebricks.common.exceptions.AlgebricksException;
import org.apache.hyracks.algebricks.core.algebra.base.ILogicalExpression;
import org.apache.hyracks.algebricks.core.algebra.base.ILogicalOperator;
import org.apache.hyracks.algebricks.core.algebra.base.IOptimizationContext;
import org.apache.hyracks.algebricks.core.algebra.base.LogicalExpressionTag;
import org.apache.hyracks.algebricks.core.algebra.expressions.AbstractFunctionCallExpression;
import org.apache.hyracks.algebricks.core.algebra.expressions.ConstantExpression;
import org.apache.hyracks.algebricks.core.algebra.expressions.IVariableTypeEnvironment;
import org.apache.hyracks.algebricks.core.algebra.expressions.ScalarFunctionCallExpression;
import org.apache.hyracks.algebricks.core.algebra.functions.FunctionIdentifier;
import org.apache.hyracks.algebricks.core.algebra.operators.logical.AbstractUnnestNonMapOperator;
import org.apache.hyracks.algebricks.core.algebra.operators.logical.TimeTravel;
import org.apache.hyracks.algebricks.core.rewriter.base.IAlgebraicRewriteRule;
import org.apache.hyracks.api.exceptions.HyracksDataException;
import org.apache.hyracks.api.exceptions.SourceLocation;
import org.apache.hyracks.util.LogRedactionUtil;

/**
 * Reduces an {@code AT SNAPSHOT} / {@code AT TIMESTAMP} value to a constant, evaluating every function in it.
 * <p>
 * The value selects which data files the scan reads, so it is consumed while the plan is being built: there
 * are no rows and no job yet, and the only thing a function can mean in this position is "the value now". That
 * makes it safe to evaluate functions here that ordinary constant folding refuses -- the clock functions above
 * all -- without changing what they mean anywhere else, because nothing about the functions themselves changes.
 * Only this one expression is treated this way.
 * <p>
 * A value that does not reduce is reported here, naming what could not be resolved -- and, for the plain
 * clock functions, the {@code _immediate} variant that can be. Variable references are never evaluated; the
 * translator has already rejected any that could occur here.
 * <p>
 * Runs after {@code ConstantFoldingRule} and before {@code UnnestToDataScanRule}, where the value is read.
 */
public class ResolveTimeTravelValueRule implements IAlgebraicRewriteRule {

    private final TimeTravelValueFoldingVisitor cfv;

    public ResolveTimeTravelValueRule(ICcApplicationContext appCtx) {
        cfv = new TimeTravelValueFoldingVisitor(appCtx);
    }

    @Override
    public boolean rewritePost(Mutable<ILogicalOperator> opRef, IOptimizationContext context)
            throws AlgebricksException {
        ILogicalOperator op = opRef.getValue();
        if (!(op instanceof AbstractUnnestNonMapOperator)) {
            return false;
        }
        TimeTravel timeTravel = ((AbstractUnnestNonMapOperator) op).getTimeTravel();
        if (timeTravel == null || timeTravel.getValueExpression().getExpressionTag() == LogicalExpressionTag.CONSTANT) {
            return false;
        }
        cfv.reset(context);
        Mutable<ILogicalExpression> valueRef = timeTravel.getValueExpressionRef();
        if (!valueRef.getValue().isFunctional()) {
            // the folded value is only right for this compilation; a cached plan would keep reading it on
            // every later run of the statement, e.g. a clock read hours ago
            context.markPlanNotReusable();
        }
        replaceWallClockCalls(valueRef, System.currentTimeMillis());
        IVariableTypeEnvironment env = op.computeInputTypeEnvironment(context);
        accessClosedFieldsByIndex(valueRef, env);
        cfv.setTypeEnvironment(env);
        // a function that needs state only a running job has fails when evaluated here, and the call is left
        // unfolded; it is reported below as unresolved
        cfv.transform(valueRef);
        ILogicalExpression value = valueRef.getValue();
        if (value.getExpressionTag() == LogicalExpressionTag.CONSTANT) {
            return true;
        }
        SourceLocation sourceLoc =
                value.getSourceLocation() != null ? value.getSourceLocation() : op.getSourceLocation();
        FunctionIdentifier jobClock = findJobClockCall(value);
        if (jobClock != null) {
            throw new CompilationException(ErrorCode.TIME_TRAVEL_VALUE_UNSUPPORTED_FUNCTION, sourceLoc,
                    sqlppNameWithAliases(jobClock), sqlppName(BuiltinFunctions.getImmediateVariant(jobClock)));
        }
        throw new CompilationException(ErrorCode.TIME_TRAVEL_VALUE_NOT_RESOLVED, sourceLoc,
                LogRedactionUtil.userData(value.toString()));
    }

    /**
     * The wall clock functions take their zone from the job, which does not exist yet, so their evaluators cannot
     * run here. The value is read as UTC, so the clock is read in UTC: in the controller's own zone it would name
     * an instant off by that zone's offset.
     */
    private static void replaceWallClockCalls(Mutable<ILogicalExpression> exprRef, long nowMillis) {
        ILogicalExpression expr = exprRef.getValue();
        if (expr.getExpressionTag() != LogicalExpressionTag.FUNCTION_CALL) {
            return;
        }
        AbstractFunctionCallExpression call = (AbstractFunctionCallExpression) expr;
        IAObject now = wallClockInUtc(call.getFunctionIdentifier(), nowMillis);
        if (now != null) {
            ConstantExpression constant = new ConstantExpression(new AsterixConstantValue(now));
            constant.setSourceLocation(call.getSourceLocation());
            exprRef.setValue(constant);
            return;
        }
        for (Mutable<ILogicalExpression> arg : call.getArguments()) {
            replaceWallClockCalls(arg, nowMillis);
        }
    }

    /**
     * @return the value {@code fid} would produce at {@code nowMillis} in UTC, or {@code null} if {@code fid} is
     *         not a wall clock function
     */
    public static IAObject wallClockInUtc(FunctionIdentifier fid, long nowMillis) {
        ZoneRules utc = ZoneOffset.UTC.getRules();
        if (fid.equals(BuiltinFunctions.CURRENT_DATETIME_IMMEDIATE)) {
            return new ADateTime(CurrentTemporalValueUtil.valueAt(ATypeTag.DATETIME, nowMillis, utc));
        } else if (fid.equals(BuiltinFunctions.CURRENT_DATE_IMMEDIATE)) {
            return new ADate((int) CurrentTemporalValueUtil.valueAt(ATypeTag.DATE, nowMillis, utc));
        } else if (fid.equals(BuiltinFunctions.CURRENT_TIME_IMMEDIATE)) {
            return new ATime((int) CurrentTemporalValueUtil.valueAt(ATypeTag.TIME, nowMillis, utc));
        }
        return null;
    }

    /**
     * A lookup by name searches only the open part of an object, so a field of the closed part reads as missing
     * -- and {@code if_missing} then picks its fallback -- until {@link ByNameToByIndexFieldAccessRule} has
     * rewritten the access to one by index. That rule runs after the value is resolved, so the rewrite it would
     * make is made here first.
     */
    private static void accessClosedFieldsByIndex(Mutable<ILogicalExpression> exprRef, IVariableTypeEnvironment env)
            throws AlgebricksException {
        ILogicalExpression expr = exprRef.getValue();
        if (expr.getExpressionTag() != LogicalExpressionTag.FUNCTION_CALL) {
            return;
        }
        AbstractFunctionCallExpression call = (AbstractFunctionCallExpression) expr;
        for (Mutable<ILogicalExpression> arg : call.getArguments()) {
            accessClosedFieldsByIndex(arg, env);
        }
        if (BuiltinFunctions.FIELD_ACCESS_BY_NAME.equals(call.getFunctionIdentifier())) {
            IAType recordType = (IAType) env.getType(call.getArguments().get(0).getValue());
            ByNameToByIndexFieldAccessRule.rewriteFieldAccess(exprRef, call,
                    TypeComputeUtils.getActualType(recordType));
        }
    }

    /**
     * A job clock function reads the job start time. A job does not exist while a time travel value is resolved,
     * so it can never be reduced here; the immediate variant registered for it reads the wall clock and can.
     */
    private static FunctionIdentifier findJobClockCall(ILogicalExpression expr) {
        if (expr.getExpressionTag() != LogicalExpressionTag.FUNCTION_CALL) {
            return null;
        }
        AbstractFunctionCallExpression call = (AbstractFunctionCallExpression) expr;
        if (BuiltinFunctions.getImmediateVariant(call.getFunctionIdentifier()) != null) {
            return call.getFunctionIdentifier();
        }
        for (Mutable<ILogicalExpression> arg : call.getArguments()) {
            FunctionIdentifier found = findJobClockCall(arg.getValue());
            if (found != null) {
                return found;
            }
        }
        return null;
    }

    private static String sqlppName(FunctionIdentifier fid) {
        return fid.getName().replace('-', '_');
    }

    /**
     * The call may have been written under an alias, which is resolved away before this rule runs, so every
     * spelling that leads to the function is named.
     */
    private static String sqlppNameWithAliases(FunctionIdentifier fid) {
        String name = sqlppName(fid);
        List<String> aliases =
                CommonFunctionMapUtil.getAliases(fid.getName()).stream().filter(alias -> !alias.equals(name)).toList();
        return aliases.isEmpty() ? name : name + " (or " + String.join(", ", aliases) + ")";
    }

    /**
     * Constant folding that evaluates every call whose arguments are constants, functional or not.
     */
    private static final class TimeTravelValueFoldingVisitor extends ConstantFoldingVisitor {

        private IVariableTypeEnvironment typeEnv;

        TimeTravelValueFoldingVisitor(ICcApplicationContext appCtx) {
            super(appCtx);
        }

        void setTypeEnvironment(IVariableTypeEnvironment typeEnv) {
            this.typeEnv = typeEnv;
        }

        @Override
        protected boolean isFoldable(ScalarFunctionCallExpression expr) {
            return true;
        }

        /**
         * Constant folding leaves a call typed ANY or as a union, so that an open object in a plan stays open.
         * This value is read once and never rewritten, so whatever is left is evaluated in one piece instead: an
         * object built along the way is only ever read by the call around it, and is never turned into a constant
         * of its own.
         */
        @Override
        public boolean transform(Mutable<ILogicalExpression> exprRef) throws AlgebricksException {
            boolean changed = super.transform(exprRef);
            ILogicalExpression expr = exprRef.getValue();
            if (expr.getExpressionTag() != LogicalExpressionTag.FUNCTION_CALL || !isEvaluable(expr)) {
                return changed;
            }
            try {
                exprRef.setValue(evaluate((ScalarFunctionCallExpression) expr));
                return true;
            } catch (HyracksDataException | AlgebricksException | RuntimeException e) {
                // a function that reads the running job, e.g. get_job_param, finds no task context here and
                // fails with an unchecked exception; the unresolved value is reported by the rule
                return changed;
            }
        }

        private boolean isEvaluable(ILogicalExpression expr) throws AlgebricksException {
            if (expr.getExpressionTag() == LogicalExpressionTag.CONSTANT) {
                return true;
            }
            if (!(expr instanceof ScalarFunctionCallExpression call) || !canEvaluate(call)) {
                return false;
            }
            boolean casts = InjectTypeCastForFunctionArgumentsRule.castsArgumentsOf(call.getFunctionIdentifier());
            for (Mutable<ILogicalExpression> arg : call.getArguments()) {
                if (!isEvaluable(arg.getValue()) || (casts && !isScalar(arg.getValue()))) {
                    return false;
                }
            }
            return true;
        }

        /**
         * The arguments of a call such as {@code CASE} are cast to the type the call produces before a query runs,
         * and are evaluated here without that cast. A scalar is the same either way, but an object keeps the
         * layout of its own type, and the call around it reads it as laid out in the produced type: a field read
         * by index is then read from the wrong place, and comes back as the wrong value.
         */
        private boolean isScalar(ILogicalExpression expr) throws AlgebricksException {
            ATypeTag tag = TypeComputeUtils.getActualType((IAType) typeEnv.getType(expr)).getTypeTag();
            return tag != ATypeTag.ANY && !tag.isDerivedType();
        }
    }
}
