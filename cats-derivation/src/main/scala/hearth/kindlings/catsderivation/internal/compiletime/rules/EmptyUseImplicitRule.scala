package hearth.kindlings.catsderivation.internal.compiletime
package rules

import hearth.MacroCommons
import hearth.fp.effect.*
import hearth.std.*

trait EmptyUseImplicitRuleImpl {
  this: EmptyMacrosImpl & MacroCommons & StdExtensions & StrictDerivationSupport =>

  @scala.annotation.nowarn("msg=is never used")
  object EmptyUseImplicitRule extends EmptyDerivationRule("use implicit Empty") {

    def apply[A: EmptyCtx]: MIO[Rule.Applicability[Expr[A]]] = {
      implicit val EmptyA: Type[alleycats.Empty[A]] = EmptyTypes.Empty[A]
      if (ectx.derivedType.exists(_.Underlying =:= Type[A]))
        MIO.pure(Rule.yielded(s"${Type[A].prettyPrint} is the self-type"))
      else
        EmptyTypes.Empty[A].summonExprIgnoring().toEither match {
          case Right(instanceExpr) =>
            buildCachedLazyVal[alleycats.Empty[A]](ectx.cache, "cached-empty-instance", s"empty_${Type[A].shortName}")(
              instanceExpr
            ) >>
              EmptyUseCachedRule[A]
          case Left(reason) =>
            if (isStrictDerivationMode)
              MIO.fail(
                new StrictDerivationError(
                  s"Strict derivation mode: no implicit Empty[${Type[A].prettyPrint}] found. Provide an explicit instance or remove StrictDerivation from scope."
                )
              )
            else
              MIO.pure(Rule.yielded(s"No implicit Empty[${Type[A].prettyPrint}]: $reason"))
        }
    }
  }
}
