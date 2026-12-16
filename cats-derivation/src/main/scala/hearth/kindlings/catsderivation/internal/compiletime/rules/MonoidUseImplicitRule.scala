package hearth.kindlings.catsderivation.internal.compiletime
package rules

import hearth.MacroCommons
import hearth.fp.effect.*
import hearth.std.*

trait MonoidUseImplicitRuleImpl {
  this: MonoidMacrosImpl & MacroCommons & StdExtensions & StrictDerivationSupport =>

  @scala.annotation.nowarn("msg=is never used")
  object MonoidUseImplicitRule extends MonoidDerivationRule("use implicit Monoid") {
    def apply[A: MonoidCtx]: MIO[Rule.Applicability[MonoidDerivationResult[A]]] = {
      implicit val MonoidA: Type[cats.kernel.Monoid[A]] = MonoidTypes.Monoid[A]
      if (moidctx.derivedType.exists(_.Underlying =:= Type[A]))
        MIO.pure(Rule.yielded(s"${Type[A].prettyPrint} is the self-type"))
      else
        MonoidTypes.Monoid[A].summonExprIgnoring().toEither match {
          case Right(instanceExpr) =>
            buildCachedLazyVal[cats.kernel.Monoid[A]](
              moidctx.cache,
              "cached-monoid-instance",
              s"monoid_${Type[A].shortName}"
            )(instanceExpr) >>
              MonoidUseCachedRule[A]
          case Left(reason) =>
            if (isStrictDerivationMode)
              MIO.fail(
                new StrictDerivationError(
                  s"Strict derivation mode: no implicit Monoid[${Type[A].prettyPrint}] found. Provide an explicit instance or remove StrictDerivation from scope."
                )
              )
            else
              MIO.pure(Rule.yielded(s"No implicit Monoid[${Type[A].prettyPrint}]: $reason"))
        }
    }
  }
}
