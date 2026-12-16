package hearth.kindlings.catsderivation.internal.compiletime
package rules

import hearth.MacroCommons
import hearth.fp.effect.*
import hearth.std.*

trait OrderUseImplicitRuleImpl {
  this: OrderMacrosImpl & MacroCommons & StdExtensions & StrictDerivationSupport =>

  object OrderUseImplicitRule extends OrderDerivationRule("use implicit Order") {
    def apply[A: OrderCtx]: MIO[Rule.Applicability[Expr[Int]]] = {
      implicit val OrderA: Type[cats.kernel.Order[A]] = OrderTypes.Order[A]
      if (octx.derivedType.exists(_.Underlying =:= Type[A]))
        MIO.pure(Rule.yielded(s"${Type[A].prettyPrint} is the self-type"))
      else
        OrderTypes.Order[A].summonExprIgnoring().toEither match {
          case Right(instanceExpr) =>
            buildCachedLazyVal[cats.kernel.Order[A]](
              octx.cache,
              "cached-order-instance",
              s"order_${Type[A].shortName}"
            )(instanceExpr) >>
              OrderUseCachedRule[A]
          case Left(reason) =>
            if (isStrictDerivationMode)
              MIO.fail(
                new StrictDerivationError(
                  s"Strict derivation mode: no implicit Order[${Type[A].prettyPrint}] found. Provide an explicit instance or remove StrictDerivation from scope."
                )
              )
            else
              MIO.pure(Rule.yielded(s"No implicit Order[${Type[A].prettyPrint}]: $reason"))
        }
    }
  }
}
