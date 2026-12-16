package hearth.kindlings.derivation.compiletime

import hearth.MacroCommons
import hearth.fp.effect.*

/** Caches an expression in a [[ValDefsCache]] as a `lazy val` - but only for the first
  * [[OverflowingLazyVals.InlineLimit]] values of one cache. The following ones are memoized in slots of a few shared
  * holders instead.
  *
  * Why: the cache is emitted as local definitions of the expression the macro expands to. A local `lazy val` that
  * another local definition reads is passed to it by the lambda-lift phase (Scala 3) as an extra parameter (a
  * `LazyRef`), and JVM methods cannot have more than 254 parameters: a sealed trait with a few hundred subtypes, whose
  * root schema (or dispatching method) reads one cached `lazy val` per subtype, fails with "Platform restriction: a
  * parameter list's length cannot exceed 254". With the overflow, the number of locals a definition reads is bounded by
  * `InlineLimit + 2 * (number of values / SlotsPerHolder)` (a holder is two locals: the slots and their locks),
  * whatever the number of subtypes.
  *
  * The values behind the limit are `def`s (reading a `def` adds no parameter - only the locals it reads itself, here
  * the holders) which look their value up in an `AtomicReferenceArray` and compute it once, under a lock of its own, on
  * the first use: the same semantic as the `lazy val` they replace (computed on demand, once), a volatile read plus a
  * null check on every later use. Derivations below the limit emit exactly what they emitted before.
  */
trait OverflowingLazyVals { this: MacroCommons =>

  import OverflowingLazyVals.*

  // Per expansion (a macro bundle is instantiated once per expansion): the state of each cache, as an MLocal shared
  // by parallel branches exactly like the cache itself (`ValDefsCache.mlocal`), and only touched inside the MIOs
  // returned by `buildCachedLazyVal` - building an MIO and not running it (or running it twice) changes nothing.
  private val counters = new java.util.IdentityHashMap[AnyRef, MLocal[(Int, Int)]]()

  private def counterOf(cache: MLocal[ValDefsCache]): MLocal[(Int, Int)] = counters.synchronized {
    Option(counters.get(cache)).getOrElse {
      val c = MLocal.unsafeSharedParallel((0, 0)) // (lazy vals so far, overflowed values so far)
      counters.put(cache, c)
      c
    }
  }

  private lazy val SlotsType: Type[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]] =
    Type.of[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]]
  private lazy val LocksType: Type[Array[AnyRef]] = Type.of[Array[AnyRef]]

  /** `cache.buildCachedWith(key, ValDefBuilder.ofLazy[T](name))(_ => init)` (`ofVal` when `strict`), or the overflowing
    * equivalent: read the result with `cache.get0Ary[T](key)`, as usual.
    */
  def buildCachedLazyVal[T: Type](
      cache: MLocal[ValDefsCache],
      key: String,
      name: String,
      strict: Boolean = false
  )(
      init: Expr[T]
  ): MIO[Unit] = {
    val counter = counterOf(cache)
    counter.get.flatMap { case (lazyVals, overflowed) =>
      if (lazyVals < InlineLimit)
        counter.set((lazyVals + 1, overflowed)) >> {
          if (strict) cache.buildCachedWith(key, ValDefBuilder.ofVal[T](name))(_ => init)
          else cache.buildCachedWith(key, ValDefBuilder.ofLazy[T](name))(_ => init)
        }
      else
        counter.set((lazyVals, overflowed + 1)) >> buildOverflowing[T](cache, key, name, overflowed)(init)
    }
  }

  private def buildOverflowing[T: Type](cache: MLocal[ValDefsCache], key: String, name: String, index: Int)(
      init: Expr[T]
  ): MIO[Unit] = {
    val holderIndex = index / SlotsPerHolder
    val slot = index % SlotsPerHolder
    val slotsKey = s"overflowing-lazy-vals-slots-$holderIndex"
    val locksKey = s"overflowing-lazy-vals-locks-$holderIndex"
    implicit val SlotsT: Type[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]] = SlotsType
    implicit val LocksT: Type[Array[AnyRef]] = LocksType
    for {
      existing <- cache.get0Ary[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]](slotsKey)
      _ <-
        if (existing.isDefined) MIO.void
        else
          cache.buildCachedWith(
            slotsKey,
            ValDefBuilder.ofLazy[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]](s"slots$holderIndex")
          )(_ =>
            Expr.quote(new java.util.concurrent.atomic.AtomicReferenceArray[AnyRef](Expr.splice(Expr(SlotsPerHolder))))
          ) >>
            cache.buildCachedWith(locksKey, ValDefBuilder.ofLazy[Array[AnyRef]](s"locks$holderIndex"))(_ =>
              Expr.quote(Array.fill[AnyRef](Expr.splice(Expr(SlotsPerHolder)))(new Object))
            )
      slots <- cache.get0Ary[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]](slotsKey)
      locks <- cache.get0Ary[Array[AnyRef]](locksKey)
      _ <- cache.buildCachedWith(key, ValDefBuilder.ofDef0[T](name))(_ => memoized[T](slots.get, locks.get, slot, init))
    } yield ()
  }

  /** One lock per value (like the `lazy val` it replaces): the locks are taken in the order of the values'
    * dependencies, so two threads cannot wait for each other. `init` may read other values (never itself: a recursive
    * reference goes through a self-record, which is a value of its own).
    */
  @scala.annotation.nowarn("msg=is never used")
  private def memoized[T: Type](
      slots: Expr[java.util.concurrent.atomic.AtomicReferenceArray[AnyRef]],
      locks: Expr[Array[AnyRef]],
      slot: Int,
      init: Expr[T]
  ): Expr[T] = {
    val slotExpr: Expr[Int] = Expr(slot)
    Expr.quote {
      val cached = Expr.splice(slots).get(Expr.splice(slotExpr))
      if (cached ne null) cached.asInstanceOf[T]
      else
        Expr.splice(locks)(Expr.splice(slotExpr)).synchronized {
          val recheck = Expr.splice(slots).get(Expr.splice(slotExpr))
          if (recheck ne null) recheck.asInstanceOf[T]
          else {
            val computed: T = Expr.splice(init)
            Expr.splice(slots).set(Expr.splice(slotExpr), computed.asInstanceOf[AnyRef])
            computed
          }
        }
    }
  }
}

object OverflowingLazyVals {

  /** How many cached values of one cache are `lazy val`s. Well below the JVM's 254 parameters, as definitions read
    * other locals as well (the config, the holders, ...).
    */
  val InlineLimit: Int = 100

  /** The number of memoized values behind one holder. */
  val SlotsPerHolder: Int = 512
}
