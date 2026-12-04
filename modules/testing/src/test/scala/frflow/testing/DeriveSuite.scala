package frflow.testing

import frflow.*
import frflow.core.example.Gen
import frflow.testing.derive.{Derive, Seed, Settings}
import frflow.testing.Shelf.*

/** The derived generators (`Derive`) and where their draws start (`Settings`, `Seed`). */
class DeriveSuite extends munit.FunSuite:
  test("FRFLOW_SEED replaces the seed: a number, or fresh; anything else keeps the settings") {
    val (s, fresh) = (Settings(Seed(3)), Seed(77))
    assertEquals(Settings.withSeed(s, Some("42"), fresh), Settings(Seed(42)))
    assertEquals(Settings.withSeed(s, Some("fresh"), fresh), Settings(fresh))
    assertEquals(Settings.withSeed(s, Some("soon"), fresh), s)
    assertEquals(Settings.withSeed(s, None, fresh), s)
    assertEquals(Settings.default, Settings(Seed(1)))
  }

  test("generated values cover the types: numbers, strings, lists, options, enums") {
    val e = FrModel("Places")(Node.claim("A place is itself.")(forall((p: Term[Place]) => p === p)))
      .elaborated.fold(es => fail(es.toString), identity)
    val d = Derive.of(e, Nil)
    val places = (0 until 200).flatMap(i => d(Gen.Derived[Place](RocqType[Place].ty), 6, Seed(5).forCase(i)))
    assert(List("Top", "Bottom", "Box").forall(c => places.exists(_.toString.startsWith(c))), places.distinct)
    val maybes = (0 until 200).flatMap(i => d(Gen.Derived[Option[Long]](RocqType[Option[Long]].ty), 6,
      Seed(5).forCase(i)))
    assert(maybes.contains(None) && maybes.exists(_.exists(_ != 0L)), maybes.distinct)
    assertEquals(d(Gen.Derived[BigInt => Boolean](RocqType[BigInt => Boolean].ty), 3, Seed(5).forCase(0)), None)
  }
