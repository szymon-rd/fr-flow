package frflow.project.rocq

import frflow.core.name.NodeId
import frflow.project.Projects
import frflow.project.pipeline.Analysis
import frflow.proof.layout.NodePart
import scala.annotation.experimental

/** A structure given a class (`lifted[C]`): what `impl` asks of its members is asked of the methods of the class's
  * code read, each value of the code read as the member's typed value. A member with a value the library has no
  * reading of yet stays as its define.
  */
@experimental class ComputedSuite extends munit.FunSuite:
  private lazy val links = Projects.bare(Projects.links)
  private lazy val payments = Projects.bare(Projects.elaborated(_root_.payments.payments))

  private def spec(a: Analysis, node: String): String =
    a.rocq.text(a.lowering.layout.ofNode(NodeId(node), NodePart.Spec)).getOrElse(fail(s"no Spec of $node"))
  private def impl(a: Analysis, node: String): String =
    spec(a, node).linesIterator.dropWhile(!_.contains(s"${node}_Obl_impl : Prop")).drop(1).next()

  test("impl takes each member to be what its method of the code read computes") {
    val asked = impl(links, "shortenedCodeResolves")
    assert(asked.startsWith("  forall (shortener_resolve : Links -> Code -> (option Url)), "), asked)
    assert(asked.contains("(Computes.computed (Conforms.run Code_classes) r_Links (Computes.p_cons r_Code " +
      "Computes.p_nil) (Reading.r_option r_Url) (Tree.Member \"links.RetiringLinks\"%string \"resolve\"%string " +
      "\"links.Code:scala.Option\"%string) (fun st a => ((shortener_resolve st (fst (a))), st)))"), asked)
    assert(asked.endsWith("(shortenedCodeResolves_claim shortener_resolve shortener_shorten)."), asked)
    assert(!spec(links, "shortenedCodeResolves").contains("retiringLinks_"))
    assert(spec(links, "shortenedCodeResolves").contains("(** Every result of the code read for shortener_resolve " +
      "and the code read for shortener_shorten meets shortenedCodeResolves. *)"))
  }

  test("a member that changes its structure gives the result with the state after, as the library takes one") {
    assert(impl(links, "shortenIsIdempotent").contains("(fun st a => (shortener_shorten st (fst (a))))"))
  }

  test("a member with no input is given nothing, and one with two a pair inside a pair") {
    val asked = impl(payments, "fittingIsAuthorised")
    assert(asked.contains("r_CardLimits Computes.p_nil Reading.r_Z (Tree.Member \"payments.RecordedLimits\"%string " +
      "\"dailyLimit\"%string \"\"%string) (fun st a => ((limits_dailyLimit st), st))"), asked)
    assert(asked.contains("(fun st a => ((limits_spent st (fst (a)) (fst ((snd (a))))), st))"), asked)
  }

  test("what else is asked of the node is as it was, and names no code read") {
    val others = spec(links, "shortenedCodeResolves").linesIterator.filterNot(_.contains("Computes.computed")).toList
    assert(others.exists(_.contains("shortenedCodeResolves_Obl_vacuous")))
    assert(!others.exists(l => l.contains("Code_classes") || l.contains("r_Links")))
  }

  test("a record is read as the object of its class, a structure's state as that of the class given for it") {
    val readings = links.rocq.text(links.lowering.layout.readings).getOrElse(fail("no readings"))
    assert(readings.contains("Definition r_Links : Reading.reading Links :=\n  Reading.r_iso (Reading.r_object " +
      "\"links.RetiringLinks\"%string (Reading.f_cons \"issued\"%string (Reading.r_list r_Link) (Reading.f_cons " +
      "\"retired\"%string (Reading.r_list r_Code) Reading.f_nil)) eq_refl)"), readings)
    assert(readings.indexOf("Definition r_Code") < readings.indexOf("Definition r_Link "), readings)
  }

  test("a member whose state has a value with no reading stays as its define") {
    assert(impl(payments, "postedIsMarked").contains("(postedIsMarked_claim postingLedger_posted postingLedger_post)"))
    assert(!spec(payments, "postedIsMarked").contains("Computes"))
  }

  test("the code read is the class's file and those of the classes its code names, not the structure's trait's") {
    val units = links.decided.theory.code.read.map(_.name)
    assertEquals(units, List("links_Code", "links_Issued", "links_Link", "links_RetiringLinks", "links_Url"))
    val code = links.rocq.text(links.lowering.layout.code).getOrElse(fail("no code"))
    assert(code.contains("Definition Code_classes : classes :=") && !code.contains("Code_runs"), code)
  }
