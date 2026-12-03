package frflow.proof

import frflow.core.name.NodeId
import frflow.proof.reading.*

/** One case per rule of `ProofRules`, and what an authored proof may contain. */
class ProofRulesSuite extends munit.FunSuite:
  private def refused(src: String): List[NotAllowed] = ProofRules.notAllowed(ProofFile(NodeId("N"), src)).map(_._2)

  private val allowed = """Require Export FrFlowGen.Crm.Domain.
    |Require Export FrFlowGen.Crm.ExpiryJob.Spec.
    |Require Export Proofs.Crm.Lemmas.
    |From FrFlow Require Export Base.
    |From Stdlib Require Import Lia.
    |
    |(** Why it holds. Admitted in a comment is not a proof given up. *)
    |Lemma ExpiryJob_Proofs_impl : ExpiryJob_Obl_impl.
    |Proof.
    |  intros; cbn.
    |  - unfold admit. apply (f "Axiom").
    |  - { lia. }
    |Qed.
    |""".stripMargin

  test("lemmas over the specs, each proven by tactics, are allowed")(assertEquals(refused(allowed), Nil))

  test("a claim of code read may use the code's trees, their meaning and what an execution of them is") {
    assertEquals(refused("""Require Import FrFlowGen.Latch.Code.
      |Require Import FrFlowGen.Latch.Code.frflow_executions_latch_Latch.
      |Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
      |Require Import FrFlow.Scala.Tree FrFlow.Scala.Meaning.
      |From FrFlow Require Import Executions.
      |Require Import FrFlow.Code.Conforms FrFlow.Rules.Walk.
      |""".stripMargin), Nil)
    assertEquals(refused("Require Import FrFlow.Sep.Wp."), List(NotAllowed.Import("FrFlow.Sep.Wp")))
  }

  private val cases = List(
    "Axiom bad : False."                       -> NotAllowed.Axiom,
    "Parameter x : nat."                       -> NotAllowed.Axiom,
    "Admitted."                                -> NotAllowed.Admit,
    "Abort."                                   -> NotAllowed.Admit,
    "Require Import iris.proofmode.proofmode." -> NotAllowed.Import("iris.proofmode.proofmode"),
    "Require Export Proofs.Crm.Other."         -> NotAllowed.Import("Proofs.Crm.Other"),
    "Definition helper : nat := 1."            -> NotAllowed.Command("Definition"),
    "Ltac t := auto."                          -> NotAllowed.Command("Ltac"),
    "Set Printing All."                        -> NotAllowed.Command("Set"))

  cases.foreach((line, rule) => test(s"refused: $line")(assert(refused(line).contains(rule), refused(line))))

  test("the shared lemmas may hold functions written by hand; a proof file may not") {
    val model = "Fixpoint twice (n : nat) : nat :=\n  match n with O => O | S m => S (S (twice m)) end.\n" +
      "Definition four : nat := twice 2.\nLemma t : four = 4.\nProof.\n  reflexivity.\nQed.\n"
    assertEquals(ProofRules.notAllowedInLemmas(ProofFile(NodeId("Lemmas"), model)), Nil)
    assertEquals(ProofRules.notAllowed(ProofFile(NodeId("free"), model)).map(_._2),
      List(NotAllowed.Command("Fixpoint"), NotAllowed.Command("Definition")))
    assertEquals(ProofRules.notAllowedInLemmas(ProofFile(NodeId("Lemmas"), "Ltac t := auto.\n")).map(_._2),
      List(NotAllowed.Command("Ltac")))
  }

  test("the shared lemmas import no lemmas") {
    val lemmas = ProofFile(NodeId("Lemmas"),
      "Require Export Proofs.Crm.Lemmas.\nLemma t : True.\nProof.\n  auto.\nQed.\n")
    assertEquals(ProofRules.notAllowedInLemmas(lemmas).map(_._2), List(NotAllowed.LemmaImport("Proofs.Crm.Lemmas")))
  }
