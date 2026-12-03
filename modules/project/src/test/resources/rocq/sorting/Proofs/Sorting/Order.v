From Stdlib Require Import List ZArith Lia Sorted.

(** In a list in order, an earlier place holds no more than a later one. *)
Lemma Order_nth (ys : list Z) :
  StronglySorted Z.le ys -> forall i j, (i < j < length ys)%nat -> (nth i ys 0 <= nth j ys 0)%Z.
Proof.
  induction 1 as [| y ys Hs IH Hall]; intros i j Hij; [cbn [length] in Hij; lia |].
  cbn [length] in Hij. destruct j as [| j]; [lia |]. destruct i as [| i]; cbn [nth].
  - apply (proj1 (Forall_forall _ _) Hall). apply nth_In. lia.
  - apply IH. lia.
Qed.
