From Stdlib Require Import List ZArith Lia.
Require Import FrFlow.Scala.Value.

(** What is used of the JVM's 32-bit integers (`Value.wrap 32`). *)

(** A number a 32-bit integer holds is itself. *)
Lemma Int32_small z : (0 <= z < 2147483648)%Z -> wrap 32 z = z.
Proof.
  intros H. unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z.
  cbn zeta. rewrite Z.mod_small by lia. destruct (Z.ltb_spec z 2147483648); lia.
Qed.

Lemma Int32_range z : (-2147483648 <= wrap 32 z < 2147483648)%Z.
Proof.
  unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z. cbn zeta.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)).
  destruct (Z.ltb_spec (z mod 4294967296) 2147483648); lia.
Qed.

(** A count that is positive as a 32-bit integer is no less than it. *)
Lemma Int32_below z : (0 <= z)%Z -> (0 < wrap 32 z)%Z -> (wrap 32 z <= z)%Z.
Proof.
  intros H. unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z. cbn zeta.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)). pose proof (Z.mod_le z 4294967296 H ltac:(lia)).
  destruct (Z.ltb_spec (z mod 4294967296) 2147483648); lia.
Qed.

(** Half of a count of two or more, by 32-bit division: at least one, and less than the count. *)
Lemma Int32_half (n : nat) :
  (2 <= wrap 32 (Z.of_nat n))%Z ->
  (1 <= Z.to_nat (wrap 32 (Z.quot (wrap 32 (Z.of_nat n)) 2)) < n)%nat.
Proof.
  intros H. pose proof (Int32_range (Z.of_nat n)). pose proof (Int32_below (Z.of_nat n) ltac:(lia) ltac:(lia)).
  remember (wrap 32 (Z.of_nat n)) as len. rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod len 2 ltac:(lia)). pose proof (Z.mod_pos_bound len 2 ltac:(lia)).
  rewrite Int32_small by lia. lia.
Qed.
