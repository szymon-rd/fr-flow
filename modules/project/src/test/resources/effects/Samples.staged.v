(** Staged: 54 units. Left to the meaning of the tree: 0. *)

From Stdlib Require Import String List ZArith.
Require Import FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Code.Ir.
Require FrFlow.Code.Prims.
Import ListNotations.
Open Scope string_scope.

Definition init_Account_new_1 : stmt :=
  Given ["opening_1"]
    (Bind "_"
       (Do (PSetField (AVar "this") "opening" (AVar "opening_1")))
     (Bind "balance_2"
        (Do (PGetField (AVar "this") "opening"))
      (Bind "_"
         (Do (PSetField (AVar "this") "balance" (AVar "balance_2")))
       (Bind "_"
          (Do (PSetField (AVar "this") "refused" (AVal (vint (0)%Z))))
        (Give (AVal VUnit)))))).

Definition m_Account_withdraw_3 : stmt :=
  Given ["n_1"]
    (Bind "test_4"
       (Bind "on_3"
          (Bind "on_2"
             (Do (PGetField (AVar "this") "balance"))
           (Do (POut (Member "scala.Int" ">=" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "n_1")])))
        (OutLazy (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_3") []
           [
             inl (AByName (Local "<by-name>" 2) [("n#1", (AVar "n_1")); ("this:frflow.project.effects.samples.Account", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
           ]))
     (Truth (AVar "test_4")
        (Bind "_"
           (Bind "value_6"
              (Bind "on_5"
                 (Do (PGetField (AVar "this") "balance"))
               (Do (POut (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "n_1")])))
            (Do (PSetField (AVar "this") "balance" (AVar "value_6"))))
         (Give (AVal (VBool true))))
        (Bind "_"
           (Bind "value_8"
              (Bind "on_7"
                 (Do (PGetField (AVar "this") "refused"))
               (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
            (Do (PSetField (AVar "this") "refused" (AVar "value_8"))))
         (Give (AVal (VBool false)))))).

Definition by_name_2 : stmt :=
  Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AFound "n#1") [] [(AVal (vint (0)%Z))]).

Definition m_Account_deposit_4 : stmt :=
  Given ["n_1"]
    (Bind "test_2"
       (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (Truth (AVar "test_2")
        (Bind "value_4"
           (Bind "on_3"
              (Do (PGetField (AVar "this") "balance"))
            (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "n_1")])))
         (Do (PSetField (AVar "this") "balance" (AVar "value_4"))))
        (Give (AVal VUnit)))).

Definition m_Account_total_5 : stmt :=
  Given []
    (Do (PGetField (AVar "this") "balance")).

Definition m_Account_refusals_6 : stmt :=
  Given []
    (Do (PGetField (AVar "this") "refused")).

Definition init_Bank_new_7 : stmt :=
  Given ["from_1"; "to_2"]
    (Bind "_"
       (Do (PSetField (AVar "this") "from" (AVar "from_1")))
     (Bind "_"
        (Do (PSetField (AVar "this") "to" (AVar "to_2")))
      (Give (AVal VUnit)))).

Definition m_Bank_transfer_8 : stmt :=
  Given ["n_1"]
    (Bind "ok_3"
       (Bind "on_2"
          (Do (PGetField (AVar "this") "from"))
        (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_2") [(AVar "n_1")])))
     (Bind "_"
        (Truth (AVar "ok_3")
           (Bind "on_4"
              (Do (PGetField (AVar "this") "to"))
            (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_4") [(AVar "n_1")])))
           (Give (AVal VUnit)))
      (Give (AVar "ok_3")))).

Definition m_Bank_drain_9 : stmt :=
  Given ["step_1"]
    (Bind "moved_2"
       (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_3"
              (Do (PGetField (AVar "this") "from"))
            (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_3") [(AVar "step_1")])))
           (Bind "_"
              (Bind "on_4"
                 (Do (PGetField (AVar "this") "to"))
               (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_4") [(AVar "step_1")])))
            (Bind "value_6"
               (Bind "on_5"
                  (Do (PHeld (AVar "moved_2")))
                (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "step_1")])))
             (Do (PSetVar (AVar "moved_2") (AVar "value_6"))))))
      (Do (PHeld (AVar "moved_2"))))).

Definition m_Bank_drainAtMost_11 : stmt :=
  Given ["step_1"; "times_2"]
    (Bind "done_3"
       (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_5"
              (Bind "on_4"
                 (Do (PHeld (AVar "done_3")))
               (Do (POut (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "times_2")])))
            (OutLazy (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_5") []
               [
                 inl (AByName (Local "<by-name>" 10) [("done#8", (AVar "done_3")); ("step#6", (AVar "step_1")); ("this:frflow.project.effects.samples.Bank", (AVar "this")); ("this:java.lang.Object", (AVar "this")); ("times#7", (AVar "times_2"))] true)
               ]))
           (Bind "_"
              (Bind "on_6"
                 (Do (PGetField (AVar "this") "to"))
               (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_6") [(AVar "step_1")])))
            (Bind "value_8"
               (Bind "on_7"
                  (Do (PHeld (AVar "done_3")))
                (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
             (Do (PSetVar (AVar "done_3") (AVar "value_8"))))))
      (Do (PHeld (AVar "done_3"))))).

Definition by_name_10 : stmt :=
  Bind "on_1"
    (Do (PGetField (AFound "this:frflow.project.effects.samples.Bank") "from"))
  (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_1") [(AFound "step#6")])).

Definition init_Cell_new_12 : stmt :=
  Given ["start_1"]
    (Bind "_"
       (Do (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "held_2"
        (Do (PGetField (AVar "this") "start"))
      (Bind "_"
         (Do (PSetField (AVar "this") "held" (AVar "held_2")))
       (Give (AVal VUnit))))).

Definition m_Cell_held___13 : stmt :=
  Given ["x_1_1"]
    (Give (AVal VUnit)).

Definition m_Cell_eq_14 : stmt :=
  Given ["other_1"]
    (Bind "on_2"
       (Do (PGetField (AVar "this") "held"))
     (Bind "arg_3"
        (Do (PGetField (AVar "other_1") "held"))
      (Do (POut (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "arg_3")])))).

Definition m_Cell_ne_15 : stmt :=
  Given ["other_1"]
    (Give (AVal (VBool false))).

Definition m_Cell_add_16 : stmt :=
  Given ["n_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Do (PGetField (AVar "this") "held"))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "n_1")])))
        (Do (PSetField (AVar "this") "held" (AVar "value_3"))))
     (Do (PGetField (AVar "this") "held"))).

Definition m_Cell_add_17 : stmt :=
  Given ["n_1"; "times_2"]
    (Bind "left_3"
       (Do (PNewVar "<var>:scala.Int" (AVar "times_2")))
     (Bind "_"
        (While
           (Bind "on_4"
              (Do (PHeld (AVar "left_3")))
            (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVal (vint (0)%Z))])))
           (Bind "_"
              (Bind "value_6"
                 (Bind "on_5"
                    (Do (PGetField (AVar "this") "held"))
                  (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "n_1")])))
               (Do (PSetField (AVar "this") "held" (AVar "value_6"))))
            (Bind "value_8"
               (Bind "on_7"
                  (Do (PHeld (AVar "left_3")))
                (Do (POut (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
             (Do (PSetVar (AVar "left_3") (AVar "value_8"))))))
      (Do (PGetField (AVar "this") "held")))).

Definition init_Counter_new_18 : stmt :=
  Given ["start_1"]
    (Bind "_"
       (Do (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "count_2"
        (Do (PGetField (AVar "this") "start"))
      (Bind "_"
         (Do (PSetField (AVar "this") "count" (AVar "count_2")))
       (Give (AVal VUnit))))).

Definition m_Counter_increment_19 : stmt :=
  Given ["by_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Do (PGetField (AVar "this") "count"))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "by_1")])))
        (Do (PSetField (AVar "this") "count" (AVar "value_3"))))
     (Do (PGetField (AVar "this") "count"))).

Definition m_Counter_current_20 : stmt :=
  Given []
    (Do (PGetField (AVar "this") "count")).

Definition m_Counter_sumTo_21 : stmt :=
  Given ["n_1"]
    (Bind "i_2"
       (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "s_3"
        (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
      (Bind "_"
         (While
            (Bind "on_4"
               (Do (PHeld (AVar "i_2")))
             (Do (POut (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "n_1")])))
            (Bind "_"
               (Bind "value_7"
                  (Bind "on_5"
                     (Do (PHeld (AVar "s_3")))
                   (Bind "arg_6"
                      (Do (PHeld (AVar "i_2")))
                    (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_6")]))))
                (Do (PSetVar (AVar "s_3") (AVar "value_7"))))
             (Bind "value_9"
                (Bind "on_8"
                   (Do (PHeld (AVar "i_2")))
                 (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
              (Do (PSetVar (AVar "i_2") (AVar "value_9"))))))
       (Do (PHeld (AVar "s_3")))))).

Definition init_Edges_new_22 : stmt :=
  Given []
    (Bind "first_4"
       (Bind "on_3"
          (Do (PGetField (AVar "this") "second"))
        (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (1)%Z))])))
     (Bind "_"
        (Do (PSetField (AVar "this") "first" (AVar "first_4")))
      (Bind "_"
         (Do (PSetField (AVar "this") "second" (AVal (vint (5)%Z))))
       (Bind "early_2"
          (Bind "on_1"
             (Do (PGetField (AVar "this") "late"))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_1") [] [(AVal (vint (1)%Z))])))
        (Bind "_"
           (Do (PSetField (AVar "this") "early" (AVar "early_2")))
         (Bind "_"
            (Do (PSetField (AVar "this") "late" (AVal (vint (7)%Z))))
          (Bind "_"
             (Do (PSetField (AVar "this") "log" (AVal (vint (0)%Z))))
           (Give (AVal VUnit))))))))).

Definition m_Edges_keep_23 : stmt :=
  Given ["c_1"; "mark_2"]
    (Bind "_"
       (Do (PSetField (AVar "c_1") "held" (AVar "mark_2")))
     (Give (AVar "c_1"))).

Definition m_Edges_receiver_24 : stmt :=
  Given []
    (Bind "c_1"
       (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVal (vint (0)%Z))]))
     (Bind "i_2"
        (Do (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
      (Bind "_"
         (Bind "test_4"
            (Bind "on_3"
               (Do (PGetField (AVar "c_1") "held"))
             (Do (POut (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVal (vint (0)%Z))])))
          (Truth (AVar "test_4")
             (Bind "on_6"
                (Bind "arg_5"
                   (Bind "_"
                      (Do (PSetVar (AVar "i_2") (AVal (vint (5)%Z))))
                    (Do (PHeld (AVar "i_2"))))
                 (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "keep" "frflow.project.effects.samples.Cell,scala.Int:frflow.project.effects.samples.Cell") (AVar "this") [(AVar "c_1"); (AVar "arg_5")])))
              (Do (PSetField (AVar "on_6") "held" (AVal (vint (2)%Z)))))
             (Give (AVal VUnit))))
       (Bind "on_7"
          (Do (PHeld (AVar "i_2")))
        (Bind "arg_9"
           (Bind "on_8"
              (Do (PGetField (AVar "c_1") "held"))
            (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (10)%Z))])))
         (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))))).

Definition m_Edges_looping_25 : stmt :=
  Given []
    (Bind "c_1"
       (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVal (vint (0)%Z))]))
     (Bind "i_2"
        (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
      (Bind "_"
         (While
            (Bind "on_3"
               (Do (PHeld (AVar "i_2")))
             (Do (POut (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVal (vint (3)%Z))])))
            (Bind "on_7"
               (Bind "arg_6"
                  (Bind "_"
                     (Bind "value_5"
                        (Bind "on_4"
                           (Do (PHeld (AVar "i_2")))
                         (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVal (vint (1)%Z))])))
                      (Do (PSetVar (AVar "i_2") (AVar "value_5"))))
                   (Do (PHeld (AVar "i_2"))))
                (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "keep" "frflow.project.effects.samples.Cell,scala.Int:frflow.project.effects.samples.Cell") (AVar "this") [(AVar "c_1"); (AVar "arg_6")])))
             (Bind "value_8"
                (Do (PHeld (AVar "i_2")))
              (Do (PSetField (AVar "on_7") "held" (AVar "value_8"))))))
       (Bind "on_10"
          (Bind "on_9"
             (Do (PHeld (AVar "i_2")))
           (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (10)%Z))])))
        (Bind "arg_11"
           (Do (PGetField (AVar "c_1") "held"))
         (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_11")]))))))).

Definition m_Edges_cells_26 : stmt :=
  Given []
    (Bind "a_1"
       (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVal (vint (1)%Z))]))
     (Bind "b_2"
        (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVal (vint (1)%Z))]))
      (Bind "_"
         (Do (PSetField (AVar "a_1") "held" (AVal (vint (7)%Z))))
       (Bind "_"
          (Do (PSetField (AVar "b_2") "held" (AVal (vint (7)%Z))))
        (Bind "on_7"
           (Bind "on_4"
              (Bind "test_3"
                 (Do (PCallMethod (Member "frflow.project.effects.samples.Cell" "eq" "frflow.project.effects.samples.Cell:scala.Boolean") (AVar "a_1") [(AVar "b_2")]))
               (Truth (AVar "test_3")
                  (Give (AVal (vint (1)%Z)))
                  (Give (AVal (vint (0)%Z)))))
            (Bind "arg_6"
               (Bind "test_5"
                  (Do (PCallMethod (Member "frflow.project.effects.samples.Cell" "ne" "frflow.project.effects.samples.Cell:scala.Boolean") (AVar "a_1") [(AVar "b_2")]))
                (Truth (AVar "test_5")
                   (Give (AVal (vint (10)%Z)))
                   (Give (AVal (vint (0)%Z)))))
             (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "arg_6")]))))
         (Bind "arg_9"
            (Bind "on_8"
               (Do (PGetField (AVar "a_1") "held"))
             (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (100)%Z))])))
          (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")])))))))).

Definition m_Edges_overloads_27 : stmt :=
  Given []
    (Bind "c_1"
       (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVal (vint (1)%Z))]))
     (Bind "on_8"
        (Bind "on_5"
           (Bind "on_2"
              (Do (PCallMethod (Member "frflow.project.effects.samples.Cell" "add" "scala.Int:scala.Int") (AVar "c_1") [(AVal (vint (2)%Z))]))
            (Bind "arg_4"
               (Bind "on_3"
                  (Do (PCallMethod (Member "frflow.project.effects.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") (AVar "c_1") [(AVal (vint (3)%Z)); (AVal (vint (4)%Z))]))
                (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (100)%Z))])))
             (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")]))))
         (Bind "arg_7"
            (Bind "on_6"
               (Do (PGetField (AVar "this") "early"))
             (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (10000)%Z))])))
          (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
      (Bind "arg_10"
         (Bind "on_9"
            (Do (PGetField (AVar "this") "late"))
          (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (100000)%Z))])))
       (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))).

Definition m_Edges_mark_28 : stmt :=
  Given ["d_1"]
    (Bind "_"
       (Bind "value_4"
          (Bind "on_3"
             (Bind "on_2"
                (Do (PGetField (AVar "this") "log"))
              (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_2") [] [(AVal (vint (10)%Z))])))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "d_1")])))
        (Do (PSetField (AVar "this") "log" (AVar "value_4"))))
     (Give (AVar "d_1"))).

Definition m_Edges_pick_29 : stmt :=
  Given ["c_1"; "d_2"]
    (Bind "_"
       (Bind "value_5"
          (Bind "on_4"
             (Bind "on_3"
                (Do (PGetField (AVar "this") "log"))
              (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (10)%Z))])))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "d_2")])))
        (Do (PSetField (AVar "this") "log" (AVar "value_5"))))
     (Give (AVar "c_1"))).

Definition m_Edges_ordering_30 : stmt :=
  Given []
    (Bind "c_2"
       (Bind "arg_1"
          (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (1)%Z))]))
        (Do (PConstruct "frflow.project.effects.samples.Cell" [] false [(AVar "arg_1")])))
     (Bind "added_6"
        (Bind "on_3"
           (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "pick" "frflow.project.effects.samples.Cell,scala.Int:frflow.project.effects.samples.Cell") (AVar "this") [(AVar "c_2"); (AVal (vint (2)%Z))]))
         (Bind "arg_4"
            (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (3)%Z))]))
          (Bind "arg_5"
             (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (4)%Z))]))
           (Do (PCallMethod (Member "frflow.project.effects.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") (AVar "on_3") [(AVar "arg_4"); (AVar "arg_5")])))))
      (Bind "_"
         (Bind "value_11"
            (Bind "on_7"
               (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (5)%Z))]))
             (Bind "arg_10"
                (Bind "on_8"
                   (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (6)%Z))]))
                 (Bind "arg_9"
                    (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (7)%Z))]))
                  (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_9")]))))
              (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_10")]))))
          (Do (PSetField (AVar "c_2") "held" (AVar "value_11"))))
       (Bind "test_12"
          (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "added_6") [] [(AVal (vint (0)%Z))]))
        (Truth (AVar "test_12")
           (Do (PGetField (AVar "this") "log"))
           (Give (AVal (vint (0)%Z)))))))).

Definition init_Numbers_new_31 : stmt :=
  Given []
    (Give (AVal VUnit)).

Definition m_Numbers_largest_32 : stmt :=
  Given ["a_1"; "b_2"; "c_3"]
    (Bind "best_4"
       (Do (PNewVar "<var>:scala.Int" (AVar "a_1")))
     (Bind "_"
        (Bind "test_6"
           (Bind "arg_5"
              (Do (PHeld (AVar "best_4")))
            (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "b_2") [] [(AVar "arg_5")])))
         (Truth (AVar "test_6")
            (Do (PSetVar (AVar "best_4") (AVar "b_2")))
            (Give (AVal VUnit))))
      (Bind "_"
         (Bind "test_8"
            (Bind "arg_7"
               (Do (PHeld (AVar "best_4")))
             (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "c_3") [] [(AVar "arg_7")])))
          (Truth (AVar "test_8")
             (Do (PSetVar (AVar "best_4") (AVar "c_3")))
             (Give (AVal VUnit))))
       (Do (PHeld (AVar "best_4")))))).

Definition m_Numbers_power_33 : stmt :=
  Given ["base_1"; "n_2"]
    (Bind "result_3"
       (Do (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
     (Bind "left_4"
        (Do (PNewVar "<var>:scala.Int" (AVar "n_2")))
      (Bind "_"
         (While
            (Bind "on_5"
               (Do (PHeld (AVar "left_4")))
             (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_5") [] [(AVal (vint (0)%Z))])))
            (Bind "_"
               (Bind "value_7"
                  (Bind "on_6"
                     (Do (PHeld (AVar "result_3")))
                   (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVar "base_1")])))
                (Do (PSetVar (AVar "result_3") (AVar "value_7"))))
             (Bind "value_9"
                (Bind "on_8"
                   (Do (PHeld (AVar "left_4")))
                 (Do (POut (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
              (Do (PSetVar (AVar "left_4") (AVar "value_9"))))))
       (Do (PHeld (AVar "result_3")))))).

Definition m_Numbers_gcd_34 : stmt :=
  Given ["a_1"; "b_2"]
    (Bind "x_3"
       (Do (PNewVar "<var>:scala.Int" (AVar "a_1")))
     (Bind "y_4"
        (Do (PNewVar "<var>:scala.Int" (AVar "b_2")))
      (Bind "_"
         (While
            (Bind "on_5"
               (Do (PHeld (AVar "x_3")))
             (Bind "arg_6"
                (Do (PHeld (AVar "y_4")))
              (Do (POut (Member "scala.Int" "!=" "scala.Int:scala.Boolean") (AVar "on_5") [] [(AVar "arg_6")]))))
            (Bind "test_9"
               (Bind "on_7"
                  (Do (PHeld (AVar "x_3")))
                (Bind "arg_8"
                   (Do (PHeld (AVar "y_4")))
                 (Do (POut (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_7") [] [(AVar "arg_8")]))))
             (Truth (AVar "test_9")
                (Bind "value_12"
                   (Bind "on_10"
                      (Do (PHeld (AVar "x_3")))
                    (Bind "arg_11"
                       (Do (PHeld (AVar "y_4")))
                     (Do (POut (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_11")]))))
                 (Do (PSetVar (AVar "x_3") (AVar "value_12"))))
                (Bind "value_15"
                   (Bind "on_13"
                      (Do (PHeld (AVar "y_4")))
                    (Bind "arg_14"
                       (Do (PHeld (AVar "x_3")))
                     (Do (POut (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_14")]))))
                 (Do (PSetVar (AVar "y_4") (AVar "value_15")))))))
       (Do (PHeld (AVar "x_3")))))).

Definition m_Numbers_triangle_35 : stmt :=
  Given ["rows_1"]
    (Bind "total_2"
       (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "row_3"
        (Do (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
      (Bind "_"
         (While
            (Bind "on_4"
               (Do (PHeld (AVar "row_3")))
             (Do (POut (Member "scala.Int" "<=" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "rows_1")])))
            (Bind "column_5"
               (Do (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
             (Bind "_"
                (While
                   (Bind "on_6"
                      (Do (PHeld (AVar "column_5")))
                    (Bind "arg_7"
                       (Do (PHeld (AVar "row_3")))
                     (Do (POut (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_6") [] [(AVar "arg_7")]))))
                   (Bind "_"
                      (Bind "value_9"
                         (Bind "on_8"
                            (Do (PHeld (AVar "total_2")))
                          (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
                       (Do (PSetVar (AVar "total_2") (AVar "value_9"))))
                    (Bind "value_11"
                       (Bind "on_10"
                          (Do (PHeld (AVar "column_5")))
                        (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVal (vint (1)%Z))])))
                     (Do (PSetVar (AVar "column_5") (AVar "value_11"))))))
              (Bind "value_13"
                 (Bind "on_12"
                    (Do (PHeld (AVar "row_3")))
                  (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_12") [] [(AVal (vint (1)%Z))])))
               (Do (PSetVar (AVar "row_3") (AVar "value_13")))))))
       (Do (PHeld (AVar "total_2")))))).

Definition m_Numbers_signOf_36 : stmt :=
  Given ["n_1"]
    (Bind "test_2"
       (Do (POut (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (Truth (AVar "test_2")
        (Give (AVal (vint (-1)%Z)))
        (Bind "test_3"
           (Do (POut (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
         (Truth (AVar "test_3")
            (Give (AVal (vint (0)%Z)))
            (Give (AVal (vint (1)%Z))))))).

Definition m_Numbers_either_40 : stmt :=
  Given ["a_1"; "b_2"]
    (Bind "on_3"
       (OutLazy (Member "scala.Boolean" "||" "scala.Boolean:scala.Boolean") (AVar "a_1") []
          [
            inl (AByName (Local "<by-name>" 37) [("a#17", (AVar "a_1")); ("b#18", (AVar "b_2")); ("this:frflow.project.effects.samples.Numbers", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
          ])
     (OutLazy (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_3") []
        [
          inl (AByName (Local "<by-name>" 38) [("a#17", (AVar "a_1")); ("b#18", (AVar "b_2")); ("this:frflow.project.effects.samples.Numbers", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
        ])).

Definition by_name_37 : stmt :=
  Give (AFound "b#18").

Definition by_name_39 : stmt :=
  Give (AFound "b#18").

Definition by_name_38 : stmt :=
  Bind "on_1"
    (OutLazy (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AFound "a#17") []
       [
         inl (AByName (Local "<by-name>" 39) [] true)
       ])
  (Do (POut (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_1") [] [])).

Definition init_Pair_new_41 : stmt :=
  Given ["left_1"; "right_2"]
    (Bind "_"
       (Do (PSetField (AVar "this") "left" (AVar "left_1")))
     (Bind "_"
        (Do (PSetField (AVar "this") "right" (AVar "right_2")))
      (Give (AVal VUnit)))).

Definition m_Pair_bump_42 : stmt :=
  Given []
    (Bind "on_2"
       (Bind "on_1"
          (Do (PGetField (AVar "this") "left"))
        (Do (PCallMethod (Member "frflow.project.effects.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_1") [(AVal (vint (1)%Z))])))
     (Bind "arg_4"
        (Bind "on_3"
           (Do (PGetField (AVar "this") "right"))
         (Do (PCallMethod (Member "frflow.project.effects.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_3") [(AVal (vint (2)%Z))])))
      (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")])))).

Definition m_Pair_same_43 : stmt :=
  Given []
    (Bind "left_1"
       (Do (PGetField (AVar "this") "left"))
     (Bind "arg_2"
        (Do (PGetField (AVar "this") "right"))
      (Do (PSame (AVar "left_1") (AVar "arg_2"))))).

Definition init_Scenarios_new_44 : stmt :=
  Given []
    (Give (AVal VUnit)).

Definition m_Scenarios_counters_45 : stmt :=
  Given []
    (Bind "pair_3"
       (Bind "arg_1"
          (Do (PConstruct "frflow.project.effects.samples.Counter" [] false [(AVal (vint (10)%Z))]))
        (Bind "arg_2"
           (Do (PConstruct "frflow.project.effects.samples.Counter" [] false [(AVal (vint (20)%Z))]))
         (Do (PConstruct "frflow.project.effects.samples.Pair" [] false [(AVar "arg_1"); (AVar "arg_2")]))))
     (Bind "on_7"
        (Bind "on_4"
           (Do (PCallMethod (Member "frflow.project.effects.samples.Pair" "bump" ":scala.Int") (AVar "pair_3") []))
         (Bind "arg_6"
            (Bind "on_5"
               (Do (PGetField (AVar "pair_3") "left"))
             (Do (PCallMethod (Member "frflow.project.effects.samples.Counter" "sumTo" "scala.Int:scala.Int") (AVar "on_5") [(AVal (vint (5)%Z))])))
          (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "arg_6")]))))
      (Bind "arg_9"
         (Bind "on_8"
            (Do (PGetField (AVar "pair_3") "right"))
          (Do (PCallMethod (Member "frflow.project.effects.samples.Counter" "current" ":scala.Int") (AVar "on_8") [])))
       (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))).

Definition m_Scenarios_sharing_46 : stmt :=
  Given []
    (Bind "one_1"
       (Do (PConstruct "frflow.project.effects.samples.Counter" [] false [(AVal (vint (1)%Z))]))
     (Bind "pair_2"
        (Do (PConstruct "frflow.project.effects.samples.Pair" [] false [(AVar "one_1"); (AVar "one_1")]))
      (Bind "bumped_3"
         (Do (PCallMethod (Member "frflow.project.effects.samples.Pair" "bump" ":scala.Int") (AVar "pair_2") []))
       (Bind "test_4"
          (Do (PCallMethod (Member "frflow.project.effects.samples.Pair" "same" ":scala.Boolean") (AVar "pair_2") []))
        (Truth (AVar "test_4")
           (Bind "arg_5"
              (Do (PCallMethod (Member "frflow.project.effects.samples.Counter" "current" ":scala.Int") (AVar "one_1") []))
            (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "bumped_3") [] [(AVar "arg_5")])))
           (Give (AVal (vint (0)%Z)))))))).

Definition m_Scenarios_banking_47 : stmt :=
  Given []
    (Bind "a_1"
       (Do (PConstruct "frflow.project.effects.samples.Account" [] false [(AVal (vint (100)%Z))]))
     (Bind "b_2"
        (Do (PConstruct "frflow.project.effects.samples.Account" [] false [(AVal (vint (5)%Z))]))
      (Bind "bank_3"
         (Do (PConstruct "frflow.project.effects.samples.Bank" [] false [(AVar "a_1"); (AVar "b_2")]))
       (Bind "moved_5"
          (Bind "test_4"
             (Do (PCallMethod (Member "frflow.project.effects.samples.Bank" "transfer" "scala.Int:scala.Boolean") (AVar "bank_3") [(AVal (vint (30)%Z))]))
           (Truth (AVar "test_4")
              (Give (AVal (vint (1)%Z)))
              (Give (AVal (vint (0)%Z)))))
        (Bind "again_7"
           (Bind "test_6"
              (Do (PCallMethod (Member "frflow.project.effects.samples.Bank" "transfer" "scala.Int:scala.Boolean") (AVar "bank_3") [(AVal (vint (500)%Z))]))
            (Truth (AVar "test_6")
               (Give (AVal (vint (1)%Z)))
               (Give (AVal (vint (0)%Z)))))
         (Bind "on_15"
            (Bind "on_12"
               (Bind "on_9"
                  (Bind "arg_8"
                     (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "again_7") [] [(AVal (vint (10)%Z))]))
                   (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "moved_5") [] [(AVar "arg_8")])))
                (Bind "arg_11"
                   (Bind "on_10"
                      (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "total" ":scala.Int") (AVar "a_1") []))
                    (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_10") [] [(AVal (vint (100)%Z))])))
                 (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_9") [] [(AVar "arg_11")]))))
             (Bind "arg_14"
                (Bind "on_13"
                   (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "total" ":scala.Int") (AVar "b_2") []))
                 (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_13") [] [(AVal (vint (10000)%Z))])))
              (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_12") [] [(AVar "arg_14")]))))
          (Bind "arg_17"
             (Bind "on_16"
                (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "refusals" ":scala.Int") (AVar "a_1") []))
              (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_16") [] [(AVal (vint (1000000)%Z))])))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_15") [] [(AVar "arg_17")]))))))))).

Definition m_Scenarios_draining_48 : stmt :=
  Given []
    (Bind "a_1"
       (Do (PConstruct "frflow.project.effects.samples.Account" [] false [(AVal (vint (50)%Z))]))
     (Bind "b_2"
        (Do (PConstruct "frflow.project.effects.samples.Account" [] false [(AVal (vint (0)%Z))]))
      (Bind "bank_3"
         (Do (PConstruct "frflow.project.effects.samples.Bank" [] false [(AVar "a_1"); (AVar "b_2")]))
       (Bind "some_4"
          (Do (PCallMethod (Member "frflow.project.effects.samples.Bank" "drainAtMost" "scala.Int,scala.Int:scala.Int") (AVar "bank_3") [(AVal (vint (7)%Z)); (AVal (vint (3)%Z))]))
        (Bind "rest_5"
           (Do (PCallMethod (Member "frflow.project.effects.samples.Bank" "drain" "scala.Int:scala.Int") (AVar "bank_3") [(AVal (vint (7)%Z))]))
         (Bind "on_13"
            (Bind "on_10"
               (Bind "on_7"
                  (Bind "arg_6"
                     (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "rest_5") [] [(AVal (vint (100)%Z))]))
                   (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "some_4") [] [(AVar "arg_6")])))
                (Bind "arg_9"
                   (Bind "on_8"
                      (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "total" ":scala.Int") (AVar "a_1") []))
                    (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (10000)%Z))])))
                 (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))
             (Bind "arg_12"
                (Bind "on_11"
                   (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "total" ":scala.Int") (AVar "b_2") []))
                 (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_11") [] [(AVal (vint (100000)%Z))])))
              (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_12")]))))
          (Bind "arg_15"
             (Bind "on_14"
                (Do (PCallMethod (Member "frflow.project.effects.samples.Account" "refusals" ":scala.Int") (AVar "a_1") []))
              (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_14") [] [(AVal (vint (10000000)%Z))])))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_15")]))))))))).

Definition m_Scenarios_computing_50 : stmt :=
  Given []
    (Bind "n_1"
       (Do (PConstruct "frflow.project.effects.samples.Numbers" [] false []))
     (Bind "truths_4"
        (Bind "test_3"
           (Bind "on_2"
              (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (AVar "n_1") [(AVal (VBool true)); (AVal (VBool false))]))
            (OutLazy (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_2") []
               [
                 inl (AByName (Local "<by-name>" 49) [("n#14", (AVar "n_1")); ("this:frflow.project.effects.samples.Scenarios", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
               ]))
         (Truth (AVar "test_3")
            (Give (AVal (vint (1)%Z)))
            (Give (AVal (vint (0)%Z)))))
      (Bind "on_13"
         (Bind "on_11"
            (Bind "on_8"
               (Bind "on_5"
                  (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "largest" "scala.Int,scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (3)%Z)); (AVal (vint (9)%Z)); (AVal (vint (4)%Z))]))
                (Bind "arg_7"
                   (Bind "on_6"
                      (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "gcd" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (84)%Z)); (AVal (vint (36)%Z))]))
                    (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (10)%Z))])))
                 (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
             (Bind "arg_10"
                (Bind "on_9"
                   (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "triangle" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (6)%Z))]))
                 (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (1000)%Z))])))
              (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))
          (Bind "arg_12"
             (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "signOf" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-5)%Z))]))
           (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_11") [] [(AVar "arg_12")]))))
       (Bind "arg_14"
          (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "truths_4") [] [(AVal (vint (100000)%Z))]))
        (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_14")])))))).

Definition by_name_49 : stmt :=
  Bind "on_1"
    (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (AFound "n#14") [(AVal (VBool true)); (AVal (VBool true))]))
  (Do (POut (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_1") [] [])).

Definition m_Scenarios_wrapping_51 : stmt :=
  Given []
    (Bind "n_1"
       (Do (PConstruct "frflow.project.effects.samples.Numbers" [] false []))
     (Bind "on_2"
        (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (7)%Z)); (AVal (vint (20)%Z))]))
      (Bind "arg_3"
         (Do (PCallMethod (Member "frflow.project.effects.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-3)%Z)); (AVal (vint (31)%Z))]))
       (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_3")]))))).

Definition m_Scenarios_edges_52 : stmt :=
  Given []
    (Bind "e_1"
       (Do (PConstruct "frflow.project.effects.samples.Edges" [] false []))
     (Bind "on_8"
        (Bind "on_5"
           (Bind "on_2"
              (Do (PGetField (AVar "e_1") "first"))
            (Bind "arg_4"
               (Bind "on_3"
                  (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "receiver" ":scala.Int") (AVar "e_1") []))
                (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (10)%Z))])))
             (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")]))))
         (Bind "arg_7"
            (Bind "on_6"
               (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "looping" ":scala.Int") (AVar "e_1") []))
             (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (1000)%Z))])))
          (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
      (Bind "arg_10"
         (Bind "on_9"
            (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "cells" ":scala.Int") (AVar "e_1") []))
          (Do (POut (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (100000)%Z))])))
       (Do (POut (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))).

Definition m_Scenarios_naming_53 : stmt :=
  Given []
    (Bind "on_1"
       (Do (PConstruct "frflow.project.effects.samples.Edges" [] false []))
     (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "overloads" ":scala.Int") (AVar "on_1") []))).

Definition m_Scenarios_ordering_54 : stmt :=
  Given []
    (Bind "on_1"
       (Do (PConstruct "frflow.project.effects.samples.Edges" [] false []))
     (Do (PCallMethod (Member "frflow.project.effects.samples.Edges" "ordering" ":scala.Int") (AVar "on_1") []))).

Definition Code_units : units := Units
  (fun s =>
    if sym_eqb s (Member "frflow.project.effects.samples.Account" "withdraw" "scala.Int:scala.Boolean") then Some m_Account_withdraw_3 else
    if sym_eqb s (Member "frflow.project.effects.samples.Account" "deposit" "scala.Int:scala.Unit") then Some m_Account_deposit_4 else
    if sym_eqb s (Member "frflow.project.effects.samples.Account" "total" ":scala.Int") then Some m_Account_total_5 else
    if sym_eqb s (Member "frflow.project.effects.samples.Account" "refusals" ":scala.Int") then Some m_Account_refusals_6 else
    if sym_eqb s (Member "frflow.project.effects.samples.Bank" "transfer" "scala.Int:scala.Boolean") then Some m_Bank_transfer_8 else
    if sym_eqb s (Member "frflow.project.effects.samples.Bank" "drain" "scala.Int:scala.Int") then Some m_Bank_drain_9 else
    if sym_eqb s (Member "frflow.project.effects.samples.Bank" "drainAtMost" "scala.Int,scala.Int:scala.Int") then Some m_Bank_drainAtMost_11 else
    if sym_eqb s (Member "frflow.project.effects.samples.Cell" "held_=" "scala.Int:scala.Unit") then Some m_Cell_held___13 else
    if sym_eqb s (Member "frflow.project.effects.samples.Cell" "eq" "frflow.project.effects.samples.Cell:scala.Boolean") then Some m_Cell_eq_14 else
    if sym_eqb s (Member "frflow.project.effects.samples.Cell" "ne" "frflow.project.effects.samples.Cell:scala.Boolean") then Some m_Cell_ne_15 else
    if sym_eqb s (Member "frflow.project.effects.samples.Cell" "add" "scala.Int:scala.Int") then Some m_Cell_add_16 else
    if sym_eqb s (Member "frflow.project.effects.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") then Some m_Cell_add_17 else
    if sym_eqb s (Member "frflow.project.effects.samples.Counter" "increment" "scala.Int:scala.Int") then Some m_Counter_increment_19 else
    if sym_eqb s (Member "frflow.project.effects.samples.Counter" "current" ":scala.Int") then Some m_Counter_current_20 else
    if sym_eqb s (Member "frflow.project.effects.samples.Counter" "sumTo" "scala.Int:scala.Int") then Some m_Counter_sumTo_21 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "keep" "frflow.project.effects.samples.Cell,scala.Int:frflow.project.effects.samples.Cell") then Some m_Edges_keep_23 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "receiver" ":scala.Int") then Some m_Edges_receiver_24 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "looping" ":scala.Int") then Some m_Edges_looping_25 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "cells" ":scala.Int") then Some m_Edges_cells_26 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "overloads" ":scala.Int") then Some m_Edges_overloads_27 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "mark" "scala.Int:scala.Int") then Some m_Edges_mark_28 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "pick" "frflow.project.effects.samples.Cell,scala.Int:frflow.project.effects.samples.Cell") then Some m_Edges_pick_29 else
    if sym_eqb s (Member "frflow.project.effects.samples.Edges" "ordering" ":scala.Int") then Some m_Edges_ordering_30 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "largest" "scala.Int,scala.Int,scala.Int:scala.Int") then Some m_Numbers_largest_32 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") then Some m_Numbers_power_33 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "gcd" "scala.Int,scala.Int:scala.Int") then Some m_Numbers_gcd_34 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "triangle" "scala.Int:scala.Int") then Some m_Numbers_triangle_35 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "signOf" "scala.Int:scala.Int") then Some m_Numbers_signOf_36 else
    if sym_eqb s (Member "frflow.project.effects.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") then Some m_Numbers_either_40 else
    if sym_eqb s (Member "frflow.project.effects.samples.Pair" "bump" ":scala.Int") then Some m_Pair_bump_42 else
    if sym_eqb s (Member "frflow.project.effects.samples.Pair" "same" ":scala.Boolean") then Some m_Pair_same_43 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "counters" ":scala.Int") then Some m_Scenarios_counters_45 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "sharing" ":scala.Int") then Some m_Scenarios_sharing_46 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "banking" ":scala.Int") then Some m_Scenarios_banking_47 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "draining" ":scala.Int") then Some m_Scenarios_draining_48 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "computing" ":scala.Int") then Some m_Scenarios_computing_50 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "wrapping" ":scala.Int") then Some m_Scenarios_wrapping_51 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "edges" ":scala.Int") then Some m_Scenarios_edges_52 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "naming" ":scala.Int") then Some m_Scenarios_naming_53 else
    if sym_eqb s (Member "frflow.project.effects.samples.Scenarios" "ordering" ":scala.Int") then Some m_Scenarios_ordering_54 else
    None)
  (fun cls =>
    if String.eqb cls "frflow.project.effects.samples.Account" then Some init_Account_new_1 else
    if String.eqb cls "frflow.project.effects.samples.Bank" then Some init_Bank_new_7 else
    if String.eqb cls "frflow.project.effects.samples.Cell" then Some init_Cell_new_12 else
    if String.eqb cls "frflow.project.effects.samples.Counter" then Some init_Counter_new_18 else
    if String.eqb cls "frflow.project.effects.samples.Edges" then Some init_Edges_new_22 else
    if String.eqb cls "frflow.project.effects.samples.Numbers" then Some init_Numbers_new_31 else
    if String.eqb cls "frflow.project.effects.samples.Pair" then Some init_Pair_new_41 else
    if String.eqb cls "frflow.project.effects.samples.Scenarios" then Some init_Scenarios_new_44 else
    None)
  (fun s =>
    None)
  (fun s =>
    if sym_eqb s (Local "<by-name>" 2) then Some by_name_2 else
    if sym_eqb s (Local "<by-name>" 10) then Some by_name_10 else
    if sym_eqb s (Local "<by-name>" 37) then Some by_name_37 else
    if sym_eqb s (Local "<by-name>" 39) then Some by_name_39 else
    if sym_eqb s (Local "<by-name>" 38) then Some by_name_38 else
    if sym_eqb s (Local "<by-name>" 49) then Some by_name_49 else
    None).

(** The definitions from outside the code calls, each with the arguments the staging took it to take
    unevaluated: the library says the same of each. *)
Definition Code_outside : list (sym * list bool) :=
  [((Member "scala.Int" ">=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean"), [true]);
   ((Member "scala.Int" ">" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "-" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "+" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "<" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "==" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "*" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "!=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "<=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Boolean" "||" "scala.Boolean:scala.Boolean"), [true]);
   ((Member "scala.Boolean" "unary_!" ":scala.Boolean"), [])].

Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.
Proof. vm_compute. reflexivity. Qed.
