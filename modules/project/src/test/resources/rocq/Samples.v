(** Statements: 54 units. Not read into a statement: 0. *)

From Stdlib Require Import String List ZArith.
Require Import FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Code.Ir.
Require FrFlow.Code.Prims.
Import ListNotations.
Open Scope string_scope.

Definition init_Account_new_1 : stmt :=
  Fun ["opening_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "opening" (AVar "opening_1")))
     (Bind "balance_2"
        (Op (PGetField (AVar "this") "opening"))
      (Bind "_"
         (Op (PSetField (AVar "this") "balance" (AVar "balance_2")))
       (Bind "_"
          (Op (PSetField (AVar "this") "refused" (AVal (vint (0)%Z))))
        (Return (AVal VUnit)))))).

Definition m_Account_withdraw_3 : stmt :=
  Fun ["n_1"]
    (Bind "test_4"
       (Bind "on_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "balance"))
           (Op (PCallExtern (Member "scala.Int" ">=" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "n_1")])))
        (CallByName (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_3") []
           [
             inl (AThunk (Local "<by-name>" 2) [("n#1", (AVar "n_1")); ("this:frflow.project.rocq.samples.Account", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
           ]))
     (If (AVar "test_4")
        (Bind "_"
           (Bind "value_6"
              (Bind "on_5"
                 (Op (PGetField (AVar "this") "balance"))
               (Op (PCallExtern (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "n_1")])))
            (Op (PSetField (AVar "this") "balance" (AVar "value_6"))))
         (Return (AVal (VBool true))))
        (Bind "_"
           (Bind "value_8"
              (Bind "on_7"
                 (Op (PGetField (AVar "this") "refused"))
               (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
            (Op (PSetField (AVar "this") "refused" (AVar "value_8"))))
         (Return (AVal (VBool false)))))).

Definition by_name_2 : stmt :=
  Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (ACaptured "n#1") [] [(AVal (vint (0)%Z))]).

Definition m_Account_deposit_4 : stmt :=
  Fun ["n_1"]
    (Bind "test_2"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (If (AVar "test_2")
        (Bind "value_4"
           (Bind "on_3"
              (Op (PGetField (AVar "this") "balance"))
            (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "n_1")])))
         (Op (PSetField (AVar "this") "balance" (AVar "value_4"))))
        (Return (AVal VUnit)))).

Definition m_Account_total_5 : stmt :=
  Fun []
    (Op (PGetField (AVar "this") "balance")).

Definition m_Account_refusals_6 : stmt :=
  Fun []
    (Op (PGetField (AVar "this") "refused")).

Definition init_Bank_new_7 : stmt :=
  Fun ["from_1"; "to_2"]
    (Bind "_"
       (Op (PSetField (AVar "this") "from" (AVar "from_1")))
     (Bind "_"
        (Op (PSetField (AVar "this") "to" (AVar "to_2")))
      (Return (AVal VUnit)))).

Definition m_Bank_transfer_8 : stmt :=
  Fun ["n_1"]
    (Bind "ok_3"
       (Bind "on_2"
          (Op (PGetField (AVar "this") "from"))
        (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_2") [(AVar "n_1")])))
     (Bind "_"
        (If (AVar "ok_3")
           (Bind "on_4"
              (Op (PGetField (AVar "this") "to"))
            (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_4") [(AVar "n_1")])))
           (Return (AVal VUnit)))
      (Return (AVar "ok_3")))).

Definition m_Bank_drain_9 : stmt :=
  Fun ["step_1"]
    (Bind "moved_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_3"
              (Op (PGetField (AVar "this") "from"))
            (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_3") [(AVar "step_1")])))
           (Bind "_"
              (Bind "on_4"
                 (Op (PGetField (AVar "this") "to"))
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_4") [(AVar "step_1")])))
            (Bind "value_6"
               (Bind "on_5"
                  (Op (PGetVar (AVar "moved_2")))
                (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "step_1")])))
             (Op (PSetVar (AVar "moved_2") (AVar "value_6"))))))
      (Op (PGetVar (AVar "moved_2"))))).

Definition m_Bank_drainAtMost_11 : stmt :=
  Fun ["step_1"; "times_2"]
    (Bind "done_3"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_5"
              (Bind "on_4"
                 (Op (PGetVar (AVar "done_3")))
               (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "times_2")])))
            (CallByName (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_5") []
               [
                 inl (AThunk (Local "<by-name>" 10) [("done#8", (AVar "done_3")); ("step#6", (AVar "step_1")); ("this:frflow.project.rocq.samples.Bank", (AVar "this")); ("this:java.lang.Object", (AVar "this")); ("times#7", (AVar "times_2"))] true)
               ]))
           (Bind "_"
              (Bind "on_6"
                 (Op (PGetField (AVar "this") "to"))
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_6") [(AVar "step_1")])))
            (Bind "value_8"
               (Bind "on_7"
                  (Op (PGetVar (AVar "done_3")))
                (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
             (Op (PSetVar (AVar "done_3") (AVar "value_8"))))))
      (Op (PGetVar (AVar "done_3"))))).

Definition by_name_10 : stmt :=
  Bind "on_1"
    (Op (PGetField (ACaptured "this:frflow.project.rocq.samples.Bank") "from"))
  (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_1") [(ACaptured "step#6")])).

Definition init_Cell_new_12 : stmt :=
  Fun ["start_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "held_2"
        (Op (PGetField (AVar "this") "start"))
      (Bind "_"
         (Op (PSetField (AVar "this") "held" (AVar "held_2")))
       (Return (AVal VUnit))))).

Definition m_Cell_held___13 : stmt :=
  Fun ["x_1_1"]
    (Return (AVal VUnit)).

Definition m_Cell_eq_14 : stmt :=
  Fun ["other_1"]
    (Bind "on_2"
       (Op (PGetField (AVar "this") "held"))
     (Bind "arg_3"
        (Op (PGetField (AVar "other_1") "held"))
      (Op (PCallExtern (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "arg_3")])))).

Definition m_Cell_ne_15 : stmt :=
  Fun ["other_1"]
    (Return (AVal (VBool false))).

Definition m_Cell_add_16 : stmt :=
  Fun ["n_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "held"))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "n_1")])))
        (Op (PSetField (AVar "this") "held" (AVar "value_3"))))
     (Op (PGetField (AVar "this") "held"))).

Definition m_Cell_add_17 : stmt :=
  Fun ["n_1"; "times_2"]
    (Bind "left_3"
       (Op (PNewVar "<var>:scala.Int" (AVar "times_2")))
     (Bind "_"
        (While
           (Bind "on_4"
              (Op (PGetVar (AVar "left_3")))
            (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVal (vint (0)%Z))])))
           (Bind "_"
              (Bind "value_6"
                 (Bind "on_5"
                    (Op (PGetField (AVar "this") "held"))
                  (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "n_1")])))
               (Op (PSetField (AVar "this") "held" (AVar "value_6"))))
            (Bind "value_8"
               (Bind "on_7"
                  (Op (PGetVar (AVar "left_3")))
                (Op (PCallExtern (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (1)%Z))])))
             (Op (PSetVar (AVar "left_3") (AVar "value_8"))))))
      (Op (PGetField (AVar "this") "held")))).

Definition init_Counter_new_18 : stmt :=
  Fun ["start_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "count_2"
        (Op (PGetField (AVar "this") "start"))
      (Bind "_"
         (Op (PSetField (AVar "this") "count" (AVar "count_2")))
       (Return (AVal VUnit))))).

Definition m_Counter_increment_19 : stmt :=
  Fun ["by_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "count"))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "by_1")])))
        (Op (PSetField (AVar "this") "count" (AVar "value_3"))))
     (Op (PGetField (AVar "this") "count"))).

Definition m_Counter_current_20 : stmt :=
  Fun []
    (Op (PGetField (AVar "this") "count")).

Definition m_Counter_sumTo_21 : stmt :=
  Fun ["n_1"]
    (Bind "i_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "s_3"
        (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
      (Bind "_"
         (While
            (Bind "on_4"
               (Op (PGetVar (AVar "i_2")))
             (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "n_1")])))
            (Bind "_"
               (Bind "value_7"
                  (Bind "on_5"
                     (Op (PGetVar (AVar "s_3")))
                   (Bind "arg_6"
                      (Op (PGetVar (AVar "i_2")))
                    (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_6")]))))
                (Op (PSetVar (AVar "s_3") (AVar "value_7"))))
             (Bind "value_9"
                (Bind "on_8"
                   (Op (PGetVar (AVar "i_2")))
                 (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
              (Op (PSetVar (AVar "i_2") (AVar "value_9"))))))
       (Op (PGetVar (AVar "s_3")))))).

Definition init_Edges_new_22 : stmt :=
  Fun []
    (Bind "first_4"
       (Bind "on_3"
          (Op (PGetField (AVar "this") "second"))
        (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (1)%Z))])))
     (Bind "_"
        (Op (PSetField (AVar "this") "first" (AVar "first_4")))
      (Bind "_"
         (Op (PSetField (AVar "this") "second" (AVal (vint (5)%Z))))
       (Bind "early_2"
          (Bind "on_1"
             (Op (PGetField (AVar "this") "late"))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_1") [] [(AVal (vint (1)%Z))])))
        (Bind "_"
           (Op (PSetField (AVar "this") "early" (AVar "early_2")))
         (Bind "_"
            (Op (PSetField (AVar "this") "late" (AVal (vint (7)%Z))))
          (Bind "_"
             (Op (PSetField (AVar "this") "log" (AVal (vint (0)%Z))))
           (Return (AVal VUnit))))))))).

Definition m_Edges_keep_23 : stmt :=
  Fun ["c_1"; "mark_2"]
    (Bind "_"
       (Op (PSetField (AVar "c_1") "held" (AVar "mark_2")))
     (Return (AVar "c_1"))).

Definition m_Edges_receiver_24 : stmt :=
  Fun []
    (Bind "c_1"
       (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVal (vint (0)%Z))]))
     (Bind "i_2"
        (Op (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
      (Bind "_"
         (Bind "test_4"
            (Bind "on_3"
               (Op (PGetField (AVar "c_1") "held"))
             (Op (PCallExtern (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVal (vint (0)%Z))])))
          (If (AVar "test_4")
             (Bind "on_6"
                (Bind "arg_5"
                   (Bind "_"
                      (Op (PSetVar (AVar "i_2") (AVal (vint (5)%Z))))
                    (Op (PGetVar (AVar "i_2"))))
                 (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "keep" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell") (AVar "this") [(AVar "c_1"); (AVar "arg_5")])))
              (Op (PSetField (AVar "on_6") "held" (AVal (vint (2)%Z)))))
             (Return (AVal VUnit))))
       (Bind "on_7"
          (Op (PGetVar (AVar "i_2")))
        (Bind "arg_9"
           (Bind "on_8"
              (Op (PGetField (AVar "c_1") "held"))
            (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (10)%Z))])))
         (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))))).

Definition m_Edges_looping_25 : stmt :=
  Fun []
    (Bind "c_1"
       (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVal (vint (0)%Z))]))
     (Bind "i_2"
        (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
      (Bind "_"
         (While
            (Bind "on_3"
               (Op (PGetVar (AVar "i_2")))
             (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVal (vint (3)%Z))])))
            (Bind "on_7"
               (Bind "arg_6"
                  (Bind "_"
                     (Bind "value_5"
                        (Bind "on_4"
                           (Op (PGetVar (AVar "i_2")))
                         (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVal (vint (1)%Z))])))
                      (Op (PSetVar (AVar "i_2") (AVar "value_5"))))
                   (Op (PGetVar (AVar "i_2"))))
                (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "keep" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell") (AVar "this") [(AVar "c_1"); (AVar "arg_6")])))
             (Bind "value_8"
                (Op (PGetVar (AVar "i_2")))
              (Op (PSetField (AVar "on_7") "held" (AVar "value_8"))))))
       (Bind "on_10"
          (Bind "on_9"
             (Op (PGetVar (AVar "i_2")))
           (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (10)%Z))])))
        (Bind "arg_11"
           (Op (PGetField (AVar "c_1") "held"))
         (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_11")]))))))).

Definition m_Edges_cells_26 : stmt :=
  Fun []
    (Bind "a_1"
       (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVal (vint (1)%Z))]))
     (Bind "b_2"
        (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVal (vint (1)%Z))]))
      (Bind "_"
         (Op (PSetField (AVar "a_1") "held" (AVal (vint (7)%Z))))
       (Bind "_"
          (Op (PSetField (AVar "b_2") "held" (AVal (vint (7)%Z))))
        (Bind "on_7"
           (Bind "on_4"
              (Bind "test_3"
                 (Op (PCallMethod (Member "frflow.project.rocq.samples.Cell" "eq" "frflow.project.rocq.samples.Cell:scala.Boolean") (AVar "a_1") [(AVar "b_2")]))
               (If (AVar "test_3")
                  (Return (AVal (vint (1)%Z)))
                  (Return (AVal (vint (0)%Z)))))
            (Bind "arg_6"
               (Bind "test_5"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Cell" "ne" "frflow.project.rocq.samples.Cell:scala.Boolean") (AVar "a_1") [(AVar "b_2")]))
                (If (AVar "test_5")
                   (Return (AVal (vint (10)%Z)))
                   (Return (AVal (vint (0)%Z)))))
             (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "arg_6")]))))
         (Bind "arg_9"
            (Bind "on_8"
               (Op (PGetField (AVar "a_1") "held"))
             (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (100)%Z))])))
          (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")])))))))).

Definition m_Edges_overloads_27 : stmt :=
  Fun []
    (Bind "c_1"
       (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVal (vint (1)%Z))]))
     (Bind "on_8"
        (Bind "on_5"
           (Bind "on_2"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Cell" "add" "scala.Int:scala.Int") (AVar "c_1") [(AVal (vint (2)%Z))]))
            (Bind "arg_4"
               (Bind "on_3"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") (AVar "c_1") [(AVal (vint (3)%Z)); (AVal (vint (4)%Z))]))
                (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (100)%Z))])))
             (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")]))))
         (Bind "arg_7"
            (Bind "on_6"
               (Op (PGetField (AVar "this") "early"))
             (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (10000)%Z))])))
          (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
      (Bind "arg_10"
         (Bind "on_9"
            (Op (PGetField (AVar "this") "late"))
          (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (100000)%Z))])))
       (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))).

Definition m_Edges_mark_28 : stmt :=
  Fun ["d_1"]
    (Bind "_"
       (Bind "value_4"
          (Bind "on_3"
             (Bind "on_2"
                (Op (PGetField (AVar "this") "log"))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_2") [] [(AVal (vint (10)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "d_1")])))
        (Op (PSetField (AVar "this") "log" (AVar "value_4"))))
     (Return (AVar "d_1"))).

Definition m_Edges_pick_29 : stmt :=
  Fun ["c_1"; "d_2"]
    (Bind "_"
       (Bind "value_5"
          (Bind "on_4"
             (Bind "on_3"
                (Op (PGetField (AVar "this") "log"))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (10)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "d_2")])))
        (Op (PSetField (AVar "this") "log" (AVar "value_5"))))
     (Return (AVar "c_1"))).

Definition m_Edges_ordering_30 : stmt :=
  Fun []
    (Bind "c_2"
       (Bind "arg_1"
          (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (1)%Z))]))
        (Op (PNew "frflow.project.rocq.samples.Cell" [] false [(AVar "arg_1")])))
     (Bind "added_6"
        (Bind "on_3"
           (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "pick" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell") (AVar "this") [(AVar "c_2"); (AVal (vint (2)%Z))]))
         (Bind "arg_4"
            (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (3)%Z))]))
          (Bind "arg_5"
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (4)%Z))]))
           (Op (PCallMethod (Member "frflow.project.rocq.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") (AVar "on_3") [(AVar "arg_4"); (AVar "arg_5")])))))
      (Bind "_"
         (Bind "value_11"
            (Bind "on_7"
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (5)%Z))]))
             (Bind "arg_10"
                (Bind "on_8"
                   (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (6)%Z))]))
                 (Bind "arg_9"
                    (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") (AVar "this") [(AVal (vint (7)%Z))]))
                  (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_9")]))))
              (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_10")]))))
          (Op (PSetField (AVar "c_2") "held" (AVar "value_11"))))
       (Bind "test_12"
          (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "added_6") [] [(AVal (vint (0)%Z))]))
        (If (AVar "test_12")
           (Op (PGetField (AVar "this") "log"))
           (Return (AVal (vint (0)%Z)))))))).

Definition init_Numbers_new_31 : stmt :=
  Fun []
    (Return (AVal VUnit)).

Definition m_Numbers_largest_32 : stmt :=
  Fun ["a_1"; "b_2"; "c_3"]
    (Bind "best_4"
       (Op (PNewVar "<var>:scala.Int" (AVar "a_1")))
     (Bind "_"
        (Bind "test_6"
           (Bind "arg_5"
              (Op (PGetVar (AVar "best_4")))
            (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "b_2") [] [(AVar "arg_5")])))
         (If (AVar "test_6")
            (Op (PSetVar (AVar "best_4") (AVar "b_2")))
            (Return (AVal VUnit))))
      (Bind "_"
         (Bind "test_8"
            (Bind "arg_7"
               (Op (PGetVar (AVar "best_4")))
             (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "c_3") [] [(AVar "arg_7")])))
          (If (AVar "test_8")
             (Op (PSetVar (AVar "best_4") (AVar "c_3")))
             (Return (AVal VUnit))))
       (Op (PGetVar (AVar "best_4")))))).

Definition m_Numbers_power_33 : stmt :=
  Fun ["base_1"; "n_2"]
    (Bind "result_3"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
     (Bind "left_4"
        (Op (PNewVar "<var>:scala.Int" (AVar "n_2")))
      (Bind "_"
         (While
            (Bind "on_5"
               (Op (PGetVar (AVar "left_4")))
             (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_5") [] [(AVal (vint (0)%Z))])))
            (Bind "_"
               (Bind "value_7"
                  (Bind "on_6"
                     (Op (PGetVar (AVar "result_3")))
                   (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVar "base_1")])))
                (Op (PSetVar (AVar "result_3") (AVar "value_7"))))
             (Bind "value_9"
                (Bind "on_8"
                   (Op (PGetVar (AVar "left_4")))
                 (Op (PCallExtern (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
              (Op (PSetVar (AVar "left_4") (AVar "value_9"))))))
       (Op (PGetVar (AVar "result_3")))))).

Definition m_Numbers_gcd_34 : stmt :=
  Fun ["a_1"; "b_2"]
    (Bind "x_3"
       (Op (PNewVar "<var>:scala.Int" (AVar "a_1")))
     (Bind "y_4"
        (Op (PNewVar "<var>:scala.Int" (AVar "b_2")))
      (Bind "_"
         (While
            (Bind "on_5"
               (Op (PGetVar (AVar "x_3")))
             (Bind "arg_6"
                (Op (PGetVar (AVar "y_4")))
              (Op (PCallExtern (Member "scala.Int" "!=" "scala.Int:scala.Boolean") (AVar "on_5") [] [(AVar "arg_6")]))))
            (Bind "test_9"
               (Bind "on_7"
                  (Op (PGetVar (AVar "x_3")))
                (Bind "arg_8"
                   (Op (PGetVar (AVar "y_4")))
                 (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "on_7") [] [(AVar "arg_8")]))))
             (If (AVar "test_9")
                (Bind "value_12"
                   (Bind "on_10"
                      (Op (PGetVar (AVar "x_3")))
                    (Bind "arg_11"
                       (Op (PGetVar (AVar "y_4")))
                     (Op (PCallExtern (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_11")]))))
                 (Op (PSetVar (AVar "x_3") (AVar "value_12"))))
                (Bind "value_15"
                   (Bind "on_13"
                      (Op (PGetVar (AVar "y_4")))
                    (Bind "arg_14"
                       (Op (PGetVar (AVar "x_3")))
                     (Op (PCallExtern (Member "scala.Int" "-" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_14")]))))
                 (Op (PSetVar (AVar "y_4") (AVar "value_15")))))))
       (Op (PGetVar (AVar "x_3")))))).

Definition m_Numbers_triangle_35 : stmt :=
  Fun ["rows_1"]
    (Bind "total_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "row_3"
        (Op (PNewVar "<var>:scala.Int" (AVal (vint (1)%Z))))
      (Bind "_"
         (While
            (Bind "on_4"
               (Op (PGetVar (AVar "row_3")))
             (Op (PCallExtern (Member "scala.Int" "<=" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "rows_1")])))
            (Bind "column_5"
               (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
             (Bind "_"
                (While
                   (Bind "on_6"
                      (Op (PGetVar (AVar "column_5")))
                    (Bind "arg_7"
                       (Op (PGetVar (AVar "row_3")))
                     (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_6") [] [(AVar "arg_7")]))))
                   (Bind "_"
                      (Bind "value_9"
                         (Bind "on_8"
                            (Op (PGetVar (AVar "total_2")))
                          (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
                       (Op (PSetVar (AVar "total_2") (AVar "value_9"))))
                    (Bind "value_11"
                       (Bind "on_10"
                          (Op (PGetVar (AVar "column_5")))
                        (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVal (vint (1)%Z))])))
                     (Op (PSetVar (AVar "column_5") (AVar "value_11"))))))
              (Bind "value_13"
                 (Bind "on_12"
                    (Op (PGetVar (AVar "row_3")))
                  (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_12") [] [(AVal (vint (1)%Z))])))
               (Op (PSetVar (AVar "row_3") (AVar "value_13")))))))
       (Op (PGetVar (AVar "total_2")))))).

Definition m_Numbers_signOf_36 : stmt :=
  Fun ["n_1"]
    (Bind "test_2"
       (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (If (AVar "test_2")
        (Return (AVal (vint (-1)%Z)))
        (Bind "test_3"
           (Op (PCallExtern (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
         (If (AVar "test_3")
            (Return (AVal (vint (0)%Z)))
            (Return (AVal (vint (1)%Z))))))).

Definition m_Numbers_either_40 : stmt :=
  Fun ["a_1"; "b_2"]
    (Bind "on_3"
       (CallByName (Member "scala.Boolean" "||" "scala.Boolean:scala.Boolean") (AVar "a_1") []
          [
            inl (AThunk (Local "<by-name>" 37) [("a#17", (AVar "a_1")); ("b#18", (AVar "b_2")); ("this:frflow.project.rocq.samples.Numbers", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
          ])
     (CallByName (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_3") []
        [
          inl (AThunk (Local "<by-name>" 38) [("a#17", (AVar "a_1")); ("b#18", (AVar "b_2")); ("this:frflow.project.rocq.samples.Numbers", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
        ])).

Definition by_name_37 : stmt :=
  Return (ACaptured "b#18").

Definition by_name_39 : stmt :=
  Return (ACaptured "b#18").

Definition by_name_38 : stmt :=
  Bind "on_1"
    (CallByName (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (ACaptured "a#17") []
       [
         inl (AThunk (Local "<by-name>" 39) [] true)
       ])
  (Op (PCallExtern (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_1") [] [])).

Definition init_Pair_new_41 : stmt :=
  Fun ["left_1"; "right_2"]
    (Bind "_"
       (Op (PSetField (AVar "this") "left" (AVar "left_1")))
     (Bind "_"
        (Op (PSetField (AVar "this") "right" (AVar "right_2")))
      (Return (AVal VUnit)))).

Definition m_Pair_bump_42 : stmt :=
  Fun []
    (Bind "on_2"
       (Bind "on_1"
          (Op (PGetField (AVar "this") "left"))
        (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_1") [(AVal (vint (1)%Z))])))
     (Bind "arg_4"
        (Bind "on_3"
           (Op (PGetField (AVar "this") "right"))
         (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_3") [(AVal (vint (2)%Z))])))
      (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")])))).

Definition m_Pair_same_43 : stmt :=
  Fun []
    (Bind "left_1"
       (Op (PGetField (AVar "this") "left"))
     (Bind "arg_2"
        (Op (PGetField (AVar "this") "right"))
      (Op (PRefEq (AVar "left_1") (AVar "arg_2"))))).

Definition init_Scenarios_new_44 : stmt :=
  Fun []
    (Return (AVal VUnit)).

Definition m_Scenarios_counters_45 : stmt :=
  Fun []
    (Bind "pair_3"
       (Bind "arg_1"
          (Op (PNew "frflow.project.rocq.samples.Counter" [] false [(AVal (vint (10)%Z))]))
        (Bind "arg_2"
           (Op (PNew "frflow.project.rocq.samples.Counter" [] false [(AVal (vint (20)%Z))]))
         (Op (PNew "frflow.project.rocq.samples.Pair" [] false [(AVar "arg_1"); (AVar "arg_2")]))))
     (Bind "on_7"
        (Bind "on_4"
           (Op (PCallMethod (Member "frflow.project.rocq.samples.Pair" "bump" ":scala.Int") (AVar "pair_3") []))
         (Bind "arg_6"
            (Bind "on_5"
               (Op (PGetField (AVar "pair_3") "left"))
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "sumTo" "scala.Int:scala.Int") (AVar "on_5") [(AVal (vint (5)%Z))])))
          (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "arg_6")]))))
      (Bind "arg_9"
         (Bind "on_8"
            (Op (PGetField (AVar "pair_3") "right"))
          (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "current" ":scala.Int") (AVar "on_8") [])))
       (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))).

Definition m_Scenarios_sharing_46 : stmt :=
  Fun []
    (Bind "one_1"
       (Op (PNew "frflow.project.rocq.samples.Counter" [] false [(AVal (vint (1)%Z))]))
     (Bind "pair_2"
        (Op (PNew "frflow.project.rocq.samples.Pair" [] false [(AVar "one_1"); (AVar "one_1")]))
      (Bind "bumped_3"
         (Op (PCallMethod (Member "frflow.project.rocq.samples.Pair" "bump" ":scala.Int") (AVar "pair_2") []))
       (Bind "test_4"
          (Op (PCallMethod (Member "frflow.project.rocq.samples.Pair" "same" ":scala.Boolean") (AVar "pair_2") []))
        (If (AVar "test_4")
           (Bind "arg_5"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "current" ":scala.Int") (AVar "one_1") []))
            (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "bumped_3") [] [(AVar "arg_5")])))
           (Return (AVal (vint (0)%Z)))))))).

Definition m_Scenarios_banking_47 : stmt :=
  Fun []
    (Bind "a_1"
       (Op (PNew "frflow.project.rocq.samples.Account" [] false [(AVal (vint (100)%Z))]))
     (Bind "b_2"
        (Op (PNew "frflow.project.rocq.samples.Account" [] false [(AVal (vint (5)%Z))]))
      (Bind "bank_3"
         (Op (PNew "frflow.project.rocq.samples.Bank" [] false [(AVar "a_1"); (AVar "b_2")]))
       (Bind "moved_5"
          (Bind "test_4"
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Bank" "transfer" "scala.Int:scala.Boolean") (AVar "bank_3") [(AVal (vint (30)%Z))]))
           (If (AVar "test_4")
              (Return (AVal (vint (1)%Z)))
              (Return (AVal (vint (0)%Z)))))
        (Bind "again_7"
           (Bind "test_6"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Bank" "transfer" "scala.Int:scala.Boolean") (AVar "bank_3") [(AVal (vint (500)%Z))]))
            (If (AVar "test_6")
               (Return (AVal (vint (1)%Z)))
               (Return (AVal (vint (0)%Z)))))
         (Bind "on_15"
            (Bind "on_12"
               (Bind "on_9"
                  (Bind "arg_8"
                     (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "again_7") [] [(AVal (vint (10)%Z))]))
                   (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "moved_5") [] [(AVar "arg_8")])))
                (Bind "arg_11"
                   (Bind "on_10"
                      (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "total" ":scala.Int") (AVar "a_1") []))
                    (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_10") [] [(AVal (vint (100)%Z))])))
                 (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_9") [] [(AVar "arg_11")]))))
             (Bind "arg_14"
                (Bind "on_13"
                   (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "total" ":scala.Int") (AVar "b_2") []))
                 (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_13") [] [(AVal (vint (10000)%Z))])))
              (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_12") [] [(AVar "arg_14")]))))
          (Bind "arg_17"
             (Bind "on_16"
                (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "refusals" ":scala.Int") (AVar "a_1") []))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_16") [] [(AVal (vint (1000000)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_15") [] [(AVar "arg_17")]))))))))).

Definition m_Scenarios_draining_48 : stmt :=
  Fun []
    (Bind "a_1"
       (Op (PNew "frflow.project.rocq.samples.Account" [] false [(AVal (vint (50)%Z))]))
     (Bind "b_2"
        (Op (PNew "frflow.project.rocq.samples.Account" [] false [(AVal (vint (0)%Z))]))
      (Bind "bank_3"
         (Op (PNew "frflow.project.rocq.samples.Bank" [] false [(AVar "a_1"); (AVar "b_2")]))
       (Bind "some_4"
          (Op (PCallMethod (Member "frflow.project.rocq.samples.Bank" "drainAtMost" "scala.Int,scala.Int:scala.Int") (AVar "bank_3") [(AVal (vint (7)%Z)); (AVal (vint (3)%Z))]))
        (Bind "rest_5"
           (Op (PCallMethod (Member "frflow.project.rocq.samples.Bank" "drain" "scala.Int:scala.Int") (AVar "bank_3") [(AVal (vint (7)%Z))]))
         (Bind "on_13"
            (Bind "on_10"
               (Bind "on_7"
                  (Bind "arg_6"
                     (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "rest_5") [] [(AVal (vint (100)%Z))]))
                   (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "some_4") [] [(AVar "arg_6")])))
                (Bind "arg_9"
                   (Bind "on_8"
                      (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "total" ":scala.Int") (AVar "a_1") []))
                    (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (10000)%Z))])))
                 (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_7") [] [(AVar "arg_9")]))))
             (Bind "arg_12"
                (Bind "on_11"
                   (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "total" ":scala.Int") (AVar "b_2") []))
                 (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_11") [] [(AVal (vint (100000)%Z))])))
              (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_10") [] [(AVar "arg_12")]))))
          (Bind "arg_15"
             (Bind "on_14"
                (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "refusals" ":scala.Int") (AVar "a_1") []))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_14") [] [(AVal (vint (10000000)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_15")]))))))))).

Definition m_Scenarios_computing_50 : stmt :=
  Fun []
    (Bind "n_1"
       (Op (PNew "frflow.project.rocq.samples.Numbers" [] false []))
     (Bind "truths_4"
        (Bind "test_3"
           (Bind "on_2"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (AVar "n_1") [(AVal (VBool true)); (AVal (VBool false))]))
            (CallByName (Member "scala.Boolean" "&&" "scala.Boolean:scala.Boolean") (AVar "on_2") []
               [
                 inl (AThunk (Local "<by-name>" 49) [("n#14", (AVar "n_1")); ("this:frflow.project.rocq.samples.Scenarios", (AVar "this")); ("this:java.lang.Object", (AVar "this"))] true)
               ]))
         (If (AVar "test_3")
            (Return (AVal (vint (1)%Z)))
            (Return (AVal (vint (0)%Z)))))
      (Bind "on_13"
         (Bind "on_11"
            (Bind "on_8"
               (Bind "on_5"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "largest" "scala.Int,scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (3)%Z)); (AVal (vint (9)%Z)); (AVal (vint (4)%Z))]))
                (Bind "arg_7"
                   (Bind "on_6"
                      (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "gcd" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (84)%Z)); (AVal (vint (36)%Z))]))
                    (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (10)%Z))])))
                 (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
             (Bind "arg_10"
                (Bind "on_9"
                   (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "triangle" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (6)%Z))]))
                 (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (1000)%Z))])))
              (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))
          (Bind "arg_12"
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "signOf" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-5)%Z))]))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_11") [] [(AVar "arg_12")]))))
       (Bind "arg_14"
          (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "truths_4") [] [(AVal (vint (100000)%Z))]))
        (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_13") [] [(AVar "arg_14")])))))).

Definition by_name_49 : stmt :=
  Bind "on_1"
    (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (ACaptured "n#14") [(AVal (VBool true)); (AVal (VBool true))]))
  (Op (PCallExtern (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_1") [] [])).

Definition m_Scenarios_wrapping_51 : stmt :=
  Fun []
    (Bind "n_1"
       (Op (PNew "frflow.project.rocq.samples.Numbers" [] false []))
     (Bind "on_2"
        (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (7)%Z)); (AVal (vint (20)%Z))]))
      (Bind "arg_3"
         (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-3)%Z)); (AVal (vint (31)%Z))]))
       (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_3")]))))).

Definition m_Scenarios_edges_52 : stmt :=
  Fun []
    (Bind "e_1"
       (Op (PNew "frflow.project.rocq.samples.Edges" [] false []))
     (Bind "on_8"
        (Bind "on_5"
           (Bind "on_2"
              (Op (PGetField (AVar "e_1") "first"))
            (Bind "arg_4"
               (Bind "on_3"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "receiver" ":scala.Int") (AVar "e_1") []))
                (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (10)%Z))])))
             (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")]))))
         (Bind "arg_7"
            (Bind "on_6"
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "looping" ":scala.Int") (AVar "e_1") []))
             (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_6") [] [(AVal (vint (1000)%Z))])))
          (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_5") [] [(AVar "arg_7")]))))
      (Bind "arg_10"
         (Bind "on_9"
            (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "cells" ":scala.Int") (AVar "e_1") []))
          (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_9") [] [(AVal (vint (100000)%Z))])))
       (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVar "arg_10")]))))).

Definition m_Scenarios_naming_53 : stmt :=
  Fun []
    (Bind "on_1"
       (Op (PNew "frflow.project.rocq.samples.Edges" [] false []))
     (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "overloads" ":scala.Int") (AVar "on_1") []))).

Definition m_Scenarios_ordering_54 : stmt :=
  Fun []
    (Bind "on_1"
       (Op (PNew "frflow.project.rocq.samples.Edges" [] false []))
     (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "ordering" ":scala.Int") (AVar "on_1") []))).

Definition Code_units : units := Units
  (fun s =>
    if sym_eqb s (Member "frflow.project.rocq.samples.Account" "withdraw" "scala.Int:scala.Boolean") then Some m_Account_withdraw_3 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Account" "deposit" "scala.Int:scala.Unit") then Some m_Account_deposit_4 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Account" "total" ":scala.Int") then Some m_Account_total_5 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Account" "refusals" ":scala.Int") then Some m_Account_refusals_6 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Bank" "transfer" "scala.Int:scala.Boolean") then Some m_Bank_transfer_8 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Bank" "drain" "scala.Int:scala.Int") then Some m_Bank_drain_9 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Bank" "drainAtMost" "scala.Int,scala.Int:scala.Int") then Some m_Bank_drainAtMost_11 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Cell" "held_=" "scala.Int:scala.Unit") then Some m_Cell_held___13 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Cell" "eq" "frflow.project.rocq.samples.Cell:scala.Boolean") then Some m_Cell_eq_14 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Cell" "ne" "frflow.project.rocq.samples.Cell:scala.Boolean") then Some m_Cell_ne_15 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Cell" "add" "scala.Int:scala.Int") then Some m_Cell_add_16 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Cell" "add" "scala.Int,scala.Int:scala.Int") then Some m_Cell_add_17 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Counter" "increment" "scala.Int:scala.Int") then Some m_Counter_increment_19 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Counter" "current" ":scala.Int") then Some m_Counter_current_20 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Counter" "sumTo" "scala.Int:scala.Int") then Some m_Counter_sumTo_21 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "keep" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell") then Some m_Edges_keep_23 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "receiver" ":scala.Int") then Some m_Edges_receiver_24 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "looping" ":scala.Int") then Some m_Edges_looping_25 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "cells" ":scala.Int") then Some m_Edges_cells_26 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "overloads" ":scala.Int") then Some m_Edges_overloads_27 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "mark" "scala.Int:scala.Int") then Some m_Edges_mark_28 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "pick" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell") then Some m_Edges_pick_29 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Edges" "ordering" ":scala.Int") then Some m_Edges_ordering_30 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "largest" "scala.Int,scala.Int,scala.Int:scala.Int") then Some m_Numbers_largest_32 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") then Some m_Numbers_power_33 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "gcd" "scala.Int,scala.Int:scala.Int") then Some m_Numbers_gcd_34 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "triangle" "scala.Int:scala.Int") then Some m_Numbers_triangle_35 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "signOf" "scala.Int:scala.Int") then Some m_Numbers_signOf_36 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") then Some m_Numbers_either_40 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Pair" "bump" ":scala.Int") then Some m_Pair_bump_42 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Pair" "same" ":scala.Boolean") then Some m_Pair_same_43 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "counters" ":scala.Int") then Some m_Scenarios_counters_45 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "sharing" ":scala.Int") then Some m_Scenarios_sharing_46 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "banking" ":scala.Int") then Some m_Scenarios_banking_47 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "draining" ":scala.Int") then Some m_Scenarios_draining_48 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "computing" ":scala.Int") then Some m_Scenarios_computing_50 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "wrapping" ":scala.Int") then Some m_Scenarios_wrapping_51 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "edges" ":scala.Int") then Some m_Scenarios_edges_52 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "naming" ":scala.Int") then Some m_Scenarios_naming_53 else
    if sym_eqb s (Member "frflow.project.rocq.samples.Scenarios" "ordering" ":scala.Int") then Some m_Scenarios_ordering_54 else
    None)
  (fun cls =>
    if String.eqb cls "frflow.project.rocq.samples.Account" then Some init_Account_new_1 else
    if String.eqb cls "frflow.project.rocq.samples.Bank" then Some init_Bank_new_7 else
    if String.eqb cls "frflow.project.rocq.samples.Cell" then Some init_Cell_new_12 else
    if String.eqb cls "frflow.project.rocq.samples.Counter" then Some init_Counter_new_18 else
    if String.eqb cls "frflow.project.rocq.samples.Edges" then Some init_Edges_new_22 else
    if String.eqb cls "frflow.project.rocq.samples.Numbers" then Some init_Numbers_new_31 else
    if String.eqb cls "frflow.project.rocq.samples.Pair" then Some init_Pair_new_41 else
    if String.eqb cls "frflow.project.rocq.samples.Scenarios" then Some init_Scenarios_new_44 else
    None)
  (fun s =>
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
