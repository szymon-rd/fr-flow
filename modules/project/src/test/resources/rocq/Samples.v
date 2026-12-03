(** Functions: 56. Not normalised: 0. *)

From Stdlib Require Import String List ZArith.
Require Import FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Code.Anf.
Require FrFlow.Code.Prims.
Import ListNotations.
Open Scope string_scope.

Definition init_Account_new_1 : func :=
  Func ["opening_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "opening" (AVar "opening_1")))
     (Bind "balance_2"
        (Op (PGetField (AVar "this") "opening"))
      (Bind "_"
         (Op (PSetField (AVar "this") "balance" (AVar "balance_2")))
       (Bind "_"
          (Op (PSetField (AVar "this") "refused" (AVal (vint (0)%Z))))
        (Return (AVal VUnit)))))).

Definition m_Account_withdraw_2 : func :=
  Func ["n_1"]
    (Bind "test_4"
       (Bind "on_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "balance"))
           (Op (PCallExtern (Member "scala.Int" ">=" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "n_1")])))
        (If (AVar "on_3")
           (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
           (Return (AVal (VBool false)))))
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

Definition m_Account_deposit_3 : func :=
  Func ["n_1"]
    (Bind "test_2"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (If (AVar "test_2")
        (Bind "value_4"
           (Bind "on_3"
              (Op (PGetField (AVar "this") "balance"))
            (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "n_1")])))
         (Op (PSetField (AVar "this") "balance" (AVar "value_4"))))
        (Return (AVal VUnit)))).

Definition m_Account_total_4 : func :=
  Func []
    (Op (PGetField (AVar "this") "balance")).

Definition m_Account_refusals_5 : func :=
  Func []
    (Op (PGetField (AVar "this") "refused")).

Definition init_Bank_new_6 : func :=
  Func ["from_1"; "to_2"]
    (Bind "_"
       (Op (PSetField (AVar "this") "from" (AVar "from_1")))
     (Bind "_"
        (Op (PSetField (AVar "this") "to" (AVar "to_2")))
      (Return (AVal VUnit)))).

Definition m_Bank_transfer_7 : func :=
  Func ["n_1"]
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

Definition m_Bank_drain_8 : func :=
  Func ["step_1"]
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

Definition m_Bank_drainAtMost_9 : func :=
  Func ["step_1"; "times_2"]
    (Bind "done_3"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_5"
              (Bind "on_4"
                 (Op (PGetVar (AVar "done_3")))
               (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_4") [] [(AVar "times_2")])))
            (If (AVar "on_5")
               (Bind "on_6"
                  (Op (PGetField (AVar "this") "from"))
                (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "withdraw" "scala.Int:scala.Boolean") (AVar "on_6") [(AVar "step_1")])))
               (Return (AVal (VBool false)))))
           (Bind "_"
              (Bind "on_7"
                 (Op (PGetField (AVar "this") "to"))
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Account" "deposit" "scala.Int:scala.Unit") (AVar "on_7") [(AVar "step_1")])))
            (Bind "value_9"
               (Bind "on_8"
                  (Op (PGetVar (AVar "done_3")))
                (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_8") [] [(AVal (vint (1)%Z))])))
             (Op (PSetVar (AVar "done_3") (AVar "value_9"))))))
      (Op (PGetVar (AVar "done_3"))))).

Definition init_Cell_new_10 : func :=
  Func ["start_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "held_2"
        (Op (PGetField (AVar "this") "start"))
      (Bind "_"
         (Op (PSetField (AVar "this") "held" (AVar "held_2")))
       (Return (AVal VUnit))))).

Definition m_Cell_held___11 : func :=
  Func ["x_1_1"]
    (Return (AVal VUnit)).

Definition m_Cell_eq_12 : func :=
  Func ["other_1"]
    (Bind "on_2"
       (Op (PGetField (AVar "this") "held"))
     (Bind "arg_3"
        (Op (PGetField (AVar "other_1") "held"))
      (Op (PCallExtern (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVar "arg_3")])))).

Definition m_Cell_ne_13 : func :=
  Func ["other_1"]
    (Return (AVal (VBool false))).

Definition m_Cell_add_14 : func :=
  Func ["n_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "held"))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "n_1")])))
        (Op (PSetField (AVar "this") "held" (AVar "value_3"))))
     (Op (PGetField (AVar "this") "held"))).

Definition m_Cell_add_15 : func :=
  Func ["n_1"; "times_2"]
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

Definition init_Counter_new_16 : func :=
  Func ["start_1"]
    (Bind "_"
       (Op (PSetField (AVar "this") "start" (AVar "start_1")))
     (Bind "count_2"
        (Op (PGetField (AVar "this") "start"))
      (Bind "_"
         (Op (PSetField (AVar "this") "count" (AVar "count_2")))
       (Return (AVal VUnit))))).

Definition m_Counter_increment_17 : func :=
  Func ["by_1"]
    (Bind "_"
       (Bind "value_3"
          (Bind "on_2"
             (Op (PGetField (AVar "this") "count"))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "by_1")])))
        (Op (PSetField (AVar "this") "count" (AVar "value_3"))))
     (Op (PGetField (AVar "this") "count"))).

Definition m_Counter_current_18 : func :=
  Func []
    (Op (PGetField (AVar "this") "count")).

Definition m_Counter_sumTo_19 : func :=
  Func ["n_1"]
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

Definition init_Edges_new_20 : func :=
  Func []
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

Definition m_Edges_keep_21 : func :=
  Func ["c_1"; "mark_2"]
    (Bind "_"
       (Op (PSetField (AVar "c_1") "held" (AVar "mark_2")))
     (Return (AVar "c_1"))).

Definition m_Edges_receiver_22 : func :=
  Func []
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

Definition m_Edges_looping_23 : func :=
  Func []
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

Definition m_Edges_cells_24 : func :=
  Func []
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

Definition m_Edges_overloads_25 : func :=
  Func []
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

Definition m_Edges_mark_26 : func :=
  Func ["d_1"]
    (Bind "_"
       (Bind "value_4"
          (Bind "on_3"
             (Bind "on_2"
                (Op (PGetField (AVar "this") "log"))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_2") [] [(AVal (vint (10)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_3") [] [(AVar "d_1")])))
        (Op (PSetField (AVar "this") "log" (AVar "value_4"))))
     (Return (AVar "d_1"))).

Definition m_Edges_pick_27 : func :=
  Func ["c_1"; "d_2"]
    (Bind "_"
       (Bind "value_5"
          (Bind "on_4"
             (Bind "on_3"
                (Op (PGetField (AVar "this") "log"))
              (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_3") [] [(AVal (vint (10)%Z))])))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVar "d_2")])))
        (Op (PSetField (AVar "this") "log" (AVar "value_5"))))
     (Return (AVar "c_1"))).

Definition m_Edges_ordering_28 : func :=
  Func []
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

Definition init_Numbers_new_29 : func :=
  Func []
    (Return (AVal VUnit)).

Definition m_Numbers_largest_30 : func :=
  Func ["a_1"; "b_2"; "c_3"]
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

Definition m_Numbers_power_31 : func :=
  Func ["base_1"; "n_2"]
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

Definition m_Numbers_gcd_32 : func :=
  Func ["a_1"; "b_2"]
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

Definition m_Numbers_triangle_33 : func :=
  Func ["rows_1"]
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

Definition m_Numbers_larger_34 : func :=
  Func ["a_1"; "b_2"]
    (Bind "test_3"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "a_1") [] [(AVar "b_2")]))
     (If (AVar "test_3")
        (Return (AVar "a_1"))
        (Return (AVar "b_2")))).

Definition m_Numbers_countUp_35 : func :=
  Func ["n_1"]
    (Bind "i_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_3"
              (Op (PGetVar (AVar "i_2")))
            (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVar "n_1")])))
           (Bind "value_5"
              (Bind "on_4"
                 (Op (PGetVar (AVar "i_2")))
               (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVal (vint (1)%Z))])))
            (Op (PSetVar (AVar "i_2") (AVar "value_5")))))
      (Op (PGetVar (AVar "i_2"))))).

Definition m_Numbers_signOf_36 : func :=
  Func ["n_1"]
    (Bind "test_2"
       (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (If (AVar "test_2")
        (Return (AVal (vint (-1)%Z)))
        (Bind "test_3"
           (Op (PCallExtern (Member "scala.Int" "==" "scala.Int:scala.Boolean") (AVar "n_1") [] [(AVal (vint (0)%Z))]))
         (If (AVar "test_3")
            (Return (AVal (vint (0)%Z)))
            (Return (AVal (vint (1)%Z))))))).

Definition m_Numbers_either_37 : func :=
  Func ["a_1"; "b_2"]
    (Bind "on_3"
       (If (AVar "a_1")
          (Return (AVal (VBool true)))
          (Return (AVar "b_2")))
     (If (AVar "on_3")
        (Bind "on_4"
           (If (AVar "a_1")
              (Return (AVar "b_2"))
              (Return (AVal (VBool false))))
         (Op (PCallExtern (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_4") [] [])))
        (Return (AVal (VBool false))))).

Definition init_Pair_new_38 : func :=
  Func ["left_1"; "right_2"]
    (Bind "_"
       (Op (PSetField (AVar "this") "left" (AVar "left_1")))
     (Bind "_"
        (Op (PSetField (AVar "this") "right" (AVar "right_2")))
      (Return (AVal VUnit)))).

Definition m_Pair_bump_39 : func :=
  Func []
    (Bind "on_2"
       (Bind "on_1"
          (Op (PGetField (AVar "this") "left"))
        (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_1") [(AVal (vint (1)%Z))])))
     (Bind "arg_4"
        (Bind "on_3"
           (Op (PGetField (AVar "this") "right"))
         (Op (PCallMethod (Member "frflow.project.rocq.samples.Counter" "increment" "scala.Int:scala.Int") (AVar "on_3") [(AVal (vint (2)%Z))])))
      (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_4")])))).

Definition m_Pair_same_40 : func :=
  Func []
    (Bind "left_1"
       (Op (PGetField (AVar "this") "left"))
     (Bind "arg_2"
        (Op (PGetField (AVar "this") "right"))
      (Op (PRefEq (AVar "left_1") (AVar "arg_2"))))).

Definition init_Scenarios_new_41 : func :=
  Func []
    (Return (AVal VUnit)).

Definition m_Scenarios_counters_42 : func :=
  Func []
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

Definition m_Scenarios_sharing_43 : func :=
  Func []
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

Definition m_Scenarios_banking_44 : func :=
  Func []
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

Definition m_Scenarios_draining_45 : func :=
  Func []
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

Definition m_Scenarios_computing_46 : func :=
  Func []
    (Bind "n_1"
       (Op (PNew "frflow.project.rocq.samples.Numbers" [] false []))
     (Bind "truths_5"
        (Bind "test_4"
           (Bind "on_2"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (AVar "n_1") [(AVal (VBool true)); (AVal (VBool false))]))
            (If (AVar "on_2")
               (Bind "on_3"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "either" "scala.Boolean,scala.Boolean:scala.Boolean") (AVar "n_1") [(AVal (VBool true)); (AVal (VBool true))]))
                (Op (PCallExtern (Member "scala.Boolean" "unary_!" ":scala.Boolean") (AVar "on_3") [] [])))
               (Return (AVal (VBool false)))))
         (If (AVar "test_4")
            (Return (AVal (vint (1)%Z)))
            (Return (AVal (vint (0)%Z)))))
      (Bind "on_14"
         (Bind "on_12"
            (Bind "on_9"
               (Bind "on_6"
                  (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "largest" "scala.Int,scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (3)%Z)); (AVal (vint (9)%Z)); (AVal (vint (4)%Z))]))
                (Bind "arg_8"
                   (Bind "on_7"
                      (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "gcd" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (84)%Z)); (AVal (vint (36)%Z))]))
                    (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_7") [] [(AVal (vint (10)%Z))])))
                 (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_6") [] [(AVar "arg_8")]))))
             (Bind "arg_11"
                (Bind "on_10"
                   (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "triangle" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (6)%Z))]))
                 (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "on_10") [] [(AVal (vint (1000)%Z))])))
              (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_9") [] [(AVar "arg_11")]))))
          (Bind "arg_13"
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "signOf" "scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-5)%Z))]))
           (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_12") [] [(AVar "arg_13")]))))
       (Bind "arg_15"
          (Op (PCallExtern (Member "scala.Int" "*" "scala.Int:scala.Int") (AVar "truths_5") [] [(AVal (vint (100000)%Z))]))
        (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_14") [] [(AVar "arg_15")])))))).

Definition m_Scenarios_wrapping_47 : func :=
  Func []
    (Bind "n_1"
       (Op (PNew "frflow.project.rocq.samples.Numbers" [] false []))
     (Bind "on_2"
        (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (7)%Z)); (AVal (vint (20)%Z))]))
      (Bind "arg_3"
         (Op (PCallMethod (Member "frflow.project.rocq.samples.Numbers" "power" "scala.Int,scala.Int:scala.Int") (AVar "n_1") [(AVal (vint (-3)%Z)); (AVal (vint (31)%Z))]))
       (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_2") [] [(AVar "arg_3")]))))).

Definition m_Scenarios_edges_48 : func :=
  Func []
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

Definition m_Scenarios_naming_49 : func :=
  Func []
    (Bind "on_1"
       (Op (PNew "frflow.project.rocq.samples.Edges" [] false []))
     (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "overloads" ":scala.Int") (AVar "on_1") []))).

Definition m_Scenarios_ordering_50 : func :=
  Func []
    (Bind "on_1"
       (Op (PNew "frflow.project.rocq.samples.Edges" [] false []))
     (Op (PCallMethod (Member "frflow.project.rocq.samples.Edges" "ordering" ":scala.Int") (AVar "on_1") []))).

Definition init_Sorting__new_51 : func :=
  Func []
    (Return (AVal VUnit)).

Definition m_Sorting__writeReplace_52 : func :=
  Func []
    (Op (PCallExtern (Member "scala.runtime.ModuleSerializationProxy" "<init>" "java.lang.Class:scala.runtime.ModuleSerializationProxy") (AVal VUnit) [] [(AVal (VObj (ClassOf "frflow.project.rocq.samples.Sorting")))])).

Definition init_Sorter_new_53 : func :=
  Func []
    (Return (AVal VUnit)).

Definition init_MergeSort_new_54 : func :=
  Func []
    (Bind "_"
       (Op (PInit "frflow.project.rocq.samples.Sorting$.Sorter" (AVar "this") []))
     (Return (AVal VUnit))).

Definition m_MergeSort_sort_55 : func :=
  Func ["numbers_1"]
    (Bind "test_3"
       (Bind "on_2"
          (Op (PCallExtern (Member "scala.collection.immutable.List" "length" ":scala.Int") (AVar "numbers_1") [] []))
        (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_2") [] [(AVal (vint (2)%Z))])))
     (If (AVar "test_3")
        (Return (AVar "numbers_1"))
        (Bind "_2__12"
           (Bind "matched_6"
              (Bind "arg_5"
                 (Bind "on_4"
                    (Op (PCallExtern (Member "scala.collection.immutable.List" "length" ":scala.Int") (AVar "numbers_1") [] []))
                  (Op (PCallExtern (Member "scala.Int" "/" "scala.Int:scala.Int") (AVar "on_4") [] [(AVal (vint (2)%Z))])))
               (Op (PCallExtern (Member "scala.collection.immutable.List" "splitAt" "scala.Int:scala.Tuple2") (AVar "numbers_1") [] [(AVar "arg_5")])))
            (Join "next_7"
               (Op (PMatchError))
             (Bind "extracted_9"
                (Bind "on_8"
                   (Op (PCallExtern (Member "scala" "Tuple2" "") (AVal VUnit) [] []))
                 (Op (PCallExtern (Member "scala.Tuple2$" "unapply" "2,scala.Tuple2:scala.Option") (AVar "on_8") [(TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))]); (TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))])] [(AVar "matched_6")])))
              (Unapply 2 (AVar "extracted_9") ["part_10"; "part_11"]
                 (Return (AVar "matched_6"))
                 (Jump "next_7")))))
         (Bind "left_13"
            (Op (PCallExtern (Member "scala.Tuple2" "_1" "") (AVar "_2__12") [] []))
          (Bind "right_14"
             (Op (PCallExtern (Member "scala.Tuple2" "_2" "") (AVar "_2__12") [] []))
           (Bind "arg_15"
              (Op (PCallMethod (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort" "scala.collection.immutable.List:scala.collection.immutable.List") (AVar "this") [(AVar "left_13")]))
            (Bind "arg_16"
               (Op (PCallMethod (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort" "scala.collection.immutable.List:scala.collection.immutable.List") (AVar "this") [(AVar "right_14")]))
             (Op (PCallMethod (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "merge" "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List") (AVar "this") [(AVar "arg_15"); (AVar "arg_16")]))))))))).

Definition m_MergeSort_merge_56 : func :=
  Func ["left_1"; "right_2"]
    (Bind "matched_4"
       (Bind "on_3"
          (Op (PCallExtern (Member "scala" "Tuple2" "") (AVal VUnit) [] []))
        (Op (PCallExtern (Member "scala.Tuple2$" "apply" "2,java.lang.Object,java.lang.Object:scala.Tuple2") (AVar "on_3") [(TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))]); (TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))])] [(AVar "left_1"); (AVar "right_2")])))
     (Join "next_5"
        (Join "next_6"
           (Join "next_7"
              (Op (PMatchError))
            (Bind "extracted_9"
               (Bind "on_8"
                  (Op (PCallExtern (Member "scala" "Tuple2" "") (AVal VUnit) [] []))
                (Op (PCallExtern (Member "scala.Tuple2$" "unapply" "2,scala.Tuple2:scala.Option") (AVar "on_8") [(TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))]); (TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))])] [(AVar "matched_4")])))
             (Unapply 2 (AVar "extracted_9") ["part_10"; "part_11"]
                (Bind "is_12"
                   (Op (PInstanceOf (AVar "part_10") (TyApp (TyRef "scala.collection.immutable.::") [(TyRef "scala.math.BigInt")])))
                 (If (AVar "is_12")
                    (Bind "extracted_14"
                       (Bind "on_13"
                          (Op (PCallExtern (Member "scala.package$" "::" "") (AVal VUnit) [] []))
                        (Op (PCallExtern (Member "scala.collection.immutable.::$" "unapply" "1,scala.collection.immutable.:::scala.Option") (AVar "on_13") [(TyRef "scala.math.BigInt")] [(AVar "part_10")])))
                     (Unapply 2 (AVar "extracted_14") ["part_15"; "part_16"]
                        (Bind "is_17"
                           (Op (PInstanceOf (AVar "part_11") (TyApp (TyRef "scala.collection.immutable.::") [(TyRef "scala.math.BigInt")])))
                         (If (AVar "is_17")
                            (Bind "extracted_19"
                               (Bind "on_18"
                                  (Op (PCallExtern (Member "scala.package$" "::" "") (AVal VUnit) [] []))
                                (Op (PCallExtern (Member "scala.collection.immutable.::$" "unapply" "1,scala.collection.immutable.:::scala.Option") (AVar "on_18") [(TyRef "scala.math.BigInt")] [(AVar "part_11")])))
                             (Unapply 2 (AVar "extracted_19") ["part_20"; "part_21"]
                                (Bind "test_22"
                                   (Op (PCallExtern (Member "scala.math.Ordered" "<=" "java.lang.Object:scala.Boolean") (AVar "part_15") [] [(AVar "part_20")]))
                                 (If (AVar "test_22")
                                    (Bind "on_23"
                                       (Op (PCallMethod (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "merge" "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List") (AVar "this") [(AVar "part_16"); (AVar "right_2")]))
                                     (Op (PCallExtern (Member "scala.collection.immutable.List" "::" "1,java.lang.Object:scala.collection.immutable.List") (AVar "on_23") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))] [(AVar "part_15")])))
                                    (Bind "on_24"
                                       (Op (PCallMethod (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "merge" "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List") (AVar "this") [(AVar "left_1"); (AVar "part_21")]))
                                     (Op (PCallExtern (Member "scala.collection.immutable.List" "::" "1,java.lang.Object:scala.collection.immutable.List") (AVar "on_24") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))] [(AVar "part_20")])))))
                                (Jump "next_7")))
                            (Jump "next_7")))
                        (Jump "next_7")))
                    (Jump "next_7")))
                (Jump "next_7"))))
         (Bind "extracted_26"
            (Bind "on_25"
               (Op (PCallExtern (Member "scala" "Tuple2" "") (AVal VUnit) [] []))
             (Op (PCallExtern (Member "scala.Tuple2$" "unapply" "2,scala.Tuple2:scala.Option") (AVar "on_25") [(TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))]); (TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))])] [(AVar "matched_4")])))
          (Unapply 2 (AVar "extracted_26") ["part_27"; "part_28"]
             (Bind "same_29"
                (Op (PCallExtern (Member "scala.package$" "Nil" "") (AVal VUnit) [] []))
              (Bind "is_30"
                 (Op (PEq (AVar "part_28") (AVar "same_29")))
               (If (AVar "is_30")
                  (Return (AVar "left_1"))
                  (Jump "next_6"))))
             (Jump "next_6"))))
      (Bind "extracted_32"
         (Bind "on_31"
            (Op (PCallExtern (Member "scala" "Tuple2" "") (AVal VUnit) [] []))
          (Op (PCallExtern (Member "scala.Tuple2$" "unapply" "2,scala.Tuple2:scala.Option") (AVar "on_31") [(TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))]); (TyApp (TyRef "scala.collection.immutable.List") [(TyAlias "scala.package$.BigInt" (TyRef "scala.math.BigInt"))])] [(AVar "matched_4")])))
       (Unapply 2 (AVar "extracted_32") ["part_33"; "part_34"]
          (Bind "same_35"
             (Op (PCallExtern (Member "scala.package$" "Nil" "") (AVal VUnit) [] []))
           (Bind "is_36"
              (Op (PEq (AVar "part_33") (AVar "same_35")))
            (If (AVar "is_36")
               (Return (AVar "right_2"))
               (Jump "next_5"))))
          (Jump "next_5"))))).

Module Account.
  Definition class : string := "frflow.project.rocq.samples.Account".
  Definition withdraw : sym := Member class "withdraw" "scala.Int:scala.Boolean".
  Definition deposit : sym := Member class "deposit" "scala.Int:scala.Unit".
  Definition total : sym := Member class "total" ":scala.Int".
  Definition refusals : sym := Member class "refusals" ":scala.Int".
End Account.

Module Bank.
  Definition class : string := "frflow.project.rocq.samples.Bank".
  Definition transfer : sym := Member class "transfer" "scala.Int:scala.Boolean".
  Definition drain : sym := Member class "drain" "scala.Int:scala.Int".
  Definition drainAtMost : sym := Member class "drainAtMost" "scala.Int,scala.Int:scala.Int".
End Bank.

Module Cell.
  Definition class : string := "frflow.project.rocq.samples.Cell".
  Definition held__ : sym := Member class "held_=" "scala.Int:scala.Unit".
  Definition eq : sym := Member class "eq" "frflow.project.rocq.samples.Cell:scala.Boolean".
  Definition ne : sym := Member class "ne" "frflow.project.rocq.samples.Cell:scala.Boolean".
  Definition add : sym := Member class "add" "scala.Int:scala.Int".
  Definition add_2 : sym := Member class "add" "scala.Int,scala.Int:scala.Int".
End Cell.

Module Counter.
  Definition class : string := "frflow.project.rocq.samples.Counter".
  Definition increment : sym := Member class "increment" "scala.Int:scala.Int".
  Definition current : sym := Member class "current" ":scala.Int".
  Definition sumTo : sym := Member class "sumTo" "scala.Int:scala.Int".
End Counter.

Module Edges.
  Definition class : string := "frflow.project.rocq.samples.Edges".
  Definition keep : sym := Member class "keep" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell".
  Definition receiver : sym := Member class "receiver" ":scala.Int".
  Definition looping : sym := Member class "looping" ":scala.Int".
  Definition cells : sym := Member class "cells" ":scala.Int".
  Definition overloads : sym := Member class "overloads" ":scala.Int".
  Definition mark : sym := Member class "mark" "scala.Int:scala.Int".
  Definition pick : sym := Member class "pick" "frflow.project.rocq.samples.Cell,scala.Int:frflow.project.rocq.samples.Cell".
  Definition ordering : sym := Member class "ordering" ":scala.Int".
End Edges.

Module Numbers.
  Definition class : string := "frflow.project.rocq.samples.Numbers".
  Definition largest : sym := Member class "largest" "scala.Int,scala.Int,scala.Int:scala.Int".
  Definition power : sym := Member class "power" "scala.Int,scala.Int:scala.Int".
  Definition gcd : sym := Member class "gcd" "scala.Int,scala.Int:scala.Int".
  Definition triangle : sym := Member class "triangle" "scala.Int:scala.Int".
  Definition larger : sym := Member class "larger" "scala.Int,scala.Int:scala.Int".
  Definition countUp : sym := Member class "countUp" "scala.Int:scala.Int".
  Definition signOf : sym := Member class "signOf" "scala.Int:scala.Int".
  Definition either : sym := Member class "either" "scala.Boolean,scala.Boolean:scala.Boolean".
End Numbers.

Module Pair.
  Definition class : string := "frflow.project.rocq.samples.Pair".
  Definition bump : sym := Member class "bump" ":scala.Int".
  Definition same : sym := Member class "same" ":scala.Boolean".
End Pair.

Module Scenarios.
  Definition class : string := "frflow.project.rocq.samples.Scenarios".
  Definition counters : sym := Member class "counters" ":scala.Int".
  Definition sharing : sym := Member class "sharing" ":scala.Int".
  Definition banking : sym := Member class "banking" ":scala.Int".
  Definition draining : sym := Member class "draining" ":scala.Int".
  Definition computing : sym := Member class "computing" ":scala.Int".
  Definition wrapping : sym := Member class "wrapping" ":scala.Int".
  Definition edges : sym := Member class "edges" ":scala.Int".
  Definition naming : sym := Member class "naming" ":scala.Int".
  Definition ordering : sym := Member class "ordering" ":scala.Int".
End Scenarios.

Module Sorting_.
  Definition class : string := "frflow.project.rocq.samples.Sorting$".
  Definition writeReplace : sym := Member class "writeReplace" ":java.lang.Object".
End Sorting_.

Module Sorter.
  Definition class : string := "frflow.project.rocq.samples.Sorting$.Sorter".
End Sorter.

Module MergeSort.
  Definition class : string := "frflow.project.rocq.samples.Sorting$.MergeSort".
  Definition sort : sym := Member class "sort" "scala.collection.immutable.List:scala.collection.immutable.List".
  Definition merge : sym := Member class "merge" "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List".
End MergeSort.

#[global] Hint Unfold Account.class Account.deposit Account.refusals Account.total Account.withdraw Bank.class Bank.drain Bank.drainAtMost Bank.transfer Cell.add Cell.add_2 Cell.class Cell.eq Cell.held__ Cell.ne Counter.class Counter.current Counter.increment Counter.sumTo Edges.cells Edges.class Edges.keep Edges.looping Edges.mark Edges.ordering Edges.overloads Edges.pick Edges.receiver MergeSort.class MergeSort.merge MergeSort.sort Numbers.class Numbers.countUp Numbers.either Numbers.gcd Numbers.larger Numbers.largest Numbers.power Numbers.signOf Numbers.triangle Pair.bump Pair.class Pair.same Scenarios.banking Scenarios.class Scenarios.computing Scenarios.counters Scenarios.draining Scenarios.edges Scenarios.naming Scenarios.ordering Scenarios.sharing Scenarios.wrapping Sorter.class Sorting_.class Sorting_.writeReplace : frflow_code.

Definition Code_functions : functions := Functions
  [(Account.withdraw, m_Account_withdraw_2);
   (Account.deposit, m_Account_deposit_3);
   (Account.total, m_Account_total_4);
   (Account.refusals, m_Account_refusals_5);
   (Bank.transfer, m_Bank_transfer_7);
   (Bank.drain, m_Bank_drain_8);
   (Bank.drainAtMost, m_Bank_drainAtMost_9);
   (Cell.held__, m_Cell_held___11);
   (Cell.eq, m_Cell_eq_12);
   (Cell.ne, m_Cell_ne_13);
   (Cell.add, m_Cell_add_14);
   (Cell.add_2, m_Cell_add_15);
   (Counter.increment, m_Counter_increment_17);
   (Counter.current, m_Counter_current_18);
   (Counter.sumTo, m_Counter_sumTo_19);
   (Edges.keep, m_Edges_keep_21);
   (Edges.receiver, m_Edges_receiver_22);
   (Edges.looping, m_Edges_looping_23);
   (Edges.cells, m_Edges_cells_24);
   (Edges.overloads, m_Edges_overloads_25);
   (Edges.mark, m_Edges_mark_26);
   (Edges.pick, m_Edges_pick_27);
   (Edges.ordering, m_Edges_ordering_28);
   (Numbers.largest, m_Numbers_largest_30);
   (Numbers.power, m_Numbers_power_31);
   (Numbers.gcd, m_Numbers_gcd_32);
   (Numbers.triangle, m_Numbers_triangle_33);
   (Numbers.larger, m_Numbers_larger_34);
   (Numbers.countUp, m_Numbers_countUp_35);
   (Numbers.signOf, m_Numbers_signOf_36);
   (Numbers.either, m_Numbers_either_37);
   (Pair.bump, m_Pair_bump_39);
   (Pair.same, m_Pair_same_40);
   (Scenarios.counters, m_Scenarios_counters_42);
   (Scenarios.sharing, m_Scenarios_sharing_43);
   (Scenarios.banking, m_Scenarios_banking_44);
   (Scenarios.draining, m_Scenarios_draining_45);
   (Scenarios.computing, m_Scenarios_computing_46);
   (Scenarios.wrapping, m_Scenarios_wrapping_47);
   (Scenarios.edges, m_Scenarios_edges_48);
   (Scenarios.naming, m_Scenarios_naming_49);
   (Scenarios.ordering, m_Scenarios_ordering_50);
   (Sorting_.writeReplace, m_Sorting__writeReplace_52);
   (MergeSort.sort, m_MergeSort_sort_55);
   (MergeSort.merge, m_MergeSort_merge_56)]
  [(Account.class, init_Account_new_1);
   (Bank.class, init_Bank_new_6);
   (Cell.class, init_Cell_new_10);
   (Counter.class, init_Counter_new_16);
   (Edges.class, init_Edges_new_20);
   (Numbers.class, init_Numbers_new_29);
   (Pair.class, init_Pair_new_38);
   (Scenarios.class, init_Scenarios_new_41);
   (Sorting_.class, init_Sorting__new_51);
   (Sorter.class, init_Sorter_new_53);
   (MergeSort.class, init_MergeSort_new_54)]
  []
  []
  [].

(** The definitions from outside the code calls, each with the arguments it is given as thunks: the
    library takes the same by name. *)
Definition Code_outside : list (sym * list bool) :=
  [((Member "scala.Int" ">=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" ">" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "-" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "+" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "<" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "==" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "*" "scala.Int:scala.Int"), []);
   ((Member "scala.Int" "!=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Int" "<=" "scala.Int:scala.Boolean"), []);
   ((Member "scala.Boolean" "unary_!" ":scala.Boolean"), []);
   ((Member "scala.runtime.ModuleSerializationProxy" "<init>" "java.lang.Class:scala.runtime.ModuleSerializationProxy"), []);
   ((Member "scala.collection.immutable.List" "length" ":scala.Int"), []);
   ((Member "scala.Int" "/" "scala.Int:scala.Int"), []);
   ((Member "scala.collection.immutable.List" "splitAt" "scala.Int:scala.Tuple2"), []);
   ((Member "scala" "Tuple2" ""), []);
   ((Member "scala.Tuple2$" "unapply" "2,scala.Tuple2:scala.Option"), []);
   ((Member "scala.Tuple2" "_1" ""), []);
   ((Member "scala.Tuple2" "_2" ""), []);
   ((Member "scala.Tuple2$" "apply" "2,java.lang.Object,java.lang.Object:scala.Tuple2"), []);
   ((Member "scala.package$" "::" ""), []);
   ((Member "scala.collection.immutable.::$" "unapply" "1,scala.collection.immutable.:::scala.Option"), []);
   ((Member "scala.math.Ordered" "<=" "java.lang.Object:scala.Boolean"), []);
   ((Member "scala.collection.immutable.List" "::" "1,java.lang.Object:scala.collection.immutable.List"), []);
   ((Member "scala.package$" "Nil" ""), [])].

Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.
Proof. vm_compute. reflexivity. Qed.
