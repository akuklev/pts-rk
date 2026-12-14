(** The pointwise, closed EA statement. After the eight quantifiers the
    registers are top, data, per, L, c, D, n, width. *)
From Stdlib Require Import Bool.Bool Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Pi1Reflection Require DiagramMatrix GuardedDiagram.
From Pi1Limits Require Export FiniteCostReadPacked.
From Pi1Limits Require FiniteCostPackDenial FiniteCostDiagram.
From FiniteReflection Require Reading Inference.
Unset Implicit Arguments.

Definition args:Fin 3->Hw.Syntax.term:=fin_match (Var 1)(fin_match (Var 2)(fin_match (Var 0) no_vars)).
Definition conclusion g p:=And
 (DiagramMatrix.fm args(Reading.test vtop vper vdata DiagramMatrix.F.zero g))
 (Not(DiagramMatrix.fm args(Reading.read vtop vper vdata DiagramMatrix.F.zero p))).
Definition matrix g p:=Imp (ren (fun i=>S(S(S i)))(FiniteCostPackDenial.body g p))
 (Imp(ren S(columns(slots_of g p)(FiniteCostDiagram.vocabulary g p)))
 (Imp(Eq(succ(Var 0))(Var 5))(conclusion g p))).
Definition sentence g p:=All(All(All(All(All(All(All(All(matrix g p)))))))).

Lemma formed g p:formula_wf TEA(sentence g p)=true /\ closed(sentence g p)=true.
Proof.
 pose proof(FiniteCostPackDenial.formed g p)as [old so].
 change(formula_wf TEA(FiniteCostPackDenial.body g p)=true)in old.
 change(scoped 5(FiniteCostPackDenial.body g p)=true)in so.
 set(s:=slots_of g p);set(xs:=FiniteCostDiagram.vocabulary g p).
 pose proof(FiniteCostPackDiagram.language s xs)as wc.
 pose proof(FiniteCostPackDiagram.scope s xs)as sc.
 cbn [FiniteCostPackDiagram.sentence FiniteCostPackDiagram.matrix closed bounded_exists Ex And le formula_wf scoped]in wc,sc.
 repeat rewrite andb_true_iff in wc,sc.
 assert(cw:formula_wf TEA(columns s xs)=true)by tauto.
 assert(cs:scoped 7(columns s xs)=true)by tauto.
 assert(sr:scoped 8(ren(fun i=>S(S(S i)))(FiniteCostPackDenial.body g p))=true)
    by(eapply scoped_ren with(n:=5);[intros;lia|exact so]).
 assert(st:scoped 8(ren S(columns s xs))=true)by(eapply scoped_ren with(n:=7);[intros;lia|exact cs]).
 assert(av:forall i,term_wf TEA(args i)=true /\ scoped_term 8(args i)=true).
 { intro i;repeat match goal with j:Fin _ |- _ => dependent elimination j end;split;reflexivity. }
 change(formula_wf TEA(matrix g p)=true /\ scoped 8(matrix g p)=true).
 unfold matrix,conclusion,And;fold s xs;cbn [scoped formula_wf].
 rewrite !formula_wf_ren,cw,old,sr,st.
 rewrite !DiagramMatrix.wf_bounded by (first [apply DiagramMatrix.read|apply DiagramMatrix.test|intro i;exact(proj1(av i))]).
 rewrite !bounded_scope by (first [apply DiagramMatrix.read|apply DiagramMatrix.test|intro i;exact(proj2(av i))]).
 split;reflexivity.
Qed.

Theorem universal (classic:h_classical) g p (auth:Inference.genuine g)(wf:formula_wf TH p=true):
 Provable TEA(sentence g p).
Proof.
 apply(@ea_model_semantic_completeness classic);[apply formed|apply formed|].
 intros M hm rho width n D c L per data top packed cols eqn.
 pose(A:=er_model_algebra M hm);set(r:=inputs rho width n D c L).
 set(u:=er_extend M top(er_extend M data(er_extend M per r)))in *.
 rewrite er_formula_denote_ren in packed,cols by exact A.
 change(er_formula_denote M r(FiniteCostPackDenial.body g p))in packed.
 change(er_formula_denote M(er_extend M data(er_extend M per r))
   (columns(slots_of g p)(FiniteCostDiagram.vocabulary g p)))in cols.
 destruct(read_header classic hm g p rho width n D c L wf packed)as [z [hz [head [trace [radix [len fail]]]]]].
 assert(lang:Forall(fun a=>formula_wf TH a=true)(FiniteCostDiagram.vocabulary g p)).
 { apply Forall_app;split;[apply guard_language,auth|apply atom_language,wf]. }
 pose proof(selected_table classic hm _ _ _ _ _ _ _ _ z _ _ radix hz lang cols)as table.
 pose proof(proj2(er_equal_term_evaluations M A u _ _ eqn D)(er_var_eval M A u 5))as [x [ev step]].
 assert(base:er_successor M top D)by
  (apply(proj1(er_unary_proper M A 0 x top D D(er_eq_sym M A top x ev)(er_eq_refl M A D))),step).
 pose proof(at_top classic hm g p c D n z width L top per data base hz head trace radix len table auth fail)as hit.
 assert(env:aligned(frame(lit top)(lit per)(lit data))args u).
 { intros i;repeat match goal with j:Fin _ |- _ => dependent elimination j end;intro y;reflexivity. }
 change(er_formula_denote M u(conclusion g p));unfold conclusion.
 rewrite (er_and_denote M classic);cbn [er_formula_denote].
 rewrite !(GuardedDiagram.faithful M classic hm)by auto using DiagramMatrix.test,DiagramMatrix.read.
 now rewrite <-!(agreement hm _ _ _ _ _ env).
Qed.
Print Assumptions formed.
Print Assumptions universal.
