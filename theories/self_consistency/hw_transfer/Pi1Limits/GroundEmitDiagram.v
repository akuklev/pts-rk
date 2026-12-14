From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require HSetoidSemantics.
From AppendixA Require FiniteModel.
From Robinson Require Import FiniteFold ModelDiagram.
From ModelData Require Lookup Table.
From ModelTruth Require Assignment Table.
From Uniform Require Language GroundLogic.
From FiniteReflection Require Import Reading Inference.
From FiniteReflection Require Diagram.
From Pi1Limits Require GroundEmitRules GroundEmitFold GroundEmitArithmetic GroundEmitFactor.
Import FirstOrder FunctionalSyntax ListNotations GroundEmitRules GroundEmitFold.
Module D := ModelData.Table.
Module A := ModelTruth.Assignment.
Module T := ModelTruth.Table.
Module M := AppendixA.FiniteModel.
Module Sema := Hw.HSetoidSemantics.
Local Abbreviation num := numeral.
Definition family := forall n, term n -> formula n.
Definition stable (F : family) := forall m n (s : Fin m -> term n) e,
 fsubst s (F m e) = F n (tsubst s e).
Definition all_at (F : family) n b e :=
 universal (implication (less_equal (variable fzero) (num b))
   (F (S n) (push (num b) (variable fzero) (num e)))).

Lemma at_equal (F : family) (stableF : stable F) n G (e t : term n) :
 derives G (equal e t) -> derives G (F n e) -> derives G (F n t).
Proof. intros eq h. pose (B := F (S n) (variable fzero)).
 assert (inst : forall x, instantiate B x = F n x) by (intro; unfold B,instantiate; apply stableF).
 rewrite <-inst. eapply equality_replace; [exact eq|now rewrite inst]. Defined.

Lemma value_push {n} G b i e :
 @derives n G (equal (push (num b) (num i) (num e)) (num (i + e * S b))).
Proof.
 exact (GroundEmitArithmetic.ground_term G (fun _=>0)
   (Language.Plus (Language.N i) (Language.Times (Language.N e) (Language.Next (Language.N b))))).
Defined.
Lemma all_yes F (ok : stable F) n G b e :
 (forall m J i, i <= b -> derives J (F m (num (i + e * S b)))) ->
 derives G (all_at F n b e).
Proof.
 intros get; apply universal_intro,implication_intro.
 set (B := F (S(S n)) (push (num b) (variable fzero) (num e))).
 assert (inst : forall x, instantiate B x = F (S n) (push (num b) x (num e))).
 { intro; unfold B,instantiate; rewrite ok. unfold push;cbn [tsubst fin_match]; now rewrite !subst_numeral. }
 rewrite <-(inst (variable fzero)). apply (bound_instance _ b); [apply here_rule|].
 intros i hi;rewrite inst. eapply at_equal; [exact ok|apply eq_sym_rule,value_push|auto].
Defined.
Lemma all_no F (ok : stable F) n G b e i (hi : i <= b) :
 (forall m J, derives J (neg (F m (num (i + e * S b))))) ->
 derives G (neg (all_at F n b e)).
Proof.
 intro get;apply implication_intro.
 pose proof (universal_elim _ _ _ (num i) (here_rule G (all_at F n b e))) as h.
 unfold instantiate in h;cbn [fsubst tsubst] in h; rewrite ok in h.
 unfold push in h; cbn [tsubst fin_match] in h; rewrite !subst_numeral in h.
 eapply implication_elim; [apply get|].
 eapply at_equal; [exact ok|apply value_push|].
 eapply implication_elim; [exact h|now apply numeral_order].
Defined.

Definition first_bad top f := find (fun i => negb (f i)) (seq 0 (S top)).
Definition every top f := match first_bad top f with None => true | Some _ => false end.

Lemma pass_all top f : first_bad top f = None <-> forall i, i <= top -> f i = true.
Proof.
 unfold first_bad;split.
 - intros h i hi; pose proof (find_none _ _ h i ltac:(apply in_seq;lia)) as p.
   cbn beta in p; destruct (f i); discriminate || reflexivity.
 - intro all;destruct (find _ _) eqn:h; [|reflexivity].
   apply find_some in h as [inside off]. apply in_seq in inside.
   rewrite all in off by lia; discriminate.
Qed.

Lemma fail_at top f i : first_bad top f = Some i -> i <= top /\ f i = false.
Proof.
 unfold first_bad. intro h;apply find_some in h as [idx off]. apply in_seq in idx.
 split; [lia|cbn beta in off; destruct (f i); discriminate || reflexivity].
Qed.

Section Packed.
Variables top c b : nat.
Definition row p : family := fun n env => Reading.read (num top) (num c) (num b) env p.
Definition assumptions g : family := fun n env => Reading.test (num top) (num c) (num b) env g.
Lemma row_stable p : stable (row p).
Proof. intros m n s e;unfold row;now rewrite read_sub,!subst_numeral. Qed.
Lemma assumptions_stable g : stable (assumptions g).
Proof. intros m n s e;unfold assumptions;now rewrite test_sub,!subst_numeral. Qed.

Fixpoint answer (p:H.formula) e :=
 match p with
 | H.Imp a z => implb (answer a e) (answer z e)
 | H.Not a => negb (answer a e)
 | H.All a => every top (fun i => answer a (i + e * S top))
 | atom => GroundEmitFactor.bit c b (T.id atom) e
 end.

Definition bounded_all F (ok:stable F) e f
 (get:forall i, i<=top -> forall n G, derives G (Lookup.literal (f i) (F n (num (i+e*S top))))) n G :
 derives G (Lookup.literal (every top f) (all_at F n top e)).
Proof.
 unfold every. destruct (first_bad top f) as [i|] eqn:scan; cbn [Lookup.literal].
 - destruct (fail_at _ _ _ scan) as [hi miss]. apply (all_no _ ok _ _ _ _ i hi).
   intros m J; specialize (get i hi m J); now rewrite miss in get.
 - apply (all_yes _ ok). intros m J i hi; specialize (get i hi m J).
   now rewrite (proj1 (pass_all _ _) scan i hi) in get.
Defined.

Definition arrow {n} G (P Q:formula n) a z :
 derives G (Lookup.literal a P) -> derives G (Lookup.literal z Q) ->
 derives G (Lookup.literal (implb a z) (implication P Q)).
Proof.
 intros l r;destruct a,z; cbn [implb Lookup.literal] in *.
 - apply implication_intro,under,r.
 - apply implication_intro; eapply implication_elim; [apply under,r|].
   eapply implication_elim; [apply here_rule|apply under,l].
 - apply implication_intro,under,r.
 - apply implication_intro,source_ex_falso; eapply implication_elim; [apply under,l|apply here_rule].
Defined.
Definition opposite {n} G (P:formula n) a :
 derives G (Lookup.literal a P) -> derives G (Lookup.literal (negb a) (neg P)).
Proof.
 destruct a; intro h; [|exact h].
 apply implication_intro; eapply implication_elim; [apply here_rule|apply under,h].
Defined.

Definition emit p : forall e n G, derives G (Lookup.literal (answer p e) (row p n (num e))).
Proof.
 induction p as [a z|r a|r a z|r a z t|p ih q jh|p ih|p ih]; intros e n G;
 try solve [apply GroundEmitFactor.cell].
 - apply arrow; [apply ih|apply jh].
 - apply opposite,ih.
 - unfold row;cbn [read];unfold raise; rewrite !rename_numeral.
   exact (bounded_all (row p) (row_stable p) e _ (fun i _ => ih (i+e*S top)) n G).
Defined.

Fixpoint admits g e :=
 match g with
 | leaf p => answer p e
 | fork l r => andb (admits l e) (admits r e)
 | bind l => every top (fun i => admits l (i+e*S top))
 end.

Definition guard_certificate g : forall e, admits g e = true -> forall n G,
 derives G (assumptions g n (num e)).
Proof.
 induction g as [a|l ih r jh|l ih];intros e yes n G.
 - pose (pr:=emit a e n G); cbn [admits] in yes; rewrite yes in pr; exact pr.
 - cbn [admits] in yes. apply Bool.andb_true_iff in yes as [lhs rhs].
   apply conjunction_intro; [now apply ih|now apply jh].
 - unfold assumptions; cbn [test];unfold raise; rewrite !rename_numeral.
   apply (all_yes (assumptions l) (assumptions_stable l)).
   intros m J i hi;apply ih. cbn [admits] in yes; unfold every in yes.
   destruct (first_bad _ _) eqn:scan; [discriminate|].
   apply (proj1 (pass_all _ _) scan i hi).
Defined.
End Packed.

Print Assumptions emit.
Print Assumptions guard_certificate.
