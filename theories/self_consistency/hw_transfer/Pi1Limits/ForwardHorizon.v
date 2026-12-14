(** For each finite stage choose a diagonal equality beyond every atom
    inspected by that stage. Its own later family is produced directly in R. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Interpretation_of_R Require DirectRStructural.
From PTSrk.Combinatory Require NativeCanonicity.
From Hw Require Import Syntax Theories Hilbert HInterpretation HFiniteMarginSemantics
 HSetoidSemantics FullNATInterpretation EAInterpretation.
From AppendixA Require FiniteModel FiniteCodes.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Reading Diagram Inference Specialize.
From FiniteArithmetic Require UniversalOrder.
From CutTransfer Require Prefix Transfer.
From Pi1Reflection Require StandardPart.
From Pi1Limits Require ForwardTable ForwardPrefix.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Module F := FiniteModel.
Unset Implicit Arguments.

Definition honest (p:H.formula) := match p with H.Eq _ _ =>true | _=>false end.
Lemma val0 (a:F.element 0) : F.val 0 a=0.
Proof. pose proof (F.bound 0 a) as fit; change (F.val 0 a<1) in fit;lia. Qed.
Lemma exact p : forall rho, ForwardTable.eval honest p=true <-> hs_formula_denote (F.model 0) rho p.
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih];intro rho;
   cbn [ForwardTable.eval honest hs_formula_denote].
 - split;[intro;apply F.ext;rewrite !val0;reflexivity|auto].
 - intuition discriminate.
 - destruct (r=?0);[|intuition discriminate].
   unfold F.inc;change (false=true <-> FiniteCodes.member
     (F.val 0 (hs_term_denote (F.model 0) rho a)) (F.val 0 (hs_term_denote (F.model 0) rho b))).
   rewrite !val0;change (false=true <-> false=true);reflexivity.
 - intuition discriminate.
 - rewrite implb_true_iff,ih,jh;reflexivity.
 - rewrite <-ih. destruct (ForwardTable.eval honest p);intuition discriminate.
 - split;[intros yes x;apply ih,yes|intro all;exact (proj2 (ih _) (all (F.base 0)))].
Qed.

Definition atom_bound p := match p with H.Eq (H.Var i) _=>S i|_=>0 end.
Fixpoint bound p := match p with
 | H.All q | H.Not q=>bound q | H.Imp a b=>Nat.max (bound a)(bound b) | a=>atom_bound a end.
Definition alter i p := match p with
 | H.Eq (H.Var a) (H.Var b)=>negb ((a=?i)&&(b=?i))
 | a=>honest a end.
Lemma unaffected i p (fits:atom_bound p<=i) : alter i p=honest p.
Proof.
 destruct p;try reflexivity;destruct t,t0;try reflexivity;cbn in fits|-*.
 rewrite (proj2(Nat.eqb_neq n i) ltac:(lia));reflexivity.
Qed.
Lemma agree i p (fits:bound p<=i) : ForwardTable.eval (alter i) p=ForwardTable.eval honest p.
Proof.
 induction p;try solve[apply unaffected,fits];cbn [bound] in fits;cbn [ForwardTable.eval];
 rewrite ?IHp1,?IHp2,?IHp by lia;reflexivity.
Qed.

Fixpoint scan g := match g with
 | Reading.leaf p=>bound p | Reading.fork l r=>Nat.max(scan l)(scan r)
 | Reading.bind body=>scan body end.
Fixpoint space g := match g with
 | Reading.leaf p=>ForwardTable.space p | Reading.fork l r=>Nat.max(space l)(space r)
 | Reading.bind body=>space body end.
Definition table i L g : Diagram.family := fun n env=>
 Reading.test (numeral 0) (numeral (Diagram.D.period L))
   (numeral (Diagram.D.payload L (ForwardTable.cells (alter i)))) env g.
Lemma stable i L g : Diagram.stable (table i L g).
Proof. intros k n s env;unfold table;now rewrite Reading.test_sub,!subst_numeral. Qed.

Lemma admit g i L (real:Inference.genuine g)(fresh:scan g<=i)(room:space g<=L) :
 forall n G, derives G (table i L g n (numeral 0)).
Proof.
 induction g as [a|g ih h jh|g ih];intros n G.
 - destruct real as [tag ax]. apply (proj1 (ForwardTable.report (alter i) a L n G room)).
   rewrite agree by exact fresh. apply (proj2 (exact a (fun _=>F.base 0))).
   exact (F.base_model 0 tag a ax _).
 - destruct real as [l r]. cbn [scan space] in *;apply conjunction_intro;[apply ih|apply jh];try assumption;lia.
 - unfold table; cbn [Reading.test];unfold Reading.raise;rewrite !rename_numeral.
   apply (Diagram.all_yes (table i L g) (stable i L g)).
   intros k J j small;replace j with 0 by lia;apply ih;assumption.
Qed.

Definition var_at b := Nat.max (scan (Prefix.stage b)) (bound (h_nat_minus_template 0)).
Definition diagonal i := hfm_prefix (S i) (H.Eq (H.Var i)(H.Var i)).

Lemma syntax i : pi1_pred_sentenceb (diagonal i)=true.
Proof.
 unfold pi1_pred_sentenceb,diagonal,closed;rewrite (proj1(hfm_prefix_shape _ _)), (proj2(hfm_prefix_shape _ _)).
 cbn [formula_wf scoped scoped_term term_wf]. rewrite Nat.add_0_r,(proj2(Nat.ltb_lt i (S i)) ltac:(lia)).
 cbn [andb]. generalize (S i);intro n. induction n;[reflexivity|].
 cbn [hfm_prefix pi1_matrixb];rewrite IHn,orb_true_r;reflexivity.
Qed.
Lemma fails b : ForwardTable.eval (alter (var_at b)) (full_nat_translation 0 (diagonal (var_at b)))=false.
Proof.
 set(i:=var_at b).
 assert(dom:ForwardTable.eval (alter i) (h_nat_minus_template 0)=true)
   by (rewrite agree by apply Nat.le_max_r;reflexivity).
 unfold diagonal;generalize (S i);intro n;induction n.
 - change (negb ((i=?i)&&(i=?i))=false);now rewrite Nat.eqb_refl.
 - change (implb (ForwardTable.eval (alter i) (h_nat_minus_template 0))
     (ForwardTable.eval (alter i) (full_nat_translation 0 (hfm_prefix n (H.Eq (H.Var i)(H.Var i)))) )=false).
   now rewrite dom,IHn.
Qed.
Theorem empty_at b :
 ~inhabited (Transfer.closed_at (Transfer.classifier (diagonal (var_at b)) 0 b)).
Proof.
 set(g:=Prefix.stage b). set(i:=var_at b).
 set(p:=full_nat_translation 0 (diagonal i)).
 pose(L:=Nat.max (space g) (ForwardTable.space p)).
 assert(deny:@derives 0 [] (neg (Reading.close g p))).
 { apply implication_intro.
   pose proof (@Specialize.specialize_diagram g p _ (numeral 0) (numeral (Diagram.D.period L))
     (numeral (Diagram.D.payload L (ForwardTable.cells (alter i)))) (here_rule [] _)) as use.
   eapply implication_elim;[exact (proj2 (ForwardTable.report (alter i) p L 0 _
      (Nat.le_max_r _ _)) ltac:(unfold p,i;rewrite (fails b);discriminate))|].
   eapply implication_elim;[exact use|exact (admit g i L (Prefix.genuine b)
     (Nat.le_max_l _ _) (Nat.le_max_l _ _) 0 _)]. }
 intros [[t typed]]. destruct (DirectRTheorem7.Theorem7.effective_deduction _ deny) as [u negated].
 exact (NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)
   (DirectRStructural.Structural.arrow_application _ _ _ _ _ negated typed)).
Qed.

Fixpoint readers n p := match n with
 | 0=>Reading.leaf p | S k=>Reading.bind (readers k p) end.
Lemma lift_axiom n p (valid:Inference.genuine (Reading.leaf p)) :
 Inference.genuine (readers n p).
Proof. induction n;assumption. Qed.
Lemma read_prefix n m q : forall k G (top c data env:FirstOrder.term k),
 derives G (Reading.test top c data env (readers n (full_nat_translation m q))) ->
 derives G (Reading.read top c data env (full_nat_translation m (hfm_prefix n q))).
Proof.
 induction n;intros k G top c data env guard;[exact guard|].
 apply universal_intro,implication_intro,implication_intro,under,IHn,ForwardPrefix.open_at,guard.
Qed.

Definition family i : Transfer.family (full_nat_translation 0 (diagonal i)).
Proof.
 set(q:=H.Eq (H.Var i) (H.Var i)).
 assert(valid:Inference.genuine (Reading.leaf (full_nat_translation 0 q))).
 { exists (LEqRefl (H.Var i));reflexivity. }
 destruct(Prefix.covers _ (lift_axiom (S i) _ valid)) as [b use].
 exists b;intros stage fit;apply DirectRTheorem7.Theorem7.effective_deduction.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 apply read_prefix,use,(Prefix.weaken_index _ _ fit),here_rule.
Defined.

Lemma ordinary i : Provable TEA (StandardPart.flat (diagonal i)).
Proof.
 unfold diagonal;generalize (S i);intro n;induction n;[exact (D_Ax (LEqRefl (H.Var i)) eq_refl)|].
 apply D_Gen,IHn.
Qed.
Lemma on_cuts i :
 Provable TEA (ea_superexp_translation (diagonal i)) /\
 Provable TEA (ea_double_superexp_translation (diagonal i)).
Proof. split;apply UniversalOrder.close;try reflexivity;exact (D_Ax (LEqRefl (H.Var i)) eq_refl). Qed.

Theorem beyond b (result:Transfer.family (full_nat_translation 0 (diagonal (var_at b)))) :
 b < projT1 result.
Proof.
 destruct result as [first later];cbn;destruct (Nat.le_gt_cases first b) as [enough|above];[|lia].
 exfalso;apply (empty_at b);constructor;exact (later b enough).
Qed.
Theorem unbounded b :
 exists phi, pi1_pred_sentenceb phi=true /\ Provable TEA (StandardPart.flat phi) /\
   Provable TEA (ea_superexp_translation phi) /\ Provable TEA (ea_double_superexp_translation phi) /\
   inhabited (Transfer.family (full_nat_translation 0 phi)) /\
   (forall result:Transfer.family (full_nat_translation 0 phi), b < projT1 result).
Proof.
 exists (diagonal (var_at b)). split;[apply syntax|]. split;[apply ordinary|].
 destruct(on_cuts (var_at b)) as [one two];split;[exact one|];split;[exact two|];split.
 - constructor;apply family.
 - apply beyond.
Qed.
Print Assumptions empty_at.
Print Assumptions family.
Print Assumptions unbounded.
