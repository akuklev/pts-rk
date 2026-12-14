(** Agreement relates the executable factor test to the independently
    packed finite model. Only its atomic entries are used. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold ModelDiagram.
From ModelData Require Lookup.
From ModelTruth Require Table.
From FiniteReflection Require Import Reading Inference.
From FiniteReflection Require Diagram Specialize.
From CutTransfer Require Prefix.
From Pi1Limits Require DiagramReplay FiniteCostDiagram GroundEmitDiagram GroundEmitFactor GroundEmitFold GroundEmitRules.
Import ListNotations FirstOrder FunctionalSyntax GroundEmitRules GroundEmitFold.
Unset Implicit Arguments.
Module E := GroundEmitDiagram.
Module T := Diagram.T.
Module D := Diagram.D.
Module M := Diagram.M.
Module Packed := FiniteCostDiagram.

Lemma every_spec top f : E.every top f = true <-> forall i, i<=top -> f i=true.
Proof.
 rewrite <- E.pass_all. unfold E.every. destruct (E.first_bad top f); intuition discriminate.
Qed.

Section Correctness.
Variables k c b L:nat.
Local Abbreviation top := (D.top k).
Lemma atom a e d (rep:DiagramReplay.represented k c b L [a]) (room:T.room k d a<=L)
 (word:e<D.size k^d) :
 GroundEmitFactor.bit c b (T.id a) e=true <-> T.den k e a.
Proof.
 rewrite GroundEmitFactor.bit_exact. apply rep; [now left|pose proof(T.here k d a);lia].
Qed.

Theorem agrees p : forall e d,
 DiagramReplay.represented k c b L (DiagramReplay.atoms p) ->
 T.room k d p<=L -> e<D.size k^d ->
 (E.answer top c b p e=true <-> T.den k e p).
Proof.
 induction p as [a z|r a|r a z|r a z t|p ih q jh|p ih|p ih]; intros e d rep fit word. 
 - exact (@atom (H.Eq a z) e d rep fit word).
 - exact (@atom (H.Rel1 r a) e d rep fit word).
 - exact (@atom (H.Rel2 r a z) e d rep fit word).
 - exact (@atom (H.Rel3 r a z t) e d rep fit word).
 - cbn [T.room] in fit.
   assert (l := ih e d (DiagramReplay.part _ _ _ _ _ _
     ltac:(apply incl_appl,incl_refl) rep) ltac:(lia) word).
   assert (r := jh e d (DiagramReplay.part _ _ _ _ _ _
     ltac:(apply incl_appr,incl_refl) rep) ltac:(lia) word).
   change (implb (E.answer top c b p e) (E.answer top c b q e)=true <-> (T.den k e p -> T.den k e q)).
   destruct (E.answer top c b p e), (E.answer top c b q e); cbn; intuition discriminate.
 - cbn [T.room] in fit. specialize(ih e d rep ltac:(lia) word).
   change (negb (E.answer top c b p e)=true <-> ~T.den k e p).
   destruct (E.answer top c b p e);cbn;intuition discriminate.
 - cbn [E.answer];rewrite every_spec; cbn [T.room] in fit.
   assert (one : forall i (hi:i<=top), E.answer top c b p (i+e*S top)=true <->
     Diagram.Sema.hs_formula_denote (M.model k)
       (Diagram.Sema.hs_extend (M.model k) (M.box k i) (Diagram.A.get k e)) p).
   { intros i hi;rewrite (ih _ (S d) rep ltac:(lia) (Diagram.next _ _ _ _ word hi)).
     apply Diagram.Sema.hs_formula_denote_ext, Diagram.valuation, hi. }
   split.
   + intros f x. assert (small:M.val k x<=top) by (apply D.top_spec,M.bound).
     specialize(f _ small). apply (one _ small) in f. replace (M.box k (M.val k x)) with x in f;
       [exact f|apply M.ext; rewrite M.unbox by apply M.bound; reflexivity].
   + intros f i hi. apply (one _ hi),f.
Qed.

Lemma genuine_pass g (genuine_guard:genuine g) : forall e d,
 DiagramReplay.represented k c b L (DiagramReplay.guard_atoms g) ->
 Diagram.budget k d g<=L -> e<D.size k^d -> E.admits top c b g e=true.
Proof.
 induction g as [a|l ih r jh|l ih];intros e d rep fit word.
 - apply (proj2 (agrees _ _ d rep fit word)).
   destruct genuine_guard as [tag ax];apply (M.base_model k tag a ax).
 - destruct genuine_guard as [gl gr]. cbn [Diagram.budget] in fit;apply andb_true_iff;split.
   + apply (ih gl e d); [eapply DiagramReplay.part;[apply incl_appl,incl_refl|exact rep]|lia|exact word].
   + apply (jh gr e d); [eapply DiagramReplay.part;[apply incl_appr,incl_refl|exact rep]|lia|exact word].
 - apply every_spec;intros i hi;apply (ih genuine_guard _ (S d));[exact rep|exact fit|now apply Diagram.next].
Qed.
End Correctness.

Lemma specialize_diagram g p G top c b :
 @derives 0 G (Reading.close g p) ->
 derives G (implication (Reading.test top c b zero g) (Reading.read top c b zero p)).
Proof.
 intro proof. pose proof (universal_elim _ _ _ top proof) as step1.
 unfold instantiate in step1; cbn [Reading.close fsubst] in step1.
 rewrite Reading.test_sub, Reading.read_sub in step1.
 pose proof (universal_elim _ _ _ c step1) as step2.
 unfold instantiate in step2; cbn [fsubst] in step2.
 rewrite Reading.test_sub, Reading.read_sub in step2.
 pose proof (universal_elim _ _ _ b step2) as step3.
 unfold instantiate in step3; cbn [fsubst] in step3.
 rewrite Reading.test_sub, Reading.read_sub in step3.
 change (derives G (implication
 (Reading.test (tsubst (fin_match b variable) (tsubst (lift_sub (fin_match c variable))
 (trename fsucc (trename fsucc top)))) (tsubst (fin_match b variable) (trename fsucc c)) b zero g)
 (Reading.read (tsubst (fin_match b variable) (tsubst (lift_sub (fin_match c variable))
 (trename fsucc (trename fsucc top)))) (tsubst (fin_match b variable) (trename fsucc c)) b zero p))) in step3.
 rewrite !ModelDiagram.lift_term,!instance_shift_term in step3. exact step3.
Defined.

Section AtStage.
Variables (k stage:nat) (p:H.formula).
Local Notation g := (Prefix.stage stage).
Local Notation top := (D.top k).
Local Notation c := (Packed.period k g p).
Local Notation b := (Packed.payload k g p).
Local Notation L := (Packed.width k g p).

Definition guard n G : derives G (E.assumptions top c b g n zero).
Proof.
 apply (E.guard_certificate top c b g 0).
 apply (genuine_pass k c b L g (Prefix.genuine stage) 0 0).
 - eapply DiagramReplay.part; [apply incl_appl,incl_refl|apply Packed.represented].
 - unfold Packed.width,Specialize.size; lia.
 - cbn;lia.
Defined.

Definition negative (bad:~T.den k 0 p) n G : derives G (neg (E.row top c b p n zero)).
Proof.
 pose proof (E.emit top c b p 0 n G) as tree.
 assert (miss:E.answer top c b p 0=false).
 { destruct (E.answer top c b p 0) eqn:bit; [|reflexivity].
   exfalso;apply bad;apply (proj1 (agrees k c b L p 0 0
     (DiagramReplay.part _ _ _ _ _ _ ltac:(apply incl_appr,incl_refl) (Packed.represented k g p))
     ltac:(unfold Packed.width,Specialize.size;lia) ltac:(cbn;lia)) bit). }
 rewrite miss in tree;exact tree.
Defined.

Definition refuter (bad:~T.den k 0 p) : @derives 0 [] (neg (Reading.close g p)).
Proof.
 apply implication_intro. pose (ctx:=[Reading.close g p]).
 pose (call:=specialize_diagram g p ctx (numeral top) (numeral c) (numeral b) (here_rule [] _)).
 eapply implication_elim; [apply negative,bad|].
 eapply implication_elim; [exact call|apply guard].
Defined.
End AtStage.
Print Assumptions guard.
Print Assumptions negative.
Print Assumptions refuter.
