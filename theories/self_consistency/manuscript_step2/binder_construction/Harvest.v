(** Simultaneously open any finite list of actual independent operation
    witnesses. A caller may use every selected code in a common EA context. *)
From SubstitutionBinders Require Import Ops.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticOriginalModelExistence ArithmeticShiftOutputSyntax ArithmeticNaturalTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Inductive request := depth (n:term) | shift (k t:term).
Definition act f r := match r with depth n=>depth(rn f n)|shift k t=>shift(rn f k)(rn f t) end.
Definition hit R W r x := match r with depth n=>fact R (Succ W) Natural[x;n]
 |shift k t=>fact R (Succ W) Shift[k;t;x] end.
Definition offer R W r := BEx W (hit (rn S R)(rn S W)(act S r)(Var 0)).
Lemma act_comp r f g : act g (act f r)=act (fun i=>g(f i)) r.
Proof. destruct r;cbn[act];rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma hit_ren R W r x f : rename_formula f(hit R W r x)=hit(rn f R)(rn f W)(act f r)(rn f x).
Proof. destruct r;cbn[hit act];rewrite fact_rename;reflexivity. Qed.
Lemma offer_ren R W r f : rename_formula f(offer R W r)=offer(rn f R)(rn f W)(act f r).
Proof. destruct r;unfold offer,BEx;cbn [act hit rename_formula];rewrite fact_rename;cbn[map rename_term lift_rename];
 change (lift_rename f 0) with 0;rewrite ArithmeticFormulaActions.rename_shift;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma enter G R W r x (h:derives G(hit R W r x)): derives G(offer R W r).
Proof. eapply (ex_intro _ _ x);destruct r;unfold inst;cbn[act hit subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;
 apply and_intro;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 h))|exact h|
                 exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 h))|exact h].
Qed.
Lemma shift_offer G W R n k t (h:derives G(ArithmeticShiftOutputSyntax.certificate W R n k t)):
 derives G(offer R W (shift k t)).
Proof. eapply ex_elim;[exact h|]. unfold shift_formula;rewrite offer_ren.
 eapply (enter _ _ _ _ (Var 0));eapply and_right;eapply and_right;apply here. Qed.
Lemma depth_offer G W R n (h:derives G(ArithmeticNaturalTotality.certificate W R n)):
 derives G(offer R W (depth n)).
Proof. eapply ex_elim;[exact h|]. unfold shift_formula;rewrite offer_ren.
 eapply (enter _ _ _ _ (Var 0));eapply and_right;eapply and_right;apply here. Qed.
Definition holds G R W f (xs:list request) (a:nat->term) :=
 forall i r, nth_error xs i=Some r -> derives G(hit (rn f R)(rn f W)(act f r)(a i)).
Lemma flatten G R W f g r x : derives G(hit (rn g(rn f R))(rn g(rn f W))(act g(act f r))x)
 -> derives G(hit (rn(fun i=>g(f i))R)(rn(fun i=>g(f i))W)(act(fun i=>g(f i))r)x).
Proof. rewrite act_comp,!ArithmeticEquality.rename_term_comp;trivial. Qed.
Theorem collect xs : forall G R W Z,
 (forall i r,nth_error xs i=Some r->derives G(offer R W r)) ->
 (forall J f a,ext G J f->holds J R W f xs a->derives J(rename_formula f Z)) -> derives G Z.
Proof.
 induction xs as [|r tail ih];intros G R W Z facts use.
 - rewrite <- (ArithmeticInductionSyntax.rename_identity Z).
   eapply(use G (fun i=>i) (fun _=>Zero)).
   + intros F h;rewrite ArithmeticInductionSyntax.rename_identity;exact h.
   + intros [|i] rr bad;discriminate.
 - eapply (ih G R W Z);[intros i rr good;exact(facts (S i) rr good)|].
   intros J f a mv remaining.
   pose proof(mv _ (facts 0 r eq_refl)) as one;rewrite offer_ren in one.
   eapply ex_elim;[exact one|]. unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   match goal with |-derives (?F::?K) _=>pose(mw:=ArithmeticSourceModelWitnesses.under_binder J F);
     pose(found:=and_right _ _ _(here K F)) end.
   eapply(use _ (fun i=>S(f i)) (fun i=>match i with 0=>Var 0|S i=>rn S(a i) end)).
   + exact(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mw).
   + intros [|i] s eq;cbn [nth_error] in eq.
     * inversion eq;subst. apply flatten;exact found.
     * pose proof(mw _ (remaining i s eq)) as h;rewrite hit_ren in h;apply flatten;exact h.
Qed.
Print Assumptions collect.
