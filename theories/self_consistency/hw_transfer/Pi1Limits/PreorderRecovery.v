(** Extending R by order reflexivity already acquires a PTS theorem
    independent of R.  It leaves all closed H diagram consequences unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Import Theories Hilbert CertifiedProofSearch.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalCountermodel DirectRTheorem7.
From FiniteReflection Require Reading Inference.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require TableExtension RelativeR RelativeRecovery ExplodingH ConstructiveOrigin.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition reflexive:=FunctionalCountermodel.order_reflexivity_sentence.
Definition transitive:formula 0:=universal(universal(universal
 (implication(less_equal(variable(fsucc(fsucc fzero)))(variable(fsucc fzero)))
 (implication(less_equal(variable(fsucc fzero))(variable fzero))
            (less_equal(variable(fsucc(fsucc fzero)))(variable fzero)))))).

Lemma order_parts M (x y:TableExtension.point M):
 TableExtension.order M x y <->
 forall k,fst y=TableExtension.digit M k ->
 exists j,fst x=TableExtension.digit M j /\ j<=k.
Proof.
 destruct x as [a px],y as [b py];destruct a,b;cbn [TableExtension.order fst];
 try solve[split;[intros _ k h;discriminate|auto]].
 all: try solve[split;[contradiction|intro f;destruct(f _ eq_refl)as [j [impossible _]];discriminate]].
 split;[intros h k eq;injection eq as <-;eauto|intro f;destruct(f _ eq_refl)as [j [eq h]];injection eq as ->;exact h].
Qed.
Definition extension b p:=@derives 0 [reflexive;transitive](Reading.close(Prefix.stage b)p).
Theorem reduction p (wf:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true)
 b (proof:extension b p): Provable TH p.
Proof.
 apply(ExplodingH.completeness p wf closed_p);intros B M hm rho.
 apply(RelativeRecovery.from_reading B M rho (Prefix.stage b) p (Prefix.genuine b) hm).
 eapply RelativeR.sound;[exact(TableExtension.congruent M rho)|exact(RelativeRecovery.schemes B M rho)|exact proof|].
 intros q [<-|[<-|[]]].
 - intro x. apply RelativeR.unit,order_parts;intros k eq;exists k;auto.
 - intros x y z xy yz;intro stop;apply xy;intro l;apply yz;intro r.
   apply stop,order_parts;intros k eq.
   destruct(proj1(order_parts M y z)r k eq)as [j [ej hj]].
   destruct(proj1(order_parts M x y)l j ej)as [i [ei hi]];exists i;split;[exact ei|lia].
Qed.
Theorem independent_realized :
 (exists t,@typ nat RankSorts 0 ε t (sentence_translation reflexive)) /\ ~derives [] reflexive.
Proof. exact(conj Theorem7.order_reflexivity_realized FunctionalCountermodel.order_reflexivity_underivable). Qed.
Print Assumptions reduction.
Print Assumptions independent_realized.
