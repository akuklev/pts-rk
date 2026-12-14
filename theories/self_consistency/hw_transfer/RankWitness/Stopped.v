(** Introduce the existential in the original open hierarchy axiom. Registers
    10/11 represent a and 12/13 represent b. The four local binders are fresh. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From Robinson Require Import FiniteFold.
From UniformTest Require Order Ordinal.
From UniformEmpty Require Carrier.
From UniformLogic Require Branch.
From HierarchyTest Require Graphs Language Positive CarrierLaw.
From RankWitness Require Cone.
Import ListNotations FirstOrder FunctionalSyntax Language.
Local Abbreviation v i := (L.V i).
Local Notation "'sh' t" := (trename fsucc t) (at level 10).

Definition arguments i : coordinate :=
  match i with O => (v 10,v 11) | _ => (v 12,v 13) end.
Definition conclusion := translate 0 arguments Positive.right.
Definition premise := translate 0 arguments Positive.left.
Local Definition subset_at := all 2 (all 3 (arrow (accepts (v 2) (v 3))
 (arrow (entry (v 2) (v 3) (v 12) (v 13)) (entry (v 2) (v 3) (v 1) (v 1))))).
Local Definition body := andp (entry (v 0) (v 1) (v 10) (v 11)) subset_at.
Local Definition refuse := all 0 (all 1 (arrow (accepts (v 0) (v 1)) (notp body))).

Lemma concrete : conclusion = notp refuse /\ premise = entry (v 12) (v 13) (v 11) (v 11).
Proof. split; reflexivity. Qed.

Local Lemma dominance {n} G (c:Carrier.carrier n) (env:nat->term n) :
 derives G (Cone.includes (env 13) (env 1)) -> derives G (read c env subset_at).
Proof.
 intro incl. refine (implication_elim _ _ _ _ _ incl).
 apply implication_intro,universal_intro,universal_intro,implication_intro,implication_intro.
 apply conjunction_intro; [|apply disjunction_left,equality_refl].
 eapply Cone.apply_at;[|eapply conjunction_left;apply Branch.here].
 apply Branch.under,Branch.under,hypothesis. cbn [map]. left. now rewrite !Cone.lift.
Qed.

Theorem write {n} G (c:Carrier.carrier n) (env:nat->term n) (z h:term n)
 (admit:derives G(Graphs.admitted c z h))
 (member:derives G(Graphs.member z h (env 10)(env 11)))
 (upper:derives G(Cone.includes (env 13) h)) :
 derives G (read c env conclusion).
Proof.
 apply implication_intro.
 pose proof (all_at _ c env 0 _ z (Branch.here G (read c env refuse))) as first.
 pose proof (all_at _ c _ 1 _ h first) as second.
 eapply implication_elim;[exact (implication_elim _ _ _ _ second (Branch.under _ _ _ admit))|].
 apply Ordinal.both;[apply Branch.under;exact member|].
 apply dominance,Branch.under;exact upper.
Qed.

Theorem full {n} G (c:Carrier.carrier n) (env:nat->term n)
 (admit:derives G(Graphs.admitted c (env 12)(env 13)))
 (complete:derives G(equal (env 10)(env 11)))
 (edge:derives G(read c env premise)) : derives G(read c env conclusion).
Proof.
 apply (write _ _ _ (env 12)(env 13) admit);[|apply Cone.identity].
 apply conjunction_intro;[eapply conjunction_left;exact edge|apply disjunction_left;exact complete].
Qed.

(** The receiver chooses the actual diagonal on failure of the rank search. *)
Lemma fallback {n} G (c:Carrier.carrier n) (a h:term n)
 (admit:derives G(Graphs.admitted c a h))
 (miss:derives G(neg(Graphs.any_band c a))) : derives G(equal a h).
Proof.
 eapply disjunction_elim;[exact(conjunction_right _ _ _ _ (conjunction_left _ _ _ _ admit))| |].
 - apply source_ex_falso. eapply implication_elim;[apply Branch.under;exact miss|].
   apply CarrierLaw.put_band with h,Branch.here.
 - eapply conjunction_left;apply Branch.here.
Qed.

Print Assumptions concrete.
Print Assumptions write.
Print Assumptions full.
Print Assumptions fallback.
