(** On the successor-closed branch the witness is an admitted term name.
    Its depth is carried through the original H existential and the subset test. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From UniformTest Require Order Ordinal.
From UniformEmpty Require Carrier.
From UniformTarget Require Cut Partial.
From UniformLogic Require Branch.
From HierarchyTest Require Graphs Language Names Positive Diagram.
From RankWitness Require Cone Stopped.
Import ListNotations FirstOrder FunctionalSyntax Language.
Local Abbreviation tr env p := (read Carrier.cut env p).

Definition a := Names.fresh 10.
Definition b := Names.fresh 13.
Definition arguments i := match i with O => a | _ => b end.
Definition premise := Names.translate_term_model 0 arguments Positive.left.
Definition conclusion := Names.translate_term_model 0 arguments Positive.right.
Local Definition z := Names.fresh 0.
Local Definition w := Names.fresh 3.
Local Definition subset_at := Names.all_names 3 (arrow (Names.named_edge w b)
                                                        (Names.named_edge w (Names.application z))).
Local Definition body := andp (Names.named_edge z a) subset_at.
Local Definition refuse := Names.all_names 0 (notp body).

Lemma concrete : conclusion = notp refuse /\ premise = Names.named_edge b (Names.application a).
Proof. split; reflexivity. Qed.

Local Lemma dominance {n} G (env:nat->term n) :
 derives G (Cone.includes (env 14) (env 1)) ->
 derives G (neg (equal (successor (env 2)) zero)) -> derives G (tr env subset_at).
Proof.
 intros cone pos. refine (implication_elim _ _ _ _ _ cone).
 apply implication_intro. refine (implication_elim _ _ _ _ _ (Branch.under _ _ _ pos)).
 apply implication_intro,universal_intro,universal_intro,universal_intro,implication_intro,implication_intro.
 apply conjunction_intro.
 - apply conjunction_intro;[|apply disjunction_left,equality_refl].
   eapply Cone.apply_at;[|eapply conjunction_left,conjunction_left;apply Branch.here].
   apply Branch.under,Branch.under,hypothesis. cbn [map]. right;left;now rewrite !Cone.lift.
 - apply disjunction_left,Branch.under,Branch.under,Branch.here.
Qed.

Definition bind_witness {n} (env:nat->term n) (x h j:term n) :=
  L.set (L.set (L.set env 0 x) 1 h) 2 j.

Theorem write {n} G (env:nat->term n) (x h j:term n)
 (admit:derives G(tr (bind_witness env x h j) (Names.valid z)))
 (edge:derives G(tr (bind_witness env x h j) (Names.named_edge z a)))
 (upper:derives G(Cone.includes (env 14) h)) : derives G(tr env conclusion).
Proof.
 apply implication_intro.
 pose proof (all_at _ Carrier.cut env 0 _ x (Branch.here G (tr env refuse))) as first.
 pose proof (all_at _ Carrier.cut _ 1 _ h first) as second.
 pose proof (all_at _ Carrier.cut _ 2 _ j second) as third.
 eapply implication_elim;[exact (implication_elim _ _ _ _ third (Branch.under _ _ _ admit))|].
 apply Ordinal.both;[apply Branch.under;exact edge|].
 apply dominance.
 - apply Branch.under;exact upper.
 - apply Branch.under,Partial.nonzero. eapply conjunction_right;exact admit.
Qed.

Theorem full {n} G (env:nat->term n)
 (resident:derives G(tr env (Names.valid b)))
 (whole:derives G(tr env (either (notp (Names.at_base a)) (same (Names.code a)(Names.top a)))))
 (left:derives G(tr env premise)) : derives G(tr env conclusion).
Proof.
 apply (write _ env (env 13)(env 14)(env 15));[exact resident| |apply Cone.identity].
 apply conjunction_intro;[exact(conjunction_left _ _ _ _ left)|].
 eapply disjunction_elim;[exact whole|apply disjunction_left,Branch.here|].
 apply disjunction_right,conjunction_intro;apply implication_intro;apply conjunction_intro.
 all: try (exact(conjunction_left _ _ _ _ (conjunction_left _ _ _ _ (Branch.under _ _ _ (Branch.under _ _ _ left))))).
 all: apply disjunction_left,Branch.under,Branch.here.
Qed.

Print Assumptions concrete.
Print Assumptions write.
Print Assumptions full.
