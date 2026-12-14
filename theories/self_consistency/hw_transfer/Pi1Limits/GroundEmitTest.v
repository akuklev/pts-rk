From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From FiniteReflection Require Import Reading.
From ModelData Require Lookup.
From CutTransfer Require Prefix.
From Pi1Limits Require Import GroundEmitCode GroundEmitTape.
From Pi1Limits Require GroundEmitCounter GroundEmitRules.
Import ListNotations FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

(** For assignment digits 0 and 1 the two factors are 2 and 3.
    Payload 2 gives the witnesses (1,0) and (0,2). *)
Definition probe:=all (factor 0).
Example concrete_code : encode 1 2 probe (write 1 1 2 probe 0)=129.
Proof. reflexivity. Qed.
Example concrete_reads : unpack 1 2 probe 129=[(1,0);(0,2)].
Proof. reflexivity. Qed.
Example forged_remainder : check 1 1 2 probe 0 (unpack 1 2 probe 65)=false.
Proof. reflexivity. Qed.
Example quantified_refutation :
 @FunctionalSyntax.derives 0 [] (neg (source (numeral 1)(numeral 1)(numeral 2) zero probe)).
Proof.
 exact (GroundEmitRules.replay (decode 1 1 2 probe 0 (unpack 1 2 probe 129) eq_refl 0 [])).
Qed.

Definition false_query := H.Rel1 0 (H.Var 0).
Example whole_family (k stage:nat) :
 @FunctionalSyntax.derives 0 [] (neg (Reading.close (Prefix.stage stage) false_query)).
Proof.
 apply GroundEmitRules.replay, (GroundEmitCounter.certificate k stage false_query).
 exact (fun h=>h).
Qed.
Print Assumptions quantified_refutation.
Print Assumptions whole_family.

(** Observe actual R3 leaves in the expanded primitive deduction. *)
Definition neq_leaf {n A} (rule:@GroundEmitRules.axiom n A) :=
 match rule with GroundEmitRules.ax_neq m j _ => [(m,j)] | _=>[] end.

Fixpoint unequal_pairs {n G A} (p:@GroundEmitRules.derives n G A) :=
 match p with
 | GroundEmitRules.theory _ _ _ a => neq_leaf a
 | GroundEmitRules.implication_intro _ _ _ _ t | GroundEmitRules.conjunction_left _ _ _ _ t
 | GroundEmitRules.conjunction_right _ _ _ _ t | GroundEmitRules.disjunction_left _ _ _ _ t
 | GroundEmitRules.disjunction_right _ _ _ _ t | GroundEmitRules.universal_intro _ _ _ t
 | GroundEmitRules.universal_elim _ _ _ _ t | GroundEmitRules.existential_intro _ _ _ _ t
 | GroundEmitRules.classical _ _ _ t => unequal_pairs t
 | GroundEmitRules.implication_elim _ _ _ _ t u | GroundEmitRules.conjunction_intro _ _ _ _ t u
 | GroundEmitRules.equality_replace _ _ _ _ _ t u | GroundEmitRules.existential_elim _ _ _ _ t u =>
   unequal_pairs t ++ unequal_pairs u
 | GroundEmitRules.disjunction_elim _ _ _ _ _ t u v => unequal_pairs t ++ unequal_pairs u ++ unequal_pairs v
 | _ => [] end.

Definition factor_leaves b := unequal_pairs (@GroundEmitFactor.cell 0 [] 1 b 0 1).
Definition universal_leaves :=
 unequal_pairs (decode 1 1 2 probe 0 (unpack 1 2 probe 129) eq_refl 0 []).
