(** These addresses follow the original rule layout. The application stores
    A and B. The two grades come from the physical operator's lambda rule. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained Machine.
From DirectBinder Require Import Shape Cursor Changed.
Import Core CommonCodes Structural ListNotations.
Definition field i : path := [true;false;true] ++ repeat true i ++ [false].
Definition op_child : path := [true;true;false].
Definition arg_child : path := [true;true;true;false].
Definition dom_path := field 2.
Definition fam_path := field 3.
Definition domain_rank := op_child ++ field 5.
Definition family_rank := op_child ++ field 6.
Definition arg_domain := arg_child ++ field 2.
Definition arg_body := arg_child ++ field 4.
Definition parameter_path := fam_path ++ [true;true;true;true].
Definition variable_bit := arg_body ++ [false;true;false;true;true;true;true].
Definition paths := [dom_path;fam_path;domain_rank;family_rank;arg_domain;arg_body;parameter_path;variable_bit].
Lemma all_transitions : Forall certified paths.
Proof. repeat constructor; vm_compute; reflexivity. Qed.
Lemma all_readers : Forall (fun p=>Typed ε (reader p) reader_type) paths.
Proof. repeat (apply Forall_cons; [Retained.check_term|]); apply Forall_nil. Qed.
Lemma field_correct p t u : In p paths -> seek p t=Some u ->
 observe p 0 (provide t) =ᵝ Run.quote u.
Proof.
 intros member found. eapply (suffix p 0 p); [|reflexivity| |exact found].
 - exact (proj1 (Forall_forall _ _) all_transitions p member).
 - unfold paths in member. repeat destruct member as [<-|member]; try discriminate; contradiction.
Qed.

Definition encode c := Run.quote (raw c).
Definition data j i := raw (Changed.tree j i).
Definition get j i p := observe p 0 (provide (data j i)).
Definition exact j i : list (path * Machine.tree) := map (fun pair=>(fst pair,raw (snd pair)))
 [(dom_path,encode_term (@Changed.dom 0));(fam_path,encode_term (Changed.family j));
  (domain_rank,encode_nat 1);(family_rank,encode_nat 2);
  (arg_domain,encode_term (@𝓤 nat 0 0));(arg_body,encode_term (@Changed.action 0 i));(parameter_path,encode_term (@𝓤 nat 1 j))]
 ++ [(variable_bit,match i with Some _=>tip | None=>num 1 end)].
Lemma physical j i : Forall (fun entry=>seek (fst entry) (data j i)=Some (snd entry)) (exact j i).
Proof. destruct i; repeat constructor. Qed.
Theorem retrieved j i : Forall (fun entry=>get j i (fst entry) =ᵝ Run.quote (snd entry)) (exact j i).
Proof.
 pose proof (physical j i) as P. apply Forall_forall. intros [p c] member.
 apply field_correct; [change (In p (map (@fst _ _) (exact j i))); exact (in_map fst _ _ member)|].
 apply (proj1 (Forall_forall _ _) P _ member).
Qed.
Print Assumptions all_transitions.
Print Assumptions all_readers.
Print Assumptions retrieved.
