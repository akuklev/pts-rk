(** A closed H sentence separating all the enumerated finite diagrams from
    Hilbert deduction.  In each finite rank the greatest code has no parent.
    In HF the singleton of every code is a parent. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts HStandardNumerals.
From Pi1Reification Require Numerals.
From AppendixA Require FiniteModel FiniteCodes.
From FiniteReflection Require Diagram Specialize.
From Interpretation_of_R.functional Require DirectRFunctionalSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition boundary := Ex (All (Not (mem (Var 1) (Var 0)))).

Lemma at_level k : Diagram.T.den k 0 boundary.
Proof.
 apply (proj2(FiniteModel.den_ex k _ _)).
 pose (size:=FiniteCodes.tower (S k)).
 assert (pos:0<size) by (pose proof (FiniteCodes.tower_step k);unfold size;lia).
 exists (FiniteModel.box k (Nat.pred size)). intros y member.
 change (FiniteCodes.member (FiniteModel.val k (FiniteModel.box k (Nat.pred size)))
                             (FiniteModel.val k y)) in member.
 rewrite FiniteModel.unbox in member by (fold size;lia).
 pose proof (FiniteCodes.member_smaller _ _ member).
 pose proof (FiniteModel.bound k y) as room;fold size in room;lia.
Qed.

Theorem ground_proofs k g :
 @DirectRFunctionalSyntax.FunctionalSyntax.derives 0 [] (Specialize.instance_at k g boundary).
Proof.
 exact (proj1(Diagram.report k _ boundary 0 0 0 [] (Nat.le_max_r _ _) ltac:(cbn;lia)) (at_level k)).
Qed.

Definition rank a := FiniteCodes.hull (S a) a.
Lemma tower_height n : n<=FiniteCodes.tower n.
Proof. induction n;[reflexivity|pose proof(FiniteCodes.tower_step n);lia]. Qed.
Lemma hull_agrees j k x : j<=k -> x<FiniteCodes.tower j ->
 FiniteCodes.hull k x=FiniteCodes.hull j x.
Proof.
 intros order small;induction order;[reflexivity|].
 rewrite FiniteCodes.hull_old;[assumption|].
 eapply Nat.lt_le_trans;[exact small|now apply FiniteCodes.tower_mono].
Qed.
Lemma rank_at k x : x<FiniteCodes.tower k -> rank x=FiniteCodes.hull k x.
Proof.
 intro small;unfold rank. destruct(Nat.le_ge_cases (S x) k) as [leq|leq].
 - symmetry;apply hull_agrees;[exact leq|pose proof(tower_height(S x));lia].
 - now apply hull_agrees.
Qed.
Lemma rank_members a b :
 FiniteCodes.member b (rank a) <->
 exists z,FiniteCodes.member z a /\ FiniteCodes.subset b (rank z).
Proof.
 assert (fit:a<FiniteCodes.tower (S a)) by (pose proof(tower_height(S a));lia).
 unfold rank at 1. rewrite FiniteCodes.hull_law by exact fit.
 split;intros [z [member below]];exists z;split;try exact member;
 pose proof(FiniteCodes.member_smaller _ _ member);rewrite (rank_at (S a) z) in * by lia;exact below.
Qed.

Definition hf : h_setoid_structure :=
 {| hs_carrier:=nat; hs_equality:=@eq nat; hs_membership:=FiniteCodes.member;
    hs_hierarchy:=rank; hs_default:=0 |}.

(** Finite separation in HF uses classical propositions only inside Prop. *)
Lemma decision_prefix (classic:h_classical) (P:nat->Prop) n :
 exists f:nat->bool,forall i,i<n->(f i=true <-> P i).
Proof.
 induction n as [|n [f good]];[exists(fun _=>false);lia|].
 destruct(classic (P n \/ ~P n) ltac:(tauto)) as [yes|no];
 [exists(fun i=>if i =? n then true else f i)|exists(fun i=>if i =? n then false else f i)];
 intros i hi;destruct(i =? n)eqn:eq.
 - apply Nat.eqb_eq in eq;subst;tauto.
 - apply good;apply Nat.eqb_neq in eq;lia.
 - apply Nat.eqb_eq in eq;subst;split;[discriminate|tauto].
 - apply good;apply Nat.eqb_neq in eq;lia.
Qed.

Lemma separate (classic:h_classical) (P:nat->Prop) a :
 exists y,forall i,FiniteCodes.member i y <-> FiniteCodes.member i a /\ P i.
Proof.
 destruct(decision_prefix classic (fun i=>FiniteCodes.member i a /\ P i) a) as [f test].
 exists (FiniteCodes.mask f a);intro i;rewrite FiniteCodes.mask_spec.
 split;[intros [small yes];now apply (test i small)|].
 intros [mem ok];pose proof (FiniteCodes.member_smaller _ _ mem) as small.
 split;[exact small|now apply (test i small)].
Qed.

Theorem hf_model (classic:h_classical) : hs_model hf.
Proof.
 intros tag p accepted. apply FiniteModel.accepted_raw in accepted.
 destruct tag;cbn [raw_axiom is_ea is_h is_hfinite guard andb] in accepted;
 try discriminate;inversion accepted;subst;clear accepted;intro rho.
 - cbn;tauto.
 - cbn;tauto.
 - cbn;intro h;apply classic;tauto.
 - cbn;firstorder.
 - intros h x;apply (proj2(hs_formula_denote_ren hf _ S _));exact h.
 - intro all;apply (proj2(hs_formula_denote_subst hf _ _ _)).
   apply (proj2(hs_formula_denote_ext hf (fun i=>hs_term_denote hf rho (single t i))
     (hs_extend hf (hs_term_denote hf rho t) rho) _ ltac:(intros [|i];reflexivity)));apply all.
 - reflexivity.
 - cbn;congruence.
 - destruct f;cbn [hs_formula_denote hs_term_denote hs_equality];congruence.
 - cbn;congruence.
 - intros eq;apply (proj2(hss_denote_iff hf classic _ _ _));cbn;tauto.
 - intros E F;apply (proj2(hss_denote_iff hf classic _ _ _));cbn in *;now rewrite E,F.
 - intros E F G;apply (proj2(hss_denote_iff hf classic _ _ _));cbn;tauto.
 - apply (proj2(hss_extensionality_formula_denote hf classic _ _ _)).
   cbn [hf hs_membership hs_equality]. split;[intros ->;tauto|].
   intro same;apply Nat.bits_inj;intro i;specialize(same i);unfold FiniteCodes.member in same.
   apply Bool.eq_true_iff_eq;exact same.
 - apply (proj2(hss_separation_formula_denote hf classic _ _ _));apply separate,classic.
 - apply (proj2(hss_hierarchy_formula_denote hf classic _ _ _));apply rank_members.
Qed.

Theorem no_hilbert (classic:h_classical) : ~Provable TH boundary.
Proof.
 intro proof. pose proof (hs_provable_sound hf (hf_model classic) boundary proof (fun _=>0)) as yes.
 apply (proj1(hss_denote_ex hf classic _ _)) in yes as [x maximal].
 apply (maximal (2^x)). unfold FiniteCodes.member. apply Nat.pow2_bits_true.
Qed.

Print Assumptions ground_proofs.
Print Assumptions hf_model.
Print Assumptions no_hilbert.

Lemma hf_numerals n : hsn_numeral hf n (FiniteCodes.ordinal n).
Proof.
 induction n;[intro i;change (~FiniteCodes.member i 0);unfold FiniteCodes.member;
   rewrite Nat.bits_0;discriminate|].
 exists (FiniteCodes.ordinal n);split;[exact IHn|]. intro i;apply FiniteCodes.ordinal_succ.
Qed.

Theorem no_hilbert_finite (classic:h_classical) : ~Provable THFinite boundary.
Proof.
 intro proof;destruct(Numerals.prefix_sound classic _ proof) as [n sound].
 specialize(sound hf (hf_model classic)
   (fun i _=>ex_intro _ _ (hf_numerals i)) (fun _=>0)).
 apply (proj1(hss_denote_ex hf classic _ _)) in sound as [x maximal].
 apply (maximal (2^x));apply Nat.pow2_bits_true.
Qed.
Print Assumptions no_hilbert_finite.
