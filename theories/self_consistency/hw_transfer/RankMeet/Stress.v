(** Fixed-code readback against every admitted observer. A family of proper
    intersections places two common bits above any prescribed cutoff. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From Uniform Require Standard.
From ModelChoice Require Virtual.
From ClosedCut Require Stopped.
From RankWitness Require StandardBits.
From RankExt Require Bits.
From RankSep Require Import Rules Domain Edges Singleton Original.
From RankMeet Require Import Rows Least Endpoint Pattern Support.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x":=(numeral x)(at level 10).
Local Abbreviation rk:=HierarchyTest.Readback.rank.
Definition selected a b j:=Nat.testbit a j && Nat.testbit b j.
Lemma mask_land a b:FiniteCodes.mask(selected a b)(S a)=Nat.land a b.
Proof. apply Nat.bits_inj;intro j;rewrite Nat.land_spec.
 destruct(Nat.testbit a j && Nat.testbit b j)eqn:B.
 - apply FiniteCodes.mask_spec;split;[apply andb_true_iff in B as[h _];pose proof(FiniteCodes.member_smaller _ _ h);lia|exact B].
 - destruct(Nat.testbit(FiniteCodes.mask(selected a b)(S a))j)eqn:H;[|reflexivity].
   exfalso;apply FiniteCodes.mask_spec in H as[_ h];unfold selected in h;congruence.
Qed.
Definition base_env {n} a b:=@Original.env n (num b)(num(rk b))(num a)(num(rk a)).
Lemma common_ground {n} a b j:instantiate(@common n(base_env a b))(num j)=
 conjunction(HierarchyTest.Graphs.bit(num j)(num a))(HierarchyTest.Graphs.bit(num j)(num b)).
Proof. unfold common;now rewrite instance. Qed.
Lemma ground_pattern {n} G a b:derives G(represents(@common n(base_env a b))(num(Nat.land a b))).
Proof.
 rewrite <-mask_land;apply compile_at.
 - apply universal_intro,implication_intro.
   match goal with |-derives (?M::?J)_=>pose(v:=conjunction_left _ _ _ _(here_rule J M))end.
   apply(Rows.index _ (variable fzero)(num a));[apply Standard.all_standard|].
   match goal with |-derives ?J _=>assert(p:derives J(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(@numeral n a))))by exact v end.
   now rewrite rename_numeral in p.
 - intros j fit;rewrite common_ground;unfold selected;destruct(Nat.testbit a j)eqn:A, (Nat.testbit b j)eqn:B;cbn [andb].
   + apply conjunction_intro;apply StandardBits.bit_ground;assumption.
   + apply implication_intro;eapply implication_elim;[apply(Bits.absent _ j b);unfold FiniteCodes.member;congruence|apply(conjunction_right _ _ _ _ (here_rule _ _))].
   + apply implication_intro;eapply implication_elim;[apply(Bits.absent _ j a);unfold FiniteCodes.member;congruence|apply(conjunction_left _ _ _ _ (here_rule _ _))].
   + apply implication_intro;eapply implication_elim;[apply(Bits.absent _ j a);unfold FiniteCodes.member;congruence|apply(conjunction_left _ _ _ _ (here_rule _ _))].
Qed.
Definition output_env {n} a b:=Original.put(@base_env n a b)(Nat.land a b).
Theorem ground {n} G a b (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(read window(output_env a b)(meet(named true 4 5)rows)).
Proof.
 apply conjunction_intro;[rewrite read_name by discriminate;exact(Domain.standard G true (Nat.land a b)cl)|].
 apply(supply window _ (output_env a b) _ _ observe_all);repeat first[apply Forall_cons|apply Forall_nil];
 [exact(ground_pattern G a b)|rewrite read_name by discriminate;exact(Domain.standard G true (Nat.land a b)cl)|
  rewrite read_name by discriminate;exact(Domain.standard G true a cl)|rewrite read_name by discriminate;exact(Domain.standard G true b cl)].
Qed.
Definition high k j:=(j=?S(S k))||(j=?S(S(S k))).
Definition operand k side:=FiniteCodes.mask(fun j=>(j=?side)||high k j)(4+k).
Lemma high_member k side:FiniteCodes.member (S(S k))(operand k side) /\ FiniteCodes.member (S(S(S k)))(operand k side).
Proof. split;apply FiniteCodes.mask_spec;split;try lia;unfold high;rewrite Nat.eqb_refl;now rewrite ?Bool.orb_true_r,?Bool.orb_true_l. Qed.
Lemma private_bit k:FiniteCodes.member 0(operand k 0) /\ ~FiniteCodes.member 0(operand k 1) /\
 FiniteCodes.member 1(operand k 1) /\ ~FiniteCodes.member 1(operand k 0).
Proof. repeat split;try(apply FiniteCodes.mask_spec;split;[lia|reflexivity]);intro H;apply FiniteCodes.mask_spec in H;destruct H as[_ H];discriminate H. Qed.
Theorem exceeds {n} G k: @derives n G(neg(bounded_support(base_env(operand k 0)(operand k 1))k)).
Proof. apply implication_intro.
 eapply implication_elim;[apply(above_bound _ (S(S k))k);lia|].
 apply(limited_at _ (common(base_env(operand k 0)(operand k 1))) k (num(S(S k))));[apply here_rule|].
 rewrite common_ground;apply conjunction_intro;apply StandardBits.bit_ground;apply high_member.
Qed.
Print Assumptions ground.
Print Assumptions exceeds.
