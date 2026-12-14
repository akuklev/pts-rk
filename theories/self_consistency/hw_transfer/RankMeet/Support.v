(** The operands may both be arbitrary. A bound on their common support
    suffices, even when neither operand has a bound by a prescribed numeral. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From Uniform Require Standard.
From RankWitness Require StandardBits.
From RankExt Require Bits.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Rows Least Endpoint Pattern.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x":=(numeral x)(at level 10).
Local Abbreviation bit:=HierarchyTest.Graphs.bit.
Local Abbreviation use x y:=(implication_elim _ _ _ _ x y).
Definition common {n}(e:nat->term n):=read window(up e 6)(need 6).
Definition bounded_support {n}(e:nat->term n)m:=limited(common e)m.
Lemma cover_number x y:x<=y \/ exists j,FiniteCodes.member j x /\ ~FiniteCodes.member j y.
Proof.
 pose(f:=fun j=>Nat.testbit x j && negb(Nat.testbit y j)).
 destruct(existsb f(List.seq 0 x))eqn:E.
 - apply existsb_exists in E as[j [_ hit]];apply andb_true_iff in hit as[on off];right;exists j;split;[exact on|].
   unfold FiniteCodes.member;apply negb_true_iff in off;congruence.
 - left;apply FiniteCodes.subset_le;intros j hit;destruct(Nat.testbit y j)eqn:b;[exact b|].
   exfalso;assert(existsb f(List.seq 0 x)=true);[|congruence].
   apply existsb_exists;exists j;split;[apply in_seq;pose proof(FiniteCodes.member_smaller _ _ hit);lia|].
   unfold f,FiniteCodes.member in *;now rewrite hit,b.
Qed.
Lemma published_at {n} G (P:formula(S n)) x t (d:derives G(represents P x)):
 derives G(conjunction(implication(bit t x)(instantiate P t))(implication(instantiate P t)(bit t x))).
Proof. rewrite <-agrees_at;apply universal_elim,d. Qed.
Lemma code_fits {n} G (e:nat->term n) x (d:derives G(represents(common e)(num x))):
 derives G(less_equal(num x)(e 2)).
Proof.
 eapply disjunction_elim;[exact(Standard.compare_at _ (e 2)x)| |apply here_rule].
 apply(bound_cases _ x(e 2));[apply here_rule|intros y _].
 destruct(cover_number x y)as[le|[j [on off]]].
 - apply(Uniform.GroundLogic.replace_name _ (set empty 0(numeral x)) 1 (Uniform.Language.Le(V 0)(V 1))(num y)(e 2));
   [apply eq_sym_rule,here_rule|apply numeral_order,le].
 - pose(v:=published_at G _ _ (num j)d).
   pose proof(use(conjunction_left _ _ _ _ v)(StandardBits.bit_ground G j x on))as p.
   unfold common in p;rewrite instance in p.
   apply source_ex_falso;eapply implication_elim;[exact(Bits.absent _ _ _ off)|].
   pose(F:=bit(num j)(@variable (S n) fzero)).
   assert(E:forall t,instantiate F t=bit(num j)t)by(intro;unfold instantiate,F;rewrite HierarchyTest.Language.bit_sub,subst_numeral;reflexivity).
   rewrite <-(E(num y));eapply equality_replace;[apply here_rule|rewrite E;apply under,under;exact(conjunction_left _ _ _ _ p)].
Qed.
Theorem construct {n} G (e:nat->term n) m
 (A:derives G(name true(e 2)(e 3)))(B:derives G(name true(e 0)(e 1)))
 (support:derives G(bounded_support e m)):derives G(read window e actual).
Proof.
 apply(write G (common e)m _ support);intros J x inc d.
 apply(supply window _ e _ _ install);repeat first[apply Forall_cons|apply Forall_nil].
 - apply(ex_at window _ e 4 _ (num x)),conjunction_intro;[exact(code_fits J e x d)|].
   change(derives J(read window(set e 4(num x))exact_bits)).
   change(derives J(represents(common e)(num x)));exact d.
 - rewrite read_name by discriminate;exact(weakening _ _ A J inc).
 - rewrite read_name by discriminate;exact(weakening _ _ B J inc).
Qed.
Theorem either_standard {n} G (e:nat->term n) m (one:e 2=num m \/ e 0=num m)
 (A:derives G(name true(e 2)(e 3)))(B:derives G(name true(e 0)(e 1))):derives G(read window e actual).
Proof. apply(construct G e m A B);apply universal_intro,implication_intro.
 match goal with |-derives (?M::?J)_=>pose(p:=here_rule J M)end.
 destruct one as[E|E];apply(Rows.index _ (variable fzero)(num m));try apply Standard.all_standard;
 [pose proof(conjunction_left _ _ _ _ p)as row;change(derives (common e::map(frename fsucc)G) (bit(variable fzero)(trename fsucc(e 2))))in row|
  pose proof(conjunction_right _ _ _ _ p)as row;change(derives (common e::map(frename fsucc)G) (bit(variable fzero)(trename fsucc(e 0))))in row];
 now rewrite E,rename_numeral in row.
Qed.
Print Assumptions construct.
Print Assumptions either_standard.
