(** Keep the two original CRT parameters through the whole prefix, including
    functionality and the bounded witnesses on either side of each step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic.
From UniformLogic Require CarrierTest StandardCapacity.
From ModelSelection Require SearchBounded.
From RankMinimum Require Restriction.
From RankPrefix Require Import Cells.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation num := FunctionalSyntax.numeral.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).

Lemma each {n} G (e:nat->term n) i k m A (ne:k<>i)(size:e k=num m)
 (go:forall j,j<=m->derives G(fm(set e i(num j))A)):
 derives G(fm e(within i(V k)A)).
Proof.
 assert(s:tm(up e i)(V k)=trename fsucc(num m))by(unfold up,set;cbn [tm];rewrite(proj2(Nat.eqb_neq k i)ne),size;reflexivity).
 cbn [within fm];rewrite s;replace (tm(up e i)(V i)) with (@variable (S n) fzero) by (unfold up,set;cbn [tm];now rewrite Nat.eqb_refl);apply SearchBounded.standard;intros j fit;rewrite instance;apply go,fit.
Qed.

Definition slice {X}(e:nat->X)i p:=set(set e 0 i)1 p.
Theorem standard_slice {n} G (e:nat->term n) i (cert:derives G(fm e Restriction.certificate))
 (inside:derives G(less_equal(num i)(e 0))):
 derives G(fm(slice e(num i)(num(2^i)))Restriction.body).
Proof.
 pose(world:=conjunction_intro _ _ _ _ (rhs(rhs(rhs cert)))(lhs(rhs(rhs cert)))).
 pose(top:=terminal G e i world inside (lhs(rhs cert))).
 pose(cells:=fun j (fit:j<=i)=>power_cell G e j world (StandardCapacity.prefix G(e 9)i j fit top)(lhs cert)).
 pose(bound:=lhs(cells i(Nat.le_refl i))).
 set(u:=slice e(num i)(num(2^i))).
 apply conjunction_intro.
 - unfold functional;apply(each G u 6 1 (2^i));try discriminate;try reflexivity;intros j jf.
   apply(each G _ 7 1 (2^i));try discriminate;try reflexivity;intros x xf.
   apply(each G _ 8 1 (2^i));try discriminate;try reflexivity;intros y yf.
   apply implication_intro.
   match goal with |-derives (?M::?J)_=>pose(P:=here_rule J M)end.
   eapply(CarrierTest.single _ e true (num j)(num x)(num y)).
   + apply under;exact(lhs(lhs world)).
   + apply under;exact(StandardCapacity.prefix G _ _ _ jf bound).
   + apply under;exact(StandardCapacity.prefix G _ _ _ xf bound).
   + apply under;exact(StandardCapacity.prefix G _ _ _ yf bound).
   + exact(lhs P).
   + exact(rhs P).
 - apply conjunction_intro;[exact(lhs(rhs(rhs(lhs world))))|].
   apply conjunction_intro;[exact(rhs(cells i (Nat.le_refl i)))|].
   unfold increment;apply(each G u 6 0 i);try discriminate;try reflexivity;intros j jf.
   apply implication_intro;destruct(Nat.eq_dec j i)as[<-|ne].
   + apply source_ex_falso;eapply implication_elim;[apply here_rule|apply equality_refl].
   + assert(sj:S j<=i)by lia.
     apply(ex_write _ _ 7 _ (num(2^j))),conjunction_intro;[apply numeral_order,Nat.pow_le_mono_r;lia|].
     apply(ex_write _ _ 8 _ (num(2^S j))),conjunction_intro;[apply numeral_order,Nat.pow_le_mono_r;lia|].
     apply conjunction_intro;[apply under;exact(rhs(cells j jf))|].
     apply conjunction_intro;[apply under;exact(rhs(cells (S j) sj))|].
     replace (2^S j) with (2^j+2^j) by (rewrite Nat.pow_succ_r';lia).
     apply eq_sym_rule,theory,ax_add.
Qed.
Print Assumptions standard_slice.
