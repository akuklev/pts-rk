(** The three successor clauses hold at every valuation of each canonical
    finite H model, even when the value would exceed its largest ordinal. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidFacts
 HFullNatGraphs HFullNatGraphLaws HNativeFullNatSyntax.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
From Pi1Stages Require Names.
From FiniteArithmetic Require GraphTable Atoms ZeroGraphs Addition.
From Pi1Limits Require ReverseSeedForward ReverseSeedLayers ReverseSeedTable ReverseFiniteNames ReverseFiniteLayers.
Unset Implicit Arguments.

Section Level.
Variable k:nat.
Local Abbreviation M := (FiniteModel.model k).
Local Abbreviation named := (GraphTable.named k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation fits := (ReverseFiniteNames.fits k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation inputs := (ReverseSeedForward.input_names k).
Local Abbreviation plus := (ReverseSeedLayers.add k).
Local Abbreviation times := (ReverseSeedLayers.product k).
Local Abbreviation power := (ReverseSeedLayers.power k).

Lemma sum_step a i b c (step:hss_successor M i b):
 hfg_add M a b c <-> exists r,hfg_add M a i r /\ hss_successor M r c.
Proof.
 split.
 - intro hit. destruct(inputs GraphTable.plus a b c hit) as (x & y & na & nb).
   destruct(Addition.predecessor k _ _ _ nb (fits _ _ nb)step)as[j [-> ni]].
   pose proof(proj1(plus x (S j) _ _ _ na nb)hit)as nc.
   rewrite Nat.add_succ_r in nc. assert(nr:name(slot(x+j))(x+j))by(apply named;pose proof(fits _ _ nc);lia).
   exists(slot(x+j));split;[exact(proj2(plus x j _ _ _ na ni)nr)|].
   exact(proj2(ZeroGraphs.successor_names k _ _ _ _ nr nc (fits _ _ nc))eq_refl).
 - intros (r & prev & next). destruct(inputs GraphTable.plus a i r prev)as(x & j & na & ni).
   pose proof(ReverseFiniteNames.successor_name k i b j ni step)as nb.
   apply(proj2(plus x (S j) _ _ _ na nb)). rewrite Nat.add_succ_r.
   exact(ReverseFiniteNames.successor_name k r c _ (proj1(plus x j _ _ _ na ni)prev)next).
Qed.

Lemma product_step a i b c (step:hss_successor M i b):
 hfg_mul M a b c <-> exists r,hfg_mul M a i r /\ hfg_add M r a c.
Proof.
 split.
 - intro hit. destruct(inputs GraphTable.times a b c hit)as(x & y & na & nb).
   destruct(Addition.predecessor k _ _ _ nb (fits _ _ nb)step)as[j [-> ni]].
   pose proof(proj1(times x (S j) _ _ _ na nb)hit)as nc.
   rewrite Nat.mul_succ_r in nc. assert(nr:name(slot(x*j))(x*j))by(apply named;pose proof(fits _ _ nc);lia).
   exists(slot(x*j));split;[exact(proj2(times x j _ _ _ na ni)nr)|exact(proj2(plus (x*j) x _ _ _ nr na)nc)].
 - intros(r & prev & sum). destruct(inputs GraphTable.times a i r prev)as(x & j & na & ni).
   pose proof(ReverseFiniteNames.successor_name k i b j ni step)as nb.
   apply(proj2(times x (S j) _ _ _ na nb)). rewrite Nat.mul_succ_r.
   exact(proj1(plus (x*j) x _ _ _ (proj1(times x j _ _ _ na ni)prev)na)sum).
Qed.

Lemma power_step i b c (step:hss_successor M i b):
 hfg_exp M b c <-> exists r,hfg_exp M i r /\ hfg_add M r r c.
Proof.
 split.
 - intro hit. destruct(inputs GraphTable.power b b c hit)as(y & _ & nb & _).
   destruct(Addition.predecessor k _ _ _ nb (fits _ _ nb)step)as[j [-> ni]].
   pose proof(proj1(power (S j) b c nb)hit)as nc.
   replace (2^S j) with (2^j+2^j) in nc by (rewrite Nat.pow_succ_r';lia).
   assert(nr:name(slot(2^j))(2^j))by(apply named;pose proof(fits _ _ nc);lia).
   exists(slot(2^j));split;[exact(proj2(power j i _ ni)nr)|exact(proj2(plus _ _ _ _ _ nr nr)nc)].
 - intros(r & prev & sum). destruct(inputs GraphTable.power i i r prev)as(j & _ & ni & _).
   pose proof(ReverseFiniteNames.successor_name k i b j ni step)as nb.
   pose proof(proj1(power j i r ni)prev)as nr.
   apply(proj2(power (S j) b c nb)). replace (2^S j) with (2^j+2^j) by (rewrite Nat.pow_succ_r';lia).
   exact(proj1(plus _ _ _ _ _ nr nr)sum).
Qed.

Local Opaque h_full_nat_add_formula h_full_nat_mul_formula h_full_nat_exp_formula
 successor hfg_add hfg_mul hfg_exp.

Theorem zero_statements rho :
 hs_formula_denote M rho hfg_add_zero_statement /\
 hs_formula_denote M rho hfg_mul_zero_statement /\
 hs_formula_denote M rho hfg_exp_zero_statement.
Proof.
 split;[|split].
 - unfold hfg_add_zero_statement. rewrite !hss_denote_imp,hss_empty_denote,FiniteModel.den_iff,
     hfg_add_formula_denote,hss_denote_eq. intros natural empty.
   destruct(Names.named k _ (proj1(ReverseFiniteLayers.natural k rho (Var 0))natural))as[x na].
   rewrite(plus x 0 _ _ _ na (ReverseFiniteNames.empty_name k _ empty)),Nat.add_0_r.
   change(name(rho 2)x <-> rho 2=rho 0).
   split;[intro nc;exact(ReverseSeedTable.same k _ x _ nc na)|intros ->;exact na].
 - unfold hfg_mul_zero_statement. rewrite !hss_denote_imp,hss_empty_denote,FiniteModel.den_iff,
     hfg_mul_formula_denote,hss_empty_denote. intros natural empty.
   destruct(Names.named k _ (proj1(ReverseFiniteLayers.natural k rho (Var 0))natural))as[x na].
   rewrite(times x 0 _ _ _ na (ReverseFiniteNames.empty_name k _ empty)),Nat.mul_0_r.
   split;[intro nc;exact(proj2(ZeroGraphs.empty_named k _ 0 nc)eq_refl)|apply ReverseFiniteNames.empty_name].
 - unfold hfg_exp_zero_statement. rewrite hss_denote_imp,hss_empty_denote,FiniteModel.den_iff,
     hfg_exp_formula_denote,hfg_one_formula_denote. intro empty.
   rewrite(power 0 _ _ (ReverseFiniteNames.empty_name k _ empty)).
   split;[intro nc;exact(proj2(ZeroGraphs.one k _ 1 nc (fits _ _ nc))eq_refl)|apply ReverseFiniteNames.one_name].
Qed.

Theorem successor_statements rho :
 hs_formula_denote M rho hfg_add_successor_statement /\
 hs_formula_denote M rho hfg_mul_successor_statement /\
 hs_formula_denote M rho hfg_exp_successor_statement.
Proof.
 split;[|split];
 unfold hfg_add_successor_statement,hfg_mul_successor_statement,hfg_exp_successor_statement;
 rewrite hss_denote_imp,Ordinals.successor,FiniteModel.den_iff,FiniteModel.den_ex;
 intro step.
 - rewrite hfg_add_formula_denote,(sum_step (rho 0)(rho 1)(rho 2)(rho 3) step).
   apply hns_ex_iff;intro r. rewrite FiniteModel.den_and,hfg_add_formula_denote,Ordinals.successor. reflexivity.
 - rewrite hfg_mul_formula_denote,(product_step (rho 0)(rho 1)(rho 2)(rho 3) step).
   apply hns_ex_iff;intro r. rewrite FiniteModel.den_and,hfg_mul_formula_denote,hfg_add_formula_denote. reflexivity.
 - rewrite hfg_exp_formula_denote,(power_step (rho 0)(rho 1)(rho 2) step).
   apply hns_ex_iff;intro r. rewrite FiniteModel.den_and,hfg_exp_formula_denote,hfg_add_formula_denote. reflexivity.
Qed.
End Level.
Print Assumptions zero_statements.
Print Assumptions successor_statements.
