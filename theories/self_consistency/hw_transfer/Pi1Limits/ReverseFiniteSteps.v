(** Each input is an actual Hilbert deduction of the displayed formula.
    Finite quantification and set equality decode its clauses constructively. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HSetoidScopedSemantics
 HSetoidFacts HFullNatGraphs HFullNatGraphLaws HNativeFullNatSyntax.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Opaque hfg_add hfg_mul hfg_exp h_full_nat_add_formula h_full_nat_mul_formula h_full_nat_exp_formula.
Lemma add (proof:Provable TH hfg_add_successor_statement) a i b c (step:hss_successor M i b):
 hfg_add M a b c <-> exists r,hfg_add M a i r /\ hss_successor M r c.
Proof.
 pose proof(hs_provable_sound M (F.base_model k) _ proof (hs_slots M [a;i;b;c])) as law.
 unfold hfg_add_successor_statement in law. rewrite hss_denote_imp in law.
 specialize(law(proj2(Ordinals.successor k (hs_slots M [a;i;b;c])(Var 1)(Var 2))step)). apply F.den_iff in law.
 rewrite hfg_add_formula_denote,F.den_ex in law.
 eapply iff_trans;[exact law|]. apply hns_ex_iff;intro r.
 rewrite F.den_and;apply hns_and_iff;[apply hfg_add_formula_denote|apply Ordinals.successor].
Qed.
Lemma product (proof:Provable TH hfg_mul_successor_statement) a i b c (step:hss_successor M i b):
 hfg_mul M a b c <-> exists r,hfg_mul M a i r /\ hfg_add M r a c.
Proof.
 pose proof(hs_provable_sound M (F.base_model k) _ proof (hs_slots M [a;i;b;c])) as law.
 unfold hfg_mul_successor_statement in law. rewrite hss_denote_imp in law.
 specialize(law(proj2(Ordinals.successor k (hs_slots M [a;i;b;c])(Var 1)(Var 2))step)). apply F.den_iff in law.
 rewrite hfg_mul_formula_denote,F.den_ex in law.
 eapply iff_trans;[exact law|]. apply hns_ex_iff;intro r.
 rewrite F.den_and;apply hns_and_iff;[apply hfg_mul_formula_denote|apply hfg_add_formula_denote].
Qed.
Lemma power (proof:Provable TH hfg_exp_successor_statement) i b c (step:hss_successor M i b):
 hfg_exp M b c <-> exists r,hfg_exp M i r /\ hfg_add M r r c.
Proof.
 pose proof(hs_provable_sound M (F.base_model k) _ proof (hs_slots M [i;b;c])) as law.
 unfold hfg_exp_successor_statement in law. rewrite hss_denote_imp in law.
 specialize(law(proj2(Ordinals.successor k (hs_slots M [i;b;c])(Var 0)(Var 1))step)). apply F.den_iff in law.
 rewrite hfg_exp_formula_denote,F.den_ex in law.
 eapply iff_trans;[exact law|]. apply hns_ex_iff;intro r.
 rewrite F.den_and;apply hns_and_iff;[apply hfg_exp_formula_denote|apply hfg_add_formula_denote].
Qed.
End Level.
Print Assumptions power.
