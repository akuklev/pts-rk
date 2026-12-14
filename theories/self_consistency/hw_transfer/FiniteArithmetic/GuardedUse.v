(** Write an actual target Hilbert proof for bounded instantiation in the
    presence of two cut variables. The matrix may contain every graph. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories Hilbert TheoryHilbertContext RelationalInterpretation
 EAInterpretation HInterpretation SuperexponentialCut HFiniteMarginSemantics FullNATInterpretation CertifiedProofSearch.
From EqualityPatterns Require Logic.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.
Definition block p := All(Imp(le(Var 0)(Var 2))p).
Definition conclusion p := Imp(le(Var 0)(Var 1))(subst0(Var 0)p).
Definition instruction p := All(All(Imp(block p)(conclusion p))).

Theorem compile T I
 (sc:interpretation_scopedb I=true)
 (wf:forall p,formula_wf TPred p=true->formula_wf T(translate I p)=true)
 (dom:formula_wf T(interp_domain I)=true) p (wf_p:formula_wf TPred p=true):
 Provable T(translate I(instruction p)).
Proof.
 assert(block_wf:formula_wf T(translate I(block p))=true)by(apply wf;cbn [block le formula_wf];exact wf_p).
 set(G:=[translate I(le(Var 0)(Var 1));translate I(block p);interp_domain I]).
 assert(H:theory_context_derives T G(translate I(block p)))by
   (apply TC_assumption;[now right;left|exact block_wf]).
 pose proof(theory_context_all_elim (Var 0) H eq_refl)as use.
 change(theory_context_derives T G (Imp(subst0(Var 0)(interp_domain I))
   (subst0(Var 0)(translate I(Imp(le(Var 0)(Var 2))p))))) in use.
 rewrite <-(translate_subst0 _ _ _ sc) in use.
 assert(domain_eq:subst0(Var 0)(interp_domain I)=interp_domain I).
 { unfold subst0;transitivity(subst Var(interp_domain I));[|apply subst_id];apply subst_ext_scoped with (n:=1);
   [intros [|i] hi;[reflexivity|lia]|exact(proj1(interpretation_scopes I sc))]. }
 rewrite domain_eq in use.
 assert(slot:theory_context_derives T G(interp_domain I))by(apply TC_assumption;[now right;right;left|assumption]).
 pose proof(TC_mp use slot)as next.
 change(theory_context_derives T G (translate I(conclusion p)))in next.
 assert(order_wf:formula_wf T(translate I(le(Var 0)(Var 1)))=true)by(apply wf;reflexivity).
 assert(here:theory_context_derives T G (translate I(le(Var 0)(Var 1))))by
   (apply TC_assumption;[now left|exact order_wf]).
 pose proof(TC_mp next here)as row;unfold G in row.
 pose proof(theory_context_deduction order_wf row)as x.
 pose proof(theory_context_deduction block_wf x)as y.
 pose proof(theory_context_empty_provable(theory_context_deduction dom y))as body.
 apply D_Gen;apply theory_context_empty_provable,theory_context_deduction;[exact dom|].
 apply TC_theorem,D_Gen,body.
Qed.

Definition hproof p wf_p m : Provable TH(full_nat_translation m(instruction p)) :=
 compile TH (full_nat_interpretation m)(full_nat_interpretation_scoped m)
 (full_nat_translation_language m)(h_nat_minus_template_language m)p wf_p.
Definition family p wf_p m : Transfer.family(full_nat_translation m(instruction p)) :=
 let c:=certified_single_proof(hproof p wf_p m) in
 @Transfer.from_certificate (certificate c) _ (certificate_ok c).
Theorem arithmetic p (wf_p:formula_wf TPred p=true) :
 Provable TEA(ea_superexp_translation(instruction p)) /\ Provable TEA(ea_double_superexp_translation(instruction p)).
Proof.
 split;apply compile;try apply ea_arithmetic_interpretation_scoped;
 try apply ea_superexp_translation_language;try apply ea_double_superexp_translation_language;
 try apply superexp_cut_formula_scoped;try apply double_superexp_cut_scoped;
 try apply superexp_cut_formula_language;try apply double_superexp_cut_language;auto.
Qed.
Print Assumptions family.
Print Assumptions arithmetic.
