(** Literal checks of the common upper bound, the two distinct
    coordinate bounds, the published H decomposition and the EA input. *)
From Hw Require Import Theories Syntax Hilbert EAInterpretation HSetoidSemantics HFiniteMarginSemantics
 HFullNatGraphLaws HMarginDecomposition SumInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeMatrix
 RelativeCardCore RelativeCardZero RelativeCardTerms RelativeCardOrdinals RelativeCardOrdinalTests
 RelativeCardSchemeTerms RelativeCardSchemeTruth
 RelativeSumCone RelativeSumActual RelativeSumRules RelativeSumMatrix RelativeSumReadback.
Unset Implicit Arguments.

Section Check.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation below := (RelativeCardZero.below B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:RelativeHLogic.eqv B M l r->B).
Local Abbreviation sum := (RelativeCardTerms.binary B M l r 0).
Definition lower_cone a b c x (na:N a)(nb:N b)(cc:core c)(cx:core x)
 (parent:J(exists y,core y /\ sum a b y /\ eqc c y))(bound:below x c):
 J(exists u v,N u /\ N v /\ ord u a /\ ord v b /\ J(exists y,core y /\ sum u v y /\ eqc x y)) :=
 RelativeSumCone.coverage B M hm l r cl cr apart a b c x na nb cc cx parent bound.
Definition each_subpair a b c u v (na:N a)(nb:N b)(cc:core c)
 (parent:J(exists y,core y /\ sum a b y /\ eqc c y))(ua:ord u a)(vb:ord v b):
 J(exists x,core x /\ below x c /\ J(exists y,core y /\ sum u v y /\ eqc x y)) :=
 RelativeSumCone.subpair B M hm l r cl cr a b c u v na nb cc parent ua vb.
Definition guard_of_sum a b c (na:N a)(nb:N b)(cc:core c)
 (parent:J(exists y,core y /\ sum a b y /\ eqc c y)) v
 (valid:forall i,core(v i))(first:v 0=c):
 RelativeCardSchemeTruth.holds B M l r v (double_superexp_cut_formula (Var 0)) :=
 RelativeSumActual.guarded B M hm l r cl cr apart a b c na nb cc parent v valid first.
Definition matrix_from_proof k p (bd:bounded p)(wf:formula_wf TPred p=true)(sc:scoped k p=true)
 (source:Provable TEA(ea_double_superexp_translation(hfm_prefix k p)))
 (atoms:RelativeSumMatrix.atomic_agreement B M l r)
 v (naturals:forall i,i<2*k->N(v i)):
 RelativeRecovery.interpret B M v (hfm_matrix (FullNATInterpretation.full_nat_interpretation 0)(sum_matrix p)) :=
 RelativeSumReadback.from_hilbert B M hm l r cl cr apart k p bd wf sc source atoms v naturals.
Definition natural_decomposition (base:Provable TH hfg_add_zero_statement)
 (step:Provable TH hfg_add_successor_statement) n v :
 RelativeRecovery.interpret B M v (hmd_decomposition_formula n) :=
 RelativeSumRules.literal B M hm base step n v.
End Check.
Print Assumptions lower_cone.
Print Assumptions each_subpair.
Print Assumptions guard_of_sum.
Print Assumptions matrix_from_proof.
Print Assumptions natural_decomposition.
