From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import Syntax Theories Hilbert EAInterpretation FullNATInterpretation
 SuperexponentialCut HSetSemantics EARelationalSemantics EANativeTowerSemantics.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Pi1Stages Require Search Boxes.
From FiniteArithmetic Require UniversalOrder.
From Pi1Reflection Require StandardPart Guard.
From Pi1Models Require Arithmetic Model TowerCut Product.
From Pi1Syntactic Require Examples LineBarrier.
From CutTransfer Require Transfer.

Theorem packet_stream_principle : Search.stream_extraction <-> Search.markov.
Proof.
 apply (Search.stream_boundary (full_nat_translation 0 (UniversalOrder.sentence 1 0 0))).
 apply (proj1(Search.exact_family _)); constructor; exact (UniversalOrder.diagonal 1 0 0).
Qed.

Definition successor_family : Transfer.family (full_nat_translation 0
 (All(All(All(Imp(Rel2 1 (Var 2)(Var 1))
 (Imp(Rel2 1 (Var 2)(Var 0))(Eq(Var 1)(Var 0)))))))) := Examples.actual.

Theorem original_term_to_ea (classic:h_classical) n k q m b t
 (matrix:bounded q)(legal:formula_wf TPred q=true)(scope:scoped n q=true)
 (typed:@typ nat RankSorts 0 ε t (Transfer.classifier(Boxes.sentence n k q)m b)):
 Provable TEA(StandardPart.flat(Boxes.sentence n k q)).
Proof. apply(Boxes.ordinary classic n k q m b matrix legal scope); now exists t. Qed.

Theorem model_and_counterexample (classic:h_classical) :
 er_model Arithmetic.model /\ exists a, TowerCut.inside a /\
 ~Guard.guarded Arithmetic.model (Product.family Arithmetic.model) a.
Proof.
 split;[apply Model.ea,classic|].
 destruct(Product.counterexample classic) as [inside [_ outside]]; eauto.
Qed.

Print Assumptions packet_stream_principle.
Print Assumptions successor_family.
Print Assumptions original_term_to_ea.
Print Assumptions model_and_counterexample.

From Pi1Stages Require TowerMotive GraphRank EquationalGraph.
From Pi1Reification Require Numerals Bodies.
From Hw Require Import Theories SuperexponentialCut.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From Interpretation_of_R.functional Require Import DirectRCodes.

Example literal_tower_rank :
 GraphRank.rank (bounded_tower_formula (Var 0)(Var 1)) = 32.
Proof. reflexivity. Qed.

Example conditional_rank_ten : @typ nat RankSorts 0 ε TowerMotive.make_binary
 (DirectRCommonCodes.CommonCodes.Arrow TowerMotive.graph_type
  (DirectRCommonCodes.CommonCodes.Arrow DirectRCodes.Codes.Domain
     (Pi1Reflection.Motive.binary))).
Proof. exact TowerMotive.formed. Qed.

Example positive_numeral_equivalence (classic:h_classical) phi (ok:pi1_pred_sentenceb phi=true):
 Provable TEA(ea_superexp_translation phi) <->
 exists m n,Provable TH(Imp(Ex(numeral n))(full_nat_translation m phi)).
Proof. exact(Numerals.positive_cut classic phi ok). Qed.

Example real_tower_escapes (classic:h_classical):
 exists x y,TowerCut.inside x /\ ent_bounded_tower Arithmetic.model x y /\ ~TowerCut.doubled y.
Proof.
 destruct(TowerCut.escape classic) as [inside [tower outside]].
 eauto 6.
Qed.
Print Assumptions literal_tower_rank.
Print Assumptions conditional_rank_ten.
Print Assumptions positive_numeral_equivalence.
Print Assumptions real_tower_escapes.

From Pi1Stages Require GraphAgreement.
From Pi1Syntactic Require Compiler Limit.
From Stdlib Require Import Lists.List.
Example reflexivity_limit :
 Provable TEA (All(le(Var 0)(Var 0))) /\
 ~exists c,check_proof TEA c (All(le(Var 0)(Var 0)))=true /\
   forallb Compiler.line_supported c=true.
Proof. exact(conj Limit.ordinary Limit.no_supported_certificate). Qed.

Theorem closed_polynomial_test (classic:h_classical) (e:EquationalGraph.equation 2)
 (real:Provable TEA(Iff(GraphAgreement.unbounded e)(bounded_tower_formula(Var 1)(Var 0)))) :
 @typ nat RankSorts 0 ε (EquationalGraph.graph e) TowerMotive.graph_type /\
 forall x,er_formula_denote Arithmetic.model
   (er_extend Arithmetic.model x(fun _=>Arithmetic.diagonal))
   (GraphAgreement.shell(GraphAgreement.unbounded e)) <-> Guard.standard Arithmetic.model x.
Proof.
 split;[apply EquationalGraph.graph_typed|]. intro x;apply GraphAgreement.selects_standard;[exact classic|].
 apply GraphAgreement.from_ea;auto using Model.ea.
Qed.
Print Assumptions reflexivity_limit.
Print Assumptions closed_polynomial_test.
