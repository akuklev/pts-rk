(** Independent checks on the actual classifier, original typing and source proofs. *)
From Hw Require Import Theories Hilbert HSetSemantics EAInterpretation FullNATInterpretation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Pi1Reflection Require StandardPart.
From Pi1Models Require Arithmetic TowerCut Product.
From Pi1Stages Require TowerMotive.
From CutTransfer Require Transfer.
From Pi1Limits Require Shared ReverseGraphs ClosureTerms ClosureExample ForwardHorizon.
Unset Implicit Arguments.

Theorem closed_graph : @typ nat RankSorts 0 ε ClosureTerms.graph TowerMotive.graph_type.
Proof. exact ClosureTerms.graph_typed. Qed.

Theorem missed_cut_element (classic:h_classical) :
 TowerCut.inside TowerCut.half /\ ~ ClosureExample.induction_test TowerCut.half.
Proof. exact(proj2(ClosureExample.distinguishes classic)). Qed.

Theorem arbitrary_proof n columns p m b (term:Term nat 0)
 (accepted:@typ nat RankSorts 0 ε term (Transfer.classifier(ReverseGraphs.sentence n columns p)m b)):
 Provable TEA(StandardPart.flat(ReverseGraphs.sentence n columns p)) /\
 Provable TEA(ea_superexp_translation(ReverseGraphs.sentence n columns p)) /\
 Provable TEA(ea_double_superexp_translation(ReverseGraphs.sentence n columns p)).
Proof. exact(Shared.reverse n columns p m b (exist _ term accepted)). Qed.

Theorem no_common_stage : forall b,exists phi,
 pi1_pred_sentenceb phi=true /\ Provable TEA(StandardPart.flat phi) /\
 inhabited(Transfer.family(full_nat_translation 0 phi)) /\
 ~ inhabited(Transfer.closed_at(Transfer.classifier phi 0 b)).
Proof.
 intro b;exists(ForwardHorizon.diagonal(ForwardHorizon.var_at b)).
 split;[apply ForwardHorizon.syntax|]. split;[apply ForwardHorizon.ordinary|].
 split;[constructor;apply ForwardHorizon.family|apply ForwardHorizon.empty_at].
Qed.
Print Assumptions closed_graph.
Print Assumptions missed_cut_element.
Print Assumptions arbitrary_proof.
Print Assumptions no_common_stage.
