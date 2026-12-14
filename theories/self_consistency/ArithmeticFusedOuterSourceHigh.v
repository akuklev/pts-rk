(** Only lambda operands of classifier grade at least two remain at the
    two original source gates. The low branch uses the checked rank-one root. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDiscreteOrder
 ArithmeticSourceLocations ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSourceLambdaGrades ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries ArithmeticSourceTypedEndpoint
 ArithmeticGuardedBetaCases ArithmeticGuardedSourceCut ArithmeticFusedOuterSourceOne ArithmeticFusedSourceLiteralProduct ArithmeticFusedSourceTreeEndpoints ArithmeticFusedSourceTreeRules ArithmeticCutCheckerTrace.
Module ArithmeticFusedOuterSourceHigh.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation beta_obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app_obs:=ArithmeticSourceApplicationObservations.observations. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target. Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation evidence:=ArithmeticSourceLambdaGrades.evidence.
Definition beta_gate_for (gate:ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.parameters->term->term->formula->formula):=forall G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body,
 beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z->derives G (Eq (wt 7)(binary (tag shape) left right))->
 derives G (Eq (wx 7)(binary TLam A body))->
 evidence G (at_model w)(p 2)(p 3)(wa 7)(p 11)(p 12) A body
 (gate (at_model w)(wt 7)(wc 7) (Imp (Le two (p 12))(typed (at_model b)(p 2)(p 3)u z(p 13)))).
Definition application_gate_for (gate:ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.parameters->term->term->formula->formula):=forall G b e mid stop r d h C p w s mode v q j k u z shape left right A body,
 app_obs G b e mid stop r d h C p w s mode v q j k u z->derives G (Eq (sub mode w)(binary (tag shape) left right))->
 derives G (Eq (w 2)(binary TLam A body))->
 evidence G (at_model mid)(p 0)(p 1)(w 10)(w 14)(w 15) A body
 (gate (at_model mid)(sub mode w)(w 11) (Imp (Le two (w 15))(target mode (at_model stop) p w u z))).
Definition beta_gate_at (gate:ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.parameters->term->formula->formula):=beta_gate_for(fun Q t _=>gate Q t).
Definition application_gate_at (gate:ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.parameters->term->formula->formula):=application_gate_for(fun Q t _=>gate Q t).
Definition beta_gate (gate:term->formula->formula):=beta_gate_at(fun _=>gate).
Definition application_gate (gate:term->formula->formula):=application_gate_at(fun _=>gate).
Definition beta_above_one:=beta_gate (fun _ Z=>Z).
Definition application_above_one:=application_gate (fun _ Z=>Z).
Definition beta (high:beta_above_one):ArithmeticGuardedBetaCases.remaining.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (later:=high G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rename_term f (p 12)) one)| |eapply imp_elim;[apply under;exact later|apply here]].
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (m:=fun Y (s:derives G Y)=>under _ (Le (rename_term f (p 12)) one) _ (move _ s)).
 pose (o:=ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs).
 exact (ArithmeticFusedOuterSourceOne.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo hi o (under _ _ _ mx) (here _ _)).
Defined.
Definition application (high:application_above_one):ArithmeticGuardedSourceCut.remaining.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (later:=high G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rename_term f (w 15)) one)| |eapply imp_elim;[apply under;exact later|apply here]].
 rewrite ArithmeticSourceApplicationObservations.target_ren,at_model_rename.
 pose (m:=fun Y (s0:derives G Y)=>under _ (Le (rename_term f (w 15)) one) _ (move _ s0)).
 pose (o:=ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs).
 exact (ArithmeticFusedOuterSourceOne.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo hi o (under _ _ _ mx) (here _ _)).
Defined.
Theorem derive (a:application_above_one)(b:beta_above_one):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (ArithmeticGuardedSourceCut.derive (application a)(beta b)). Qed.
Definition other t Z:=Imp (Not (ArithmeticFusedSourceLiteralProduct.literal t)) Z.
Lemma split_subject G A H Z (product:derives G (Imp A Z))(other0:derives G (Imp (Not A)(Imp H Z))):derives G (Imp H Z).
Proof.
 eapply or_elim;[exact (classical G A)| |eapply imp_elim;[apply under;exact other0|apply here]].
 apply imp_intro;eapply imp_elim;[apply under,under;exact product|apply under,here].
Qed.

Definition beta_other (rest:beta_gate other):beta_above_one.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (yes:=ArithmeticFusedSourceLiteralProduct.beta_when G e a b c r d i k w p wa wc wt wx v q j h u z obs).
 eapply split_subject;[exact (move _ yes)|exact (rest G e a b c r d i k w p wa wc wt wx v q j h u z
   shape left right A body obs node lam J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)].
Defined.
Definition application_other (rest:application_gate other):application_above_one.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (yes:=ArithmeticFusedSourceLiteralProduct.application_when G b e mid stop r d h C p w s mode v q j k u z obs).
 eapply split_subject;[exact (move _ yes)|exact (rest G b e mid stop r d h C p w s mode v q j k u z
   shape left right A body obs node lam J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)].
Defined.
Theorem derive_other (a:application_gate other)(b:beta_gate other):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (derive (application_other a)(beta_other b)). Qed.

Definition beyond_product_trees Q t Z:=Imp (Not (ArithmeticFusedSourceTreeEndpoints.product_tree Q t)) Z.

Definition beta_beyond_trees (rest:beta_gate_at beyond_product_trees):beta_above_one.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose(covered:=ArithmeticFusedSourceTreeEndpoints.beta_when _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 eapply split_subject;[exact(move _ covered)|exact(rest G e a b c r d i k w p wa wc wt wx v q j h u z
 shape left right A body obs node lam J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)].
Defined.

Definition application_beyond_trees (rest:application_gate_at beyond_product_trees):application_above_one.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose(covered:=ArithmeticFusedSourceTreeEndpoints.application_when _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 eapply split_subject;[exact(move _ covered)|exact(rest G b e mid stop r d h C p w s mode v q j k u z
 shape left right A body obs node lam J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)].
Defined.

Theorem derive_beyond_product_trees (a:application_gate_at beyond_product_trees)(b:beta_gate_at beyond_product_trees):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact(derive(application_beyond_trees a)(beta_beyond_trees b)). Qed.
Definition beyond_source_trees Q t C Z:=beyond_product_trees Q t (Imp (Not (ArithmeticFusedSourceTreeRules.pair Q t C)) Z).

Definition beta_beyond_source_trees (rest:beta_gate_for beyond_source_trees):beta_gate_at beyond_product_trees.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose(covered:=ArithmeticFusedSourceTreeRules.beta_when _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 apply imp_intro. eapply split_subject;[apply under;exact(move _ covered)|eapply imp_elim;[apply under;exact(rest G e a b c r d i k w p wa wc wt wx v q j h u z
 shape left right A body obs node lam J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)|apply here]].
Defined.

Definition application_beyond_source_trees (rest:application_gate_for beyond_source_trees):application_gate_at beyond_product_trees.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose(covered:=ArithmeticFusedSourceTreeRules.application_when _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 apply imp_intro. eapply split_subject;[apply under;exact(move _ covered)|eapply imp_elim;[apply under;exact(rest G b e mid stop r d h C p w s mode v q j k u z
 shape left right A body obs node lam J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin)|apply here]].
Defined.

Theorem derive_beyond_source_trees (a:application_gate_for beyond_source_trees)(b:beta_gate_for beyond_source_trees):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact(derive_beyond_product_trees(application_beyond_source_trees a)(beta_beyond_source_trees b)). Qed.
End ArithmeticFusedOuterSourceHigh.
Print Assumptions ArithmeticFusedOuterSourceHigh.derive.
Print Assumptions ArithmeticFusedOuterSourceHigh.derive_other.
Print Assumptions ArithmeticFusedOuterSourceHigh.derive_beyond_product_trees.
Print Assumptions ArithmeticFusedOuterSourceHigh.derive_beyond_source_trees.
