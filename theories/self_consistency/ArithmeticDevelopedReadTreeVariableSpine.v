(** An entire retained variable spine has an atomic read in the same
    checker. The enclosed script is smaller than the paid full script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticReadbackLambdaCases ArithmeticReadbackNodeCases ArithmeticBinaryConstructors
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedVariableSpineWeak
 ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeBudget
 ArithmeticNeutralReadbackEnvelope ArithmeticDevelopedReadTreeNeutralApplication.
Module ArithmeticDevelopedReadTreeVariableSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation branch:=ArithmeticRelativeHornCases.branch. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation app:=(binary TApp). Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument.
Local Abbreviation aux Q op xs:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))op xs).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Theorem atomic G Q D n t d y goal (mk:derives G(conditions Q))(neutral:derives G(inert D t))(cert:derives G(rd Q n t d y))
 (go:forall J f e,ext G J f->derives J(Le e(rn f d))->derives J(aux(rm f Q) ReadA[rn f n;rn f t;e;rn f y])->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact(normal_model _ _ mk)|exact cert];split;[|split;[|split;[|exact tt]]].
 - unfold branch,ArithmeticQuantifierBlocks.raise.
   match goal with |-derives (?F::?L) _=>pose(J:=F::L);pose(f:=fun i=>4+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(normal_bound Q)F);
   pose(args:=fun i=>arg J read_atomic(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot ReadN)
       [Var 0;Var 1;unary CVar(Var 2);Var 3][n;t;d;y]i eq_refl(here L F));
   pose(en:=args 0);pose(et:=args 1);pose(ed:=args 2);pose(ey:=args 3);
   pose(child:=ArithmeticReadbackLambdaCases.child J false(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query ReadN[n;t;d;y])(here L F))end.
   apply(go J f(Var 2)m).
   + eapply right_equality;[exact ed|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   + eapply ArithmeticFactTransport.transport;[|exact child];eqs.
 - unfold branch,ArithmeticQuantifierBlocks.raise;apply false_elim.
   match goal with |-derives (?F::?L) _=>pose(J:=F::L);pose(f:=fun i=>7+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G(normal_bound Q)F);
   pose(head:=arg J read_lambda(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot ReadN)
      (ArithmeticReadbackNodeCases.arguments ArithmeticBinaryConstructors.LamNode)[n;t;d;y]1 eq_refl(here L F))end.
   eapply imp_elim;[eapply(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda J(rn f D)(rn f t));lift m neutral ArithmeticFusedOccurrenceCopySpineClosed.inert_ren|].
   eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact head.
 - unfold branch,ArithmeticQuantifierBlocks.raise;apply false_elim.
   match goal with |-derives (?F::?L) _=>pose(J:=F::L);pose(f:=fun i=>6+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 6 G(normal_bound Q)F);
   pose(args:=fun i=>arg J read_expand(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot ReadN)
      [Var 0;Var 1;binary CConversion(Var 2)(Var 3);Var 4][n;t;d;y]i eq_refl(here L F));
   pose(en:=args 0);pose(et:=args 1);pose(child:=ArithmeticReadbackLambdaCases.child J true(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query ReadN[n;t;d;y])(here L F))end.
   eapply(ArithmeticFusedVariableSpineWeak.no_weak J(rm f Q)(rn f D)(rn f n)(rn f t)(Var 2)(Var 5));
     [lift m mk conditions_rename|lift m neutral ArithmeticFusedOccurrenceCopySpineClosed.inert_ren|].
   eapply ArithmeticFactTransport.transport;[|exact child];eqs.
Qed.

Theorem application G full K v n k u fn a fr d F D
 (space:ArithmeticDevelopedReadTreeNeutralApplication.room G K v n k u fn a)
 (left:derives G(rec true K v n k u fn fr d F))(right:derives G(result true K v n k u a))
 (rigid:derives G(inert D fr)):derives G(result full K v n k u(app fn a)).
Proof.
 pose(mk:=ArithmeticDevelopedReadTreeNeutralApplication.model0 _ _ _ _ _ _ _ _ space).
 eapply(atomic G K D n fr d F _ mk rigid(and_left _ _ _ (and_right _ _ _ left))).
 intros J f e more bound part;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ left)as child;rewrite ArithmeticDevelopedReadTreeWitness.rec_ren in child.
 pose(fees:=and_right _ _ _ (and_right _ _ _ child)).
 eapply(ArithmeticDevelopedReadTreeNeutralApplication.after_left J full (rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)(rn f fr)e(rn f F)
   (ArithmeticDevelopedReadTreeNeutralApplication.later more space));[|lift more right ArithmeticDevelopedReadTreeWitness.result_ren].
 apply and_intro;[exact(and_left _ _ _ child)|apply and_intro;[exact part|]].
 apply and_intro;[exact(and_left _ _ _ fees)|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ fees))]].
 eapply ArithmeticNeutralReadbackEnvelope.smaller;[exact bound|exact(and_left _ _ _ (and_right _ _ _ fees))].
Qed.
End ArithmeticDevelopedReadTreeVariableSpine.
Print Assumptions ArithmeticDevelopedReadTreeVariableSpine.application.
