(** Select the product grade in EA and emit every graft in the receiving checker. *)
From CutTransform Require Import SubstRules.
From BinderLambda Require Export LambdaClauses.
From BinderConstruction Require Geometry.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Opaque Seed.pad LambdaRule.width.
Lemma grade G Q R S z (sm:derives G(model Q R(Succ Q))) (mid:derives G(model(LambdaRule.width Q) S(Succ(LambdaRule.width Q))))
 (h:derives G(ordinary Q R z)):derives G(ArithmeticTypedSourceProductGrade.grade (LambdaRule.width Q) S (z 11)(z 12)
   (ArithmeticTypedSourceProductGrade.ceiling(z 9)(z 10))).
Proof.
 pose(v:=SubstRules.assign [z 0;z 1;z 2;z 3;z 4;z 6;z 7;z 9;z 10;z 11;z 12]).
 eapply (LambdaRule.numeric G Q R S v);[exact mid| |exact sm].
 unfold LambdaRule.guards;cbn [ArithmeticClauseInvariant.formulas].
 repeat (apply and_intro;[pull h|]);apply eq_reflexivity.
Qed.
Lemma rule_width G Q:derives G(Le (Seed.pad(Seed.pad(LambdaRule.width Q))) (it 528 Q)).
Proof. eapply transitive;[apply Seed.ceiling|]. change 528 with (14+(14+500)).
 rewrite !ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,Seed.ceiling.
Qed.
Theorem with_rules G Q R W T z Z (sm:derives G(model Q R(Succ Q))) (dest:derives G(model W T(Succ W)))
 (room:derives G(Le(it 528 Q)W)) (h:derives G(ordinary Q R z))
 (use:forall J f m,extends G J f->(forall p,derives J(clause p (rn f W)(rn f T)(action f z)m))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (at_model G (LambdaRule.width Q));intros J f S0 mf _ work. rewrite LambdaRule.width_ren in work.
 moved mf sm source_model. pose proof (mf _ h) as gd;rewrite ordinary_ren in gd.
 pose proof (grade _ _ _ _ _ source_model work gd) as gr.
 pose proof (Geometry.promote _ _ _ _ _ _ (ArithmeticTermTowerBounds.increasing 500 J (rn f Q)) source_model work gd) as raw.
 change (derives J(ordinary (LambdaRule.width(rn f Q)) S0 (action f z))) in raw.
 moved mf room cap0. pose proof (transitive _ _ _ _ (rule_width J (rn f Q)) cap0) as fit.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact gr].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?C) _=>pose (mg:=under_block 2 J (LambdaRule.width(rn f Q)) H);pose (fields:=and_right _ _ _ (here C H)) end.

 pose proof (mg _ raw) as raw1;rewrite ordinary_ren in raw1.
 moved mg work m1. moved mf dest d0. moved mg d0 d1. moved mg fit l1. rewrite !Seed.pad_ren in l1.
 eapply (pads _ (ArithmeticClauseFormula.up 2 (LambdaRule.width(rn f Q))));intros L j S1 S2 mj mid _ big.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ _ (rn j (Var 1)) (chain _ _ _ _ _ (chain _ _ _ _ _ mf mg) mj));intro p.
 moved mj m1 m. moved mj d1 d. moved mj l1 inc. rewrite !Seed.pad_ren in inc.
 pose proof (mj _ raw1) as guards;rewrite ordinary_ren in guards.
 moved mj (and_left _ _ _ fields) num. moved mj (and_right _ _ _ fields) maximum0.
 rewrite <-(ArithmeticEquality.rename_term_comp W j (fun i=>2+f i)),<-(ArithmeticEquality.rename_term_comp W (fun i=>2+i) f).
 rewrite <-(ArithmeticEquality.rename_term_comp T j (fun i=>2+f i)),<-(ArithmeticEquality.rename_term_comp T (fun i=>2+i) f).
 unfold clause. eapply ArithmeticModelCarrier.original_fact;[exact inc|exact big|exact d|].
 pose proof (rules L _ _ _ _ _ _ _ p m mid big guards num maximum0) as done.
 unfold clause in done;destruct p;cbn [key subject premises13] in *;unfold action in *;
 repeat rewrite ArithmeticEquality.rename_term_comp in done;repeat rewrite ArithmeticEquality.rename_term_comp;exact done.
Qed.
Print Assumptions with_rules.
