(** Rebuild the classifier of a lambda from its domain and family premises.
    The grade is computed in the original checker from the two source numerals. *)
From SourceInduction Require Export ProductRule.
From BinderConstruction Require Induction RightCodomain.
From SignedPacket Require SourceRule Conversion Graft.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductGrade ArithmeticNumericEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rr R Q op xs := (fact R (Succ Q) op xs).
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation lam := (binary TLam).
Local Opaque Seed.pad.
Definition raw_lam v := tj (v 0) (v 1) (lam (v 4) (v 6)) (pi (v 4) (v 5)).
Definition guards v R Q := ArithmeticClauseInvariant.formulas
 [rr R Q Natural [v 0;v 2];rr R Q Context [v 2;v 1];rr R Q Scope [v 2;v 4];rr R Q Scope [Succ (v 2);v 5];
 rr R Q Scope [Succ (v 2);v 6];rr R Q Natural [v 7;v 9];rr R Q Natural [v 8;v 10];rr R Q Natural [v 3;Succ (v 2)]].
Lemma guards_ren v R Q f:rename_formula f (guards v R Q)=guards (action f v) (rn f R) (rn f Q).
Proof. unfold guards;cbn [ArithmeticClauseInvariant.formulas rename_formula];rewrite !fact_rename;reflexivity. Qed.

Lemma picked G q Q R j (inc:derives G (Le q Q)) (M:derives G (model Q R (Succ Q))) (p:derives G (pick q j)):
 derives G (Induction.actual Q R j).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact p]. unfold ArithmeticQuantifierBlocks.raise;rewrite Induction.actual_ren.
 let H:=top_h in pose proof H as child. match goal with |-derives (?H::?C) _=>pose (mf:=under_block 1 G q H) end.
 moved mf M sm. eapply Induction.enter,read_root;[exact child|exact (mf _ inc)|exact sm].
Qed.
Lemma graft G Q R T S v n nv
 (M:derives G (model Q R (Succ Q))) (mid:derives G (model (Seed.pad Q) T (Succ (Seed.pad Q))))
 (big:derives G (model (Seed.pad (Seed.pad Q)) S (Succ (Seed.pad (Seed.pad Q)))))
 (gd:derives G (guards v R Q)) (num:derives G (rr R Q Natural [n;nv])) (mx:derives G (rr R Q Maximum [Succ (v 9);v 10;nv]))
 (dom:derives G (Induction.actual Q R (tj (v 0) (v 1) (v 4) (U (v 7)))))
 (fam:derives G (Induction.actual Q R (tj (v 3) (ext (v 1) (v 4)) (v 5) (U (v 8))))):
 derives G (Induction.actual (Seed.pad (Seed.pad Q)) S (tj (v 0) (v 1) (pi (v 4) (v 5)) (U n))).
Proof.
 pose proof (RightCodomain.product_rule G Q R T (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8) (v 9) (v 10) n nv M mid
  ltac:(pull gd) ltac:(pull gd) ltac:(pull gd) ltac:(pull gd) ltac:(pull gd) ltac:(pull gd) ltac:(pull gd) mx num) as clause.
 eapply ex_elim;[exact dom|]. unfold shift_formula;rewrite Induction.actual_ren,!Seed.pad_ren.
 match goal with |-derives (?H::?J) _=>pose (mf:=under_binder G H);pose (d:=and_right _ _ _ (here J H)) end.
 moved mf M m. moved mf mid m1. rewrite Seed.pad_ren in m1. moved mf big m2. rewrite !Seed.pad_ren in m2.
 moved mf clause ru. rewrite Seed.pad_ren in ru. pose proof (mf _ fam) as ff;rewrite Induction.actual_ren in ff.
 eapply RightCodomain.finish;[exact m|exact m1|exact m2|exact ru|exact d|exact ff].
Qed.

Definition width Q := it 500 Q.
Lemma width_ren Q f:rn f (width Q)=width (rn f Q).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma numeric G Q R S v (M:derives G (model (width Q) S (Succ (width Q)))) (gd:derives G (guards v R Q))
 (sm:derives G (model Q R (Succ Q))):
 derives G (ArithmeticTypedSourceProductGrade.grade (width Q) S (v 9) (v 10) (ArithmeticTypedSourceProductGrade.ceiling (v 7) (v 8))).
Proof.
 pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (ArithmeticTermTowerBounds.increasing 500 G Q) sm M).
 assert (ra:derives G (rr R Q Natural [v 7;v 9])) by (pull gd).
 assert (rb:derives G (rr R Q Natural [v 8;v 10])) by (pull gd).
 pose (a:=fun n:nat=>match n with 0=>v 9|_=>v 10 end).
 assert (fit:forall i,derives G (Le (a i) Q)) by (intros [|i];[exact (Graft.field _ _ _ _ _ 1 ra)|exact (Graft.field _ _ _ _ _ 1 rb)]).
 Ltac pay t a fit := eapply transitive;[exact (ArithmeticTermTowerBounds.expression_bound t _ a _ fit)|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 eapply ArithmeticTypedSourceProductGrade.construct;[exact M|exact (cp _ _ ra)|exact (cp _ _ rb)| | |].
 - pay (ArithmeticNumericEnvelopes.head_limit (Succ (Var 0))) a fit.
 - pay (invoke Maximum [Succ (Var 0);Var 1;Succ (Var 0)]) a fit.
 - pay (invoke Maximum [Succ (Var 0);Var 1;Var 1]) a fit.
Qed.
Local Opaque width.
Definition shape5 := fst (snd (snd (snd (snd (snd all_layouts))))).
Theorem lambda_builder k (step:534<=k):builder k original _ shape5.
Proof.
 open_rule shape5. pick_at f fits kids shape5 0 p0. pick_at f fits kids shape5 1 p1.
 local_guards ArithmeticCheckerRules.rule_lambda raw f V R gd.
 pose (v:=fun i=>Var (f i)). change (derives G (guards v (rn f R) (rn f V))) in gd.
 eapply (at_model G (width q));intros J h T mh _ work. rewrite completed_ren. rewrite width_ren in work.
 moved mh M sm. moved mh fits vq. moved mh root src. moved mh budget cost.
 pose proof (mh _ gd) as gd0;rewrite guards_ren in gd0.
 pose (z:=action h v).
 pose proof (ArithmeticTermTowerBounds.increasing 500 J (rn h q)) as qw.
 pose proof (transitive _ _ _ _ vq qw) as vw.
 pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs vw sm work).
 pose proof (cp _ _ src) as base.
 assert (guards0:derives J (guards z T (width (rn h q)))).
 { unfold guards;cbn [ArithmeticClauseInvariant.formulas];repeat (apply and_intro;[apply cp;pull gd0|]);apply eq_reflexivity. }
 assert (dom:derives J (Induction.actual (width (rn h q)) T (tj (z 0) (z 1) (z 4) (U (z 7))))).
 { eapply picked;[exact qw|exact work|pose proof (mh _ p0) as x;rewrite pick_ren in x;exact x]. }
 assert (fam:derives J (Induction.actual (width (rn h q)) T (tj (z 3) (ext (z 1) (z 4)) (z 5) (U (z 8))))).
 { eapply picked;[exact qw|exact work|pose proof (mh _ p1) as x;rewrite pick_ren in x;exact x]. }
 assert (grades:derives J (ArithmeticTypedSourceProductGrade.grade (width (rn h q)) T (z 9) (z 10) (ArithmeticTypedSourceProductGrade.ceiling (z 7) (z 8)))).
 { eapply (at_model J (rn h q));intros K j R' mj _ srcmodel. rewrite ArithmeticTypedSourceProductGrade.grade_rename,width_ren,ArithmeticTypedSourceProductGrade.ceiling_rename.
   moved mj work dst1. rewrite width_ren in dst1. moved mj sm sm1. moved mj vq inc1. pose proof (mj _ gd0) as g0;rewrite guards_ren in g0.
   eapply (numeric _ _ _ _ (action j z));[exact dst1| |exact srcmodel].
   unfold guards;cbn [ArithmeticClauseInvariant.formulas];repeat (apply and_intro;[apply (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc1 sm1 srcmodel);pull g0|]);apply eq_reflexivity. }
 assert (space:derives J (Le (capacity (Conversion.price (width (rn h q)))) (rn h out))).
 { eapply transitive;[apply SourceRule.storage_price|]. eapply transitive;[|exact cost].
   change (derives J (Le (ArithmeticTermTowerBounds.iterate 34 (it 500 (rn h q))) (it k (rn h q)))).
   rewrite <-ArithmeticTermTowerBounds.iterate_add. apply ArithmeticTermTowerBounds.height_monotone,step. }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact grades]. unfold ArithmeticQuantifierBlocks.raise;rewrite completed_ren.
 match goal with |-derives (?H::?C) _=>pose (mj:=under_block 2 J (width (rn h q)) H);pose (data:=and_right _ _ _ (here C H)) end.
 moved mj work md. moved mj base src1. pose proof (mj _ guards0) as guards1;rewrite guards_ren in guards1.
 pose proof (mj _ dom) as d1;rewrite Induction.actual_ren in d1. pose proof (mj _ fam) as f1;rewrite Induction.actual_ren in f1.
 eapply (pads _ (up 2 (width (rn h q))));intros K i T1 T2 mi m1 bound m2. rewrite completed_ren.
 moved mi md ready. moved mi src1 parent0. pose proof (mi _ guards1) as guards2;rewrite guards_ren in guards2.
 moved mi (and_left _ _ _ data) number. moved mi (and_right _ _ _ data) maximum0.
 pose proof (mi _ d1) as d2;rewrite Induction.actual_ren in d2. pose proof (mi _ f1) as f2;rewrite Induction.actual_ren in f2.
 pose proof (graft _ _ _ _ _ _ _ _ ready m1 m2 guards2 number maximum0 d2 f2) as formed.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (widen_price _ _) ready m2 parent0) as parent.
 pose proof (mj _ space) as s1. pose proof (mi _ s1) as sb.
 change (derives K (Le (capacity (rn i (up 2 (Conversion.price (width (rn h q)))))) (rn i (up 2 (rn h out))))) in sb.
 unfold up in sb;rewrite !SourceRule.price_ren in sb.
 eapply (from_decoded false _ _ T2 _ _ _ _ _ Zero);[eapply transitive;[apply store_floor|exact sb]|exact (transitive _ _ _ _ bound sb)|exact sb|exact m2|exact parent|].
 eapply actual_rows;[eapply Induction.enter;exact parent|eapply Induction.enter;exact parent|exact formed].
Qed.
Print Assumptions numeric.
Print Assumptions lambda_builder.
