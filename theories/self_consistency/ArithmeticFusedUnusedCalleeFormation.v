(** A callee that ignores its own binder preserves the observed sort even
    when the supplied operand is itself a higher-grade lambda. Only the
    callee body must be a shift. Its dependent classifier is recovered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypedSourceWeakening
 ArithmeticSourceModelWitnesses ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypingFunctionality
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampPrefixSupply ArithmeticTypingShiftSetup ArithmeticFreshProductGrades ArithmeticTypedInsertion
 ArithmeticFusedSelectedResultWeakening ArithmeticFusedSelectedResultShiftRead ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticFactTransport ArithmeticShiftCancellation ArithmeticOperationLeaves ArithmeticRigidReadback ArithmeticNeutralClassifierReadback ArithmeticTreeDeductions
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticRankedLookupInterfaces ArithmeticFusedSpineWeakeningFormation
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.
Module ArithmeticFusedUnusedCalleeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation mod0:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation fp:=ArithmeticGreedyClassifierGrades.footprint. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source. Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation move:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation script P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Import EAProofTactics.TransportLift.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma same_type G P Q n D t U V (mp:derives G(mod0 P))(mq:derives G(mod0 Q))(lhs:derives G(ty P n D t U))
 (rhs:derives G(ty Q n D t V)):derives G(Eq U V).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(fp P)(fp Q)));intros J f R N T A m _ _ _ _ mm.
 pose proof(m _ mp)as mp1;rewrite ArithmeticTypedSourceTransfer.models_rename in mp1.
 pose proof(m _ mq)as mq1;rewrite ArithmeticTypedSourceTransfer.models_rename in mq1.
 pose(il:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ mp1
   mm(ArithmeticAdditionCancellation.extend_right J _ _)).
 pose(ir:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ mq1
   mm(ArithmeticDigitBounds.extend_left J _ _)).
 eapply ArithmeticTypingFunctionality.type_unique;[exact(original_model _ _ mm)|exact(normal_model _ _ mm)| |].
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters f P)_ ArithmeticNormalizedProgram.Typing _ il);lift m lhs ArithmeticTypedEnvironmentSyntax.typing_rename.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters f Q)_ ArithmeticNormalizedProgram.Typing _ ir);lift m rhs ArithmeticTypedEnvironmentSyntax.typing_rename.
Qed.

Lemma shifted G M n D A g gv F c cv t B (mm:derives G(conditions M))(binder:derives G(sorted M n D A g gv))(normal:derives G(nf M n A))
 (seen:derives G(sorted M n D F c cv))(body:derives G(ty M(Succ n)(xt D A)t B))(sh:wit G Shift[Zero;F;t]):derives G(Eq B(srt c)).
Proof.
 eapply(ArithmeticSelectedStampPrefixSupply.supply G M _ mm);intros J f P O m base _ _.
 pose(inc:=and_left _ _ _ (and_right _ _ _ base)). pose(cfg:=and_left _ _ _ base).
 pose(a0:=ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc ltac:(lift m binder ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 pose(v0:=ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc ltac:(lift m seen ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 pose(norm:=ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters f M)(src P) ArithmeticNormalizedProgram.Normal _ inc
   ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)).
 pose(ins:=ArithmeticTypedInsertion.construct J P(rn f n)(rn f D)(rn f A)(rn f g)(rn f gv)cfg(and_left _ _ _ a0)norm(and_right _ _ _ a0)).
 pose(op:=ArithmeticFusedSelectedResultWeakening.named J P(rn f n)(rn f D)(rn f F)(srt(rn f c))Zero(rn f t)
   cfg (and_left _ _ _ v0)(zero _ _)(move _ _ _ _ _ m sh)).
 pose(raised:=ArithmeticFreshProductGrades.sorted_shift J P(rn f n)(rn f D)Zero(xt(rn f D)(rn f A))(rn f F)(rn f t)(rn f c)(rn f cv)
   cfg(and_left _ _ _ ins)v0 op).
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply(same_type J (rename_parameters f M)(dst P)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f t)(rn f B)(srt(rn f c))).
 - apply ArithmeticTypedSourceTransfer.joint;lift m mm conditions_rename.
 - apply and_intro;[exact(S.target_original _ _ cfg)|exact(S.target_auxiliary _ _ cfg)].
 - pose proof(m _ body)as b;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in b;exact b.
 - exact(and_left _ _ _ raised).
Qed.

Theorem at_scripts G M n D A g gv t B y F c cv Z base raw h out k
 (mm:derives G(conditions M))(binder:derives G(sorted M n D A g gv))(normal:derives G(nf M n A))
 (seen:derives G(sorted M n D F c cv))(body:derives G(ty M(Succ n)(xt D A)t B))(nt:derives G(nf M(Succ n)t))
 (image:wit G Shift[Zero;base;t])(left:derives G(script M n y t F raw h))(right:derives G(script M n y B Z out k)):derives G(Eq Z(srt c)).
Proof.
 destruct image as [W [R [mr op]]].
 pose(x:=ArithmeticShiftCancellation.cross_model G W R(syntax_bound M)(syntax_table M)Zero y base t raw mr(original_model _ _ mm)op(and_left _ _ _ left)).
 assert(rd:derives G(read M n base h F))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ left)];eqs).
 assert(source:wit G Shift[Zero;base;t])by(exists W,R;split;assumption).
 eapply(ArithmeticFusedSelectedResultShiftRead.normal_image G M M n D base h F(srt c)t _ mm(ArithmeticTypedSourceTransfer.joint _ _ mm)
   (and_left _ _ _ seen)rd nt source);intros J f m im.
 pose(M1:=rename_parameters f M).
 pose proof(m _ body)as b;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in b.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(eq0:=shifted J M1(rn f n)(rn f D)(rn f A)(rn f g)(rn f gv)(rn f F)(rn f c)(rn f cv)(rn f t)(rn f B)
   cfg ltac:(lift m binder ArithmeticWorkerBodyLabelledLambda.sorted_rename)ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift m seen ArithmeticWorkerBodyLabelledLambda.sorted_rename)b im).
 pose proof(m _ right)as cr;rewrite ArithmeticNeutralClassifierReadback.pair_ren in cr.
 assert(s0:derives J(fact(syntax_table M1)(Succ(syntax_bound M1))Substitute[Zero;rn f y;srt(rn f c);rn f out])).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cr)];eqs. }
 pose(eq1:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ cfg)s0).
 assert(rd1:derives J(read M1(rn f n)(srt(rn f c))(rn f k)(rn f Z))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cr)];eqs. }
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;apply symmetry.
 exact(ArithmeticRigidReadback.leaf J false _ _ _ _ _ _ _ _ _ (normal_model _ _ cfg)rd1).
Qed.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Lemma cert_ren M n D A t B g gv e ev f:rename_formula f(cert M n D A t B g gv e ev)=
 cert(rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f t)(rn f B)(rn f g)(rn f gv)(rn f e)(rn f ev).
Proof. unfold cert,ArithmeticFusedRetainedCalleeFormation.certified;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren;reflexivity. Qed.
Theorem at_receipts G M n D A t B g gv e ev y F c cv Z base (mm:derives G(conditions M))
 (data0:derives G(cert M n D A t B g gv e ev))(seen:derives G(sorted M n D F c cv))
 (im:wit G Shift[Zero;base;t])(left:derives G(receipt M n y t F))(right:derives G(receipt M n y B Z)):derives G(Eq Z(srt c)).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact left|];intros J f x h m sr rd.
 pose(M1:=rename_parameters f M).
 assert(l:derives J(script M1(rn f n)(rn f y)(rn f t)(rn f F)x h))by(apply and_intro;assumption).
 pose proof(m _ right)as cr;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in cr.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact cr|];intros K g1 z k m1 sr1 rd1.
 pose(fg:=fun j=>g1(f j)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1).
 pose proof(m1 _ l)as left0;rewrite ArithmeticNeutralClassifierReadback.pair_ren in left0.
 cbn [M1 rename_parameters map_parameters syntax_bound normal_bound syntax_table normal_table] in left0,sr1,rd1.
 repeat rewrite rename_term_comp in left0;repeat rewrite rename_term_comp in sr1;repeat rewrite rename_term_comp in rd1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose(M2:=rename_parameters fg M). pose(cfg:=ltac:(lift both mm conditions_rename):derives K(conditions M2)).
 pose proof(both _ data0)as data1;rewrite cert_ren in data1.
 pose(kids:=ArithmeticFusedZeroHead.children K M2 ArithmeticBinaryConstructors.PiNode (rn fg n)(rn fg A)(rn fg B)cfg(and_left _ _ _ data1)).
 pose(pr:=and_left _ _ _ (and_right _ _ _ data1)). pose(bd:=and_right _ _ _ (and_right _ _ _ data1)).
 exact(at_scripts K M2(rn fg n)(rn fg D)(rn fg A)(rn fg g)(rn fg gv)(rn fg t)(rn fg B)(rn fg y)(rn fg F)(rn fg c)(rn fg cv)(rn fg Z)(rn fg base)
   (rn g1 x)(rn g1 h)z k cfg(and_left _ _ _ pr)(and_left _ _ _ kids)ltac:(lift both seen ArithmeticWorkerBodyLabelledLambda.sorted_rename)
   (and_left _ _ _ bd)(and_right _ _ _ bd)(move _ _ _ _ _ both im)left0(and_intro _ _ _ sr1 rd1)).
Qed.
Theorem when_unused G M n D A t B g gv e ev y F c cv Z (mm:derives G(conditions M))
 (data0:derives G(cert M n D A t B g gv e ev))(seen:derives G(sorted M n D F c cv))
 (left:derives G(receipt M n y t F))(right:derives G(receipt M n y B Z)):
 derives G(Imp(ArithmeticFusedSpineWeakeningFormation.image M t)(Eq Z(srt c))).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?P::?K) _=>pose(f:=fun j=>1+j);pose(J:=P::K);
   pose(m:=fun H(v:derives G H)=>ArithmeticSourceModelWitnesses.under_block 1 (ArithmeticFusedSpineWeakeningFormation.image M t::G)(syntax_bound M)P H
     (under G (ArithmeticFusedSpineWeakeningFormation.image M t) H v))end.
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply(at_receipts J (rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f t)(rn f B)(rn f g)(rn f gv)(rn f e)(rn f ev)(rn f y)(rn f F)
   (rn f c)(rn f cv)(rn f Z)(Var 0));[lift m mm conditions_rename|lift m data0 cert_ren|lift m seen ArithmeticWorkerBodyLabelledLambda.sorted_rename|
   |lift m left ArithmeticNeutralClassifierReadback.receipt_ren|lift m right ArithmeticNeutralClassifierReadback.receipt_ren].
 exists(rn f(syntax_bound M)),(rn f(syntax_table M));split;[lift m (original_model _ _ mm) model_rename|apply here].
Qed.
End ArithmeticFusedUnusedCalleeFormation.
Print Assumptions ArithmeticFusedUnusedCalleeFormation.at_scripts.
Print Assumptions ArithmeticFusedUnusedCalleeFormation.when_unused.
