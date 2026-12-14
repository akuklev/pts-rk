(** A zero-headed call on a variable argument in an actual sort component.
    Both receipts and the normalized operand typing are reconstructed before
    the non-lambda comparison at the lower callee. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticFusedSelectedSortHead ArithmeticFusedOriginalSortSquare ArithmeticFusedRawVariableOperand
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn ArithmeticFusedSelectedProductFrame
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticReadbackParallelAtomic ArithmeticRankedSubstitutionVariable ArithmeticFusedCopiedVariableOperand ArithmeticGuardedArgumentWorker
 ArithmeticFusedSpineImages ArithmeticFusedPaidClassifierAgreement ArithmeticTreeDeductions ArithmeticNaturalFunctionality
 ArithmeticSelectedStampWitness ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticNeutralScopeInputs ArithmeticProjectedRawInput
 ArithmeticNeutralClassifierReadback ArithmeticAuxiliaryTypingConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSingleModelSelection ArithmeticGreedyClassifierGrades.
Module ArithmeticFusedExposedVariableGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation recpt Q:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation signed:=ArithmeticFusedSelectedProductFrame.functional. 
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation src:=ArithmeticSelectedStampWitness.obs.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac size_up m h:=let b:=fresh in pose proof(m _ h)as b;cbn[rename_formula]in b;rewrite iterate_rename in b;exact b.
Local Opaque iterate.

Definition data0 M n D y A t B F da:=And(typed M n D y A)(And(recpt M n y t F)(recpt M n y B(srt da))).
Lemma data_ren M n D y A t B F da f:rename_formula f(data0 M n D y A t B F da)=
 data0(rename_parameters f M)(rn f n)(rn f D)(rn f y)(rn f A)(rn f t)(rn f B)(rn f F)(rn f da).
Proof. unfold data0;cbn[rename_formula];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticNeutralClassifierReadback.receipt_ren,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Lemma returns G Q N M v j n D u T name arg U V a0 i0 b0 j0 s h bscript rawF script F da A t B ca cb ar fr
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(space:derives G(covers M Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (root:derives G(ty Q n D u T))(actual:derives G(Eq u(lam A t)))(parent:derives G(Eq T(pi A B)))
 (dom:derives G(ty Q n D A(srt ca)))(cod:derives G(ty Q(Succ n)(xt D A)B(srt cb)))
 (original:derives G(mix Q N j(Succ n)(xt D T)(var name)(var arg)(srt da)U V a0 i0 b0 j0 s h bscript))
 (idx:derives G(raw Q Natural[name;Zero]))(subf:derives G(raw Q Substitute[Zero;u;var name;fr]))(suba:derives G(raw Q Substitute[Zero;u;var arg;ar]))
 (shape:derives G(Eq rawF(app fr ar)))(rd:derives G(read Q n rawF script F)):derives G(data0 M n D ar A t B F da).
Proof.
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq mm space).
 pose(room:=ArithmeticNeutralScopeInputs.source G Q M v cs cn bs).
 pose(owner:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ original))).
 pose(oldarg:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ original)))).
 pose(su:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm room root).
 pose(sb:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm room cod).
 pose(sarg:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm room oldarg).
 pose(coords:=fun i=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound Q)(normal_table Q)ArithmeticNormalizedProgram.Typing[n;D;u;T]i root)cn).
 pose(bb:=transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound Q)(normal_table Q)ArithmeticNormalizedProgram.Typing[Succ n;xt D A;B;srt cb]2 cod)cn).
 pose(aa:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[Zero;u;var arg;ar]3 suba))cs).
 pose(cx:=ArithmeticBinaryConstructors.binary_equal G GExtend D T D(pi A B)(eq_reflexivity _ _)parent).
 assert(fn0:derives G(ty Q(Succ n)(xt D(pi A B))(var name)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact owner];eqs).
 pose(f0:=ArithmeticTypedSourceTransfer.numeric G Q M Substitute _ incl subf).
 pose(subject:=ArithmeticFusedSelectedSortHead.subject G M n u name A t rawF ar fr script F mm
   (ArithmeticTypedSourceTransfer.numeric G Q M Natural _ incl idx)f0 actual shape(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.ReadN _ incl rd)).
 eapply(ArithmeticFusedSelectedSortHead.at_variable G Q M n D u name U V A B _ mq mm space su idx fn0).
 intros J g ur m shifted left right;rewrite data_ren.
 pose(P:=rename_parameters g Q);pose(Y:=rename_parameters g M).
 pose(mq1:=ltac:(lift m mq conditions_rename):derives J(conditions P));pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions Y)).
 pose proof(m _ original)as src1;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticArgumentPruning.unary_rename in src1.
 pose(fn1:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src1))).
 pose(arg1:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src1)))).
 pose proof(m _ dom)as dom1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in dom1.
 pose proof(m _ suba)as a;rewrite fact_rename in a;cbn[map rename_term]in a;rewrite ArithmeticArgumentPruning.unary_rename in a.
 pose proof(m _ parent)as par;cbn[rename_formula]in par;rewrite ArithmeticBinaryConstructors.binary_rename in par.
 apply and_intro.
 - eapply(ArithmeticFusedRawVariableOperand.at_application J P Y(rn g v)(rn g n)(rn g D)(rn g T)(rn g u)(rn g A)(rn g B)(rn g U)(rn g V)(rn g name)(rn g arg)(rn g ar)(rn g ca)
    mq1 mm1 ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)(m _ cs)(m _ cn)
    ltac:(size_up m (transitive _ _ _ _ (height_monotone 256 3413 ltac:(lia)G v)bs))ltac:(size_up m (transitive _ _ _ _ (height_monotone 256 1264 ltac:(lia)G v)bn))
    par ltac:(lift m idx fact_rename)fn1 arg1 dom1 left a).
 - apply and_intro;[lift m subject ArithmeticNeutralClassifierReadback.receipt_ren|].
   pose(sa1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sarg).
   rewrite ArithmeticArgumentPruning.unary_rename in sa1.
   eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of J(syntax_bound P)(syntax_table P)(rn g n)(var(rn g arg))(rn g u)(rn g ar)_ (original_model _ _ mq1)a
    (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)sa1).
   intros K l more sa;rewrite ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
   change(derives K(recpt(rename_parameters l(rename_parameters g M))(rn l(rn g n))(rn l(rn g ar))(rn l(rn g B))(srt(rn l(rn g da))))).
   rewrite ArithmeticSingleModelSelection.model_comp,!rename_term_comp.
   pose(fg:=fun z=>l(g z));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose proof(both _ original)as src2;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticBinaryConstructors.binary_rename,
    !ArithmeticArgumentPruning.unary_rename in src2.
   pose(sh:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more shifted).
   pose(br:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more right).
   cbn[map rename_term]in sh,br;repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in br.
   rewrite !rename_term_comp in sa.
   pose proof(both _ suba)as ar2;rewrite fact_rename in ar2;cbn[map rename_term]in ar2;rewrite ArithmeticArgumentPruning.unary_rename in ar2.
   pose(cfg:=ltac:(lift both mq conditions_rename):derives K(conditions(rename_parameters fg Q))).
   eapply(ArithmeticFusedOriginalSortSquare.at_original K(rename_parameters fg Q)(rename_parameters fg N)(rename_parameters fg M)(rn fg v)(rn fg j)(rn fg n)(xt(rn fg D)(rn fg T))
     Zero(rn fg u)(var(rn fg name))(var(rn fg arg))(rn fg da)(rn fg U)(rn fg V)(rn fg a0)(rn fg i0)(rn fg b0)(rn fg j0)(rn fg s)(rn fg h)(rn fg bscript)
     (rn fg ar)(rn fg B)(rn l ur)cfg ltac:(lift both mm conditions_rename)(both _ cs)(both _ cn)ltac:(size_up both bs)ltac:(size_up both bn)(zero _ _)
     (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ both su)sa(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ both sb)(both _ (coords 0))(both _ (coords 2))(both _ aa)(both _ bb)src2 sh br
     (ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ cfg ar2)).
Qed.

Lemma inert G Q n C name arg U V u ar (mq:derives G(conditions Q))(idx:derives G(raw Q Natural[name;Zero]))
 (fn:derives G(ty Q n C(var name)(pi U V)))(operand:derives G(ty Q n C(var arg)U))(sub:derives G(raw Q Substitute[Zero;u;var arg;ar])):
 derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda ar)).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.indices G _ _ Zero u arg ar _ (original_model _ _ mq)sub).
 - intros J g high i code m num guard pred e;cbn[Not rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
   exact(ArithmeticFusedSpineImages.transfer J(var code)(rn g ar)(symmetry _ _ _ e)(ArithmeticReadbackParallelAtomic.leaf_head J true code)).
 - intros J g m num e;pose proof(m _ fn)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in op.
   pose proof(m _ operand)as a;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in a.
   apply false_elim;eapply(ArithmeticFusedCopiedVariableOperand.same_index J(rename_parameters g Q)(rn g n)(rn g C)(rn g name)(rn g arg)(rn g U)(rn g V));
     [lift m mq conditions_rename|lift m idx fact_rename|exact num|exact op|exact a].
Qed.

Theorem price G X N M v j n D u T table mark k A t B ca i cb l weight al bl height name arg U V ua ui vb vi s h bscript rawF script F da value c price0 ar fr
 (Q:=src X)(mq:derives G(conditions Q))(mm:derives G(conditions M))(space:derives G(covers M Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (sign:derives G(signed X table n D u T mark k A t B ca i cb l weight al bl height))
 (root:derives G(ty Q n D u T))(original:derives G(mix Q N j(Succ n)(xt D T)(var name)(var arg)(srt da)U V ua ui vb vi s h bscript))
 (idx:derives G(raw Q Natural[name;Zero]))(subf:derives G(raw Q Substitute[Zero;u;var name;fr]))(suba:derives G(raw Q Substitute[Zero;u;var arg;ar]))
 (shape:derives G(Eq rawF(app fr ar)))(rd:derives G(read Q n rawF script F))(number:derives G(num Q da value))(seen:derives G(sorted Q n D F c price0)):
 derives G(And(Eq da c)(Eq value price0)).
Proof.
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq mm space).
 pose(actual:=and_left _ _ _ sign). pose(parent:=and_left _ _ _ (and_right _ _ _ sign)).
 assert(ranks:derives G(grades Q n D A B ca i cb l))by field sign.
 pose(vals:=returns G Q N M v j n D u T name arg U V ua ui vb vi s h bscript rawF script F da A t B ca cb ar fr mq mm space cs cn bs bn
   root actual parent(and_left _ _ _ (and_left _ _ _ ranks))(and_left _ _ _ (and_right _ _ _ ranks))original idx subf suba shape rd).
 pose(normal:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D u T mq mm(and_left _ _ _ space)(and_right _ _ _ space)root).
 assert(nf0:derives G(nf M n(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 assert(decl:derives G(ArithmeticFusedRetainedCalleeFormation.body_fields M n D A t B ca i cb l)).
 { apply and_intro;[exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ incl ranks)|apply and_intro].
   - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incl);field sign.
   - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl);field sign. }
 pose(fn0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ original))).
 pose(arg0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ original)))).
 pose(neutral:=inert G Q(Succ n)(xt D T)name arg U V u ar mq idx fn0 arg0 suba).
 pose(seen1:=ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ incl seen).
 pose(eq0:=ArithmeticFusedPaidClassifierAgreement.compare G M n D ar A t B F(srt da)(srt c)ca i cb l mm nf0 decl(and_left _ _ _ vals)
   ltac:(apply imp_intro,false_elim;eapply imp_elim;[apply under;exact neutral|apply here])
   (and_left _ _ _ (and_right _ _ _ vals))(and_right _ _ _ (and_right _ _ _ vals))(and_left _ _ _ seen1)).
 pose(code:=ArithmeticTreeDeductions.unary_injective _ _ _ _ eq0);apply and_intro;[exact code|].
 eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ mq)|exact number|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen)];split;[apply symmetry;exact code|split;[apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticFusedExposedVariableGrade.
Print Assumptions ArithmeticFusedExposedVariableGrade.price.
