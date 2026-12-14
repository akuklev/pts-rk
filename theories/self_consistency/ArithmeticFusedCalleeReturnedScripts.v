(** Recover the two decreasing component reads of the callee in the fixed
    destination. The counted residual may have used unrelated path tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticSuccessorDeductions
 ArithmeticFusedCalleeHeadBounds ArithmeticFusedHigherCalleeHistory ArithmeticFusedCallerHeadGrades ArithmeticFusedHigherFiringInterface
 ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedPaidReadReturn ArithmeticCapturedLowerEntry ArithmeticCapturedBinderRead
 ArithmeticCapturedBinderRows ArithmeticProjectedRawInput ArithmeticSubstitutionCrossModel ArithmeticSourceModelWitnesses ArithmeticTypedSourcePackets ArithmeticNormalizedFacts
 ArithmeticNormalizedProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseFormula
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticParallelPassBounds ArithmeticFactTransport.
Module ArithmeticFusedCalleeReturnedScripts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation script:=(ArithmeticCapturedBinderRead.script false). Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation exp0:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation left:=ArithmeticFusedSymbolicResidualProduct.left_after. Local Abbreviation right:=ArithmeticFusedSymbolicResidualProduct.right_after.
Local Abbreviation count:=ArithmeticFusedSymbolicResidualProduct.actual_count. Local Abbreviation room:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Ltac grow m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.
Definition fields M n L H a b ct j dl dr:=And(Le(Add ct(script dl dr))j)
 (And(Le(Succ dl)j)(And(Le(Succ dr)j)(And(read M n L dl a)(read M(Succ n)H dr b)))).
Definition packet M n L H a b ct j:=exists_block 2 j(fields(up_parameters 2 M)(up 2 n)(up 2 L)(up 2 H)(up 2 a)(up 2 b)(up 2 ct)(up 2 j)(Var 1)(Var 0)).
Lemma fields_ren M n L H a b ct j dl dr f:rename_formula f(fields M n L H a b ct j dl dr)=fields(rename_parameters f M)(rn f n)(rn f L)(rn f H)(rn f a)(rn f b)(rn f ct)(rn f j)(rn f dl)(rn f dr).
Proof. unfold fields;cbn[rename_formula rename_term];unfold script,ArithmeticCapturedBinderRead.script,ArithmeticCapturedBinderRead.inner;
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticTypedSourcePackets.read_rename;reflexivity. Qed.
Lemma fields_sub M n L H a b ct j dl dr f:subst_formula f(fields M n L H a b ct j dl dr)=fields(subst_parameters f M)(subst_term f n)(subst_term f L)(subst_term f H)(subst_term f a)(subst_term f b)(subst_term f ct)(subst_term f j)(subst_term f dl)(subst_term f dr).
Proof. unfold fields,script,ArithmeticCapturedBinderRead.script,ArithmeticCapturedBinderRead.inner;cbn[subst_formula subst_term];rewrite !ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma packet_ren M n L H a b ct j f:rename_formula f(packet M n L H a b ct j)=packet(rename_parameters f M)(rn f n)(rn f L)(rn f H)(rn f a)(rn f b)(rn f ct)(rn f j).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G M n L H a b ct j dl dr (data:derives G(fields M n L H a b ct j dl dr)):derives G(packet M n L H a b ct j).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>dr|_=>dl end)).
 - intros [|[|i]] lt0;try lia;apply ArithmeticCallBounds.forget_successor;field data.
 - rewrite fields_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact data.
Qed.
Theorem at_row G M v s t x h y j old new A B depth a b
 (mm:derives G(conditions M))(space:derives G(room v M))(r:derives G(row M s t x h y j))(ad:adv G(s 0)(s 4)(s 2)old new)(e:exp0 G(s 0)old new A B depth)
 (nn:derives G(Le(s 0)(iterate 1752 v)))(raw:derives G(Le y(iterate 1752 v)))(price:derives G(Le j(iterate 1752 v)))
 (normal:derives G(Le(s 6)(iterate 1752 v)))(shape:derives G(Eq(s 6)(pi a b))):
 derives G(packet M(s 0)(left _ _ _ _ _ _ _ e)(right _ _ _ _ _ _ _ e)a b(count _ _ _ _ _ _ _ e)j).
Proof.
 pose(pair0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))))))))).
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique G _ _ (syntax_bound M)(syntax_table M)Zero(s 2)(s 4)new y
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ ad)(original_model _ _ mm)(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ ad)(and_left _ _ _ pair0)).
 pose(nb:=left_equality _ _ _ _ (symmetry _ _ _ eq0)raw).
 pose(pp:=left_equality _ _ _ _ shape normal).
 pose(aa:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TPi a b))pp).
 pose(bb:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G TPi a b))pp).
 eapply(ArithmeticFusedHigherCalleeHistory.at_row G M s t x h y j old new A B depth _ mm r ad e).
 intros J f Y k dl dr c z ca i cb l m my paid script0 out rc.
 rewrite packet_ren. pose(v1:=rn f v). pose(w:=iterate 1752 v1). pose(big:=iterate 78 w). pose(M1:=rename_parameters f M).
 pose(site:=ArithmeticFusedHigherFiringInterface.exposed_up _ _ _ _ _ _ _ _ _ m e).
 destruct(ArithmeticFusedCallerHeadGrades.fields_up G(s 0)old new A B depth e true J f m)as [el [er ec]];fold site in el,er,ec.
 change (left _ _ _ _ _ _ _ site=rn f(left _ _ _ _ _ _ _ e)) in el.
 change (right _ _ _ _ _ _ _ site=rn f(right _ _ _ _ _ _ _ e)) in er.
 change (count _ _ _ _ _ _ _ site=rn f(count _ _ _ _ _ _ _ e)) in ec.
 pose(jb:=ltac:(grow m price):derives J(Le(rn f j)w)). pose(nn0:=ltac:(grow m nn):derives J(Le(rn f(s 0))w)).
 pose(cnt:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right J(rn f(count _ _ _ _ _ _ _ e))k)paid).
 pose(path0:=ArithmeticFusedCalleeHeadBounds.components J(rn f(s 0))(rn f old)(rn f new)(rn f A)(rn f B)(rn f depth)w site
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m(ArithmeticFusedSymbolicClassifierAdvance.after_scope _ _ _ _ _ _ ad))nn0 ltac:(grow m nb)
 ltac:(rewrite ec;exact(transitive _ _ _ _ cnt jb))).
 rewrite el,er in path0. pose(cc:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left J(rn f(count _ _ _ _ _ _ _ e))k)paid).
 pose(sm:=ArithmeticCapturedBinderRows.scripts J false k dl dr script0).
 pose(cl:=transitive _ _ _ _ (and_left _ _ _ sm)cc). pose(cr:=transitive _ _ _ _ (and_right _ _ _ sm)cc).
 pose proof(m _ shape)as shape0;cbn[rename_formula]in shape0;rewrite ArithmeticBinaryConstructors.binary_rename in shape0.
 pose(eq1:=transitivity _ _ _ _ (symmetry _ _ _ out)shape0).
 pose(top:=increasing 78 J w).
 assert(succn:derives J(Le(Succ(rn f(s 0)))big)).
 {eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;exact nn0|eapply transitive with(t:=iterate 1 w);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]]. }
 pose proof(m _ space)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 assert(cap:derives J(Le(iterate 164 big)(iterate 3413 v1)))by(unfold big,w;rewrite <-!iterate_add;apply height_monotone;lia).
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(recover:=ArithmeticFusedPaidReadReturn.recover J Y M1 big).
 pose(bs:=transitive _ _ _ _ cap(and_left _ _ _ funds)). pose(bn:=transitive _ _ _ _ cap(and_right _ _ _ funds)).
 eapply(pack _ _ _ _ _ _ _ _ _ dl dr);unfold fields;apply and_intro;[eapply left_equality;[apply addition;[apply eq_reflexivity|exact script0]|exact paid]|apply and_intro;[exact cl|apply and_intro;[exact cr|apply and_intro]]].
 - eapply recover;[exact my|exact mm1|exact bs|exact bn|exact(transitive _ _ _ _ nn0 top)|field path0|
   exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ cl)(transitive _ _ _ _ jb top))|
   eapply transitive;[grow m aa|exact top]|].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rc)];repeat first[split|exact tt|apply eq_reflexivity|exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq1)].
 - eapply recover;[exact my|exact mm1|exact bs|exact bn|exact succn|field path0|
   exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ cr)(transitive _ _ _ _ jb top))|
   eapply transitive;[grow m bb|exact top]|].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ rc))];repeat first[split|exact tt|apply eq_reflexivity|exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq1)].
Qed.
End ArithmeticFusedCalleeReturnedScripts.
Print Assumptions ArithmeticFusedCalleeReturnedScripts.at_row.
