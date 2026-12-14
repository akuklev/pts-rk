(** Use the enclosing typing stamp at a signed callee whose reads were constructed in the destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedCalleeProductRead ArithmeticFusedExposedCalleeRow ArithmeticFusedSortGradeInduction ArithmeticFusedMarkedCallee
 ArithmeticSourceBinderOffsets ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticFusedSymbolicOffsetRoot ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedOperandNeutralChildren ArithmeticDevelopedOperandComparison ArithmeticDevelopedClassifierGrades ArithmeticFusedMarkedOperandHistory
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDiscreteOrder
 ArithmeticFusedSelectedProductFrame ArithmeticSelectedStampWitness ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedPathDeclarationHead ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedRetainedCalleeFormation
 ArithmeticMaximumFunctionality ArithmeticTypedProductGrades ArithmeticNeutralTraceReadback ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicPlateauSweep ArithmeticFusedPaidCalleeFormation ArithmeticFusedCalleeReceipt ArithmeticFusedPathDeclarationProductWindow ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicClassifierHead ArithmeticRankStampNodes ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedRetainedPaidReturn ArithmeticHereditaryNormalSyntax ArithmeticCapturedDependentApplication.
Module ArithmeticFusedPhysicalPaidCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs. Local Abbreviation output:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation loc:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation bounds:=ArithmeticFusedCalleeProductRead.bounds. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.


Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced.

Lemma classifier G M w pass n D arg B cls initial last len L ix old new U0 t A0 C0 price terminal dom cod sh root count script a b av bv
 (mm:derives G(conditions M))(read:derives G(priced M w n arg B cls))
 (pass0:derives G(frame pass))(scope:sc G n initial)(sb:sc G(Succ n)B)(pos:derives G(loc pass n initial last len L ix arg))
 (ad:adv G n B initial old new)(path:prod G n U0 t A0 C0 price old terminal dom cod sh)
 (caller:interface G root n D dom cod(pi a b)count script a b av bv):derives G(Eq cls(pi a b)).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ read);intros J f y j m by0 bj got.
 cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 pose(path1:=ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ m path).
 pose(caller1:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ caller J f m).
 pose proof(m _ pos)as pos1;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in pos1.
 pose(M1:=rename_parameters f M). pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 exact(ArithmeticDevelopedOperandComparison.caller J M1(ren f pass)(syntax_bound M1)(syntax_table M1)(rn f n)(rn f B)(rn f initial)(rn f old)(rn f new)
 (rn f U0)(rn f t)(rn f A0)(rn f C0)(rn f price)(rn f terminal)(rn f dom)(rn f cod)(rn f sh)(ren f root)(rn f D)(rn f a)(rn f b)
 (rn f count)(rn f script)(rn f av)(rn f bv)(rn f last)(rn f len)(rn f L)(rn f ix)(rn f arg)y j(rn f cls)mm1
 ltac:(lift m pass0 ArithmeticParallelPassObservation.frame_rename)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)
 ad1 path1 caller1(and_left _ _ _ pos1)(and_left _ _ _ (and_right _ _ _ pos1))(and_right _ _ _ (and_right _ _ _ pos1))(original_model _ _ mm1)(and_left _ _ _ got)(and_right _ _ _ got)).
Qed.
Lemma matched G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 arg ann B cls ca0 av0 cb0 bv0 body rank
 (M:=dst F T R)(c:=slots n D arg ann B fn cls ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))
 (product:derives G(row K n k u(pi U V)xp dp P))(kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (operand:derives G(typed M n D arg ann))(paid:derives G(ArithmeticFusedRetainedPaidReturn.priced_return M v n D arg ann body B fn cls ca0 av0 cb0 bv0))(e:derives G(Eq cls(pi(l 5)(l 6))))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av0)rank)):derives G(ArithmeticFusedPaidCalleeFormation.result M v c body(l 5)(l 6)ca av cb bv).

Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res). pose(sk:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(sq:=ArithmeticFusedPathDeclarationProductRanks.qsize res). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(obs:=ArithmeticFusedOperandNeutralChildren.at_product G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 res prev geo fit source rf ra product kids cls0).
 pose(ty0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ source))).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ty0)(and_right _ _ _ sq))).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ty0)(transitive _ _ _ _ (and_right _ _ _ sq)(increasing 1150 G v))).
 pose(dd:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ geo)cc).
 pose(cap:=height_monotone 1150 1200 ltac:(lia)G v).
 pose(result_bound:=fun t0 x0 h0 z0 (seen:derives G(row K n k u t0 x0 h0 z0))=>transitive _ _ _ _
 (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ seen))(transitive _ _ _ _ (and_right _ _ _ sk)cap)).
 pose(pp:=left_equality _ _ _ _ (and_left _ _ _ (and_right _ _ _ kids))(result_bound _ _ _ _ product)).
 pose(qnum:=fun c0 v0 (code:derives G(num Q c0 v0))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ Natural[c0;v0]1 code))
 (transitive _ _ _ _ (and_left _ _ _ sq)(increasing 1200 G v))).
 eapply(ArithmeticFusedPaidCalleeFormation.at_product G M v c body(l 5)(l 6)ca av cb bv rank mm pay);
 [|exact operand|exact paid|field obs|exact e| |exact ih|exact lower].
 - intros [|[|[|[|[|[|idx]]]]]];first[exact(transitive _ _ _ _ nn(increasing 1200 G v))|exact dd|exact(result_bound _ _ _ _ rf)|exact pp|
   exact(qnum ca av ltac:(field source))|exact(qnum cb bv ltac:(field source))|destruct idx;apply zero].
 - apply and_intro;apply and_intro;first[field obs|eapply(ArithmeticTypedSourceTransfer.numeric G Q M Natural _ iq);field source].
Qed.
Theorem at_predecessor G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 arg ann B cls ca0 av0 cb0 bv0 body pass initial last len L ix old new U0 t A0 C0 price terminal dom cod sh root count script rank
 (M:=dst F T R)(c:=slots n D arg ann B fn cls ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))
 (product:derives G(row K n k u(pi U V)xp dp P))(kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (operand:derives G(typed M n D arg ann))(paid:derives G(ArithmeticFusedRetainedPaidReturn.priced_return M v n D arg ann body B fn cls ca0 av0 cb0 bv0))(pass0:derives G(frame pass))(scope:sc G n initial)(sb:sc G(Succ n)B)
 (pos:derives G(loc pass n initial last len L ix arg))(ad:adv G n B initial old new)
 (path:prod G n U0 t A0 C0 price old terminal dom cod sh)(caller:interface G root n D dom cod(pi(l 5)(l 6))count script(l 5)(l 6)av bv)
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av0)rank)):derives G(ArithmeticFusedPaidCalleeFormation.result M v c body(l 5)(l 6)ca av cb bv).


Proof.
 eapply(matched G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 arg ann B cls ca0 av0 cb0 bv0 body rank res prev geo fit source rf ra product kids cls0 operand paid);[|exact ih|exact lower].
 eapply(classifier G M(iterate 1752 v)pass n D arg B cls initial last len L ix old new U0 t A0 C0 price terminal dom cod sh root count script(l 5)(l 6)av bv
 (ArithmeticFusedPathDeclarationProductRanks.normal res)ltac:(field paid)pass0 scope sb pos ad path caller).
Qed.


(** The signed source pays the domain decrease. Its caller supplies a physical
    classifier history to the very product formed by the enclosing stamp. *)
Definition signed_result M v (s:nat->term) body a b ca av cb bv rank:=
 And(ArithmeticFusedPaidCalleeFormation.result M v s body a b ca av cb bv)
 (And(priced M(iterate 1752 v)(s 0)(s 2)(s 4)(s 6))(ArithmeticTypedProductGrades.bounds av bv rank)).
Theorem at_digits G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height
 ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H typed_arg typed_index
 (O:=ArithmeticSelectedStampWitness.obs label)(n:=at0 0)(M:=dst F T R)(product_type:=pi(l 5)(l 6))
 (c:=slots n D typed_arg ann B fn product_type ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (base:ArithmeticFusedPathDeclarationHead.basis G O F T R budget v r0 p0 q0 root0 at0 D C1)
 (pt:derives G(ArithmeticFusedSymbolicOffsetEvidence.point O F r0 n(at0 2)(at0 1)D(at0 3)expected))
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table(r0 0)(r0 1)(r0 2)(r0 3)name rank oldA source_body oldB ca0 av0 cb0 bv0 g al bl height))
 (hit:derives G(Eq(at0 3)(binary TLam ann body)))(visible:derives G(Eq expected(pi ann B)))
 (subject_frame:derives G(frame subject_pass))(operand_frame:derives G(frame arg_pass))
 (charge:derives G(ArithmeticNeutralTraceReadback.fields subject_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (classifier_charge:derives G(ArithmeticNeutralTraceReadback.fields root rounds v))(sx:sc G n initial)(operand:derives G(typed M n D typed_arg ann))(typed_position:derives G(loc arg_pass n initial endpoint len L typed_index typed_arg))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next subject_pass n body initial word steps fn))
 (position:derives G(loc arg_pass n initial endpoint len L ix arg))
 (head:derives G(ArithmeticTypedSourcePackets.read O(Succ n)original script cod))(ad:adv G n B initial old fresh)
 (mr:derives G(model W S0(Succ W)))(sub0:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;original;old]))
 (sub1:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;cod;pi dom codomain]))
 (caller:interface G root n D dom codomain product_type rounds H(l 5)(l 6)av bv)(ih:derives G(prior M rank)):
 derives G(And(signed_result M v c body(l 5)(l 6)ca av cb bv rank)
 (ArithmeticFusedRetainedPaidReturn.priced_return M v n D arg ann body B fn product_type ca0 av0 cb0 bv0)).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(sk:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(normal:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u).
 pose(nf0:=normal f fr fh fn mk mm sk pay rf). pose(np:=normal(pi U V)xp dp P mk mm sk pay product).
 assert(nz:derives G(ArithmeticHereditaryNormalSyntax.normal M n product_type)).
 {eapply ArithmeticFactTransport.transport;[|exact np];repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ (and_right _ _ _ kids))]. }
 pose(ranked:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mark))).
 assert(paid_at:forall digit index,derives G(loc arg_pass n initial endpoint len L index digit)->
 derives G(ArithmeticFusedRetainedPaidReturn.priced_return M v n D digit ann body B fn product_type ca0 av0 cb0 bv0)).
 {intros digit index seen.
 exact(ArithmeticFusedRetainedPaidReturn.physical_at_product G O F T R budget v r0 p0 q0 root0 at0 D C1 expected oldA oldB ca0 av0 cb0 bv0 ann body B
 subject_pass arg_pass root initial endpoint len L index digit fn product_type word steps whole original script cod old fresh(pi dom codomain)W S0 rounds H
 base pt ltac:(field mark)(and_left _ _ _ ranked)hit visible subject_frame operand_frame
 (ArithmeticGreedyBetaInterfaces.observer _ _ _ _ _ _ _ _ _ _ _ _ _ caller)charge arg_size classifier_charge sx
 nf0 nz run seen head ad mr sub0 sub1(ArithmeticGreedyBetaInterfaces.product_path _ _ _ _ _ _ _ _ _ _ _ _ _ caller)).
 }
 apply and_intro;[|exact(paid_at arg ix position)].
 pose(data0:=paid_at typed_arg typed_index typed_position).
 pose(formed:=matched G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 typed_arg ann B product_type ca0 av0 cb0 bv0 body rank res prev geo fit source rf ra product kids cls0 operand data0(eq_reflexivity G product_type)ih
 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ranked)))).
 pose(maximum:=ArithmeticMaximumFunctionality.maximum_view G (syntax_bound M)(syntax_table M)(Succ(syntax_bound M))(Succ av)bv bv0
 (original_model _ _ mm)ltac:(field formed)).
 pose(upper:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ ranked))).
 unfold signed_result;apply and_intro;[exact formed|apply and_intro;[field data0|apply and_intro]];
 eapply transitive;[exact(and_left _ _ _ maximum)|exact upper|exact(and_left _ _ _ (and_right _ _ _ maximum))|exact upper].
Qed.
Theorem signed_return G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height
 ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H
 (O:=ArithmeticSelectedStampWitness.obs label)(n:=at0 0)(M:=dst F T R)(product_type:=pi(l 5)(l 6))
 (c:=slots n D arg ann B fn product_type ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (base:ArithmeticFusedPathDeclarationHead.basis G O F T R budget v r0 p0 q0 root0 at0 D C1)
 (pt:derives G(ArithmeticFusedSymbolicOffsetEvidence.point O F r0 n(at0 2)(at0 1)D(at0 3)expected))
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table(r0 0)(r0 1)(r0 2)(r0 3)name rank oldA source_body oldB ca0 av0 cb0 bv0 g al bl height))
 (hit:derives G(Eq(at0 3)(binary TLam ann body)))(visible:derives G(Eq expected(pi ann B)))
 (subject_frame:derives G(frame subject_pass))(operand_frame:derives G(frame arg_pass))
 (charge:derives G(ArithmeticNeutralTraceReadback.fields subject_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (classifier_charge:derives G(ArithmeticNeutralTraceReadback.fields root rounds v))(sx:sc G n initial)(operand:derives G(typed M n D arg ann))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next subject_pass n body initial word steps fn))
 (position:derives G(loc arg_pass n initial endpoint len L ix arg))
 (head:derives G(ArithmeticTypedSourcePackets.read O(Succ n)original script cod))(ad:adv G n B initial old fresh)
 (mr:derives G(model W S0(Succ W)))(sub0:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;original;old]))
 (sub1:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;cod;pi dom codomain]))
 (caller:interface G root n D dom codomain product_type rounds H(l 5)(l 6)av bv)(ih:derives G(prior M rank)):
 derives G(signed_result M v c body(l 5)(l 6)ca av cb bv rank).
Proof. exact(and_left _ _ _ (at_digits G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H arg ix
 res prev geo fit source rf ra product kids cls0 base pt mark hit visible subject_frame operand_frame charge arg_size classifier_charge sx operand position run position head ad mr sub0 sub1 caller ih)). Qed.
Theorem along_history G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height
 ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H
 (O:=ArithmeticSelectedStampWitness.obs label)(n:=at0 0)(M:=dst F T R)(product_type:=pi(l 5)(l 6))
 (c:=slots n D endpoint ann B fn product_type ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (base:ArithmeticFusedPathDeclarationHead.basis G O F T R budget v r0 p0 q0 root0 at0 D C1)
 (pt:derives G(ArithmeticFusedSymbolicOffsetEvidence.point O F r0 n(at0 2)(at0 1)D(at0 3)expected))
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table(r0 0)(r0 1)(r0 2)(r0 3)name rank oldA source_body oldB ca0 av0 cb0 bv0 g al bl height))
 (hit:derives G(Eq(at0 3)(binary TLam ann body)))(visible:derives G(Eq expected(pi ann B)))
 (subject_frame:derives G(frame subject_pass))(operand_frame:derives G(frame arg_pass))
 (charge:derives G(ArithmeticNeutralTraceReadback.fields subject_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (classifier_charge:derives G(ArithmeticNeutralTraceReadback.fields root rounds v))(sx:sc G n initial)(operand:derives G(typed M n D endpoint ann))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next subject_pass n body initial word steps fn))
 (position:derives G(loc arg_pass n initial endpoint len L ix arg))
 (head:derives G(ArithmeticTypedSourcePackets.read O(Succ n)original script cod))(ad:adv G n B initial old fresh)
 (mr:derives G(model W S0(Succ W)))(sub0:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;original;old]))
 (sub1:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;cod;pi dom codomain]))
 (caller:interface G root n D dom codomain product_type rounds H(l 5)(l 6)av bv)(ih:derives G(prior M rank)):
 derives G(And(signed_result M v c body(l 5)(l 6)ca av cb bv rank)
 (ArithmeticFusedRetainedPaidReturn.priced_return M v n D arg ann body B fn product_type ca0 av0 cb0 bv0)).
Proof.
 pose(walk:=and_left _ _ _ position).
 pose(last:=and_intro _ _ _ walk(and_intro _ _ _ (zero G len)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk))).
 exact(at_digits G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H endpoint Zero
 res prev geo fit source rf ra product kids cls0 base pt mark hit visible subject_frame operand_frame charge arg_size classifier_charge sx operand last run position head ad mr sub0 sub1 caller ih).
Qed.
Theorem at_signed G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height
 ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H
 (O:=ArithmeticSelectedStampWitness.obs label)(n:=at0 0)(M:=dst F T R)(product_type:=pi(l 5)(l 6))
 (c:=slots n D arg ann B fn product_type ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (base:ArithmeticFusedPathDeclarationHead.basis G O F T R budget v r0 p0 q0 root0 at0 D C1)
 (pt:derives G(ArithmeticFusedSymbolicOffsetEvidence.point O F r0 n(at0 2)(at0 1)D(at0 3)expected))
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table(r0 0)(r0 1)(r0 2)(r0 3)name rank oldA source_body oldB ca0 av0 cb0 bv0 g al bl height))
 (hit:derives G(Eq(at0 3)(binary TLam ann body)))(visible:derives G(Eq expected(pi ann B)))
 (subject_frame:derives G(frame subject_pass))(operand_frame:derives G(frame arg_pass))
 (charge:derives G(ArithmeticNeutralTraceReadback.fields subject_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (classifier_charge:derives G(ArithmeticNeutralTraceReadback.fields root rounds v))(sx:sc G n initial)(operand:derives G(typed M n D arg ann))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next subject_pass n body initial word steps fn))
 (position:derives G(loc arg_pass n initial endpoint len L ix arg))
 (head:derives G(ArithmeticTypedSourcePackets.read O(Succ n)original script cod))(ad:adv G n B initial old fresh)
 (mr:derives G(model W S0(Succ W)))(sub0:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;original;old]))
 (sub1:derives G(fact S0(Succ W)Substitute[at0 2;at0 3;cod;pi dom codomain]))
 (caller:interface G root n D dom codomain product_type rounds H(l 5)(l 6)av bv)(ih:derives G(prior M rank)):
 derives G(ArithmeticFusedPaidCalleeFormation.result M v c body(l 5)(l 6)ca av cb bv).
Proof. exact(and_left _ _ _ (signed_return G Q K F T R budget v r j k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A label table r0 p0 q0 root0 at0 C1 expected oldA source_body oldB ca0 av0 cb0 bv0 name rank g al bl height ann body B arg subject_pass arg_pass root initial endpoint len L ix word steps whole original script cod old fresh W S0 dom codomain rounds H
 res prev geo fit source rf ra product kids cls0 base pt mark hit visible subject_frame operand_frame charge arg_size classifier_charge sx operand run position head ad mr sub0 sub1 caller ih)). Qed.
End ArithmeticFusedPhysicalPaidCallee.
Print Assumptions ArithmeticFusedPhysicalPaidCallee.at_predecessor.
Print Assumptions ArithmeticFusedPhysicalPaidCallee.at_signed.
Print Assumptions ArithmeticFusedPhysicalPaidCallee.signed_return.
Print Assumptions ArithmeticFusedPhysicalPaidCallee.along_history.
