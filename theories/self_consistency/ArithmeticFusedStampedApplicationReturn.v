(** Return at the original stamped application from its three compact reads.
    Left steps no longer require a residual-operator history or an assumed
    beta edge. The actual firing data and the neutral conclusion are derived. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTermTowerBounds
 ArithmeticFusedApplicationFiring ArithmeticFusedStampedBetaEntry ArithmeticFusedCopiedCalleeSource ArithmeticFusedCopiedCalleeEntry ArithmeticFusedCopiedBetaFactors
 ArithmeticFusedCopiedFactorRead ArithmeticFusedCalleeReadNormal ArithmeticFusedCalleeReceipt ArithmeticFusedPathDeclarationSquarePrice ArithmeticNeutralLiteralEndpoint
 ArithmeticCapturedDependentApplication ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticNeutralApplicationTyping ArithmeticFusedPathDeclarationNeutralEndpoint
 ArithmeticJointBetaInputs ArithmeticFusedOuterReadback ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticTypedSourceTransfer ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticTypingRowDescent ArithmeticFusedPathDeclarationApplicationSource ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticRankStampNodes
 ArithmeticParallelPassObservation ArithmeticCapturedBetaEndpoint ArithmeticArgumentPruning.
Module ArithmeticFusedStampedApplicationReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation cap:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation room:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller. Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation ans:=ArithmeticFusedCopiedBetaFactors.answer. Local Abbreviation firing:=ArithmeticFusedApplicationFiring.firing.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma at_facts G K M v n D a da an fn y z A C ca av cb bv w
 (mk:derives G(conditions K))(mm:derives G(conditions M))(small:derives G(cap K(iterate 1150 v)))(paid:derives G(room v M))
 (ch:derives G(kids M n D fn an A C z ca cb))(na:derives G(num M ca av))(nb:derives G(num M cb bv))
 (cls:derives G(priced M(iterate 3054 v)n an C z))(arg:derives G(read K n a da an))(ff:derives G(firing K n a fn y w)):
 derives G(rows M v(slots n D an A C y z ca av cb bv)(w 1)).
Proof.
 pose(op:=and_left _ _ _ ff). pose(body:=and_left _ _ _ (and_right _ _ _ ff)). pose(tail0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ff))).
 pose(lim:=transitive _ _ _ _ (and_right _ _ _ small)(height_monotone 1150 2352 ltac:(lia)G v)).
 pose(c:=fun j=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ j tail0)lim).
 pose(subj:=ArithmeticFusedCopiedFactorRead.at_reads G K M(syntax_bound K)(syntax_table K)v n a an da(w 2)(w 1)(w 3)(w 4)y _ (w 5)
 mk mm paid small arg body(original_model _ _ mk)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ff)))(ArithmeticFusedCopiedBetaFactors.of_read _ _ _ _ _ _ mk tail0)(c 2)(c 3)).
 assert(fit:derives G(Le(iterate 128(iterate 2352 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G K M(iterate 2352 v)n(w 4)(w 5)y mk mm(transitive _ _ _ _ fit(and_left _ _ _ paid))(transitive _ _ _ _ fit(and_right _ _ _ paid))(c 0)(c 3)tail0).
 assert(ch1:derives G(kids M n D(lam(w 0)(w 1))an A C z ca cb)).
 {apply and_intro;[|exact(and_right _ _ _ ch)]. apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ ch))| |exact(and_right _ _ _ (and_left _ _ _ ch))];eqs. }
 eapply(ArithmeticFusedCopiedCalleeEntry.paired_at 3054 3054 ltac:(lia)ltac:(lia)G M v(slots n D an A C y z ca av cb bv)(w 1));
 [exact(ArithmeticFusedCopiedCalleeEntry.declarations G M n D an A C y z ca av cb bv(w 1)(w 0)mm ch1 na nb)|field ch|exact norm|exact subj|exact cls].
Qed.

Lemma neutral G K M v n D F a fn an h y z A C ca av cb bv
 (mk:derives G(conditions K))(mm:derives G(conditions M))(small:derives G(cap K(iterate 1150 v)))(paid:derives G(room v M))
 (ch:derives G(kids M n D fn an A C z ca cb))(na:derives G(num M ca av))(nb:derives G(num M cb bv))
 (cls:derives G(priced M(iterate 3054 v)n an C z))(whole:derives G(read K n(app F a)h y))(shape:derives G(Eq y(app fn an)))
 (dd:derives G(Le D(iterate 1200 v)))(zz:derives G(Le z(iterate 1200 v))):derives G(typed M n D y z cb).
Proof.
 pose(lim:=transitive _ _ _ _ (and_right _ _ _ small)(height_monotone 1150 1200 ltac:(lia)G v)).
 pose(c:=fun j=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ j whole)lim).
 assert(fit:derives G(Le(iterate 256(iterate 1200 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(bs:=transitive _ _ _ _ fit(and_left _ _ _ paid)). pose(bn:=transitive _ _ _ _ fit(and_right _ _ _ paid)).
 pose(low0:=height_monotone 128 256 ltac:(lia)G(iterate 1200 v)).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G K M(iterate 1200 v)n(app F a)h y mk mm(transitive _ _ _ _ low0 bs)(transitive _ _ _ _ low0 bn)(c 0)(c 3)whole).
 assert(flat:derives G(nf M n(app fn an)))by(eapply ArithmeticFactTransport.transport;[|exact norm];eqs).
 pose(rigid:=ArithmeticJointBetaInputs.source_not_lambda G M n fn an mm flat).
 pose(p:=ArithmeticFusedPathDeclarationNeutralEndpoint.slots n D fn an z A C ca av cb bv).
 assert(k:derives G(ArithmeticNeutralApplicationTyping.children M p)).
 {unfold ArithmeticNeutralApplicationTyping.children,p,ArithmeticFusedPathDeclarationNeutralEndpoint.slots;cbn[nth].
 pose(kf:=and_left _ _ _ ch). pose(rest:=and_right _ _ _ ch). pose(ka:=and_left _ _ _ rest).
 pose(kd:=and_left _ _ _ (and_right _ _ _ rest)). pose(kc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose(kz:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 repeat first[solve[field kf]|solve[field ka]|solve[field kd]|solve[field kc]|solve[field kz]|exact na|exact nb|exact rigid|apply and_intro]. }
 pose(out0:=ArithmeticNeutralApplicationTyping.application G M(iterate 1200 v)p mm k(ArithmeticFusedCalleeReceipt.forget _ _ _ _ _ _ _ cls)bs bn(c 0)dd(left_equality _ _ _ _ shape(c 3))zz).
 eapply(ArithmeticFusedOuterReadback.typed G M M n D y(app fn an)z z cb);[|exact shape|apply eq_reflexivity|exact out0].
 unfold inc;repeat first[solve[apply ArithmeticTypedSourceTransfer.joint;exact mm]|apply reflexive|apply and_intro].
Qed.

Theorem at_reads G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A h y Z
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))
 (product:derives G(row K n k u(pi U V)xp dp P))(ps:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A))
 (whole:derives G(read K n(app fr ar)h y))(keep:derives G(Imp(typed M n D y A cb)Z))(go:ans G M v n D an(l 5)(l 6)y A ca av cb bv fn Z):derives G Z.
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(small:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(paid:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(ch:=ArithmeticFusedCopiedCalleeSource.at_source G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A res prev geo fit src rf ra product ps cls).
 pose(cert:=ArithmeticFusedStampedBetaEntry.classifier G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b ar ah an xp dp P l z d A res geo src ra ps cls).
 assert(na:derives G(num M ca av))by(eapply ArithmeticTypedSourceTransfer.numeric;[exact iq|field src]).
 assert(nb:derives G(num M cb bv))by(eapply ArithmeticTypedSourceTransfer.numeric;[exact iq|field src]).
 eapply or_elim;[exact(ArithmeticFusedApplicationFiring.follow G K n fr fh ar ah fn an y h mk(and_right _ _ _ rf)(and_right _ _ _ ra)whole)| |].
 - pose(source_arg:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src)))).
   pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
   pose(dd:=ArithmeticFusedPathDeclarationProductWindow.tight G v C D(and_left _ _ _ geo)
   (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 source_arg)(transitive _ _ _ _ qb(increasing 1150 G v)))).
   pose(zz:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ cls))(transitive _ _ _ _ (and_right _ _ _ small)(height_monotone 1150 1200 ltac:(lia)G v))).
   eapply imp_elim;[apply under;exact keep|].
   eapply(neutral _ K M v n D fr ar fn an h y A(l 5)(l 6)ca av cb bv);first[apply here|apply under;assumption].
 - eapply(ArithmeticBoundedQuantifierBlocks.eliminate 6);[|apply here]. unfold ArithmeticQuantifierBlocks.raise.
   match goal with |-derives (?H::?C0) _=>pose(f1:=fun i=>6+i);pose(J:=H::C0);pose(fact0:=here C0 H);
   assert(m:mv G J f1)by(intros Y dp0;apply ArithmeticSourceModelWitnesses.under_block;apply under;exact dp0)end.
   pose(M1:=rename_parameters f1 M). pose(K1:=rename_parameters f1 K).
   pose proof(m _ small)as size;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in size.
   pose proof(m _ cert)as pay;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename in pay.
   unfold ArithmeticTypedSourcePackets.nat_value in na,nb.
   apply(go J f1(Var 0)(Var 1)m (and_left _ _ _ fact0)).
   eapply(at_facts J K1 M1(rn f1 v)(rn f1 n)(rn f1 D)(rn f1 ar)(rn f1 ah)(rn f1 an)(rn f1 fn)(rn f1 y)(rn f1 A)(rn f1(l 5))(rn f1(l 6))(rn f1 ca)(rn f1 av)(rn f1 cb)(rn f1 bv)Var);
   [lift m mk conditions_rename|lift m mm conditions_rename|exact size|lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|lift m ch ArithmeticCapturedDependentApplication.smaller_ren|
   unfold num;lift m na ArithmeticCheckerFacts.fact_rename|unfold num;lift m nb ArithmeticCheckerFacts.fact_rename|exact pay|
   lift m (and_right _ _ _ ra) ArithmeticTypedSourcePackets.read_rename|exact fact0].
Qed.
End ArithmeticFusedStampedApplicationReturn.
Print Assumptions ArithmeticFusedStampedApplicationReturn.at_reads.
