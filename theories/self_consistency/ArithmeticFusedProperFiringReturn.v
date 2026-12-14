(** A proper operator whose compact read returns a lambda cannot have a
    retained variable head. The original signed occurrence therefore pays
    its strict domain decrease, including after arbitrarily many left steps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticNormalizedFacts
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedVariableSpineWeak ArithmeticReadbackLeafSteps ArithmeticRigidReadback
 ArithmeticCapturedApplicationRead ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticSourceModelWitnesses ArithmeticArgumentPruning
 ArithmeticTypedProductGrades ArithmeticFusedReadFiringGrades ArithmeticFusedBinderOperatorOrigin ArithmeticFusedStampedApplicationReturn ArithmeticFusedReturnGradeInduction ArithmeticFusedOuterReadback
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticTypingRowDescent
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticCapturedLiteralEntry ArithmeticSourceTypedEndpoint
 ArithmeticTypedSourceTransfer ArithmeticParallelPassObservation ArithmeticFusedCopiedBetaFactors.
Module ArithmeticFusedProperFiringReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar).
Local Abbreviation pi:=(binary TPi). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation spine:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation chart:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation paid:=ArithmeticFusedBinderOperatorOrigin.paid.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma application_spine G K D Z n f a d A b (mk:derives G(conditions K))(tab:derives G(chart D Z))(s:derives G(spine D Z(app f a)))
 (rd:derives G(read K n(app f a)d(lam A b))):derives G Bot.
Proof.
 eapply(ArithmeticCapturedApplicationRead.observe G K n f a d(lam A b)Bot mk rd).
 - intros J g df da F B m shape _ _ _;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact shape];discriminate.
 - intros J g w h u m _ edge _. eapply ArithmeticFusedVariableSpineWeak.at_table;[lift m tab ArithmeticFusedOccurrenceCopyVariableSpine.model_ren|lift m mk conditions_rename| |exact edge].
   pose proof(m _ s)as r;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren,ArithmeticBinaryConstructors.binary_rename in r;exact r.
Qed.
Lemma at_spine G K D Z n t d A b (mk:derives G(conditions K))(tab:derives G(chart D Z))(s:derives G(spine D Z t))(rd:derives G(read K n t d(lam A b))):derives G Bot.
Proof.
 eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row G D Z t Bot tab s).
 - intros J g x m shape. pose proof(m _ rd)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
   assert(one:derives J(read(rename_parameters g K)(rn g n)(var x)(rn g d)(lam(rn g A)(rn g b))))by(eapply ArithmeticFactTransport.transport;[|exact r];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact shape]).
   pose(v:=ArithmeticRigidReadback.leaf J true _ _ _ _ _ _ _ _ _ (normal_model _ _ ltac:(lift m mk conditions_rename))one).
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact v];discriminate.
 - intros J g f a m shape _. pose proof(m _ rd)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
   eapply(application_spine J(rename_parameters g K)(rn g D)(rn g Z)(rn g n)f a(rn g d)(rn g A)(rn g b)).
   + lift m mk conditions_rename.
   + lift m tab ArithmeticFusedOccurrenceCopyVariableSpine.model_ren.
   + eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact shape|lift m s ArithmeticFusedOccurrenceCopyVariableSpine.row_ren].
   + eapply ArithmeticFactTransport.transport;[|exact r];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact shape].
Qed.
Theorem excludes G K D n t d A b (mk:derives G(conditions K))(s:derives G(inert D t))(rd:derives G(read K n t d(lam A b))):derives G Bot.
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineClosed.fresh G D Bot);intros J g Z m cap tab.
 pose proof(m _ rd)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
 eapply at_spine;[lift m mk conditions_rename|exact tab|eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact cap|exact tab|lift m s ArithmeticFusedOccurrenceCopySpineClosed.inert_ren]|exact r].
Qed.

Theorem at_reads G Q K N F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A h y
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(norm:derives G(nf M(Succ n)(app f a)))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))(ps:derives G(fields K false n k u U V xp dp P l))
 (cls:derives G(row K n k u X z d A))(whole:derives G(read K n(app fr ar)h y))(incl:derives G(inc M N))(ih:derives G(prior M N(r 8))):derives G(typed N n D y A cb).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(choice:=ArithmeticFusedReadFiringGrades.signed_choice G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv s hs b fr fr res geo fit norm src(and_left _ _ _ rf)(reflexive _ _)).
 eapply(ArithmeticFusedStampedApplicationReturn.at_reads G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A h y _ res prev geo fit src rf ra product ps cls whole).
 - apply imp_intro;eapply ArithmeticFusedOuterReadback.typed;[apply under;exact incl|apply eq_reflexivity|apply eq_reflexivity|apply here].
 - intros J g ann body m shape call;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
   pose(M1:=rename_parameters g M). pose(N1:=rename_parameters g N). pose(K1:=rename_parameters g K).
   pose proof(m _ choice)as p;unfold paid,ArithmeticFusedBinderOperatorOrigin.paid,ArithmeticTypedProductGrades.bounds in p;cbn[rename_formula rename_term]in p;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in p.
   eapply or_elim;[exact p| |apply false_elim].
   + eapply(ArithmeticFusedReturnGradeInduction.at_lower_row _ M1 N1(rn g(r 8))(rn g v)(slots(rn g n)(rn g D)(rn g an)(rn g(l 5))(rn g(l 6))(rn g y)(rn g A)(rn g ca)(rn g av)(rn g cb)(rn g bv))body).
     * apply under;lift m incl ArithmeticTypedSourceTransfer.includes_rename.
     * apply under;lift m ih ArithmeticFusedReturnGradeInduction.prior_ren.
     * exact(and_left _ _ _ (and_left _ _ _ (here _ _))).
     * apply under;exact call.
   + pose proof(m _ (and_right _ _ _ rf))as rd;rewrite ArithmeticTypedSourcePackets.read_rename in rd.
     eapply(excludes _ K1(rn g fr)(rn g n)(rn g fr)(rn g fh)ann body);[apply under;lift m mk conditions_rename|apply here|apply under;eapply ArithmeticFactTransport.transport;[|exact rd];eqs].
Qed.
End ArithmeticFusedProperFiringReturn.
Print Assumptions ArithmeticFusedProperFiringReturn.excludes.
Print Assumptions ArithmeticFusedProperFiringReturn.at_reads.
