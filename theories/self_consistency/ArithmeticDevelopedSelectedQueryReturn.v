(** When a call returns its argument with the same original classifier, the
    argument's two recursive queries answer every demand on the parent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticTreeCodes
 ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticHereditaryNormalSetup ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticDevelopedClassifierNormal ArithmeticNormalReadIdentity
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDevelopedCertifiedShift.
Module ArithmeticDevelopedSelectedQueryReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma classifier_identity G Q n D x A script T (mq:derives G(conditions Q))(typed:derives G(ty Q n D x A))(rd:derives G(read Q n A script T)):
 derives G(Eq A T).
Proof.
 pose(b:=Add(syntax_bound Q)(normal_bound Q));pose(cap:=ArithmeticTermTowerBounds.iterate 3413 b).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap);intros J f R N T0 A0 more _ _ _ _ mk.
 pose(Q0:=rm f Q);pose(v:=rn f b);pose(P:=ArithmeticTypedModelSyntax.instance(rn f cap)R N T0 A0).
 assert(cq:derives J(conditions Q0))by(lift more mq conditions_rename).
 assert(fit:derives J(ArithmeticFusedPathDeclarationSquarePrice.bounds Q0 v))by(apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert(cash:derives J(ArithmeticFusedPathDeclarationSquarePrice.radius v P)).
 { unfold ArithmeticFusedPathDeclarationSquarePrice.radius;unfold P,cap;rewrite ArithmeticTermTowerBounds.iterate_rename;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed J Q0 P v(rn f n)(rn f D)(rn f x)(rn f A)cq mk fit cash ltac:(lift more typed ArithmeticTypedEnvironmentSyntax.typing_rename)).
 assert(incl:derives J(ArithmeticTypedSourceTransfer.includes Q0 P)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ cq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro]];
 eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ fit)| |exact(and_right _ _ _ fit)|];eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticTermTowerBounds.increasing|field cash|apply ArithmeticTermTowerBounds.increasing|field cash]. }
 exact(ArithmeticNormalReadIdentity.readback_identity J true(normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(rn f n)(rn f A)(rn f script)(rn f T)
  (normal_model _ _ mk)normal(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ incl ltac:(lift more rd ArithmeticTypedSourcePackets.read_rename))).
Qed.
Lemma original G X n E fn x T o (mq:derives G(conditions(obs X)))(caller:derives G(src X n E fn x T o))
 (weakened:derives G(ArithmeticDevelopedCertifiedShift.witnessed Zero(o 0)(o 1))):derives G(Eq T(o 0)).
Proof.
 pose(Q:=obs X);pose(data:=and_left _ _ _ (and_right _ _ _ caller)).
 assert(old:derives G(ArithmeticCheckerFacts.fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;x;o 1;o 6]))by field data.
 pose(cancel:=ArithmeticDevelopedCertifiedShift.cancel G Zero(o 0)(o 1)(syntax_bound Q)(syntax_table Q)x(o 6)weakened(original_model _ _ mq)old).
 assert(r0:derives G(read Q n(o 6)(o 7)T))by field data.
 assert(rd:derives G(read Q n(o 0)(o 7)T))by(eapply ArithmeticFactTransport.transport;[|exact r0];eqs).
 apply symmetry;eapply(classifier_identity G Q n E x(o 0)(o 7)T mq);[field data|exact rd].
Qed.
Lemma on_sweep G Q N E p n U T ar al F L y b z c
 (same:derives G(Eq T U))(ey:derives G(Eq z y))(eb:derives G(Eq c b))(guard:derives G(keep p n ar al y b))
 (right:derives G(sweep Q N E p n U ar al(pair y b))):derives G(sweep Q N E p n T F L(pair z c)).
Proof.
 apply ArithmeticDevelopedSweepPriceQuery.introduce.
 intros J f out mark A B ca i cb j ann body more et el head product ranks unused.
 pose(idt:=transitivity _ _ _ _ (symmetry _ _ _ (more _ ey))et);pose(idl:=transitivity _ _ _ _ (symmetry _ _ _ (more _ eb))el).
 pose proof(more _ right)as query;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in query.
 pose(rd:=ArithmeticDevelopedSweepPriceQuery.use J(rm f Q)(rn f N)(rn f E)(rr f p)(rn f n)(rn f U)(rn f ar)(rn f al)(rn f y)(rn f b)A B ca i cb j ann body
  query(transitivity _ _ _ _ idt head)(transitivity _ _ _ _ (symmetry _ _ _ (more _ same))product)ranks ltac:(lift more guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point _ _ _ _ _ _ _ _ _ (symmetry _ _ _ idt)(symmetry _ _ _ idl)rd).
Qed.
Theorem on_endpoint G Q K Y E D p n k arg U T ar al F L y b z c
 (same:derives G(Eq T U))(ey:derives G(Eq z y))(eb:derives G(Eq c b))(guard:derives G(keep p n ar al y b))
 (right:derives G(ep Q K Y E D p n k arg U ar al(pair y b))):derives G(ep Q K Y E D p n k arg T F L(pair z c)).
Proof.
 apply ArithmeticDevelopedEndpointPriceQuery.introduce.
 intros J f cb raw h V more ty0 read0;rewrite ArithmeticCallSyntax.pair_rename.
 pose proof(more _ same)as id0;cbn[rename_formula]in id0.
 assert(ct:derives J(ty(rm f Q)(Succ(rn f n))(rn f E)(rn f U)(srt cb)))by(eapply ArithmeticFactTransport.transport;[|exact ty0];eqs).
 assert(cr:derives J(row(rm f K)(rn f n)(rn f k)(rn f arg)(rn f U)raw h V))by(apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ read0)];eqs|exact(and_right _ _ _ read0)]).
 pose proof(more _ right)as query;rewrite ArithmeticDevelopedEndpointPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in query.
 pose(s:=ArithmeticDevelopedEndpointPriceQuery.use J(rm f Q)(rm f K)(rm f Y)(rn f E)(rn f D)(rr f p)(rn f n)(rn f k)(rn f arg)(rn f U)(rn f ar)(rn f al)(pair(rn f y)(rn f b))cb raw h V query ct cr).
 exact(on_sweep J(rm f Y)(rn f n)(rn f D)(rr f p)(rn f n)V V(rn f ar)(rn f al)(rn f F)(rn f L)(rn f y)(rn f b)(rn f z)(rn f c)
  (eq_reflexivity _ _)(more _ ey)(more _ eb)ltac:(lift more guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)s).
Qed.
End ArithmeticDevelopedSelectedQueryReturn.
Print Assumptions ArithmeticDevelopedSelectedQueryReturn.on_endpoint.
