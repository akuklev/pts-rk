(** The selected callee is normal in the designated checker at the physical
    endpoint of any offset path. Either rank witness at that endpoint still
    has the raw checker in which its scope can be recovered. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticOffsetGradeRecovery
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticDevelopedSignedNormal
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalClass ArithmeticDevelopedOffsetLambda
 ArithmeticDevelopedOffsetLambdaPath ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource ArithmeticFusedOccurrenceCopyHead
 ArithmeticDevelopedTerminalContractum ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalNormal.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table.
Local Abbreviation cert:=ArithmeticDevelopedOffsetLambda.certified. Local Abbreviation rm:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation checker:=ArithmeticTypedSourceTransfer.models. Local Abbreviation price:=ArithmeticDevelopedSignedNormal.price.
Local Abbreviation rename_checker:=ArithmeticHereditaryNormalSetup.rename_parameters.

Lemma along G M p V A R B n t l m F L i j
 (mp:derives G(models p))(original:derives G(raw B R(Succ B)))(ranked:derives G(rm(table V A R(Succ B))))
 (src:bounds G p n t l)(dst:bounds G p m F L)(route:derives G(path p(key n t l)(key m F L)))
 (seed:derives G(cert(table V A R(Succ B))n t l i j))
 (target:derives G(checker M))(paid:derives G(price M m F)):derives G(nf M m F).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J z R1 Z1 Y U T ext bank.
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose(p1:=ren z p). pose(w:=table(rn z V)(rn z A)(rn z R)(Succ(rn z B))).
 assert(m0:derives J(models p1))by(lift ext mp ArithmeticUniformStampObservers.models_ren).
 assert(r0:derives J(raw(rn z B)(rn z R)(Succ(rn z B))))by(lift ext original ArithmeticCheckerFacts.model_rename).
 assert(w0:derives J(rm w))by exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext ranked).
 pose proof(ext _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(ext _ seed)as start;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in start.
 assert(s0:derives J(cert w(rn z n)(rn z t)(rn z l)(rn z i)(rn z j))).
 { erewrite <-ArithmeticDevelopedOffsetLambda.cert_ext;[exact start|intro h;destruct h as [|[|[|h]]];reflexivity]. }
 pose(arrived:=ArithmeticDevelopedOffsetLambdaPath.along J p1(rn z V)(rn z A)(rn z R)(Succ(rn z B))R1 Z1 Y U T
   (rn z n)(rn z t)(rn z l)(rn z m)(rn z F)(rn z L)(rn z i)(rn z j)bank m0 w0
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)track s0).
 assert(target1:derives J(checker(rename_checker z M)))by(lift ext target ArithmeticTypedSourceTransfer.models_rename).
 assert(paid1:derives J(price(rename_checker z M)(rn z m)(rn z F)))by(lift ext paid ArithmeticDevelopedSignedNormal.price_ren).
 eapply or_elim;[exact arrived| |].
 - eapply(ArithmeticDevelopedSignedNormal.from_mark _ _ (rn z B)(rn z R)(rn z V)(rn z A)_ _ (rn z L));
   [apply under;exact target1|apply under;exact r0|apply under;exact w0|eapply and_left;apply here|apply under;exact paid1].
 - eapply(ArithmeticDevelopedSignedNormal.from_mark _ _ (ArithmeticFusedOccurrenceCopyOffsetEdge.base p1)R1(ArithmeticDevelopedNormalObserver.carrier p1)Z1 _ _ (rn z L));
   [apply under;exact target1|apply under;exact(ArithmeticDevelopedNormalObserver.source_raw _ _ _ _ _ _ _ bank)|
    apply under;exact(ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ bank)|eapply and_left;apply here|apply under;exact paid1].
Qed.

Theorem after_offsets G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L M
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E b c n y))
 (old:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E f x C o))
 (pick:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box w)c f))
 (head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (mp:derives G(models p))(src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(path p(key n uf l)(key m F L)))
 (target:derives G(checker M))(paid:derives G(price M m F)):derives G(nf M m F).
Proof.
 eapply(ArithmeticDevelopedTerminalContractum.observation_with_raw G X Z P w Q U D V T oh th N E b c n y f x C o uf l _ grant at0 old pick head fixT fixL).
 intros K z W A R bound mv raw0 ranked row known;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof(mv _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 eapply(along K(rename_checker z M)(ren z p)W A R bound(rn z n)(rn z uf)(rn z l)(rn z m)(rn z F)(rn z L)(rn z(o 3))(rn z(o 5))).
 - lift mv mp ArithmeticUniformStampObservers.models_ren.
 - exact raw0.
 - exact ranked.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv src).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv dst).
 - exact track.
 - apply and_intro;[eapply ArithmeticDevelopedNormalClass.pack;exact row|exact known].
 - lift mv target ArithmeticTypedSourceTransfer.models_rename.
 - lift mv paid ArithmeticDevelopedSignedNormal.price_ren.
Qed.
End ArithmeticDevelopedPhysicalNormal.
Print Assumptions ArithmeticDevelopedPhysicalNormal.after_offsets.
