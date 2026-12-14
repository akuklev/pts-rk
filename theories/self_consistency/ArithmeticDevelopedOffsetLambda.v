(** A registered offset carries the zero cap and both exact formation
    grades into a single fixed rank observer at the physical endpoint. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction
 ArithmeticRankStampShiftSupply ArithmeticRankedOffsetSupply ArithmeticOffsetGradeRecovery ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticFusedSelectedOffsetReading ArithmeticDevelopedTerminalOffset
 ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticDevelopedObservedNode
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetLambda.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table.
Local Abbreviation W:=ArithmeticFusedOccurrenceCopyOffsetEdge.base. Local Abbreviation O:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation rm:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation row:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation normal:=ArithmeticDevelopedNormalClass.normal. Local Abbreviation enlarged:=ArithmeticFusedSelectedOffsetReading.table.
Definition certified (w:nat->term)n t l i j:=And(normal(w 0)(w 1)n t l)(rd w n t l i j).
Definition fixed p R Z:=table(cap p)Z R(Succ(W p)).
Lemma cert_ext w v n t l i j(E:forall h,w h=v h):certified w n t l i j=certified v n t l i j.
Proof. unfold certified;rewrite E,E,(ArithmeticFusedOccurrenceCopyInterface.reading_ext w v _ _ _ _ _ E);reflexivity. Qed.
Lemma cert_ren w n t l i j f:rename_formula f(certified w n t l i j)=certified(ren f w)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. unfold certified;cbn[rename_formula];rewrite ArithmeticDevelopedNormalClass.normal_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren;reflexivity. Qed.
Lemma cert_sub w n t l i j f:subst_formula f(certified w n t l i j)=certified(sub f w)(subst_term f n)(subst_term f t)(subst_term f l)(subst_term f i)(subst_term f j).
Proof. unfold certified;cbn[subst_formula];rewrite ArithmeticDevelopedNormalClass.normal_sub,ArithmeticFusedOccurrenceCopyInterface.reading_sub;reflexivity. Qed.
Lemma fixed_ren p R Z f h:rn f(fixed p R Z h)=fixed(ren f p)(rn f R)(rn f Z)h.
Proof. destruct h as [|[|[|h]]];cbn[fixed table rename_term];first[apply ArithmeticDevelopedNormalSupply.carrier_ren|rewrite ArithmeticDevelopedNormalSupply.width_ren;reflexivity|reflexivity]. Qed.
Local Ltac output:=rewrite cert_ren;erewrite cert_ext;[|intro;apply fixed_ren].
Lemma shifted_row G p w R Z Y U T A n t l i j g h k amt m u d a b (s:bank G p R Z Y U T)(M:derives G(models p))(old:derives G(rm w))
 (tmp:derives G(rm(enlarged(w 0)(W p)R A)))(zero:derives G(row w Zero n t l g h))(grades:derives G(rd w n t l i j))
 (op:derives G(edge p k amt t u))(at0:derives G(row(pars p)d m u l a b)):derives G(certified(fixed p R Z)m u l i j).
Proof.
 pose(sc:=ArithmeticDevelopedNormalObserver.scope G p R Z Y U T d m u l a b s M at0).
 pose(raw:=ArithmeticDevelopedNormalObserver.source_raw _ _ _ _ _ _ _ s).
 pose(om:=ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ s).
 pose(sh:=ArithmeticFusedOccurrenceCopyOffsetEdge.read G p k amt t u Y U(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ s)
 (ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ s)(ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ s)om op).
 pose(moved:=ArithmeticRankedOffsetSupply.observed G(w 0)(w 1)(w 2)(w 3)(W p)R A(O p)U Y Zero n t l g h k amt m u old zero raw tmp om sh sc).
 pose(stored:=ArithmeticDevelopedNormalObserver.shrink G p R Z Y U T _ _ _ _ m u l g h s tmp moved sc(ArithmeticRankedCompactRows.field G(pars p)d m u l a b 3 at0)).
 pose(reading:=ArithmeticFusedSelectedOffsetReading.observed G w(W p)R A(O p)U Y n t l i j k amt m u old tmp raw om grades sh sc).
 apply and_intro;[exact(ArithmeticDevelopedNormalClass.pack G(cap p)Z m u l g h stored)|].
 exact(ArithmeticDevelopedTerminalOffset.register G(enlarged(w 0)(W p)R A)(fixed p R Z)m m u l i j Zero g h tmp(ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ s)reading stored).
Qed.
Lemma at_row G p w R Z Y U T n t l i j g h k amt m u d a b (s:bank G p R Z Y U T)(M:derives G(models p))(old:derives G(rm w))
 (zero:derives G(row w Zero n t l g h))(grades:derives G(rd w n t l i j))
 (op:derives G(edge p k amt t u))(at0:derives G(row(pars p)d m u l a b)):derives G(certified(fixed p R Z)m u l i j).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.rank_table G(ArithmeticRankStampShiftSupply.size(w 0)(W p))R(Succ(W p)));intros J f A mv tmp.
 output. rewrite ArithmeticRankStampShiftSupply.size_rename,ArithmeticDevelopedNormalSupply.width_ren in tmp.
 eapply(shifted_row J(ren f p)(ren f w)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)A(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f g)(rn f h)(rn f k)(rn f amt)(rn f m)(rn f u)(rn f d)(rn f a)(rn f b)
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv s));[lift mv M ArithmeticUniformStampObservers.models_ren|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv old)|exact tmp| |lift mv grades ArithmeticFusedOccurrenceCopyInterface.reading_ren|lift mv op ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|].
 - unfold row in zero|-*;lift mv zero ArithmeticRankedRedexProgram.fact_rename.
 - pose proof(mv (ArithmeticDevelopedObservedNode.atom0 p m u l d a b)at0)as v;rewrite ArithmeticDevelopedObservedNode.atom_ren in v;exact v.
Qed.
Lemma at_node G p w R Z Y U T n t l i j k amt m u d a b (s:bank G p R Z Y U T)(M:derives G(models p))(source:derives G(rm w))
 (start:derives G(certified w n t l i j))(op:derives G(edge p k amt t u))(at0:derives G(row(pars p)d m u l a b)):
 derives G(certified(fixed p R Z)m u l i j).
Proof.
 eapply(ArithmeticDevelopedNormalClass.open_normal G(w 0)(w 1)n t l _ (and_left _ _ _ start));intros J f g h mv root.
 output.
 eapply(at_row J(ren f p)(ren f w)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)g h(rn f k)(rn f amt)(rn f m)(rn f u)(rn f d)(rn f a)(rn f b)
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv s));[lift mv M ArithmeticUniformStampObservers.models_ren|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv source)|exact root| |lift mv op ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|].
 - pose proof(mv _ (and_right _ _ _ start))as gr;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in gr;exact gr.
 - pose proof(mv (ArithmeticDevelopedObservedNode.atom0 p m u l d a b)at0)as at1;rewrite ArithmeticDevelopedObservedNode.atom_ren in at1;exact at1.
Qed.
Theorem shift G p w R Z Y U T n t l i j k amt m u (s:bank G p R Z Y U T)(M:derives G(models p))(source:derives G(rm w))
 (start:derives G(certified w n t l i j))(op:derives G(edge p k amt t u))(seen:derives G(ArithmeticDevelopedObservedNode.now p m u l)):
 derives G(certified(fixed p R Z)m u l i j).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p m u l _ seen);intros J f d a b mv at0.
 output.
 eapply(at_node J(ren f p)(ren f w)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f k)(rn f amt)(rn f m)(rn f u)d a b
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv s));[lift mv M ArithmeticUniformStampObservers.models_ren|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv source)|lift mv start cert_ren|lift mv op ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|exact at0].
Qed.
End ArithmeticDevelopedOffsetLambda.
Print Assumptions ArithmeticDevelopedOffsetLambda.shift.
