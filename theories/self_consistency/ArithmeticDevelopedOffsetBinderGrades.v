(** Recover both caller grades from a lambda at any depth reached by
    the registered prefix, including prefixes with several binder lifts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticRankedRedexCases
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyInterface ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticOffsetGradeRecovery ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticDevelopedOffsetLambda ArithmeticDevelopedOffsetLambdaPath ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedSelectedQuerySource ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedTerminalContractum ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetBinderGrades.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation cert:=ArithmeticDevelopedOffsetLambda.certified.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation rk:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.

Lemma agree G p q n m t l i j v z (M:derives G(rk p))(N:derives G(rk q))
 (prior:derives G(read0 p n t l i j))(here0:derives G(read0 q m t l v z)):derives G(And(Eq i v)(Eq j z)).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true p t l n i j);[exact prior|].
 intros J f s mv _ a.
 pose proof(mv _ here0)as now;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in now.
 pose (P:=ren f p);pose (Q:=ren f q);pose (pm:=ArithmeticRankedOccurrenceInduction.lift_model G p J f mv M);pose (qm:=ArithmeticRankedOccurrenceInduction.lift_model G q J f mv N).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language J true Q(rn f t)(rn f l)(rn f m)(rn f v)(rn f z));[exact now|].
 intros K g r mg bounds b.
 assert (ca:derives J(ArithmeticFusedOccurrenceCopySweepCode.side(P 0)(P 1)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)s 0)) by exact a.
 pose proof(mg _ ca)as ar;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in ar.
 pose (both:=ArithmeticFusedOccurrenceCopySweepChain.same_entry K(ren g P)(ren g Q)(rn g(rn f n))(rn g(rn f m))(rn g(rn f t))(rn g(rn f l))
 (rn g(rn f i))(rn g(rn f j))(rn g(rn f v))(rn g(rn f z))(ren g s)0 r 0
 (ArithmeticRankedOccurrenceInduction.lift_model J P K g mg pm)(ArithmeticRankedOccurrenceInduction.lift_model J Q K g mg qm)ar b).
 exact both.
Qed.
Theorem along G p V A R B n t l m F L I J q k i j
 (mp:derives G(models p))(ranked:derives G(rk(table V A R B)))(mq:derives G(rk q))
 (src:bounds G p n t l)(dst:bounds G p m F L)(route:derives G(path p(key n t l)(key m F L)))
 (seed:derives G(cert(table V A R B)n t l I J))(read:derives G(read0 q k F L i j)):derives G(And(Eq I i)(Eq J j)).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros H f R1 Z1 Y U T more bank.
 pose(pp:=ren f p);pose(w:=table(rn f V)(rn f A)(rn f R)(rn f B)).
 pose(rd:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mq).
 assert(w0:derives H(rk w))by exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ranked).
 pose proof(more _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(more _ seed)as start;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in start.
 assert(s0:derives H(cert w(rn f n)(rn f t)(rn f l)(rn f I)(rn f J))).
 { erewrite <-ArithmeticDevelopedOffsetLambda.cert_ext;[exact start|intros [|[|[|v]]];reflexivity]. }
 pose(arrived:=ArithmeticDevelopedOffsetLambdaPath.along H pp(rn f V)(rn f A)(rn f R)(rn f B)R1 Z1 Y U T
 (rn f n)(rn f t)(rn f l)(rn f m)(rn f F)(rn f L)(rn f I)(rn f J)bank ltac:(lift more mp ArithmeticUniformStampObservers.models_ren)w0
 (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src)(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst)track s0).
 pose proof(more _ read)as now;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in now.
 pose(fresh_rank:=ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ bank).
 eapply or_elim;[exact arrived| |].
 all:match goal with |-derives (cert ?a _ _ _ _ _ :: _) _=>eapply(agree _ a (ren f q)(rn f m)(rn f k)(rn f F)(rn f L)(rn f I)(rn f J)(rn f i)(rn f j))end;
 [apply under;first[exact w0|exact fresh_rank]|apply under;exact rd|eapply and_right;apply here|apply under;exact now].
Qed.

Theorem at_origin G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L q k i j
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E b c n y))
 (old:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E f x C o))
 (pick:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box w)c f))
 (head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (mp:derives G(models p))(src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(path p(key n uf l)(key m F L)))
 (ranked:derives G(rk q))(read:derives G(read0 q k F L i j)):derives G(And(Eq(o 3)i)(Eq(o 5)j)).
Proof.
 eapply(ArithmeticDevelopedTerminalContractum.observation_with_raw G X Z P w Q U D V T oh th N E b c n y f x C o uf l _ grant at0 old pick head fixT fixL).
 intros K z W A R size more raw0 first entry known.
 pose proof(more _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 eapply(along K(ren z p)W A R(Succ size)(rn z n)(rn z uf)(rn z l)(rn z m)(rn z F)(rn z L)(rn z(o 3))(rn z(o 5))(ren z q)(rn z k)(rn z i)(rn z j)).
 - lift more mp ArithmeticUniformStampObservers.models_ren.
 - exact first.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ranked).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst).
 - exact track.
 - apply and_intro;[eapply ArithmeticDevelopedNormalClass.pack;exact entry|exact known].
 - lift more read ArithmeticFusedOccurrenceCopyInterface.reading_ren.
Qed.
End ArithmeticDevelopedOffsetBinderGrades.
Print Assumptions ArithmeticDevelopedOffsetBinderGrades.at_origin.
