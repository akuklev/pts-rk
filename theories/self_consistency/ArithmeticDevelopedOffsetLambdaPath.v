(** Carry an exact lambda reading along an arbitrary offset-only prefix.
    The initial observer can have unrelated bounds. After the first offset
    the same supplementary observer suffices at every physical destination. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticOffsetGradeRecovery ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticDevelopedOffsetLambda ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetLambdaPath.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation rm:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation cert:=ArithmeticDevelopedOffsetLambda.certified. Local Abbreviation fixed:=ArithmeticDevelopedOffsetLambda.fixed.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Definition source(e:fs):=table(e 12)(e 13)(e 14)(e 15).
Definition target(e:fs):=table(e 16)(e 17)(e 18)(e 19).
Definition wire(p w v:fs)k:=match k with 12=>w 0|13=>w 1|14=>w 2|15=>w 3|16=>v 0|17=>v 1|18=>v 2|19=>v 3|_=>p k end.
Definition either(e:fs)n t l i j:=Or(cert(source e)n t l i j)(cert(target e)n t l i j).
Lemma cert_bounded w n t l i j:bounded(cert w n t l i j).
Proof. apply bounded_and;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded]. Qed.
Lemma same (e v:fs)(H:forall h,e h=v h)h:source e h=source v h /\ target e h=target v h.
Proof. destruct h as [|[|[|h]]];split;apply H. Qed.
Lemma move (e:fs)f h:rn f(source e h)=source(ren f e)h /\ rn f(target e h)=target(ren f e)h.
Proof. destruct h as [|[|[|h]]];split;reflexivity. Qed.
Lemma replace (e:fs)f h:st f(source e h)=source(sub f e)h /\ st f(target e h)=target(sub f e)h.
Proof. destruct h as [|[|[|h]]];split;reflexivity. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ n t l i j=>either e n t l i j)
 (fun e _ n t l i j=>bounded_or _ _ (cert_bounded _ _ _ _ _ _)(cert_bounded _ _ _ _ _ _))
 (fun e v d n t l i j H=>ltac:(unfold either;f_equal;apply ArithmeticDevelopedOffsetLambda.cert_ext;intro h;first[apply(proj1(same e v H h))|apply(proj2(same e v H h))]))
 (fun e d n t l i j f=>ltac:(unfold either;cbn[rename_formula];rewrite !ArithmeticDevelopedOffsetLambda.cert_ren;f_equal;apply ArithmeticDevelopedOffsetLambda.cert_ext;intro h;first[apply(proj1(move e f h))|apply(proj2(move e f h))]))
 (fun e d n t l i j f=>ltac:(unfold either;cbn[subst_formula];rewrite !ArithmeticDevelopedOffsetLambda.cert_sub;f_equal;apply ArithmeticDevelopedOffsetLambda.cert_ext;intro h;first[apply(proj1(replace e f h))|apply(proj2(replace e f h))])).
Record observers G e R Z Y U T:=Observers{
 ambient:derives G(models e);original:derives G(rm(source e));physical:bank G e R Z Y U T;
 agrees:forall h,target e h=fixed e R Z h}.
Lemma lift G e R Z Y U T J f(ext:mv G J f)(data:observers G e R Z Y U T):
 observers J(ren f e)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T).
Proof. destruct data as [m w s eq];constructor.
 - pose proof(ext _ m)as v;rewrite ArithmeticUniformStampObservers.models_ren in v;exact v.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model G(source e)J f ext w).
 - exact(ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ ext s).
 - intro h;rewrite <-ArithmeticDevelopedOffsetLambda.fixed_ren,<-eq;apply eq_sym,move.
Qed.
Lemma advance G e R Z Y U T i j s (data:observers G e R Z Y U T)(edge:derives G(shift e s))
 (prev:derives G(either e(s 0)(s 1)(s 2)i j)):derives G(either e(s 3)(s 4)(s 2)i j).
Proof.
 destruct data as [m w b eq]. apply or_right;rewrite(ArithmeticDevelopedOffsetLambda.cert_ext(target e)(fixed e R Z)_ _ _ _ _ eq).
 pose(off:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge))). pose(node:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge))).
 eapply or_elim;[exact prev| |].
 - eapply(ArithmeticDevelopedOffsetLambda.shift _ e(source e)R Z Y U T(s 0)(s 1)(s 2)i j(s 5)(s 6)(s 3)(s 4));[destruct b;constructor;apply under;assumption|apply under;exact m|apply under;exact w|apply here|apply under;exact off|apply under;exact node].
 - eapply(ArithmeticDevelopedOffsetLambda.shift _ e(fixed e R Z)R Z Y U T(s 0)(s 1)(s 2)i j(s 5)(s 6)(s 3)(s 4));[destruct b;constructor;apply under;assumption|apply under;exact m|apply under;exact(ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ b)|rewrite <-(ArithmeticDevelopedOffsetLambda.cert_ext(target e)(fixed e R Z)_ _ _ _ _ eq);apply here|apply under;exact off|apply under;exact node].
Qed.
Theorem along G p A B C D R Z Y U T n t l m u a i j (b:bank G p R Z Y U T)(mp:derives G(models p))(w:derives G(rm(table A B C D)))
 (src:bounds G p n t l)(dst:bounds G p m u a)(path:derives G(ArithmeticDevelopedOffsetPrefix.path p(key n t l)(key m u a)))
 (seed:derives G(cert(table A B C D)n t l i j)):derives G(Or(cert(table A B C D)m u a i j)(cert(fixed p R Z)m u a i j)).
Proof.
 pose(e:=wire p(table A B C D)(fixed p R Z)).
 assert(kit:observers G e R Z Y U T)by(constructor;[exact mp|exact w|destruct b;constructor;assumption|intro h;destruct h as [|[|[|h]]];reflexivity]).
 eapply(ArithmeticDevelopedOffsetInduction.along G motive e i j n t l m u a src dst path);[apply or_left;exact seed|].
 intros J f ext K g s more fit op old.
 eapply advance;[exact(lift _ _ _ _ _ _ _ _ _ more(lift _ _ _ _ _ _ _ _ _ ext kit))|exact op|exact old].
Qed.
End ArithmeticDevelopedOffsetLambdaPath.
Print Assumptions ArithmeticDevelopedOffsetLambdaPath.along.
