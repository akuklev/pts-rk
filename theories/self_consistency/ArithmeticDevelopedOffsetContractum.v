(** After any registered sequence of binder offsets, a sweep at the
    selected call uses the original domain price and its actual shifted body. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticOffsetGradeRecovery ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticFusedOccurrenceCopyInterface
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetLambda ArithmeticDevelopedOffsetLambdaPath
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetContractum.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation cert:=ArithmeticDevelopedOffsetLambda.certified. Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation rm:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac step_ren move step:=let v:=fresh in pose proof(move _ step)as v;unfold seen in v|-*;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in v;
 unfold tag in v|-*;rewrite !ArithmeticCallSyntax.pair_rename in v;exact v.
Lemma apply_read G w q m f l x b k level u a i j (md:derives G(rm w))(src:derives G(cert w m f l i j))
 (qm:derives G(tables q))(step:derives G(seen q level(app f x)(tag k l b)u a)):derives G(run q level f x l b u a i).
Proof.
 eapply(ArithmeticDevelopedNormalClass.open_normal G(w 0)(w 1)m f l _ (and_left _ _ _ src));intros J z g h ext root.
 rewrite ArithmeticDevelopedSelectedContractum.ren.
 eapply(ArithmeticDevelopedSelectedContractum.at_call J(ren z w)(ren z q)(rn z m)(rn z level)(rn z f)(rn z x)(rn z l)(rn z b)(rn z k)(rn z u)(rn z a)g h(rn z i)(rn z j)
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext md)root).
 - pose proof(ext _ (and_right _ _ _ src))as old;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in old;exact old.
 - pose proof(ext _ qm)as v;unfold tables in v|-*;rewrite ArithmeticLiftedPassProgram.model_ren in v;exact v.
 - step_ren ext step.
Qed.
Lemma move_bounds G p n t l J f(ext:mv G J f)(b:bounds G p n t l):bounds J(ren f p)(rn f n)(rn f t)(rn f l).
Proof. destruct b as [[N T] L];repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ N)|exact(ext _ T)|exact(ext _ L)]. Qed.
Theorem at_call G p A B C D q n f l m F L x b k level u a i j
 (mp:derives G(models p))(md:derives G(rm(table A B C D)))(src:bounds G p n f l)(dst:bounds G p m F L)
 (route:derives G(path p(key n f l)(key m F L)))(start:derives G(cert(table A B C D)n f l i j))
 (qm:derives G(tables q))(step:derives G(seen q level(app F x)(tag k L b)u a)):derives G(run q level F x L b u a i).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J z R Z Y U T ext obs.
 rewrite ArithmeticDevelopedSelectedContractum.ren.
 pose(w:=table(rn z A)(rn z B)(rn z C)(rn z D)).
 assert(m0:derives J(models(ren z p)))by(pose proof(ext _ mp)as v;rewrite ArithmeticUniformStampObservers.models_ren in v;exact v).
 assert(w0:derives J(rm w))by exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext md).
 pose proof(ext _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(ext _ start)as seed;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in seed.
 assert(s0:derives J(cert w(rn z n)(rn z f)(rn z l)(rn z i)(rn z j))).
 { erewrite <-ArithmeticDevelopedOffsetLambda.cert_ext;[exact seed|intro h;destruct h as [|[|[|h]]];reflexivity]. }
 pose(end0:=ArithmeticDevelopedOffsetLambdaPath.along J(ren z p)(rn z A)(rn z B)(rn z C)(rn z D)R Z Y U T(rn z n)(rn z f)(rn z l)(rn z m)(rn z F)(rn z L)(rn z i)(rn z j)obs m0 w0
 (move_bounds _ _ _ _ _ _ _ ext src)(move_bounds _ _ _ _ _ _ _ ext dst)track s0).
 pose proof(ext _ qm)as qm1;unfold tables in qm1;rewrite ArithmeticLiftedPassProgram.model_ren in qm1.
 assert(edge:derives J(seen(ren z q)(rn z level)(app(rn z F)(rn z x))(tag(rn z k)(rn z L)(rn z b))(rn z u)(rn z a)))by(step_ren ext step).
 eapply or_elim;[exact end0| |].
 - eapply(apply_read _ w(ren z q)(rn z m)(rn z F)(rn z L)(rn z x)(rn z b)(rn z k)(rn z level)(rn z u)(rn z a)(rn z i)(rn z j));[apply under;exact w0|apply here|apply under;exact qm1|apply under;exact edge].
 - eapply(apply_read _ (ArithmeticDevelopedOffsetLambda.fixed(ren z p)R Z)(ren z q)(rn z m)(rn z F)(rn z L)(rn z x)(rn z b)(rn z k)(rn z level)(rn z u)(rn z a)(rn z i)(rn z j));[apply under;exact(ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ obs)|apply here|apply under;exact qm1|apply under;exact edge].
Qed.
End ArithmeticDevelopedOffsetContractum.
Print Assumptions ArithmeticDevelopedOffsetContractum.at_call.
