(** At an exposed beta head, the subject's actual ReadN already carries
    the body substitution and its continuation. The original sort read
    reconstructs the other receipt when the two substitutions meet. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticNormalizedInversion ArithmeticCapturedApplicationRead ArithmeticWeakBetaView
 ArithmeticFusedPaidSortReturn ArithmeticFusedPaidCallerRead ArithmeticFusedPaidReadReturn ArithmeticFusedSymbolicClassifierAdvance ArithmeticProjectedRawInput
 ArithmeticNeutralClassifierReadback ArithmeticSingleModelSelection ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticParallelPassObservation ArithmeticFusedPaidFiringRead.
Module ArithmeticFusedDirectSortRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation receipt Q:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation raw W R k a t x:=(fact R(Succ W)Substitute[k;a;t;x]).
Local Ltac size_up m h:=let b:=fresh in pose proof(m _ h)as b;cbn[rename_formula]in b;rewrite iterate_rename in b;exact b.
Local Opaque iterate.

Theorem subject G Q n A t y h F (mq:derives G(conditions Q))(rd:derives G(read Q n(app(lam A t)y)h F)):
 derives G(receipt Q n y t F).
Proof.
 eapply(ArithmeticCapturedApplicationRead.observe G Q n(lam A t)y h F _ mq rd).
 - intros J f dh dk U V m _ _ head _;rewrite ArithmeticBinaryConstructors.binary_rename in head.
   apply false_elim;eapply ArithmeticNormalizedInversion.atomic_no_lambda;[apply normal_model;lift m mq conditions_rename|exact head].
 - intros J f w h0 raw0 m _ weak rest;rewrite ArithmeticBinaryConstructors.binary_rename in weak.
   pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters f Q))).
   rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
   eapply ArithmeticNeutralClassifierReadback.close;[eapply ArithmeticWeakBetaView.beta_view;[exact(normal_model _ _ cfg)|exact weak]|exact rest].
Qed.

Lemma caller G Q M v n k u t h c old W R
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cut:derives G(Le k n))(su:sc G n u)(sold:sc G n old)(nn:derives G(Le n v))(uu:derives G(Le u v))
 (rd:derives G(read Q(Succ n)t h(srt c)))(mw:derives G(model W R(Succ W)))(before:derives G(raw W R k u t old)) X
 (use:ArithmeticFusedPaidCallerRead.offer G M n old(srt c)(iterate 1100 v)X):derives G X.
Proof.
 pose(normal:=ArithmeticFusedPaidSortReturn.normal_sort G Q M v n t h c mq mm cs cn bs bn nn rd).
 pose(zb:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)t h(srt c)3 rd)cn).
 pose(cost:=height_monotone 1100 1264 ltac:(lia)G v).
 eapply(ArithmeticFusedPaidSortReturn.trace G Q v n k u t h c old W R X mq cs cn cut su nn uu rd mw before).
 intros J f I T p m mt a b fp pay walk. pose(Q1:=rename_parameters f Q);pose(M1:=rename_parameters f M).
 pose proof(m _ normal)as nz;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename in nz.
 pose proof(m _ rd)as hd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in hd.
 assert(zz:derives J(Le(srt(rn f c))(iterate 301(rn f v))))by(eapply transitive;[|apply increasing];rewrite <-ArithmeticArgumentPruning.unary_rename;exact(m _ zb)).
 eapply(ArithmeticFusedPaidCallerRead.at_cut J Q1 M1 M1 p(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(srt(rn f c))(rn f h)(rn f old)
   (srt(rn f c))(srt(rn f c))Zero(srt(rn f c))I T _ ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)
   ltac:(lift m mm conditions_rename)fp(m _ cs)(m _ cn)(m _ uu)(m _ cut)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sold)pay zz ltac:(size_up m (transitive _ _ _ _ cost bs))ltac:(size_up m (transitive _ _ _ _ cost bn))hd mt a b walk nz).
 intros K g d more db r;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite <-iterate_rename,rename_term_comp in db. unfold M1 in r;rewrite ArithmeticSingleModelSelection.model_comp,ArithmeticArgumentPruning.unary_rename,!rename_term_comp in r.
 eapply(use K (fun j=>g(f j))d(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more));[exact db|rewrite ArithmeticArgumentPruning.unary_rename;exact r].
Qed.

Theorem classifier G Q M v n k u t script c y B old W R W1 R1
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cut:derives G(Le k n))(su:sc G n u)(sy:sc G n y)(sB:sc G(Succ n)B)(nn:derives G(Le n v))(uu:derives G(Le u v))(yy:derives G(Le y v))(bb:derives G(Le B v))
 (rd:derives G(read Q(Succ n)t script(srt c)))(mw:derives G(model W R(Succ W)))(before:derives G(raw W R k u t old))
 (mw1:derives G(model W1 R1(Succ W1)))(inner:derives G(raw W1 R1 Zero y B old)):derives G(receipt M n y B(srt c)).
Proof.
 pose(same:=ArithmeticFusedPaidReadReturn.raw_at G W1 R1 M v n y B old mw1 mm sy sB nn yy bb
   (transitive _ _ _ _ (height_monotone 153 1264 ltac:(lia)G v)bs)inner).
 eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of G W1 R1 n B y old _ mw1 inner sy sB);intros J f m sold.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters f M))).
 pose proof(m _ rd)as h0;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in h0.
 eapply(caller J (rename_parameters f Q)(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f script)(rn f c)(rn f old)(rn f W)(rn f R)
   ltac:(lift m mq conditions_rename)cfg(m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)(m _ cut)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)sold(m _ nn)(m _ uu)h0 ltac:(lift m mw model_rename)ltac:(lift m before fact_rename)).
 intros K g d more _ r;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose(fg:=fun j=>g(f j));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite ArithmeticSingleModelSelection.model_comp,ArithmeticArgumentPruning.unary_rename,!rename_term_comp in r.
 eapply ArithmeticNeutralClassifierReadback.close;[lift both (and_right _ _ _ same) fact_rename|exact r].
Qed.
End ArithmeticFusedDirectSortRead.
Print Assumptions ArithmeticFusedDirectSortRead.subject.
Print Assumptions ArithmeticFusedDirectSortRead.classifier.
