(** At a selected application, price the original classifier ReadN and then
    its developed read at the operand digit. The observed Standard path can
    have large tables. Its two actual substitutions and the signed caller
    read determine a new bounded prefix with the same endpoints. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourcePackets ArithmeticProjectedRawInput ArithmeticReadbackScopeBounds ArithmeticNeutralRawResult ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticFusedPathDeclarationPrefixPrice ArithmeticFusedPathDeclarationClassifierPrice ArithmeticFusedPaidReadReturn ArithmeticFusedPaidFiringRead
 ArithmeticFusedZeroBinderPrice ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticNeutralTraceReadback ArithmeticCallBounds
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticNeutralClassifierReadback
 ArithmeticFusedCallerDigitRead ArithmeticDevelopedReadbackSupply ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedSubstitutionSweep
 ArithmeticFusedMarkedOperandHistory ArithmeticDevelopedReadbackAgreement ArithmeticSingleModelSelection ArithmeticSubstitutionCrossModel.
Module ArithmeticFusedPaidCallerRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation fields:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation room:=ArithmeticReadbackScopeBounds.limit.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation ret:=ArithmeticFusedPaidFiringRead.use_pair.
Local Opaque iterate.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
Definition offer G M n t z w X:=forall J f d,mv G J f->derives J(Le d(rn f w))->
 derives J(read(rename_parameters f M)(rn f n)(rn f t)d(rn f z))->derives J(rename_formula f X).

Theorem at_cut G P Q M q v n k U t T h old terminal z len L W R X
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mm:derives G(conditions M))(fq:derives G(frame q))
 (cs:derives G(Le(syntax_bound P)v))(cn:derives G(Le(normal_bound P)v))(uu:derives G(Le U v))
 (cut:derives G(Le k n))(sU:sc G n U)(sold:sc G n old)(fee:derives G(fields q len v))(zz:derives G(Le z(iterate 301 v)))
 (bs:derives G(Le(iterate 1100 v)(syntax_bound M)))(bn:derives G(Le(iterate 1100 v)(normal_bound M)))
 (source:derives G(read P(Succ n)t h T))(mr:derives G(model W R(Succ W)))(before:derives G(fact R(Succ W)Substitute[k;U;t;old]))
 (after:derives G(fact R(Succ W)Substitute[k;U;T;terminal]))(walk:derives G(hist(q 0)(q 5)n terminal z len L))(norm:derives G(nf Q n z))
 (use:offer G M n old z(iterate 1100 v)X):derives G X.
Proof.
 pose(small:=ArithmeticSourceSubstitutionReadbackPrice.read_field G P (Succ n)t h T).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (small 0 source))cn).
 pose(tt0:=transitive _ _ _ _ (small 1 source)cn). pose(hh:=transitive _ _ _ _ (small 2 source)cn).
 assert(scope:sc G(Succ n)t).
 { eapply (ArithmeticNeutralRawResult.read_scoped G P (Succ n)t h T (syntax_bound M)(syntax_table M)mp(original_model _ _ mm));[|exact source].
   eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackScopeBounds.limit_subst eq_refl);[exact cs|exact cn]|].
   eapply transitive;[|exact bs];apply height_monotone,Nat.leb_le;vm_compute;reflexivity. }
 assert(raw0:derives G(Le old(iterate 153 v))).
 { eapply (ArithmeticProjectedRawInput.observe G v n k U t _ sU scope cut nn uu tt0).
   intros J f y m point;cbn [rename_formula];rewrite iterate_rename.
   pose(eq0:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ (rn f k)(rn f U)(rn f t)y(rn f old)
     (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ point)ltac:(lift m mr model_rename)
     (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ point)ltac:(lift m before fact_rename)).
   eapply left_equality;[exact eq0|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ point)]. }
 eapply (ArithmeticFusedPathDeclarationPrefixPrice.bounded G P v n k U t h T W R W R old terminal X
    mp cs cn cut sU nn uu source mr before mr after sold raw0).
 intros J f R0 N H S i m lim seed.
 pose(q1:=ren f q). pose(v1:=rn f v). pose(M1:=rename_parameters f M). pose(Q1:=rename_parameters f Q).
 pose(pk:=ArithmeticFusedPathDeclarationClassifierPrice.after J Q1 q1 v1 (rn f n)(rn f old)i(rn f h)(rn f terminal)(rn f z)(rn f len)(rn f L)R0 N H S
    ltac:(lift m mq conditions_rename)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)
    ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)seed lim ltac:(lift m walk ArithmeticNormalHistorySyntax.history_rename)).
 pose(pay:=ArithmeticFusedPathDeclarationClassifierPrice.price J q1 v1(rn f n)(rn f old)(rn f h)(rn f z)(rn f len)
    ltac:(lift m fee ArithmeticFusedPaidFiringRead.fields_ren)(m _ nn)ltac:(size_up m zz)ltac:(size_up m raw0)(m _ hh)).
 eapply (ArithmeticFusedPaidFiringRead.open_paid J M1 _ _ _ _ _ _ ltac:(lift m mm conditions_rename)pk pay ltac:(size_up m bs)ltac:(size_up m bn)).
 intros K g d more cost rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold M1 in rd;rewrite ArithmeticSingleModelSelection.model_comp,!rename_term_comp in rd.
 unfold v1 in cost;rewrite <- (iterate_rename 1100 v f),rename_term_comp in cost.
 exact(use K _ d(join _ _ _ _ _ m more)cost rd).
Qed.
Theorem at_head G P Q M q v n U t T h old terminal z len L W R X
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mm:derives G(conditions M))(fq:derives G(frame q))
 (cs:derives G(Le(syntax_bound P)v))(cn:derives G(Le(normal_bound P)v))(uu:derives G(Le U v))
 (sU:sc G n U)(sold:sc G n old)(fee:derives G(fields q len v))(zz:derives G(Le z(iterate 301 v)))
 (bs:derives G(Le(iterate 1100 v)(syntax_bound M)))(bn:derives G(Le(iterate 1100 v)(normal_bound M)))
 (source:derives G(read P(Succ n)t h T))(mr:derives G(model W R(Succ W)))(before:derives G(raw W R t U old))
 (after:derives G(raw W R T U terminal))(walk:derives G(hist(q 0)(q 5)n terminal z len L))(norm:derives G(nf Q n z))
 (use:offer G M n old z(iterate 1100 v)X):derives G X.
Proof.
 exact(at_cut G P Q M q v n Zero U t T h old terminal z len L W R X mp mq mm fq cs cn uu (zero G n)
   sU sold fee zz bs bn source mr before after walk norm use).
Qed.
Theorem at_digit G P M r v n B x old new endpoint H len idx y z d Z
 (mp:derives G(conditions P))(mm:derives G(conditions M))(fr:derives G(frame r))(sx:sc G n x)(sb:sc G(Succ n)B)(sy:sc G n y)
 (nn:derives G(Le n v))(bb:derives G(Le B v))(yy:derives G(Le y(iterate 650 v)))(zz:derives G(Le z(iterate 301 v)))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (ad:adv G n B x old new)(loc:derives G(pos r n x endpoint len H idx y))
 (rd:derives G(read P n old d z))(dd:derives G(Le d(iterate 1100 v)))(use:ret G M n y B z(iterate 1100 v)Z):derives G Z.
Proof.
 destruct ad as [W R mr sub E F S0 raw0 graph edge so sn].
 eapply (ArithmeticDevelopedReadbackSupply.forward G P true n old d z new E E F S0 Z mp rd raw0 graph (or_right _ _ _ edge)).
 intros J f Q residual m mq _ limit after.
 eapply (ArithmeticFusedCallerDigitRead.across J Q(rn f W)(rn f R)(ren f r)(rn f n)(rn f B)(rn f x)(rn f endpoint)(rn f len)
   (rn f H)(rn f idx)(rn f y)(rn f new)residual(rn f z)_ mq ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
   (sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m sb)ltac:(lift m mr model_rename)ltac:(lift m sub ArithmeticGuardedSubstitutionSweep.raw_ren)
   after ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K g C a c more mc price pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=join _ _ _ _ _ m more). pose(fg:=fun i=>g(f i)).
 pose(short:=transitive _ _ _ _ price (more _ limit)).
 pose(final:=transitive _ _ _ _ short (more _ (m _ dd))).
 cbn [rename_formula] in final;rewrite !rename_term_comp in final.
 apply (use K fg a c both final).
 repeat rewrite rename_term_comp in pair.
 eapply and_right;eapply (ArithmeticFusedPaidReadReturn.at_script K C (rename_parameters fg M)(iterate 650(rn fg v))(iterate 1100(rn fg v))
    (rn fg n)(rn fg y)(rn fg B)(rn fg z)a c mc ltac:(lift both mm conditions_rename)(sc_up _ _ _ _ _ both sy)(sc_up _ _ _ _ _ both sb)).
 - eapply transitive;[exact(both _ nn)|apply increasing].
 - size_up both yy.
 - eapply transitive;[exact(both _ bb)|apply increasing].
 - rewrite <-iterate_add;apply height_monotone;lia.
 - eapply transitive;[size_up both zz|apply height_monotone;lia].
 - rewrite iterate_rename in final;exact final.
 - rewrite <-iterate_add;size_up both bs.
 - rewrite <-iterate_add;size_up both bn.
 - exact pair.
Qed.
End ArithmeticFusedPaidCallerRead.
Print Assumptions ArithmeticFusedPaidCallerRead.at_head.
Print Assumptions ArithmeticFusedPaidCallerRead.at_digit.
Print Assumptions ArithmeticFusedPaidCallerRead.at_cut.
