(** Every registered firing from an application to a lambda has a first
    selected beta. The earlier-sweep case retains its suffix to this firing. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticRankedOccurrenceInduction
 ArithmeticDevelopedFirstFiring ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedFiringDecrease ArithmeticDevelopedFiringOrigin ArithmeticDevelopedSourcePolicy
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum ArithmeticDevelopedPathInvariant
 ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampWitness
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFirstSelectedBeta.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation suffix:=ArithmeticDevelopedFirstFiring.suffix.
Local Abbreviation callback:=ArithmeticDevelopedFiringAfterOffsets.callback.
Theorem rooted_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 derives J(Le N(rn f n))->ArithmeticDevelopedFirstFiring.recorded J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFiringAfterOffsets.rooted_callback J(rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(src:bounds G p(s 4)(s 8)(s 9))by(repeat split;first[exact(and_left _ _ _ lim)|exact(and_left _ _ _ (and_right _ _ _ lim))|exact(and_right _ _ _ (and_right _ _ _ lim))]).
 eapply(ArithmeticDevelopedFirstFiring.choose_recorded G p(s 4)(s 8)(s 9)n t l u a A src b(and_right _ _ _ (and_right _ _ _ hit))op).
 intros J f N F L Y B ext room pre pass age trail.
 pose proof(ext _ hit)as hit1;rewrite ArithmeticDevelopedFiringOrigin.point_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in hit1.
 pose proof(ext _ r)as r1;rewrite ArithmeticLiftedPassStorage.ready_ren in r1.
 eapply(ArithmeticDevelopedFiringAfterOffsets.at_reached_prefix J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(ren f p)(ren f q)(ren f s)
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)(fields(ren f p))N F L Y B(rename_formula f A));
 [apply ArithmeticInductionSyntax.rename_bounded;exact small|lift ext allow ArithmeticDevelopedFiringDecrease.facts_ren|exact hit1|lift ext mp ArithmeticUniformStampObservers.models_ren|
 exact r1|lift ext op ArithmeticLiftedPassInvariant.graph_ren|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext b)|lift ext app0 ArithmeticFusedOccurrenceCopyHead.shape_ren|
 pose proof(ext _ non)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no|lift ext lam ArithmeticFusedOccurrenceCopyHead.shape_ren|
 exact room|exact pre|do 3 eapply and_right;exact r1|exact pass|exact(go J f N F L Y B ext room pre pass age trail)].
Qed.
Theorem recorded_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 derives J(Le N(rn f n))->ArithmeticDevelopedFirstFiring.recorded J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFiringAfterOffsets.signed_using true J(rx f X)(rn f Z)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(rooted_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B more room path step age record.
 pose(handle:=go J f N F L Y B more room path step age record).
 intros I g fn x C o uf ux bl br m1 original chosen et eb prices formed cut arg pair.
 exact(handle I g fn x C o uf ux bl br m1 original chosen et eb prices formed cut arg(and_left _ _ _ pair)).
Qed.
Theorem ordered_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 derives J(Le N(rn f n))->suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFiringAfterOffsets.signed_callback J(rx f X)(rn f Z)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(recorded_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B more room path op0 age record.
 assert(tail0:suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)).
 { destruct record as [same|[_ stored]];[left;exact same|right;exact stored]. }
 pose(handler:=go J f N F L Y B more room path op0 age tail0).
 intros I g fn x C o uf ux bl br step original selected et el prices formed cut arg guard.
 exact(handler I g fn x C o uf ux bl br step original selected et el prices formed cut arg).
Qed.
Theorem signed_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFiringAfterOffsets.signed_callback J(rx f X)(rn f Z)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(ordered_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext room pre pass _ trail;exact(go J f N F L Y B ext room pre pass trail).
Qed.
Theorem bounded_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFiringAfterOffsets.bounded_callback J(rx f X)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(signed_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext room pre pass trail K g fn x C o uf ux bl br move orig picked et el pr pc bc operand.
 intros I h F0 X0 L0 B0 y a0 more start stop arg_start arg_stop.
 exact(go J f N F L Y B ext room pre pass trail K g fn x C o uf ux bl br move orig picked et el pr I h F0 X0 L0 B0 y a0 more start stop).
Qed.
Theorem at_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(prefix(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 callback J(rx f X)(ren f w)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(bounded_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext room pre pass trail.
 intros K g fn x C o uf ux bl br move orig picked et el pr K0 h F0 V0 L0 B0 out lab more start stop left right act.
 exact(go J f N F L Y B ext room pre pass trail K g fn x C o uf ux bl br move orig picked et el pr K0 h F0 V0 L0 B0 out lab more left right act).
Qed.
End ArithmeticDevelopedFirstSelectedBeta.
Print Assumptions ArithmeticDevelopedFirstSelectedBeta.at_firing.
Print Assumptions ArithmeticDevelopedFirstSelectedBeta.recorded_firing.
Print Assumptions ArithmeticDevelopedFirstSelectedBeta.rooted_firing.
