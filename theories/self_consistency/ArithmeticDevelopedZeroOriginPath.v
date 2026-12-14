(** A zero-cap source in any ranked model cannot reach an application
    which changes to a lambda. An initial sweep fixes the source itself.
    The first genuine offset installs it in the destination observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticFactTransport
 ArithmeticScopeCarrier ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction
 ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticFusedOccurrenceCopyHead
 ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedSymbolicZeroSweep
 ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalClass ArithmeticDevelopedQueryPath
 ArithmeticDevelopedPathInvariant ArithmeticDevelopedZeroOriginOffset ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedZeroOriginPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included.
Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation model0:=ArithmeticRankedRedexProgram.model. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedQueryPath.path. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Lemma cap_ext p q (E:forall k,p k=q k):cap p=cap q.
Proof. unfold cap,ArithmeticDevelopedNormalObserver.room,ArithmeticFusedOccurrenceCopyOffsetEdge.base,rank;repeat rewrite E;reflexivity. Qed.
Lemma cap_sub p f:st f(cap p)=cap(sub f p).
Proof. unfold cap,ArithmeticRankedCompactRows.cap,ArithmeticRankedRedexProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn[List.map].
 unfold ArithmeticDevelopedNormalObserver.room,ArithmeticFusedOccurrenceCopyOffsetEdge.base;cbn[subst_term];rewrite ArithmeticScopeCarrier.scope_limit_subst,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Definition live p (_:term)n t l src Z:=Or(Eq(code n t l)src)(inc(cap p)Z n t l).
Definition predicate:=ArithmeticRankedOccurrenceInduction.Motive live
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply bounded_eq|apply ArithmeticDevelopedNormalClass.inc_bounded]))
 (fun p q d n t l i j eq=>ltac:(unfold live;rewrite(cap_ext p q eq);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold live;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticDevelopedNormalClass.inc_ren,ArithmeticDevelopedNormalSupply.carrier_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold live;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticDevelopedNormalClass.inc_sub,cap_sub;reflexivity)).
Definition original G V tab n0 t0 l0 n t l g h (eq:derives G(Eq(code n t l)(code n0 t0 l0)))(before:derives G(mark tab V Zero n0 t0 l0 g h)):
 derives G(mark tab V Zero n t l g h).
Proof.
 pose(nm:=ArithmeticPairDeductions.first _ _ _ _ _ eq);pose(pair:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 pose(tm:=ArithmeticPairDeductions.first _ _ _ _ _ pair);pose(lm:=ArithmeticPairDeductions.second _ _ _ _ _ pair).
 eapply ArithmeticFactTransport.transport;[|exact before];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
Defined.
Definition fixed G p q V F w tab n t l g h u a(M:derives G(model0 V F w tab))(r:derives G(ready p q))(op:derives G(edge p n t l u a))
 (zero:derives G(mark tab V Zero n t l g h)):derives G(And(Eq u t)(Eq a l)).
Proof. pose(old:=fun k=>nth k[V;tab;F;w]Zero);exact(ArithmeticFusedSymbolicZeroSweep.fixed G old(ArithmeticLiftedPassStorage.fields p)n t l g h n u a M zero(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r)))op). Defined.
Lemma advance G p q R Z Y U T V F w tab n t l g h (b:bank G p R Z Y U T)(mp:derives G(ArithmeticUniformStampObservers.models p))
 (pass:derives G(ready p q))(M:derives G(model0 V F w tab))(initial:derives G(mark tab V Zero n t l g h)):
 ArithmeticDevelopedPathInvariant.advances G predicate p(code n t l)Z.
Proof.
 intros J f s bit mv bounds0 motion prior.
 change(derives J(live(ren f p)Zero(s 0)(s 1)(s 2)(rn f(code n t l))(rn f Z)))in prior.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in prior.
 change(derives J(live(ren f p)Zero(ArithmeticDevelopedPathInvariant.depth s bit)(s 4)(ArithmeticDevelopedPathInvariant.label s bit)(rn f(code n t l))(rn f Z))).
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply or_elim;[exact prior| |].
 all:match goal with |-derives (?H::?K) _=>pose(m:=fun D(v:derives G D)=>under K H _ (mv _ v));pose(b1:=ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ m b);
 assert(tables:derives (H::K)(ready(ren f p)(ren f q)))by(lift m pass ArithmeticLiftedPassStorage.ready_ren);
 assert(model:derives (H::K)(ArithmeticUniformStampObservers.models(ren f p)))by(lift m mp ArithmeticUniformStampObservers.models_ren)end.
 - pose(row:=original _ (rn f V)(rn f tab)(rn f n)(rn f t)(rn f l)(s 0)(s 1)(s 2)(rn f g)(rn f h)(here _ _)
 ltac:(lift m initial ArithmeticRankedRedexProgram.fact_rename)).
   destruct bit.
   + apply or_right,or_right;eapply(ArithmeticDevelopedZeroOriginOffset.observed _ (ren f p) _ _ _ _ _ (rn f V)(rn f F)(rn f w)(rn f tab)(s 0)(s 1)(s 2)(rn f g)(rn f h)(s 5)(s 6)(s 3)(s 4)b1 model);
     [lift m M ArithmeticRankedRedexProgram.model_rename|exact row|apply under;eapply and_left;do 2 eapply and_right;exact motion|apply under;do 3 eapply and_right;exact motion].
   + pose(same:=fixed _ (ren f p)(ren f q)(rn f V)(rn f F)(rn f w)(rn f tab)(s 0)(s 1)(s 2)(rn f g)(rn f h)(s 4)(s 5)
     ltac:(lift m M ArithmeticRankedRedexProgram.model_rename)tables ltac:(apply under;eapply and_left;exact motion)row).
     apply or_left;eapply transitivity;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact(and_left _ _ _ same)|exact(and_right _ _ _ same)]]|apply here].
 - destruct bit;apply or_right.
   + eapply(ArithmeticDevelopedNormalClass.shift _ (ren f p) _ _ _ _ _(s 0)(s 1)(s 2)(s 5)(s 6)(s 3)(s 4)b1 model);
     [apply under;eapply and_left;do 2 eapply and_right;exact motion|apply under;do 3 eapply and_right;exact motion|apply here].
   + eapply(ArithmeticDevelopedNormalClass.sweep _ (ren f p)(ren f q) _ _ _ _ _ (s 0)(s 1)(s 2)(s 4)(s 5)b1 tables);[apply under;eapply and_left;exact motion|apply here].
Qed.
Theorem excludes G p q V F w tab n t l g h m u a y b (M:derives G(model0 V F w tab))(row:derives G(mark tab V Zero n t l g h))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ready p q))(old:bounds G p n t l)(now:bounds G p m u a)
 (reach:derives G(path p(code n t l)(code m u a)))(fired:derives G(edge p m u a y b))(neg:derives G(Not(shape true u)))(yes:derives G(shape true y)):derives G Bot.
Proof.
 destruct old as [[bn bt] bl];destruct now as [[bm bu] ba].
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T mv bank0.
 pose(p0:=ren f p). pose(q0:=ren f q).
 assert(stable:ArithmeticDevelopedPathInvariant.stable J predicate p0(code(rn f n)(rn f t)(rn f l))Z).
 { intros K k m0;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
   eapply(advance K(ren k p0)(ren k q0) _ _ _ _ _(rn k(rn f V))(rn k(rn f F))(rn k(rn f w))(rn k(rn f tab)) _ _ _ (rn k(rn f g))(rn k(rn f h))(ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ m0 bank0)).
   - pose proof(mv _ mp)as v;rewrite ArithmeticUniformStampObservers.models_ren in v;lift m0 v ArithmeticUniformStampObservers.models_ren.
   - pose proof(mv _ r)as v;rewrite ArithmeticLiftedPassStorage.ready_ren in v;lift m0 v ArithmeticLiftedPassStorage.ready_ren.
   - pose proof(mv _ M)as v;rewrite ArithmeticRankedRedexProgram.model_rename in v;lift m0 v ArithmeticRankedRedexProgram.model_rename.
   - pose proof(mv _ row)as v;rewrite ArithmeticRankedRedexProgram.fact_rename in v;lift m0 v ArithmeticRankedRedexProgram.fact_rename. }
 assert(walk:derives J(path p0(code(rn f n)(rn f t)(rn f l))(code(rn f m)(rn f u)(rn f a))))by(pose proof(mv _ reach)as z;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in z;exact z).
 pose(hit:=ArithmeticDevelopedPathInvariant.along J predicate p0(code(rn f n)(rn f t)(rn f l))Z(rn f n)(rn f t)(rn f l)(rn f m)(rn f u)(rn f a)
 ltac:(repeat split;unfold p0;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(mv _ bn)|exact(mv _ bt)|exact(mv _ bl)|exact(mv _ bm)|exact(mv _ bu)|exact(mv _ ba)])
 ltac:(repeat split;unfold p0;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(mv _ bn)|exact(mv _ bt)|exact(mv _ bl)|exact(mv _ bm)|exact(mv _ bu)|exact(mv _ ba)])walk ltac:(apply or_left,eq_reflexivity)stable).
 eapply or_elim;[exact hit| |].
 all:match goal with |-derives (?H::?K) _=>pose(tr:=fun D(v:derives G D)=>under K H _ (mv _ v));assert(non:derives (H::K)(Not(shape true(rn f u))))by(pose proof(tr _ neg)as z;unfold Not in z;cbn[rename_formula]in z;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in z;exact z);
 assert(pass0:derives (H::K)(ready p0 q0))by(lift tr r ArithmeticLiftedPassStorage.ready_ren);
 assert(e:derives (H::K)(edge p0(rn f m)(rn f u)(rn f a)(rn f y)(rn f b)))by(lift tr fired ArithmeticLiftedPassInvariant.graph_ren);
 assert(lam:derives (H::K)(shape true(rn f y)))by(lift tr yes ArithmeticFusedOccurrenceCopyHead.shape_ren)end.
 - pose(mark0:=original _ (rn f V)(rn f tab)(rn f n)(rn f t)(rn f l)(rn f m)(rn f u)(rn f a)(rn f g)(rn f h)(here _ _) ltac:(lift tr row ArithmeticRankedRedexProgram.fact_rename)).
   pose(eq:=fixed _ p0 q0(rn f V)(rn f F)(rn f w)(rn f tab)(rn f m)(rn f u)(rn f a)(rn f g)(rn f h)(rn f y)(rn f b)ltac:(lift tr M ArithmeticRankedRedexProgram.model_rename)pass0 e mark0).
   pose(cast:=eq_subst _ _ _(shape true(Var 0))(and_left _ _ _ eq));unfold inst in cast;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_sub in cast;exact(imp_elim _ _ _ non(cast lam)).
 - match goal with |-derives (?H::?K) _=>assert(bank1:bank(H::K)p0 R Z Y U T)by(destruct bank0;constructor;apply under;assumption)end.
   eapply imp_elim;[exact(ArithmeticDevelopedNormalClass.changed_head _ p0 q0 R Z Y U T(rn f m)(rn f u)(rn f a)(rn f y)(rn f b)bank1 pass0 e non lam)|apply here].
Qed.
End ArithmeticDevelopedZeroOriginPath.
Print Assumptions ArithmeticDevelopedZeroOriginPath.excludes.
