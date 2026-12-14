(** The body paid for by the original caller is the body used in the physical
    substitution and stamp copy. A lifted sweep of that body preserves both
    the term and its actual binder-child stamp at any insertion depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticFusedSymbolicZeroSweep
 ArithmeticFusedSymbolicZeroSweepSyntax ArithmeticOffsetGradeRecovery ArithmeticUniformStampObservers ArithmeticDevelopedOffsetInduction
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedSelectedQuerySource ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedSourcePolicy ArithmeticDevelopedTerminalContractum
 ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetContractum ArithmeticDevelopedPhysicalNormal ArithmeticDevelopedNormalClass
 ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticDevelopedOffsetLambda ArithmeticDevelopedOffsetLambdaPath
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedSignedNormal ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticNormalViews ArithmeticTermTowerBounds ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticDevelopedComponentChecker ArithmeticOccurrenceRouteAlternatives ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticDevelopedFiringDecrease ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation checker:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation price:=ArithmeticDevelopedSignedNormal.price. Local Abbreviation room:=ArithmeticDevelopedComponentChecker.price.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table.
Local Abbreviation cert:=ArithmeticDevelopedOffsetLambda.certified. Local Abbreviation ranked:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation mark:=ArithmeticRankedRedexCases.entry. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation same:=ArithmeticFusedSymbolicZeroSweepSyntax.same.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation query n t:=(invoke Scope[n;t]).
Local Abbreviation syntax_cost:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation normal_cost:=ArithmeticRawNormalRecoverySyntax.limit.
Local Abbreviation height:=ArithmeticTermTowerBounds.height.
Lemma query_heights:height(syntax_cost(query(Var 0)(Var 1)))<=552 /\ height(normal_cost(query(Var 0)(Var 1)))<=552.
Proof. vm_compute;split;lia. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma callee_price G M p m F L (dst:bounds G p m F L)(paid:derives G(room M(rank p))):derives G(price M m F).
Proof.
 destruct dst as [[bm bt] bl]. pose(env:=fun k=>match k with 0=>m|_=>F end).
 assert(fit:forall k,derives G(Le(env k)(rank p)))by(intros [|k];assumption).
 pose proof(ArithmeticTermTowerBounds.expression_bound(syntax_cost(query(Var 0)(Var 1)))G env(rank p)fit)as sc.
 pose proof(ArithmeticTermTowerBounds.expression_bound(normal_cost(query(Var 0)(Var 1)))G env(rank p)fit)as nc.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in sc.
 rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst in nc.
 apply and_intro;[eapply transitive;[exact sc|]|eapply transitive;[exact nc|]];
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,query_heights|exact(and_left _ _ _ paid)|
 apply ArithmeticTermTowerBounds.height_monotone,query_heights|exact(and_right _ _ _ paid)].
Qed.
Lemma body_normal G M m F A t (md:derives G(checker M))(parent:derives G(nf M m F))(head:derives G(Eq F(lam A t))):
 derives G(nf M(Succ m)t).
Proof.
 eapply and_right;eapply(ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ m A t(and_right _ _ _ md)).
 eapply ArithmeticFactTransport.transport;[|exact parent];repeat first[split|exact tt|apply eq_reflexivity|exact head].
Qed.

(** Invert the zero-cap row at the actual lambda. The projections from the
    term equality and the binder-stamp equality identify the same child. *)
Lemma fixed_row G w q m F L g h A t k i al bl level u a
 (md:derives G(ranked w))(row:derives G(mark w Zero m F L g h))
 (head:derives G(Eq F(lam A t)))(stamp:derives G(Eq L(bind k i al bl)))
 (tab:derives G(tables q))(step:derives G(seen q level t bl u a)):derives G(same t bl u a).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G w Zero m F L g h _ md row).
 intros J f ext v s fit ed en et el eg eh checks kids.
 pose proof(ext _ head)as hv;cbn[rename_formula]in hv;rewrite ArithmeticBinaryConstructors.binary_rename in hv.
 pose(shape:=transitivity _ _ _ _ et hv).
 destruct v as [[]|[]|[]];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact shape];discriminate].
 pose proof(ext _ stamp)as sv;cbn[rename_formula]in sv;unfold bind in sv;rewrite !ArithmeticCallSyntax.pair_rename in sv.
 pose(labels:=transitivity _ _ _ _ el sv).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape).
 pose(label:=ArithmeticPairDeductions.second _ _ _ _ _(ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 assert(child:derives J(mark(ren f w)Zero(Succ(rn f m))(rn f t)(rn f bl)(s 7)(s 9))).
 { eapply ArithmeticFactTransport.transport;[|exact(snd kids)];repeat first[split|exact tt|apply eq_reflexivity|exact ed|exact(successor _ _ _ en)|exact body|exact label]. }
 eapply(ArithmeticFusedSymbolicZeroSweep.fixed J(ren f w)(ren f q)(Succ(rn f m))(rn f t)(rn f bl)(s 7)(s 9)(rn f level)(rn f u)(rn f a));
 [exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext md)|exact child|
 unfold tables in tab|-*;lift ext tab ArithmeticLiftedPassProgram.model_ren|unfold seen in step|-*;lift ext step ArithmeticLiftedPassProgram.fact_ren].
Qed.

Lemma fixed_cert G w q m F L i j A t k al bl level u a(md:derives G(ranked w))(root:derives G(cert w m F L i j))
 (head:derives G(Eq F(lam A t)))(stamp:derives G(Eq L(bind k i al bl)))
 (tab:derives G(tables q))(step:derives G(seen q level t bl u a)):derives G(same t bl u a).
Proof.
 eapply(ArithmeticDevelopedNormalClass.open_normal G(w 0)(w 1)m F L _ (and_left _ _ _ root)).
 intros J f g h ext row.
 eapply(fixed_row J(ren f w)(ren f q)(rn f m)(rn f F)(rn f L)g h(rn f A)(rn f t)(rn f k)(rn f i)(rn f al)(rn f bl)(rn f level)(rn f u)(rn f a)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext md).
 - exact row.
 - pose proof(ext _ head)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof(ext _ stamp)as e;cbn[rename_formula]in e;unfold bind in e|-*;rewrite !ArithmeticCallSyntax.pair_rename in e;exact e.
 - unfold tables in tab|-*;lift ext tab ArithmeticLiftedPassProgram.model_ren.
 - unfold seen in step|-*;lift ext step ArithmeticLiftedPassProgram.fact_ren.
Qed.

Local Ltac move_head ext H:=let e:=fresh in pose proof(ext _ H)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
Local Ltac move_stamp ext H:=let e:=fresh in pose proof(ext _ H)as e;cbn[rename_formula]in e;unfold bind in e|-*;rewrite !ArithmeticCallSyntax.pair_rename in e;exact e.

Lemma fixed_path G p V Z R D n x l m F L i j q A t k al bl level u a
 (mp:derives G(models p))(md:derives G(ranked(table V Z R D)))
 (src:bounds G p n x l)(dst:bounds G p m F L)(route:derives G(path p(key n x l)(key m F L)))
 (root:derives G(cert(table V Z R D)n x l i j))(head:derives G(Eq F(lam A t)))(stamp:derives G(Eq L(bind k i al bl)))
 (tab:derives G(tables q))(step:derives G(seen q level t bl u a)):derives G(same t bl u a).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R1 Z1 Y U T ext bank.
 pose(p1:=ren f p). pose(w:=table(rn f V)(rn f Z)(rn f R)(rn f D)).
 assert(mp1:derives J(models p1))by(lift ext mp ArithmeticUniformStampObservers.models_ren).
 assert(md1:derives J(ranked w))by exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext md).
 pose proof(ext _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(ext _ root)as seed;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in seed.
 assert(r0:derives J(cert w(rn f n)(rn f x)(rn f l)(rn f i)(rn f j))).
 { erewrite <-ArithmeticDevelopedOffsetLambda.cert_ext;[exact seed|intro h;destruct h as [|[|[|h]]];reflexivity]. }
 pose(found:=ArithmeticDevelopedOffsetLambdaPath.along J p1(rn f V)(rn f Z)(rn f R)(rn f D)R1 Z1 Y U T
   (rn f n)(rn f x)(rn f l)(rn f m)(rn f F)(rn f L)(rn f i)(rn f j)bank mp1 md1
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)track r0).
 assert(hd:derives J(Eq(rn f F)(lam(rn f A)(rn f t))))by(move_head ext head).
 assert(lb:derives J(Eq(rn f L)(bind(rn f k)(rn f i)(rn f al)(rn f bl))))by(move_stamp ext stamp).
 assert(tq:derives J(tables(ren f q)))by(unfold tables in tab|-*;lift ext tab ArithmeticLiftedPassProgram.model_ren).
 assert(op:derives J(seen(ren f q)(rn f level)(rn f t)(rn f bl)(rn f u)(rn f a)))by(unfold seen in step|-*;lift ext step ArithmeticLiftedPassProgram.fact_ren).
 pose(md2:=ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ bank).
 eapply or_elim;[exact found| |].
 all: match goal with |-derives (cert ?observer _ _ _ _ _ :: _) _ => eapply(fixed_cert _ observer (ren f q)(rn f m)(rn f F)(rn f L)(rn f i)(rn f j)(rn f A)(rn f t)(rn f k)(rn f al)(rn f bl)(rn f level)(rn f u)(rn f a)) end;
 [apply under;first[exact md1|exact md2]|apply here|apply under;exact hd|apply under;exact lb|apply under;exact tq|apply under;exact op].
Qed.

(** The concrete run retains its original domain grade, argument substitution,
    and body stamp. The body sweep may use any registered lifted-pass table. *)
Theorem at_caller G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L M q arg argmark out label s
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E b c n y))
 (old:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E f x C o))
 (pick:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box w)c f))
 (head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (mp:derives G(models p))(src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(path p(key n uf l)(key m F L)))
 (target:derives G(checker M))(paid:derives G(room M(rank p)))
 (actual:derives G(run(fields q arg argmark(o 3))F L m out label s)):
 (derives G(nf M(Succ m)(s 3)) *
  (forall pass level u a,derives G(tables pass)->derives G(seen pass level(s 3)(s 6)u a)->derives G(same(s 3)(s 6)u a)))%type.
Proof.
 pose(hd:=and_left _ _ _ actual). pose(lb:=and_left _ _ _ (and_right _ _ _ actual)).
 split.
 - pose(parent:=ArithmeticDevelopedPhysicalNormal.after_offsets G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L M
     grant at0 old pick head fixT fixL mp src dst route target(callee_price G M p m F L dst paid)).
   exact(body_normal G M m F(s 2)(s 3)target parent hd).
 - intros pass level u a tab step.
   eapply(ArithmeticDevelopedTerminalContractum.observation G X Z P w Q U D V T oh th N E b c n y f x C o uf l _ grant at0 old pick head fixT fixL).
   intros K z W A R depth mv md row reading.
   pose proof(mv _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
   eapply(fixed_path K(ren z p)W A R depth(rn z n)(rn z uf)(rn z l)(rn z m)(rn z F)(rn z L)(rn z(o 3))(rn z(o 5))
      (ren z pass)(rn z(s 2))(rn z(s 3))(rn z(s 4))(rn z(s 5))(rn z(s 6))(rn z level)(rn z u)(rn z a)).
   + lift mv mp ArithmeticUniformStampObservers.models_ren.
   + exact md.
   + exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv src).
   + exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv dst).
   + exact track.
   + apply and_intro;[eapply ArithmeticDevelopedNormalClass.pack;exact row|exact reading].
   + move_head mv hd.
   + move_stamp mv lb.
   + unfold tables in tab|-*;lift mv tab ArithmeticLiftedPassProgram.model_ren.
   + unfold seen in step|-*;lift mv step ArithmeticLiftedPassProgram.fact_ren.
Qed.
(** Open the registered substitution itself, keeping its bounded run and
    identifying its binder stamp with the original selected operand's stamp. *)
Definition observed G M q m F L arg b out label source_label i result:=forall J z s,
 ArithmeticSourceModelWitnesses.extends G J z->(forall k,k<7->derives J(Le(s k)(rn z(q 0))))->
 derives J(run(fields(ren z q)(rn z arg)(rn z b)(rn z i))(rn z F)(rn z L)(rn z m)(rn z out)(rn z label)s)->
 derives J(Eq(rn z source_label)(bind(s 4)(rn z i)(s 5)(s 6)))->
 derives J(nf(rename_parameters z M)(Succ(rn z m))(s 3))->
 (forall pass level u a,derives J(tables pass)->derives J(seen pass level(s 3)(s 6)u a)->derives J(same(s 3)(s 6)u a))->
 derives J(rename_formula z result).
Theorem at_contractum G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L M q arg argmark out label result
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E b c n y))
 (old:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E f x C o))
 (pick:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box w)c f))
 (head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (mp:derives G(models p))(src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(path p(key n uf l)(key m F L)))
 (target:derives G(checker M))(paid:derives G(room M(rank p)))
 (actual:derives G(ArithmeticDevelopedSelectedContractum.contractum q m F arg L argmark out label(o 3)))
 (go:observed G M q m F L arg argmark out label(w 6)(o 3)result):derives G result.
Proof.
 pose(same_source:=transitivity _ _ _ _ (ArithmeticDevelopedOffsetInduction.same_label G p n uf l m F L src dst route)fixL).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticDevelopedSelectedContractum.language G true(fields q arg argmark(o 3))F L m out label);[exact actual|].
 intros J z s ext fit row.
 pose proof(ext _ route)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(ext _ paid)as paid1;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in paid1.
 pose(result0:=at_caller J(ArithmeticSelectedStampWitness.ren z X)(rn z Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters z P)(ren z w)
   (rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)(rn z N)(rn z E)(rn z b)(rn z c)(rn z n)(rn z y)
   (rn z f)(rn z x)(rn z C)(ren z o)(rn z uf)(rn z l)(ren z p)(rn z m)(rn z F)(rn z L)(rename_parameters z M)
   (ren z q)(rn z arg)(rn z argmark)(rn z out)(rn z label)s
   ltac:(lift ext grant ArithmeticDevelopedFiringDecrease.facts_ren)ltac:(lift ext at0 ArithmeticFusedSelectedIndexedPosition.anchor_ren)
   ltac:(lift ext old ArithmeticOriginalApplicationOccurrences.origin_ren)ltac:(lift ext pick ArithmeticFusedOccurrenceCopyChoice.picked_ren)
   ltac:(lift ext head ArithmeticFusedOccurrenceCopyHead.shape_ren)(ext _ fixT)(ext _ fixL)ltac:(lift ext mp ArithmeticUniformStampObservers.models_ren)
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)
   track ltac:(lift ext target ArithmeticTypedSourceTransfer.models_rename)paid1 row).
 eapply(go J z s ext fit row);[eapply transitivity;[apply symmetry;exact(ext _ same_source)|exact(and_left _ _ _ (and_right _ _ _ row))]|
 exact(fst result0)|exact(snd result0)].
Qed.
End ArithmeticDevelopedPhysicalBody.
Print Assumptions ArithmeticDevelopedPhysicalBody.at_caller.
Print Assumptions ArithmeticDevelopedPhysicalBody.at_contractum.
