(** Locate the changing function of a registered caller from the caller's own
    entry and its physical parent. The endpoint of each original-child offset
    history is an INPUT of the earlier beta's decorated pass. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedFiringDecrease ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticOriginalApplicationOccurrences ArithmeticSourceModelWitnesses
 ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticUniformStampObservers ArithmeticUniformSweepBetaSource ArithmeticLiftedPassEdges ArithmeticLiftedPassProgram
 ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticDevelopedEnclosingCalleeEdge
 ArithmeticFusedSelectedIndexedQuery ArithmeticFactTransport ArithmeticDevelopedPrefixedSpineFrame.
Module ArithmeticDevelopedEnclosingCallerLink.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation arity:=ArithmeticLiftedPassProgram.arity.

(** The two histories and the physical pass refer to exactly the same slots. *)
Definition children G X Z P w (a p:fs) f x W n (v:fs) goal:=
 forall J h o uf ux lf lx,ext G J h->
 derives J(orig(rx h X)(rn h(a 0))(rn h(a 1))(rn h f)(rn h x)(rn h W)o)->
 derives J(reg(rx h X)(rn h Z)(rp h P)(rr h w)(rr h a)(rn h f)(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11))->
 derives J(reg(rx h X)(rn h Z)(rp h P)(rr h w)(rr h a)(rn h x)(o 12)ux lx(o 0)(o 3)(o 13))->
 track J(rr h p)(rn h(a 4))uf lf(rn h n)(rn h(v 1))(rn h(v 3))->
 track J(rr h p)(rn h(a 4))ux lx(rn h n)(rn h(v 2))(rn h(v 4))->
 derives J(rename_formula h goal).

Definition placed G X Z P w a p (q:fs) f x W n t l A B mu goal:=
 forall J h v,ext G J h->
 (forall i,i<arity beta->derives J(Le(v i)(rn h(q 0))))->
 derives J(Eq(v 0)(rn h n))->derives J(Eq(app(v 1)(v 2))(rn h t))->
 derives J(Eq(tag(v 5)(v 3)(v 4))(rn h l))->
 derives J(Eq(v 12)(lam(rn h A)(rn h B)))->derives J(Eq(v 13)(rn h mu))->
 derives J(obs(rr h q)beta v)->
 children J(rx h X)(rn h Z)(rp h P)(rr h w)(rr h a)(rr h p)(rn h f)(rn h x)(rn h W)(rn h n)v(rename_formula h goal).

Local Lemma locate G X Z P w I U D V C oh th (a p q:fs) f x W l u m g h n t b A B mu goal
 (auth:derives G(grant X Z P w I U D V C oh th))(bank:derives G(models p))
 (node:derives G(reg X Z P w a(app f x)l u m W g h))(past:track G p(a 4)u m n t b)
 (table:derives G(tables q))(pass:derives G(seen q n t b(lam A B)mu))
 (go:placed G X Z P w a p q f x W n t b A B mu goal):derives G goal.
Proof.
 pose(ap:=ArithmeticDevelopedPhysicalApplicationOrigin.visible_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ auth node bank past).
 eapply(ArithmeticLiftedPassCases.invert_bounded G q n t b(lam A B)mu goal table pass).
 intros J z move kind v fits dep et el eu ea real;rewrite ArithmeticBinaryConstructors.binary_rename in eu.
 destruct kind as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eu];discriminate].
 - pose proof(move _ ap)as visible;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in visible.
   eapply(ArithmeticDevelopedRegisteredLeaf.split_head J false(rn z t)_ visible).
   intros K j y s up isapp;apply false_elim.
   pose proof(up _ et)as binder;cbn[rename_formula]in binder;change(derives K(Eq(rn j(lam(v 1)(v 2)))(rn j(rn z t))))in binder.
   rewrite ArithmeticBinaryConstructors.binary_rename in binder.
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact(transitivity _ _ _ _ binder isapp)];discriminate.
 - pose proof(move _ auth)as access;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in access.
   pose proof(move _ node)as entry;unfold reg in entry;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,ArithmeticBinaryConstructors.binary_rename in entry.
   pose proof(move _ bank)as bank1;rewrite ArithmeticUniformStampObservers.models_ren in bank1.
   destruct(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move past)as [[start [[bn bt]bl]]route].
   pose(equal:=ArithmeticDevelopedPhysicalApplicationOrigin.key_equal _ (rn z n) _ _ _ _ (symmetry _ _ _ et)(symmetry _ _ _ el)).
   pose(full:=ArithmeticDevelopedPhysicalApplicationOrigin.change_end _ _ _ _ _ equal route).
   pose(stop:=(bn,left_equality _ _ _ _ (symmetry _ _ _ et)bt,left_equality _ _ _ _ (symmetry _ _ _ el)bl)).
   eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered J(rx z X)(rn z Z)(rp z P)(rr z w)
    (rn z I)(rn z U)(rn z D)(rn z V)(rn z C)(rn z oh)(rn z th)(rr z a)(rn z f)(rn z x)(rn z W)
    (rn z l)(rn z u)(rn z m)(rn z g)(rn z h)(rr z p)(rn z n)(v 1)(v 2)(v 5)(v 3)(v 4)_ access entry bank1 start stop full).
   exact(go J z v move fits dep et el eu ea real).
Qed.

Theorem at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol
 f x y W label raw old g h goal
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol)
 (n:=s 1)(ad:=addr n a)
 (node:derives G(reg X Z P w ad(app(app f x)y)label raw old W g h))
 (past:track G p(ad 4)raw old n(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s))
 (go:forall J z o uf ux bl br,ext G J z->
  derives J(orig(rx z X)(rn z(ad 0))(rn z(ad 1))(app(rn z f)(rn z x))(rn z y)(rn z W)o)->
  derives J(reg(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(app(rn z f)(rn z x))(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))->
  derives J(reg(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rn z y)(o 12)ux br(o 0)(o 3)(o 13))->
  track J(rr z p)(rn z(ad 4))uf bl(rn z n)(rn z(s 2))(rn z(s 4))->
  track J(rr z p)(rn z(ad 4))ux br(rn z n)(rn z(s 3))(rn z(s 5))->
  placed J(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rr z p)(rr z(grid p))
   (rn z f)(rn z x)(pi(o 0)(o 1))(rn z n)(rn z(s 2))(rn z(s 4))(rn z(r 2))(rn z(r 3))(rn z(r 4))(rename_formula z goal)):
 derives G goal.
Proof.
 pose(parent:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.frame parent)).
 pose(pass:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.sons parent))).
 assert(table:derives G(tables(grid p)))by(field(ArithmeticDevelopedEnclosingCalleeEdge.observers _ parent)).
 destruct event as [[auth rest1 rest2 rest3 money paid place my]lv cash ih st es rec fr align cert post lhs rhs].
 destruct past as [[start stop]route].
 eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered G X Z P w I U D V C oh th ad(app f x)y W label raw old g h p n(s 2)(s 3)(s 10)(s 4)(s 5)_ auth node bank start stop route).
 intros J z o uf ux bl br more outer left right lt rt;rewrite ArithmeticBinaryConstructors.binary_rename in left,outer.
 pose proof(more _ auth)as access;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in access.
 pose proof(more _ bank)as bank1;rewrite ArithmeticUniformStampObservers.models_ren in bank1.
 pose proof(more _ table)as table1;unfold tables in table1;rewrite ArithmeticLiftedPassProgram.model_ren in table1.
 assert(edge:derives G(seen(grid p)n(s 2)(s 4)(lam(r 2)(r 3))(r 4)))by exact pass.
 pose proof(more _ edge)as leftpass;unfold seen in leftpass;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in leftpass.
 eapply(locate J(rx z X)(rn z Z)(rp z P)(rr z w)(rn z I)(rn z U)(rn z D)(rn z V)(rn z C)(rn z oh)(rn z th)
  (rr z ad)(rr z p)(rr z(grid p))(rn z f)(rn z x)(pi(o 0)(o 1))(o 10)uf bl(o 9)(o 11)(rn z n)(rn z(s 2))(rn z(s 4))
  (rn z(r 2))(rn z(r 3))(rn z(r 4))_ access bank1 left lt table1 leftpass).
 exact(go J z o uf ux bl br more outer left right lt rt).
Qed.
End ArithmeticDevelopedEnclosingCallerLink.
Print Assumptions ArithmeticDevelopedEnclosingCallerLink.at_caller.
