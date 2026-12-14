(** Both original children at the same physical call. A subsequent beta
    may depend on either child's sweep, so the two entries share a single
    frame and the term and stamp equations for the actual copy. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticSelectedStampViews ArithmeticSelectedStampStorage
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedApplication ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedPath ArithmeticFusedZeroHead
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticDevelopedOperandAncestry ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringDecrease
 ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPath ArithmeticRankedRedexProgram
 ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticRankedOccurrenceInduction ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticTreeDeductions
 ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticUniformStampObservers ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedBinderPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedPrefixParameters.
Module ArithmeticDevelopedRegisteredChildren.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rn:=rename_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation fs:=(nat->term). Local Abbreviation contents:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation visited:=ArithmeticDevelopedOperandAncestry.visit. Local Abbreviation route:=ArithmeticDevelopedOperandAncestry.for_source.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation frame:=ArithmeticFusedOccurrenceCopySpineFrame.frame. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition entry X Z P w (s:fs):=contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5).
Lemma both G X Z P w Q U D V T oh th s f x C o uf ux bl br
 (authorized:derives G(grant X Z P w Q U D V T oh th))
 (anchor:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (path:derives G(visited(route X w(s 2))(s 1)(app f x)(label o)))
 (chosen:derives G(sel(obs X)(ArithmeticSelectedStampWitness.selections X)(s 0)(s 3)(app f x)(label o)(w 7)))
 (fr:frame G X Z(s 0)(s 1)(box w)(s 3)(s 5)(w 6)f x C o uf ux bl br):
 derives G(And(entry X Z P w s f(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))
              (entry X Z P w s x(o 12)ux br(o 0)(o 3)(o 13))).
Proof.
 destruct fr as [original fn arg left0 right0 parent joined].
 apply and_intro;[|exact(ArithmeticDevelopedOperandAncestry.right_operand G X Z P w Q U D V T oh th _ _ _ _ _ _ f x C o ux br authorized anchor original path chosen arg right0)].
 pose(actual:=ArithmeticDevelopedOperandAncestry.child G(route X w(s 2))(s 1)f x(o 5)(o 10)(o 12)false path
   (ArithmeticDevelopedOperandAncestry.from_grant _ _ _ _ _ _ _ _ _ _ _ _ (s 2)authorized)).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by get authorized.
 pose(picked:=ArithmeticSelectedStampViews.application G(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticSelectedStampWitness.selections X)
   (ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))(s 0)(s 3)f x(o 10)(o 12)(o 5)(w 7)
   (and_left _ _ _ (and_right _ _ _ models))chosen).
 pose(head:=and_left _ _ _ original);pose(mark0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ original))))).
 apply and_intro;[apply and_intro;[exact(and_right _ _ _ actual)|apply and_intro;[exact anchor|apply and_intro;[exact(and_left _ _ _ picked)|exact left0]]]|].
 apply and_intro;[exact fn|apply and_intro;[get head|apply and_intro]].
 - exact(ArithmeticFusedZeroHead.first G(obs X)ArithmeticBinaryConstructors.AppNode(s 0)f x ltac:(get authorized)(and_left _ _ _ head)).
 - exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ mark0))).
Qed.
Theorem at_source G X Z P w Q U D V T oh th (s:fs) f x C l raw mark g h A
 (authorized:derives G(grant X Z P w Q U D V T oh th))
 (parent:derives G(entry X Z P w s(app f x)l raw mark C g h))
 (go:forall J z o uf ux bl br,mv G J z->
  derives J(Eq(rn z raw)(app uf ux))->derives J(Eq(rn z mark)(tag(o 5)bl br))->
  derives J(origin(rx z X)(rn z(s 0))(rn z(s 1))(rn z f)(rn z x)(rn z C)o)->
  derives J(And(entry(rx z X)(rn z Z)(rp z P)(rr z w)(rr z s)(rn z f)(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))
               (entry(rx z X)(rn z Z)(rp z P)(rr z w)(rr z s)(rn z x)(o 12)ux br(o 0)(o 3)(o 13)))->
  derives J(rename_formula z A)):derives G A.
Proof.
 pose(occ:=and_left _ _ _ parent);pose(position:=and_right _ _ _ occ);pose(source:=and_right _ _ _ parent).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by get authorized.
 eapply(ArithmeticFusedOccurrenceCopySpineFrame.read G X Z(s 0)(s 1)(box w)(s 3)(s 5)(w 6)f x C l raw mark A);
 [get authorized|get models|exact(and_left _ _ _ source)|exact(and_right _ _ _ (and_right _ _ _ position))|].
 intros J z o uf ux bl br more label0 raw0 mark0 fr.
 pose proof(more _ authorized)as auth;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth.
 pose proof(more _ parent)as old;unfold entry in old;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,ArithmeticBinaryConstructors.binary_rename in old.
 pose(old_occ:=and_left _ _ _ old);pose(pos:=and_right _ _ _ old_occ);pose(old_sel:=and_left _ _ _ (and_right _ _ _ pos)).
 pose(Y:=rx z X);pose(w1:=rr z w);pose(s1:=rr z s).
 assert(chosen:derives J(sel(obs Y)(ArithmeticSelectedStampWitness.selections Y)(s1 0)(s1 3)(app(rn z f)(rn z x))(label o)(w1 7))).
 { unfold sel;eapply ArithmeticFactTransport.transport;[|exact old_sel];repeat first[split|apply eq_reflexivity|exact label0|exact tt]. }
 assert(path:derives J(visited(route Y w1(s1 2))(s1 1)(app(rn z f)(rn z x))(label o))).
 { pose(cap0:=ArithmeticFusedSelectedIndexedPath.pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))).
   apply and_intro.
   - apply and_intro;[get cap0|apply and_intro;[get cap0|apply and_intro;[get cap0|]]].
     eapply ArithmeticOrderDeductions.left_equality;[exact label0|get cap0].
   - unfold ArithmeticFusedSelectedPath.reached;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old_occ)];repeat first[split|apply eq_reflexivity|exact label0|exact tt]. }
 eapply(go J z o uf ux bl br more raw0 mark0).
 - exact(ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr).
 - exact(both J Y(rn z Z)(rp z P)w1(rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)s1(rn z f)(rn z x)(rn z C)o uf ux bl br auth
    (and_left _ _ _ pos)path chosen fr).
Qed.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation lam:=(binary TLam).
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation data:=ArithmeticLiftedPassCases.observations.
(** In the beta case both sweeps precede substitution. The operator can
    itself be an application which only becomes a lambda in this sweep. *)
Theorem beta_children G q n uf ux k bl br A B l H
 (table:derives G(tabs q))(edge:derives G(seen q n(app uf ux)(tag k bl br)(lam A B)l))
 (go:forall J z v,mv G J z->(forall i,i<ArithmeticLiftedPassProgram.arity beta->derives J(Le(v i)(rn z(q 0))))->
  derives J(Eq(v 12)(lam(rn z A)(rn z B)))->derives J(Eq(v 13)(rn z l))->
  derives J(seen(rr z q)(rn z n)(rn z uf)(rn z bl)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))->
  derives J(seen(rr z q)(rn z n)(rn z ux)(rn z br)(v 8)(v 10))->
  derives J(And(ArithmeticLiftedPassConstructors.actual_copy(rr z q)v)(ArithmeticLiftedPassConstructors.beta_op(rr z q)v))->
  derives J(rename_formula z H)):derives G H.
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G q n(app uf ux)(tag k bl br)(lam A B)l H table edge).
 intros J z more kind v fits en et el eu ea obs0;rewrite ArithmeticBinaryConstructors.binary_rename in et,eu.
 destruct kind as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 - apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eu];discriminate.
 - unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
   pose(ef:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);pose(ex:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et).
   pose(parts:=ArithmeticPairDeductions.second _ _ _ _ _ el);pose(left0:=ArithmeticPairDeductions.first _ _ _ _ _ parts);pose(right0:=ArithmeticPairDeductions.second _ _ _ _ _ parts).
   eapply(go J z v more fits eu ea);[| |exact(and_right _ _ _ (and_right _ _ _ obs0))].
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ obs0)];repeat first[split|apply eq_reflexivity|assumption|exact tt].
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ obs0))];repeat first[split|apply eq_reflexivity|assumption|exact tt].
Qed.
Definition track G p n t l m u a:=(bounds G p n t l * bounds G p m u a * derives G(path p(key n t l)(key m u a)))%type.
Lemma track_ren G p n t l m u a J z (more:mv G J z)(r:track G p n t l m u a):
 track J(rr z p)(rn z n)(rn z t)(rn z l)(rn z m)(rn z u)(rn z a).
Proof. destruct r as [[first last]past];split;[split;apply ArithmeticDevelopedOffsetContractum.move_bounds with(G:=G);assumption|].
 pose proof(more _ past)as h;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in h;exact h. Qed.
Lemma track_source G p n t l m v a u b (et:derives G(Eq t u))(el:derives G(Eq l b))(r:track G p n t l m v a):track G p n u b m v a.
Proof.
 destruct r as [[[[bn bt]bl]stop]past];repeat split;[exact bn|eapply ArithmeticOrderDeductions.left_equality;[exact et|exact bt]|eapply ArithmeticOrderDeductions.left_equality;[exact el|exact bl]|exact(fst(fst stop))|exact(snd(fst stop))|exact(snd stop)|].
 eapply ArithmeticDevelopedBinderPrefix.change_source;[|exact past];unfold key;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 apply ArithmeticCallCongruence.pair_equal;apply symmetry;assumption.
Qed.
Definition read_children G q p n uf ux bl br m A B final H:=forall J z F V L R v,mv G J z->
 track J(rr z p)(rn z n)(rn z uf)(rn z bl)(rn z m)F L->
 track J(rr z p)(rn z n)(rn z ux)(rn z br)(rn z m)V R->
 (forall i,i<ArithmeticLiftedPassProgram.arity beta->derives J(Le(v i)(rn z(q 0))))->
 derives J(Eq(v 12)(lam(rn z A)(rn z B)))->derives J(Eq(v 13)(rn z final))->
 derives J(seen(rr z q)(rn z m)F L(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))->
 derives J(seen(rr z q)(rn z m)V R(v 8)(v 10))->
 derives J(And(ArithmeticLiftedPassConstructors.actual_copy(rr z q)v)(ArithmeticLiftedPassConstructors.beta_op(rr z q)v))->
 derives J(rename_formula z H).
Lemma after_offsets G p q n uf ux k bl br m t l A B final H
 (reg:derives G(models p))(table:derives G(tabs q))(r:track G p n(app uf ux)(tag k bl br)m t l)
 (op:derives G(seen q m t l(lam A B)final))(go:read_children G q p n uf ux bl br m A B final H):derives G H.
Proof.
 destruct r as [[start stop]past].
 eapply(ArithmeticDevelopedPrefixSweep.both_children G p q n uf ux k bl br m t l m(lam A B)final H reg start stop past op).
 intros K g s more fl fr xl xr left0 right0 physical;rewrite ArithmeticBinaryConstructors.binary_rename in physical.
 eapply(beta_children K(rr g q)(rn g m)(s 0)(s 1)(s 2)(s 3)(s 4)(rn g A)(rn g B)(rn g final)(rename_formula g H)
   ltac:(unfold tabs in table|-*;lift more table ArithmeticLiftedPassProgram.model_ren) physical).
 intros J z v ext fits et el actF actX ret;pose(h:=fun i=>z(g i)).
 pose(mv2:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more ext).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 specialize(go J h(rn z(s 0))(rn z(s 1))(rn z(s 3))(rn z(s 4))v mv2).
 assert(reassoc:forall a b c d w y,track J(rr z(rr g p))(rn z(rn g a))(rn z(rn g b))(rn z(rn g c))(rn z(rn g d))w y->
   track J(rr h p)(rn h a)(rn h b)(rn h c)(rn h d)w y).
 { intros a b c d w y re;repeat rewrite rename_term_comp in re.
   assert(same:ArithmeticDevelopedPrefixParameters.agree(rr z(rr g p))(rr h p))by(intros j _;apply rename_term_comp).
   destruct re as [[first last]past0].
   rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ same)in first.
   rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ same)in last.
   rewrite(ArithmeticDevelopedPrefixParameters.path_eq _ _ _ _ same)in past0.
   exact(first,last,past0). }
 eapply go.
 - apply reassoc;exact(track_ren K(rr g p)(rn g n)(rn g uf)(rn g bl)(rn g m)(s 0)(s 3)J z ext(fl,fr,left0)).
 - apply reassoc;exact(track_ren K(rr g p)(rn g n)(rn g ux)(rn g br)(rn g m)(s 1)(s 4)J z ext(xl,xr,right0)).
 - intros i sm;pose proof(fits i sm)as b0;change(derives J(Le(v i)(rn z(rn g(q 0)))))in b0;rewrite rename_term_comp in b0;exact b0.
 - rewrite !rename_term_comp in et;exact et.
 - rewrite rename_term_comp in el;exact el.
 - unfold seen,rr in actF|-*;rewrite !rename_term_comp in actF;exact actF.
 - unfold seen,rr in actX|-*;rewrite !rename_term_comp in actX;exact actX.
 - unfold ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op,rr in ret|-*;rewrite !rename_term_comp in ret;exact ret.
Qed.
(** A callback receives both typed sources before the physical pass is
    opened, so its induction hypotheses can be used on the two actual
    child transitions in the resulting context. *)
Theorem at_firing G X Z P w Q U D V T oh th s f x C l raw mark g h p q m t a A B final H
 (authorized:derives G(grant X Z P w Q U D V T oh th))(parent:derives G(entry X Z P w s(app f x)l raw mark C g h))
 (reg:derives G(models p))(table:derives G(tabs q))(r:track G p(s 4)raw mark m t a)(op:derives G(seen q m t a(lam A B)final))
 (go:forall J z o uf ux bl br,mv G J z->derives J(origin(rx z X)(rn z(s 0))(rn z(s 1))(rn z f)(rn z x)(rn z C)o)->
  derives J(And(entry(rx z X)(rn z Z)(rp z P)(rr z w)(rr z s)(rn z f)(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))
               (entry(rx z X)(rn z Z)(rp z P)(rr z w)(rr z s)(rn z x)(o 12)ux br(o 0)(o 3)(o 13)))->
  read_children J(rr z q)(rr z p)(rn z(s 4))uf ux bl br(rn z m)(rn z A)(rn z B)(rn z final)(rename_formula z H)):derives G H.
Proof.
 eapply(at_source G X Z P w Q U D V T oh th s f x C l raw mark g h H authorized parent).
 intros J z o uf ux bl br more raw0 mark0 orig entries.
 eapply(after_offsets J(rr z p)(rr z q)(rn z(s 4))uf ux(o 5)bl br(rn z m)(rn z t)(rn z a)(rn z A)(rn z B)(rn z final)(rename_formula z H));
 [lift more reg ArithmeticUniformStampObservers.models_ren|unfold tabs in table|-*;lift more table ArithmeticLiftedPassProgram.model_ren|
 exact(track_source _ _ _ _ _ _ _ _ _ _ raw0 mark0(track_ren _ _ _ _ _ _ _ _ _ _ more r))| |exact(go J z o uf ux bl br more orig entries)].
 pose proof(more _ op)as pass0;unfold seen in pass0;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in pass0;exact pass0.
Qed.
End ArithmeticDevelopedRegisteredChildren.
Print Assumptions ArithmeticDevelopedRegisteredChildren.at_source.
Print Assumptions ArithmeticDevelopedRegisteredChildren.after_offsets.
Print Assumptions ArithmeticDevelopedRegisteredChildren.at_firing.
