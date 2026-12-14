(** At a physical application the original registration and its offset path
    determine both registered children and their paths to these exact inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticRankedRedexProgram
 ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetSpine ArithmeticDevelopedOffsetChildren
 ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedPrefixSweep ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedOffsetContractum ArithmeticDevelopedSourcePolicy
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticUniformStampObservers ArithmeticOriginalApplicationOccurrences ArithmeticSourceModelWitnesses
 ArithmeticDevelopedFiringDecrease ArithmeticDevelopedRegisteredSubject ArithmeticDevelopedRegisteredLeaf ArithmeticFusedOccurrenceCopyHead ArithmeticFusedSelectedIndexedQuery ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalApplicationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation pi:=(binary TPi).
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Definition key_equal := ArithmeticDevelopedRegisteredSubject.key_equal.
Lemma change_end G p x y z (eq:derives G(Eq y z))(old:derives G(path p x y)):derives G(path p x z).
Proof.
 pose(cast:=eq_subst G y z(path(ren S p)(shift_term x)(Var 0))eq).
 unfold inst in cast;rewrite !ArithmeticDevelopedOffsetPrefix.path_sub,!instantiate_shift_term in cast.
 match type of cast with derives _ (path ?p0 _ _) -> derives _ (path ?p1 _ _) =>
 rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p0 p _ _ (fun i=>instantiate_shift_term _ _)),
 (ArithmeticDevelopedOffsetPrefix.path_ext p1 p _ _ (fun i=>instantiate_shift_term _ _))in cast end.
 exact(cast old).
Qed.
Lemma paths G p i f x g l b n F V j L B (bank:derives G(models p))
 (from:bd G p i(app f x)(tag g l b))(to:bd G p n(app F V)(tag j L B))
 (trace:derives G(path p(key i(app f x)(tag g l b))(key n(app F V)(tag j L B)))):
 derives G(And(path p(key i f l)(key n F L))(path p(key i x b)(key n V B))).
Proof.
 pose(kids:=ArithmeticDevelopedOffsetSpine.project G p i f x g l b n(app F V)(tag j L B)bank from to trace).
 eapply(ArithmeticDevelopedOffsetChildren.open_children G p(key i f l)(key i x b)n(app F V)(tag j L B)_ kids).
 intros J h s more parts;cbn[rename_formula];rewrite !ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren.
 pose proof(and_left _ _ _ parts)as et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 pose proof(and_left _ _ _ (and_right _ _ _ parts))as el;unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 pose(marks:=ArithmeticPairDeductions.second _ _ _ _ _ el).
 pose proof(and_right _ _ _ (and_right _ _ _ parts))as lines;rewrite !ArithmeticFusedOccurrenceCopyTree.key_ren in lines.
 apply and_intro.
 - eapply change_end;[apply key_equal;apply symmetry;[exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et)|exact(ArithmeticPairDeductions.first _ _ _ _ _ marks)]|exact(and_left _ _ _ lines)].
 - eapply change_end;[apply key_equal;apply symmetry;[exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et)|exact(ArithmeticPairDeductions.second _ _ _ _ _ marks)]|exact(and_right _ _ _ lines)].
Qed.
Theorem registered_grade G X Z P w Q U D V T oh th (s:fs) f x W l u a g h p n F V0 j L B H
 (auth:derives G(grant X Z P w Q U D V T oh th))(source:derives G(reg X Z P w s(app f x)l u a W g h))
 (bank:derives G(models p))(from:bd G p(s 4)u a)(to:bd G p n(app F V0)(tag j L B))
 (trace:derives G(path p(key(s 4)u a)(key n(app F V0)(tag j L B))))
 (go:forall J z o uf ux bl br,ext G J z->derives J(Eq(rn z j)(o 5))->
 derives J(orig(rx z X)(rn z(s 0))(rn z(s 1))(rn z f)(rn z x)(rn z W)o)->
 derives J(reg(rx z X)(rn z Z)(rp z P)(ren z w)(ren z s)(rn z f)(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))->
 derives J(reg(rx z X)(rn z Z)(rp z P)(ren z w)(ren z s)(rn z x)(o 12)ux br(o 0)(o 3)(o 13))->
 track J(ren z p)(rn z(s 4))uf bl(rn z n)(rn z F)(rn z L)->
 track J(ren z p)(rn z(s 4))ux br(rn z n)(rn z V0)(rn z B)->derives J(rename_formula z H)):
 derives G H.
Proof.
 eapply(ArithmeticDevelopedRegisteredChildren.at_source G X Z P w Q U D V T oh th s f x W l u a g h H auth source).
 intros J z o uf ux bl br more et el origin kids.
 pose(prior:=ArithmeticDevelopedRegisteredChildren.track_ren G p(s 4)u a n(app F V0)(tag j L B)J z more(pair(pair from to)trace)).
 pose proof(ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ et el prior)as history.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in history.
 destruct history as [[left right]run].
 pose proof(more _ bank)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 pose(both:=paths _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp left right run).
 pose(fee:=ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ left right run).
 pose(root:=ArithmeticPairDeductions.first _ _ _ _ _ fee).
 eapply(go J z o uf ux bl br more root origin(and_left _ _ _ kids)(and_right _ _ _ kids));split;[split| |split|].
 - exact(ArithmeticDevelopedPrefixSweep.left_bounds _ _ _ _ _ _ _ _ left).
 - exact(ArithmeticDevelopedPrefixSweep.left_bounds _ _ _ _ _ _ _ _ right).
 - exact(and_left _ _ _ both).
 - exact(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ left).
 - exact(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ right).
 - exact(and_right _ _ _ both).
Qed.
Theorem registered G X Z P w Q U D V T oh th (s:fs) f x W l u a g h p n F V0 j L B H
 (auth:derives G(grant X Z P w Q U D V T oh th))(source:derives G(reg X Z P w s(app f x)l u a W g h))
 (bank:derives G(models p))(from:bd G p(s 4)u a)(to:bd G p n(app F V0)(tag j L B))
 (trace:derives G(path p(key(s 4)u a)(key n(app F V0)(tag j L B))))
 (go:forall J z o uf ux bl br,ext G J z->
 derives J(orig(rx z X)(rn z(s 0))(rn z(s 1))(rn z f)(rn z x)(rn z W)o)->
 derives J(reg(rx z X)(rn z Z)(rp z P)(ren z w)(ren z s)(rn z f)(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))->
 derives J(reg(rx z X)(rn z Z)(rp z P)(ren z w)(ren z s)(rn z x)(o 12)ux br(o 0)(o 3)(o 13))->
 track J(ren z p)(rn z(s 4))uf bl(rn z n)(rn z F)(rn z L)->
 track J(ren z p)(rn z(s 4))ux br(rn z n)(rn z V0)(rn z B)->derives J(rename_formula z H)):
 derives G H.
Proof.
 eapply(registered_grade G X Z P w Q U D V T oh th s f x W l u a g h p n F V0 j L B H auth source bank from to trace).
 intros J z o uf ux bl br more _;exact(go J z o uf ux bl br more).
Qed.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Definition reg_inst := ArithmeticDevelopedRegisteredSubject.reg_inst.
Definition subject_at := ArithmeticDevelopedRegisteredSubject.subject_at.
Lemma visible_app G X Z P w Q U D V T oh th (s:fs) f x W l u a g h p n F L
 (auth:derives G(grant X Z P w Q U D V T oh th))(source:derives G(reg X Z P w s(app f x)l u a W g h))
 (bank:derives G(models p))(where0:track G p(s 4)u a n F L):derives G(shape false F).
Proof.
 eapply(ArithmeticDevelopedRegisteredChildren.at_source G X Z P w Q U D V T oh th s f x W l u a g h _ auth source).
 intros J z o uf ux bl br more et el origin kids;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose(prior:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more where0).
 destruct(ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ et el prior)as [[first last]trace].
 pose proof(more _ bank)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 pose(points:=ArithmeticDevelopedOffsetSpine.project _ _ _ _ _ _ _ _ _ _ _ md first last trace).
 eapply(ArithmeticDevelopedOffsetChildren.open_children _ _ _ _ _ _ _ _ points);intros I j a0 up fs0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 exact(ArithmeticFusedOccurrenceCopyHead.shape_at _ false _ _ _ (and_left _ _ _ fs0)).
Qed.
Theorem original_leaf G X Z P w Q U D V T oh th (s:fs) t W l u a g h p n F L
 (auth:derives G(grant X Z P w Q U D V T oh th))(source:derives G(reg X Z P w s t l u a W g h))
 (bank:derives G(models p))(where0:track G p(s 4)u a n F L)(leaf:derives G(Not(shape false F))):derives G(Not(shape false t)).
Proof.
 apply imp_intro;eapply(ArithmeticDevelopedRegisteredLeaf.split_head _ false t _ (here G _)).
 intros J f fn x more eq0;pose(move:=fun A (b:derives G A)=>more _ (under G(shape false t)A b)).
 pose proof(move _ source)as old;unfold reg in old;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren in old.
 pose(node:=subject_at J(rx f X)(rn f Z)(rp f P)(ren f w)(ren f s)(rn f t)(app fn x)(rn f l)(rn f u)(rn f a)(rn f W)(rn f g)(rn f h)eq0 old).
 pose proof(move _ leaf)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 eapply imp_elim;[exact no|].
 eapply(visible_app J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(ren f s)
 fn x(rn f W)(rn f l)(rn f u)(rn f a)(rn f g)(rn f h)(ren f p)(rn f n)(rn f F)(rn f L)).
 - pose proof(move _ auth)as orig0;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in orig0;exact orig0.
 - exact node.
 - pose proof(move _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - exact(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move where0).
Qed.
End ArithmeticDevelopedPhysicalApplicationOrigin.
Print Assumptions ArithmeticDevelopedPhysicalApplicationOrigin.registered.
