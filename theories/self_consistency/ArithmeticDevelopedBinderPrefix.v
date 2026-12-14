(** Project an entire registered lambda offset prefix under the binder,
    preserving the physical label of its annotation and body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedPathClosure ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedBinderChildren
 ArithmeticDevelopedOffsetFrame ArithmeticDevelopedOffsetBinderFrame ArithmeticDevelopedOffsetBinder ArithmeticDevelopedQueryPath ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedBinderPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation children:=ArithmeticDevelopedBinderChildren.children. Local Abbreviation fields:=ArithmeticDevelopedBinderChildren.fields.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Lemma move_room G p s K f(ext:mv G K f)(fit:room G p s):room K(rr f p)(rr f s).
Proof. intros i b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(ext _ (fit i b)). Qed.
Lemma change_source G p i k z (eq:derives G(Eq i k))(path:derives G(prefix p k z)):derives G(prefix p i z).
Proof.
 pose(cast:=eq_subst G k i(prefix(rr S p)(Var 0)(shift_term z))(symmetry _ _ _ eq)).
 unfold inst in cast;rewrite !ArithmeticDevelopedOffsetPrefix.path_sub,!instantiate_shift_term in cast.
 match type of cast with derives _ (prefix ?p0 _ _) -> derives _ (prefix ?p1 _ _) =>
 rewrite (ArithmeticDevelopedOffsetPrefix.path_ext p0 p _ _ (fun h=>instantiate_shift_term _ _)),(ArithmeticDevelopedOffsetPrefix.path_ext p1 p _ _ (fun h=>instantiate_shift_term _ _))in cast end.
 exact(cast path).
Qed.
Lemma finish G p i j s v F X (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v))(out:derives G(Eq(s 4)(lam F X))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(et:=and_left _ _ _ old). pose(el:=and_left _ _ _ (and_right _ _ _ old)).
 pose(pair:=ArithmeticDevelopedOffsetBinderFrame.children G p s(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)F X bank fit op et el out).
 eapply(ArithmeticDevelopedBinderChildren.pack G p i j(s 3)(s 4)(s 2)F X(v 2)(v 3)(v 4)(v 5)out el(fit 4 ltac:(lia))(fit 2 ltac:(lia))).
 - eapply ArithmeticFusedPathClosure.compose;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|exact(and_left _ _ _ pair)].
 - apply or_right;eapply or_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))| |].
   + eapply change_source;[apply here|apply under;exact(and_right _ _ _ pair)].
   + eapply ArithmeticFusedPathClosure.compose;[apply here|apply under;exact(and_right _ _ _ pair)].
Qed.
Lemma advance G p i j s v (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v)):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(off:=ArithmeticDevelopedOffsetFrame.rename_edge G p(s 5)(s 6)(s 1)(s 4)(lam(v 0)(v 1))(s 4)(and_left _ _ _ old)(eq_reflexivity _ _)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))).
 pose(hd:=ArithmeticDevelopedOffsetBinder.head G p _ _ _ _ _ off).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact hd];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDevelopedBinderChildren.children_ren.
 match goal with |-derives (?H::?J) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(s 4)H);pose(f:=fun k=>2+k);pose(et:=here J H)end.
 eapply(finish _ (rr f p)(rn f i)(rn f j)(rr f s)(rr f v)(Var 1)(Var 0));[|exact(move_room _ _ _ _ _ ext fit)| | |exact et].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
 - pose proof(ext _ old)as v0;rewrite ArithmeticDevelopedBinderChildren.fields_ren in v0;exact v0.
Qed.
Lemma step G p i j s (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(children p i j(s 0)(s 1)(s 2))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 eapply(ArithmeticDevelopedBinderChildren.open_children G p i j(s 0)(s 1)(s 2)_ old);intros K f v ext prior;rewrite ArithmeticDevelopedBinderChildren.children_ren.
 eapply(advance K(rr f p)(rn f i)(rn f j)(rr f s)v);[|exact(move_room _ _ _ _ _ ext fit)| |exact prior].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
Qed.
Theorem project G p n f x g d l b m u a (model:derives G(models p))(src:bounds G p n(lam f x)(tag g d l b))(dst:bounds G p m u a)
 (path:derives G(prefix p(key n(lam f x)(tag g d l b))(key m u a))):derives G(children p(key n f l)(key(Succ n)x b)m u a).
Proof.
 eapply(ArithmeticDevelopedOffsetInduction.along G ArithmeticDevelopedBinderChildren.motive p(key n f l)(key(Succ n)x b)n(lam f x)(tag g d l b)m u a src dst path).
 - destruct src as [[nb tb]lb]. pose(P:=ArithmeticBinaryConstructors.LamNode).
   destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)tb)as [F X].
   destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g d l b(rank p)lb)as [[[_ _]L]B].
   eapply(ArithmeticDevelopedBinderChildren.pack G p _ _ n(lam f x)(tag g d l b)f x g d l b(eq_reflexivity _ _)(eq_reflexivity _ _)tb lb);[apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption|apply or_left,eq_reflexivity].
 - intros J f0 ext K h s more fit op old.
   pose proof(ext _ model)as b0;rewrite ArithmeticUniformStampObservers.models_ren in b0.
   pose proof(more _ b0)as b1;rewrite ArithmeticUniformStampObservers.models_ren in b1.
   exact(step K(rr h(rr f0 p))_ _ s b1 fit op old).
Qed.
End ArithmeticDevelopedBinderPrefix.
Print Assumptions ArithmeticDevelopedBinderPrefix.project.
