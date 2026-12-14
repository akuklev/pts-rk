(** Any registered offset prefix of a marked application projects to
    offset prefixes on its two original children with their actual marks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedPathClosure ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetChildren
 ArithmeticDevelopedOffsetFrame ArithmeticDevelopedOffsetApplication ArithmeticDevelopedQueryPath ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation children:=ArithmeticDevelopedOffsetChildren.children. Local Abbreviation fields:=ArithmeticDevelopedOffsetChildren.fields.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Lemma move_room G p s K f(ext:mv G K f)(fit:room G p s):room K(rr f p)(rr f s).
Proof. intros i b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(ext _ (fit i b)). Qed.
Lemma finish G p i j s v F X (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v))(out:derives G(Eq(s 4)(app F X))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(et:=and_left _ _ _ old). pose(el:=and_left _ _ _ (and_right _ _ _ old)).
 pose(pair:=ArithmeticDevelopedOffsetFrame.children G p s(v 0)(v 1)(v 2)(v 3)(v 4)F X bank fit op et el out).
 eapply(ArithmeticDevelopedOffsetChildren.pack G p i j(s 3)(s 4)(s 2)F X(v 2)(v 3)(v 4)out el(fit 4 ltac:(lia))(fit 2 ltac:(lia))).
 - eapply ArithmeticFusedPathClosure.compose;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|exact(and_left _ _ _ pair)].
 - eapply ArithmeticFusedPathClosure.compose;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|exact(and_right _ _ _ pair)].
Qed.
Lemma advance G p i j s v (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v)):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(off:=ArithmeticDevelopedOffsetFrame.rename_edge G p(s 5)(s 6)(s 1)(s 4)(app(v 0)(v 1))(s 4)(and_left _ _ _ old)(eq_reflexivity _ _)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))).
 pose(hd:=ArithmeticDevelopedOffsetApplication.head G p _ _ _ _ _ off).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact hd];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDevelopedOffsetChildren.children_ren.
 match goal with |-derives (?H::?J) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(s 4)H);pose(f:=fun k=>2+k);pose(et:=here J H)end.
 eapply(finish _ (rr f p)(rn f i)(rn f j)(rr f s)(rr f v)(Var 1)(Var 0));[|exact(move_room _ _ _ _ _ ext fit)| | |exact et].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
 - pose proof(ext _ old)as v0;rewrite ArithmeticDevelopedOffsetChildren.fields_ren in v0;exact v0.
Qed.
Lemma step G p i j s (bank:derives G(models p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(children p i j(s 0)(s 1)(s 2))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 eapply(ArithmeticDevelopedOffsetChildren.open_children G p i j(s 0)(s 1)(s 2)_ old);intros K f v ext prior;rewrite ArithmeticDevelopedOffsetChildren.children_ren.
 eapply(advance K(rr f p)(rn f i)(rn f j)(rr f s)v);[|exact(move_room _ _ _ _ _ ext fit)| |exact prior].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
Qed.
Theorem project G p n f x g l b m u a (model:derives G(models p))(src:bounds G p n(app f x)(tag g l b))(dst:bounds G p m u a)
 (path:derives G(prefix p(key n(app f x)(tag g l b))(key m u a))):derives G(children p(key n f l)(key n x b)m u a).
Proof.
 eapply(ArithmeticDevelopedOffsetInduction.along G ArithmeticDevelopedOffsetChildren.motive p(key n f l)(key n x b)n(app f x)(tag g l b)m u a src dst path).
 - destruct src as [[nb tb]lb]. pose(P:=ArithmeticBinaryConstructors.AppNode).
   destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)tb)as [F X].
   destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g Zero l b(rank p)lb)as [[[_ _]L]B].
   eapply(ArithmeticDevelopedOffsetChildren.pack G p _ _ n(app f x)(tag g l b)f x g l b(eq_reflexivity _ _)(eq_reflexivity _ _)tb lb);
   apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption.
 - intros J f0 ext K h s more fit op old.
   pose proof(ext _ model)as b0;rewrite ArithmeticUniformStampObservers.models_ren in b0.
   pose proof(more _ b0)as b1;rewrite ArithmeticUniformStampObservers.models_ren in b1.
   exact(step K(rr h(rr f0 p))_ _ s b1 fit op old).
Qed.
End ArithmeticDevelopedOffsetSpine.
Print Assumptions ArithmeticDevelopedOffsetSpine.project.
