(** At a marked application use its own compact dependent read to
    construct the substituted product and both actual component rows.
    The source-side receipt may come from a separate physical checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticFusedCompactSpineOrigin ArithmeticFusedCopiedClassifierCut ArithmeticCapturedBinderRows
 ArithmeticCapturedBinderRead ArithmeticNormalizedApplicationOrigin ArithmeticProjectedRawInput ArithmeticTypedSourceTransfer ArithmeticBinaryConstructors
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSignedProductCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation script:=ArithmeticCapturedBinderRead.script. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw M k a t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;a;t;x]).
Local Abbreviation shift M a l:=(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;a;l]).
Local Opaque iterate.
Local Ltac funds m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Definition projected G M v n k a L U z X:=forall J f l ar br h dh dk A B,mv G J f->
 derives J(Le(pi ar br)(iterate 153(rn f v)))->derives J(Le h(iterate 3157(rn f v)))->
 derives J(Eq(rn f z)(pi A B))->derives J(Eq h(script false dh dk))->
 derives J(And(Le(Succ dh)h)(Le(Succ dk)h))->derives J(shift(rename_parameters f M)(rn f a)l)->
 derives J(row(rename_parameters f M)(rn f n)(rn f k)(rn f a)(rn f L)ar dh A)->
 derives J(row(rename_parameters f M)(Succ(rn f n))(Succ(rn f k))l(rn f U)br dk B)->derives J(rename_formula f X).

Lemma components G M v n k a L U x h z X (mm:derives G(conditions M))(cost:derives G(Le x(iterate 153 v)))(pay:derives G(Le h(iterate 3157 v)))
 (whole:derives G(row M n k a(pi L U)x h z))(go:projected G M v n k a L U z X):derives G X.
Proof.
 eapply(ArithmeticCapturedBinderRows.project G M false n k a(pi L U)L U x h z X mm(eq_reflexivity _ _)whole).
 intros J f l ar br dh dk A B move shape ez eh sl rl rr.
 eapply(go J f l ar br(rn f h)dh dk A B move);[|funds move pay|exact ez|exact eh|exact(ArithmeticCapturedBinderRows.scripts J false _ _ _ eh)|exact sl|exact rl|exact rr].
 eapply left_equality;[exact shape|funds move cost].
Qed.
Lemma carry G M v n k a L U z X J f (m:mv G J f)(go:projected G M v n k a L U z X):
 projected J(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f a)(rn f L)(rn f U)(rn f z)(rename_formula f X).
Proof.
 intros K g l ar br h dh dk A B more cost pay ez eh low sl rl rr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !rename_term_comp in cost,pay,ez. rewrite ArithmeticCapturedBetaEndpoint.model_comp in sl,rl,rr.
 unfold shift in sl;repeat rewrite rename_term_comp in sl;repeat rewrite rename_term_comp in rl;repeat rewrite rename_term_comp in rr.
 exact(go K _ l ar br h dh dk A B (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)cost pay ez eh low sl rl rr).
Qed.
Theorem at_mark G Q P M label v n k a D f y L U o old h z X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mm:derives G(conditions M))(ml:derives G(conditions(obs label)))
 (inc:derives G(ArithmeticTypedSourceTransfer.includes Q(obs label)))(parent:derives G(typed Q(Succ n)D(app f y)(pi L U)))
 (signed:derives G(orig label(Succ n)D f y(pi L U)o))(cut:derives G(Le k n))(sa:sc G n a)
 (start:derives G(row P n k a(o 6)old h z))(cn:derives G(Le(normal_bound Q)v))(aa:derives G(Le a v))
 (oo:derives G(Le old(iterate 1451 v)))(hh:derives G(Le h(iterate 1451 v)))(zz:derives G(Le z(iterate 1451 v)))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 3413 v)(normal_bound M)))
 (go:projected G M v n k a L U z X):derives G X.
Proof.
 pose(orig0:=and_left _ _ _ (and_right _ _ _ signed)).
 eapply(ArithmeticFusedCompactSpineOrigin.from_parent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X mq ml inc parent orig0).
 intros J g d s move fs;rewrite ArithmeticBinaryConstructors.binary_rename in fs.
 assert(dependent:derives J(read(rename_parameters g Q)(Succ(rn g n))(rn g(o 6))d(pi(rn g L)(rn g U))))by field fs.
 pose proof(move _ start)as r;rewrite ArithmeticCapturedBinderRows.row_ren in r.
 pose(P1:=rename_parameters g P). pose(M1:=rename_parameters g M).
 pose(pm:=ltac:(lift move mp conditions_rename):derives J(conditions P1)).
 pose(km:=ltac:(lift move mm conditions_rename):derives J(conditions M1)).
 eapply(ArithmeticFusedCopiedClassifierCut.copied J(rename_parameters g Q)P1 M1(rn g v)(rn g n)(rn g k)(rn g a)(rn g(o 6))d(pi(rn g L)(rn g U))
 (syntax_bound P1)(syntax_table P1)(rn g old)(rn g h)(rn g z)_ ltac:(lift move mq conditions_rename)pm km(move _ cut)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa)dependent(original_model _ _ pm)(and_left _ _ _ r)(and_right _ _ _ r)
 (move _ cn)(move _ aa)ltac:(funds move oo)ltac:(funds move hh)ltac:(funds move zz)ltac:(funds move bs)ltac:(funds move bn)).
 intros K l x j more price paid sub rd;rewrite ArithmeticBinaryConstructors.binary_rename in sub.
 eapply(components K(rename_parameters l M1)(rn l(rn g v))(rn l(rn g n))(rn l(rn g k))(rn l(rn g a))(rn l(rn g L))(rn l(rn g U))x j(rn l(rn g z))_
 ltac:(lift more km conditions_rename)price paid(and_intro _ _ _ sub rd)).
 exact(carry _ _ _ _ _ _ _ _ _ _ _ _ more (carry _ _ _ _ _ _ _ _ _ _ _ _ move go)).
Qed.
End ArithmeticFusedSignedProductCut.
Print Assumptions ArithmeticFusedSignedProductCut.at_mark.
