(** Substitute into the argument, then into the lambda body. Both original
    substitution outputs fit the first digit of the same physical window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCallBounds ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses
 ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticDevelopedRawValueBound ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedReadTreeContractumStart.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate. Local Opaque iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation seed mid:=(ArithmeticSourceLocations.digit mid). Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation lam A body:=(binary TLam A body).
Lemma body_scope G n A body (s:sc G n(lam A body)):sc G(Succ n)body.
Proof. destruct s as [W [R [m h]]];exists W,R;split;[exact m|].
 exact(and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n A body m h)). Qed.
Lemma argument G B n k u a br (value:val G(it 21(it 256 B))n k u a br)
 (su:sc G n u)(sa:sc G(Succ n)a)(cut:derives G(Le k n))(nn:derives G(Le n(it 256 B)))
 (uu:derives G(Le u(it 21(it 256 B))))(aa:derives G(Le a(it 256 B))):derives G(Le br(it 351 B)).
Proof.
 eapply(ArithmeticDevelopedRawValueBound.at_value G _ _ (it 275 B)n k u a br
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)su sa cut).
 - eapply transitive;[exact nn|apply(height_monotone 256 277);lia].
 - exact uu.
 - eapply transitive;[exact aa|apply(height_monotone 256 277);lia].
Qed.
Theorem body G B n br A body0 z (value:val G(it 351 B)n Zero br body0 z)
 (sb:sc G n br)(su:sc G n(lam A body0))(nn:derives G(Le n(it 256 B)))
 (uu:derives G(Le(lam A body0)(it 277 B)))(bb:derives G(Le br(it 351 B))):derives G(Le z(it 425 B)).
Proof.
 pose(st:=body_scope _ _ _ _ su).
 eapply(ArithmeticDevelopedRawValueBound.at_value G _ _ (it 349 B)n Zero br body0 z
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)sb st(zero _ _)).
 - eapply transitive;[exact nn|apply(height_monotone 256 351);lia].
 - exact bb.
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply transitive;[exact uu|apply(height_monotone 277 351);lia].
Qed.
Theorem at_argument G B n k A body0 a br goal (u:=lam A body0)
 (actual:val G(it 277 B)n k u a br)(su:sc G n u)(sa:sc G(Succ n)a)(cut:derives G(Le k n))
 (nn:derives G(Le n(it 256 B)))(uu:derives G(Le u(it 277 B)))(aa:derives G(Le a(it 256 B)))
 (go:forall J f z,mv G J f->val J(it 351(rn f B))(rn f n)Zero(rn f br)(rn f body0)z->
  derives J(Le(rn f br)(it 351(rn f B)))->derives J(Le z(it 425(rn f B)))->
  derives J(Le(Add(rn f n)z)(it 432(rn f B)))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(bb:=argument _ _ _ _ _ _ _ actual su sa cut nn uu aa).
 pose(sb:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ actual).
 assert(ns:derives G(Le n(it 351 B)))by(eapply transitive;[exact nn|apply(height_monotone 256 351);lia]).
 assert(ts:derives G(Le body0(it 351 B))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply transitive;[exact uu|apply(height_monotone 277 351);lia]. }
 eapply(ArithmeticProjectedRawInput.observe G(it 351 B)n Zero br body0 goal sb(body_scope _ _ _ _ su)(zero _ _)ns bb ts).
 intros J f z more v0;rewrite iterate_rename in v0.
 pose proof(more _ bb)as bs;cbn[rename_formula]in bs;rewrite iterate_rename in bs.
 pose proof(more _ nn)as n0;cbn[rename_formula]in n0;rewrite iterate_rename in n0.
 pose proof(more _ uu)as u0;cbn[rename_formula]in u0;unfold u in u0;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in u0.
 pose(s1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more su);unfold u in s1;rewrite ArithmeticBinaryConstructors.binary_rename in s1.
 pose(zb:=body J(rn f B)(rn f n)(rn f br)(rn f A)(rn f body0)z v0(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sb)s1 n0 u0 bs).
 eapply(go J f z more v0 bs zb).
 eapply transitive;[apply(sum_bound _ _ _ (it 425(rn f B)));[eapply transitive;[exact n0|apply(height_monotone 256 425);lia]|exact zb]|].
 exact(height_monotone 427 432 ltac:(lia)J(rn f B)).
Qed.
End ArithmeticDevelopedReadTreeContractumStart.
Print Assumptions ArithmeticDevelopedReadTreeContractumStart.at_argument.
