(** At a retained lambda, the physical grade request determines the
    two formation grades of the actual signed source child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticUniformContractumSupply ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyFiring ArithmeticFusedOccurrenceCopyApplicationView
 ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticDevelopedReturnedBinderOrigin ArithmeticDevelopedSelectedBody
 ArithmeticSourceModelWitnesses ArithmeticLiftedPassEdges ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedReturnedBinderTyping.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation data:=ArithmeticDevelopedSelectedBody.data.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation orig:=ArithmeticDevelopedReturnedBinderOrigin.origins.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation call:=ArithmeticFusedOccurrenceCopyApplicationView.reading. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).

Definition argument p (s r:nat->term) out i j:=And(Eq(r 9)(r 6))(And(Eq out(r 7))(read0(pars p)(s 1)(r 6)(r 7)i j)).
Definition result G X Z n D t T l i j B:=forall J f s,mv G J f->(forall k,k<19->derives J(Le(s k)(width(rx f X))))->
 derives J(data(rx f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f T)(rn f l)(rn f i)(rn f j)s)->derives J(rename_formula f B).

Lemma discharge G X Z n D t T l p s r out i j B (table:derives G(chart X Z))(source:derives G(rank(src X)))(physical:derives G(rank(pars p)))
 (child:derives G(row X Z n D t T l))(term0:derives G(Eq t(r 3)))(mark:derives G(Eq l(r 11)))
 (returned:derives G(orig p s r out i j))(use_body:result G X Z n D t T l i j B)(use_arg:derives G(Imp(argument p s r out i j)B)):derives G B.
Proof.
 eapply or_elim;[exact returned| |exact(imp_elim _ _ _ (under _ _ _ use_arg)(here _ _))].
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(actual:=here K H)end.
 eapply(ArithmeticDevelopedSelectedBody.from_observer J(pars p)(Succ(s 1))X Z n D t T l i j B);
 [apply under;exact table|apply under;exact source|apply under;exact child|apply under;exact physical| |].
 - eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply under;exact term0|apply under;exact mark|exact actual].
 - intros K f y more;apply(use_body K f y);intros F h;apply more,under;exact h.
Qed.

Theorem at_body G X Z n D u T l a b v p s r d old P C out h i j B
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(signed:derives G(data X Z n D u T l a b v))
 (body_term:derives G(Eq(v 1)(r 3)))(body_mark:derives G(Eq(v 8)(r 11)))(fr:frame G p old s d r P)
 (aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))
 (asked:derives G(read0(pars p)(s 1)(r 9)out i j))
 (use_body:result G X Z(Succ n)(xt D(v 0))(v 1)(v 4)(v 8)i j B)(use_arg:derives G(Imp(argument p s r out i j)B)):derives G B.
Proof.
 eapply(discharge G X Z(Succ n)(xt D(v 0))(v 1)(v 4)(v 8)p s r out i j B table source).
 - field (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 - field signed.
 - exact body_term.
 - exact body_mark.
 - exact(ArithmeticDevelopedReturnedBinderOrigin.at_firing G p s r d old P C out h i j fr aligned cp last asked).
 - exact use_body.
 - exact use_arg.
Qed.

Theorem at_call G X Z n D u T l a b v p q s r d old P C out h i j B w N k j0 R
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(signed:derives G(data X Z n D u T l a b v))
 (body_term:derives G(Eq(v 1)(r 3)))(body_mark:derives G(Eq(v 8)(r 11)))(fr:frame G p old s d r P)
 (physical:site G R p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))(model0:derives G(rank w))
 (caller:derives G(call w N(app(s 2)(s 3))(tag(s 10)(s 4)(s 5))k j0))(callee:derives G(read0(pars p)(s 1)(lam(r 2)(r 3))(r 4)k j0))
 (cp:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))(asked:derives G(read0(pars p)(s 1)(r 9)out i j))
 (use_body:result G X Z(Succ n)(xt D(v 0))(v 1)(v 4)(v 8)i j B)(use_arg:derives G(Imp(argument p s r out i j)B)):derives G B.
Proof.
 eapply(at_body G X Z n D u T l a b v p s r d old P C out h i j B table source signed body_term body_mark fr);[|exact cp|exact last|exact asked|exact use_body|exact use_arg].
 exact(ArithmeticFusedOccurrenceCopyFiring.compare G w p q N k j0 R d old s r P model0 caller callee physical fr).
Qed.
End ArithmeticDevelopedReturnedBinderTyping.
Print Assumptions ArithmeticDevelopedReturnedBinderTyping.at_call.
