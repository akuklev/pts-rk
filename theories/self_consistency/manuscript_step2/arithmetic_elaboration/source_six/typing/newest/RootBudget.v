(** Compare the physical operand formation to a chosen formation at the
    digit for their actual heights, on the original comparison tape. *)
From Stdlib Require Import List.
From ManuscriptPassSize Require PhaseDigit RankWindow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require Resources.
From ManuscriptGeneratedComparison Require PhysicalRead Conversion.
From ManuscriptComparisonCases Require MeasuredPair FormationAgreement PairLevel.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticCallBounds
 ArithmeticBoundedDigits ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Definition frame (e:nat->term):=RankWindow.input(e 20)(e 21)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(e 13)(e 14)(e 15)(e 16).
Lemma select G e p h k Z (env:derives G(Resources.data e))(root:derives G(frame e))
 (below:derives G(DepthView.below(e 18)(e 19)p h))
 (cap:derives G(Le h(e 8)))(other:derives G(Le k(e 8)))
 (use:forall J f i z,mv G J f->derives J(Depth.tree(rn f(e 18))(rn f(e 19))(rn f p)i)->
  derives J(Le(Conversion.index(act f e)(Add i(rn f k)))(rn f(e 11)))->
  derives J(Le z(rn f(e 12)))->derives J(Conversion.target(act f e)(Add i(rn f k))z)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 assert(ext:derives G(Le(Conversion.index e(Add h k))(e 11)))by exact(PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add h k)root(ArithmeticAdditionOrder.monotone _ _ _ _ _ cap other)).

 eapply(PhysicalRead.enter G true _ _ _ _ _ below);intros I f i m strict ht.
 pose proof(m _ ext)as E;cbn[rename_formula]in E;rewrite Conversion.index_ren in E.
 assert(span:derives I(Le(Conversion.index(act f e)(Add i(rn f k)))(rn f(e 11)))).
 { eapply transitive;[|exact E]. apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone,
   ArithmeticAdditionOrder.left_monotone,ArithmeticCallBounds.forget_successor,strict. }
 pose proof(m _ env)as F;rewrite Resources.data_ren in F.
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (Resources.tower _ _ F)span);intros J g z m' paid digit.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;set(u:=fun j=>g(f j)).
 assert(move:mv G J u)by(intros A P;unfold u;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(m' _ (m _ P))).
 pose proof(m' _ ht)as H;unfold Depth.tree in H;rewrite DepthView.row_ren in H.
 pose proof(m' _ span)as S0;cbn[rename_formula]in S0;rewrite Conversion.index_ren in S0.
 rewrite Conversion.index_ren in digit.
 repeat rewrite ArithmeticEquality.rename_term_comp in H.
 unfold act in paid;repeat rewrite ArithmeticEquality.rename_term_comp in paid.

 apply(use J u (rn g i)z move H).
 - unfold Conversion.index,Occurrence.position in S0|-*.
   unfold act in S0;cbv beta in S0;cbn[rename_term]in S0;repeat rewrite ArithmeticEquality.rename_term_comp in S0;exact S0.
 - exact paid.
 - unfold Conversion.target,Conversion.index,Occurrence.position,act in digit|-*;cbv beta in digit;cbn[rename_term]in digit;
   repeat rewrite ArithmeticEquality.rename_term_comp in digit;exact digit.
Qed.
Local Abbreviation row e op xs:=(fact(e 1)(Succ(e 0))op xs).
Local Abbreviation tag e H p x l:=(SubjectTags.row(Storage.ceiling(e 0))H p x l).
Theorem compare G e tags p q h k d C T b b' n x l y l' g g'
 (models:derives G(PairLevel.resources e tags))(root:derives G(frame e))
 (below:derives G(DepthView.below(e 18)(e 19)p h))(right:derives G(Depth.tree(e 18)(e 19)q k))
 (cap:derives G(Le h(e 8)))(other:derives G(Le k(e 8)))
 (lhs:derives G(row e Tree[p;tj d C T(U b)]))(rhs:derives G(row e Tree[q;tj d C T(U b')]))
 (depth:derives G(row e Natural[d;n]))(L:derives G(tag e tags p x l))(R:derives G(tag e tags q y l'))
 (one:derives G(row e Natural[b;g]))(two:derives G(row e Natural[b';g'])):
 derives G(And(Eq x y)(Eq g g')).
Proof.
 eapply(select G e p h k _ (and_left _ _ _ models)root below cap other).
 intros J f i z m hp span paid digit.
 pose proof(m _ models)as M;rewrite PairLevel.resources_ren in M.
 pose proof(m _ right)as H;unfold Depth.tree in H;rewrite DepthView.row_ren in H.
 pose proof(MeasuredPair.original_move G J f e p d C T(U b)m lhs)as A.
 pose proof(MeasuredPair.original_move G J f e q d C T(U b')m rhs)as B.
 rewrite ArithmeticArgumentPruning.unary_rename in A,B.
 pose proof(m _ depth)as N;pose proof(m _ one)as G1;pose proof(m _ two)as G2;rewrite fact_rename in N,G1,G2.
 pose(P:=FormationAgreement.from_formations J(act f e)(rn f tags)i(rn f k)z(rn f p)(rn f q)(rn f d)(rn f C)(rn f T)
  (rn f b)(rn f b')(rn f n)(rn f x)(rn f l)(rn f y)(rn f l')(rn f g)(rn f g') M span paid digit hp H A B N
  (MeasuredPair.tag_move _ _ _ _ _ _ _ _ m L)(MeasuredPair.tag_move _ _ _ _ _ _ _ _ m R) G1 G2).
 exact(and_intro _ _ _ (and_left _ _ _ P)(and_right _ _ _(and_right _ _ _ P))).
Qed.
Print Assumptions compare.
