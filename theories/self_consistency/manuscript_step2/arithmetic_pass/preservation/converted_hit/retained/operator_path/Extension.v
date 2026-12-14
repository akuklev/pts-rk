(** Append a physical conversion to a path whose body proof has already
    been selected. Both branches retain that very proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticArgumentPruning
 ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticCallArguments.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptDegreeDescent Require Import StayedLambda.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunction.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Import Path.
From ManuscriptRetainedOperatorPath Require Pinned.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.

Lemma append G e c parent old new final t B i j p x y q l r k
 (M:derives G(resources e))(child:derives G(stored e c old B i j p x y q))
 (pin:derives G(Eq p k))
 (ib:derives G(Le i(e 0)))(xb:derives G(Le x(e 0)))(qb:derives G(Le q(e 0)))
 (key:derives G(Eq(node CConversion[old;new;c;t])parent))(pb:derives G(Le parent(e 0)))
 (a:derives G(fact(e 1)(Succ(e 0))Code[e 6;old;l]))(b:derives G(fact(e 1)(Succ(e 0))Code[e 6;final;r]))
 (edge:derives G(fact(e 1)(Succ(e 0))Tree[e 6;t;l;r])):derives G(Pinned.packet e parent final k).
Proof.
 pose (lt:=right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]2 ltac:(cbn;lia))).
 pose (body:=L _ _ _ child).
 assert (body':derives G(Body.stored e parent B i j p)).
 { apply and_intro;[eapply transitive;[exact(L _ _ _ body)|apply ArithmeticCallBounds.forget_successor,lt]|exact(R _ _ _ body)]. }
 assert(paid:derives G(Le(principal e B)parent)).
 { eapply (GradeDispatch.either _ _ _ _ (R _ _ _(R _ _ _ child))); intros J move src.
   - apply (left_equality _ _ _ _ (symmetry _ _ _ src)), ArithmeticCallBounds.forget_successor.
     exact(move _ (right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]0 ltac:(cbn;lia)))).
   - eapply transitive;[exact src|apply ArithmeticCallBounds.forget_successor;exact(move _ lt)]. }
 eapply (GradeDispatch.either _ _ _ _ (L _ _ _(R _ _ _ child)));intros J m E.
 - pose(cost:=ArithmeticCallBounds.forget_successor _ _ _
     (m _ (right_equality _ _ _ _ key(child_code G CConversion[old;new;c;t]3 ltac:(cbn;lia))))).
   apply(Pinned.put J e parent final B i j p l r t k (m _ body')(m _ ib)
     (m _ (Workspace.field _ _ _ _ _ 2 edge))(m _ (Workspace.field _ _ _ _ _ 3 edge))
     (m _ (Workspace.field _ _ _ _ _ 1 edge)));[|apply or_right;exact(m _ paid)|exact(m _ pin)|exact cost].
   apply or_right,and_intro.
   + exact cost.
   + apply and_intro;[|apply and_intro;[exact(m _ b)|exact(m _ (copy _ _ _ _ M edge))]].
     eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry;exact E|apply eq_reflexivity|exact(m _ a)].
 - pose(first:=L _ _ _(R _ _ _ E)). pose(middle:=L _ _ _(R _ _ _(R _ _ _ E))). pose(path:=R _ _ _(R _ _ _(R _ _ _ E))).
   pose(mm:=m _ M).
   pose(join:=ErasureFunction.unique J (e 2)(e 0)(e 3)(e 1)(e 6)(e 6)old l y
    (L _ _ _(L _ _ _ mm))(L _ _ _(R _ _ _ mm))(m _ a)middle).
   pose(last:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _) join (eq_reflexivity _ _)(m _ edge)).
   pose(cost:=right_equality _ _ _ _ (m _ key)(join_size J old new c t q (L _ _ _ E))).
   apply(Pinned.put _ e _ _ B i j p x r (binary ETrans q t) k(m _ body')(m _ ib)(m _ xb)
      (m _ (Workspace.field _ _ _ _ _ 3 edge))(transitive _ _ _ _ cost(m _ pb)));[|apply or_right;exact(m _ paid)|exact(m _ pin)|exact cost].
   apply or_right,and_intro;[exact cost|apply and_intro;[exact first|apply and_intro;[exact(m _ b)|]]].
   exact(transitive_row _ _ _ _ _ _ _ mm(m _ qb)(m _ xb)path last).
Qed.

Lemma conversion G e c parent old new final t l r k
 (M:derives G(resources e))(Q:derives G(Pinned.packet e c old k))
 (key:derives G(Eq(node CConversion[old;new;c;t])parent))(pb:derives G(Le parent(e 0)))
 (a:derives G(fact(e 1)(Succ(e 0))Code[e 6;old;l]))(b:derives G(fact(e 1)(Succ(e 0))Code[e 6;final;r]))
 (edge:derives G(fact(e 1)(Succ(e 0))Tree[e 6;t;l;r])):derives G(Pinned.packet e parent final k).
Proof.
 eapply(Pinned.read _ _ _ _ _ _ Q);intros J f m v bs row pin;rewrite Pinned.packet_ren.
 pose proof(m _ M)as mm;rewrite resources_ren in mm.
 pose proof(m _ key)as code;cbn [rename_formula]in code;unfold node in code;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename in code.
 pose proof(m _ a)as aa;pose proof(m _ b)as bb;pose proof(m _ edge)as ee;
 rewrite fact_rename in aa,bb,ee.
 exact(append J (act f e)(rn f c)(rn f parent)(rn f old)(rn f new)(rn f final)(rn f t)
 (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(rn f l)(rn f r)(rn f k) mm row pin(bs 1 ltac:(lia))(bs 4 ltac:(lia))(bs 6 ltac:(lia))
 code (m _ pb) aa bb ee).
Qed.
Print Assumptions append.
Print Assumptions conversion.
