(** The table witnesses share one width. The held certificate types the
    full output at the old caller classifier and carries its actual marker.
    The subject path, when requested, uses the very same six table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticDigitSubstitution ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticContextInsertionSyntax ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptReachSetup Require Models.
From ManuscriptFiringDomain Require Operand.
From ManuscriptHitCommon Require Receiver Edge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.

Definition subject (both:bool) U H n f oldU x:=
 if both then Edge.path U H n(TypingProgram.ap f oldU)x else Eq Zero Zero.
Definition contents both U R H K n D E x y Y j f oldU:=
 And(model U R(Succ U))(And(TypingProgram.model U R(Succ U)H)
 (And(CertificateLabels.model U K)(And(Operand.held U H K n D E x y Y j)(subject both U H n f oldU x)))).
Definition matrix both(a:env):=contents both(a 3)(a 0)(a 1)(a 2)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)(a 11)(a 12).
Definition result both U n D E x y Y j f oldU:=
 locals 3(Supply.price U)(matrix both Var)[U;n;D;E;x;y;Y;j;f;oldU](fun _=>Zero).

Lemma held_sub U H K n D E x y Y j s:subst_formula s(Operand.held U H K n D E x y Y j)=
 Operand.held(st s U)(st s H)(st s K)(st s n)(st s D)(st s E)(st s x)(st s y)(st s Y)(st s j).
Proof.
 unfold Operand.held,BEx,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row;
 cbn [subst_formula];rewrite !fact_subst;cbn [map st lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity.
Qed.
Lemma matrix_sub both a s:subst_formula s(matrix both a)=matrix both(mapped(st s)a).
Proof.
 unfold matrix,contents,TypingProgram.model,CertificateLabels.model;cbn [subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,
   !ArithmeticHornModelSubstitution.relative_operator_subst,held_sub.
 destruct both;unfold subject,TypingProgram.ap;[rewrite Edge.path_sub,ArithmeticContextInsertionSyntax.binary_subst|];reflexivity.
Qed.
Lemma small both U n D E x y Y j f oldU:bounded(result both U n D E x y Y j f oldU).
Proof.
 apply locals_bounded;unfold matrix,contents.
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 do 2(apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|]).
 apply bounded_and;[apply bounded_ex,bounded_and;apply fact_bounded|destruct both;[apply Edge.small|apply bounded_eq]].
Qed.
Lemma result_ren both U n D E x y Y j f oldU h:rename_formula h(result both U n D E x y Y j f oldU)=
 result both(rn h U)(rn h n)(rn h D)(rn h E)(rn h x)(rn h y)(rn h Y)(rn h j)(rn h f)(rn h oldU).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma result_sub both U n D E x y Y j f oldU h:subst_formula h(result both U n D E x y Y j f oldU)=
 result both(st h U)(st h n)(st h D)(st h E)(st h x)(st h y)(st h Y)(st h j)(st h f)(st h oldU).
Proof. unfold result;rewrite locals_sub;reflexivity. Qed.

Theorem put G both U n D E x y Y j f oldU R H K (worlds:Receiver.worlds G U R H K)
 (raw_bound:le G R(Supply.price U))(six_bound:le G H(Supply.price U))(label_bound:le G K(Supply.price U))
 (held:derives G(Operand.held U H K n D E x y Y j))(path:derives G(subject both U H n f oldU x)):
 derives G(result both U n D E x y Y j f oldU).
Proof.
 apply(introduce G 3(Supply.price U)(matrix both Var)[U;n;D;E;x;y;Y;j;f;oldU](fun _=>Zero)(fields[R;H;K](fun _=>Zero))).
 - intros [|[|[|i]]] b;try lia;first[exact raw_bound|exact six_bound|exact label_bound].
 - unfold call;rewrite (matrix_sub both Var).
   exact(and_intro _ _ _ (Models.raw worlds)(and_intro _ _ _ (Models.six worlds)
    (and_intro _ _ _ (Models.labels worlds)(and_intro _ _ _ held path)))).
Qed.
Theorem use G both U n D E x y Y j f oldU Z (packet:derives G(result both U n D E x y Y j f oldU))
 (go:forall J h,mv G J h->forall R H K,Receiver.worlds J(rn h U)R H K->
  le J R(Supply.price(rn h U))->le J H(Supply.price(rn h U))->le J K(Supply.price(rn h U))->
  derives J(Operand.held(rn h U)H K(rn h n)(rn h D)(rn h E)(rn h x)(rn h y)(rn h Y)(rn h j))->
  derives J(subject both(rn h U)H(rn h n)(rn h f)(rn h oldU)(rn h x))->derives J(rename_formula h Z)):
 derives G Z.
Proof.
 apply(eliminate G 3(Supply.price U)(matrix both Var)[U;n;D;E;x;y;Y;j;f;oldU](fun _=>Zero)Z packet).
 intros J h m a bounds row;unfold call in row;rewrite (matrix_sub both Var) in row.
 pose(t:=and_right _ _ _ row);pose(k:=and_right _ _ _ t);pose(rest:=and_right _ _ _ k).
 apply(go J h m(a 0)(a 1)(a 2));try (apply bounds;lia).
 - constructor;[exact(and_left _ _ _ row)|exact(and_left _ _ _ t)|exact(and_left _ _ _ k)].
 - exact(and_left _ _ _ rest).
 - exact(and_right _ _ _ rest).
Qed.
Print Assumptions put.
Print Assumptions use.
Print Assumptions small.
Print Assumptions result_ren.
Print Assumptions result_sub.
