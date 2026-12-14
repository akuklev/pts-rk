(** Introduce the displaced syntax and its cancelling variable cut in a
    prescribed original checker. The donor checker can have any width. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRebaseIdentity Require Space.
From BinderConstruction Require Index Recover.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticRawSubstitutionModelSyntax ArithmeticPolynomialShift ArithmeticPolynomialShiftSyntax
 ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses ArithmeticModelCarrier ArithmeticNaturalHeadRecovery
 ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticTermTowerBounds ArithmeticPairSquaring
 ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticDigitSubstitution.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation rel := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation variable := (unary TVar).
Local Abbreviation sq := ArithmeticPairSquaring.square.

Definition rows W R n k i t x :=
 And(row W R Shift[Succ k;t;x])
 (And(row W R Scope[Succ n;x])(row W R Substitute[k;variable i;x;t])).
Definition result W R n k i t := BEx (sq t)
 (rows (shift_term W)(shift_term R)(shift_term n)(shift_term k)(shift_term i)(shift_term t)(Var 0)).
Lemma rows_ren W R n k i t x f : rename_formula f(rows W R n k i t x)=
 rows(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f t)(rn f x).
Proof. unfold rows;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma result_ren W R n k i t f : rename_formula f(result W R n k i t)=
 result(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f t).
Proof. unfold result,BEx, sq;cbn [rename_formula rename_term];rewrite rows_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma bounded_result W R n k i t : bounded(result W R n k i t).
Proof. unfold result;apply bounded_ex;unfold rows;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma put G W R n k i t x (fit:derives G(Le x(sq t)))(acts:derives G(rows W R n k i t x)):
 derives G(result W R n k i t).
Proof. eapply(ex_intro _ _ x);unfold rows,inst;cbn [subst_formula subst_term replace_zero];
 rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fit acts). Qed.
Lemma read G W R n k i t Z (r:derives G(result W R n k i t))
 (use:forall J f,rel G J f->forall x,derives J(Le x(sq(rn f t)))->
 derives J(rows(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f t)x)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact r|].
 match goal with |-derives (?b::?gg) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G b);pose(p:=here gg b)end.
 exact(use _ S m(Var 0)(and_left _ _ _ p)(and_right _ _ _ p)). Qed.

Lemma finish G M P W R n k i t x
 (small:derives G(model M P(Succ M)))(dst:derives G(model W R(Succ W)))
 (grow:derives G(Le M W))(fee:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target M)W))
 (num:derives G(row M P Natural[i;k]))(arg:derives G(row M P Scope[n;variable i]))
 (inside:derives G(Le(Succ k)n))(sh:derives G(row M P Shift[Succ k;t;x]))
 (sc:derives G(row M P Scope[Succ n;x])) :
 derives G(rows W R n k i t x).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G M W P R op xs grow small dst).
 pose(idx:=Index.put _ W R k (variable i) i (eq_reflexivity _ _) (copy _ _ num)).
 pose(cut:=Recover.construct _ _ _ _ _ _ _ _ _ _ small dst grow fee idx arg sc
       (ArithmeticCallBounds.forget_successor _ _ _ inside)sh).
 exact(and_intro _ _ _(copy _ _ sh)(and_intro _ _ _(copy _ _ sc)cut)).
Qed.
Definition two x y (j:nat):=nth j[x;y]Zero.
Lemma bounds G x y z (X:derives G(Le x z))(Y:derives G(Le y z)):Workspace.small G(two x y)z.
Proof. intros [|[|j]];[exact X|exact Y|destruct j;apply zero]. Qed.

Theorem in_model G z O F W R P n k i t (M:=Space.middle z)
 (src:derives G(model O F(Succ O)))(dst:derives G(model W R(Succ W)))
 (small:derives G(model M P(Succ M)))(room:derives G(Le(Space.price z)W))
 (depth:derives G(Le n z))(syntax:derives G(Le t z))(index:derives G(Le i z))
 (inside:derives G(Le(Succ k)n))(num:derives G(row M P Natural[i;k]))
 (scoped:derives G(row O F Scope[n;t])) : derives G(result W R n k i t).
Proof.
 pose(cap:=Space.cost G (ArithmeticPolynomialShiftSyntax.capacity(Var 0)(Var 1))
   (two n t) z ltac:(vm_compute;lia)(bounds _ _ _ _ depth syntax)).
 pose(ad:=Space.cost G (invoke Scope[Var 0;variable(Var 1)])
   (two n i) z ltac:(vm_compute;lia)(bounds _ _ _ _ depth index)).
 pose(arg:=ArithmeticScopeConstructors.leaf G true M P n i k small num inside ad).
 pose(gr:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone Space.levels
      (Space.target_levels+Space.levels) ltac:(lia) G z)room).
 pose(fee:=transitive _ _ _ _ (Space.substitution G z)room).
 eapply ex_elim;[exact(ArithmeticPolynomialShift.construct G O F M P n(Succ k)t src small cap inside scoped)|].
 unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?b::?gg) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G b);pose(p:=here gg b)end.
 pose proof(m _ small)as sm;pose proof(m _ dst)as dm;rewrite model_rename in sm,dm.
 pose proof(m _ num)as nu;pose proof(m _ arg)as ar;rewrite fact_rename in nu,ar.
 pose proof(m _ fee)as fee';cbn[rename_formula]in fee';rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in fee'.
 apply(put _ _ _ _ _ _ _ (Var 0)(and_left _ _ _ p)).
 eapply finish;[exact sm|exact dm|exact(m _ gr)|exact fee'|exact nu|exact ar|exact(m _ inside)|
 exact(and_left _ _ _(and_right _ _ _ p))|exact(and_right _ _ _(and_right _ _ _ p))].
Qed.
Print Assumptions in_model.
