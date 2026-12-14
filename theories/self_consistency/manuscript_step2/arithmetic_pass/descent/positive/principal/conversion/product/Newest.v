(** The newest variable retains its grade through any six-rule conversion
    spine, even when its resulting classifier is not a product. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction HeadFacts.
From ManuscriptPassPreservation Require VariableContext.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticNaturalFunctionality
 ArithmeticFactTransport ArithmeticTypedVariable ArithmeticTreeDeductions ArithmeticHornModelSubstitution ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition task (p x:nat->term):=Imp(Eq(x 4)(var(p 4)))(lookup(p 0)(p 1)(x 3)Zero(x 6)).
Definition schema:=task(fun i=>Var(7+i))Var.
Definition setup (p:nat->term):=And(model(p 3)(p 2)(Succ(p 3)))(fact(p 2)(Succ(p 3))Natural[p 4;Zero]).
Lemma value p x:ArithmeticFusedSymbolicVectorClock.value 7 schema p x=task p x.
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,schema,task,var,lookup;cbn [subst_formula];rewrite ArithmeticTypedVariable.unary_subst,fact_subst;reflexivity. Qed.
Lemma setup_sub p:subst_formula p(setup Var)=setup p.
Proof. unfold setup;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst;reflexivity. Qed.
Lemma cases:TypingInduction.handles schema(setup Var).
Proof.
 intros G p a x k member M fm _ _ F child raw I;rewrite setup_sub in fm;destruct k;cbn in member;try solve[exfalso;intuition discriminate].
 all:rewrite value;apply imp_intro;match goal with |-derives (?A :: ?J) _=>pose(ctx:=A::J);pose(eq:=transitivity _ _ _ _ (under _ A _ (F 4))(here J A)) end.
 1,3,4,5:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq];discriminate.
 - pose(idx:=ArithmeticTreeDeductions.unary_injective _ TVar _ _ eq).
   assert(num:derives ctx (fact(p 2)(Succ(p 3))Natural[p 4;a 4])).
   { eapply two_equal;[exact idx|apply eq_reflexivity|apply under;exact(raw 0 _ _ eq_refl)]. }
   pose(z:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ (under _ _ _(and_left _ _ _ fm))num(under _ _ _(and_right _ _ _ fm))).
   eapply ArithmeticCallArguments.three_equal;[apply under;exact(F 2)|exact z|apply under;exact(F 6)|apply under;exact(child 1 _ _ eq_refl)].
 - pose proof(I 0 _ eq_refl)as sub;rewrite value in sub.
   pose(previous:=imp_elim ctx _ _ (under _ _ _ sub)eq).
   eapply ArithmeticCallArguments.three_equal;[apply under;exact(F 2)|apply eq_reflexivity|apply under;exact(F 6)|exact previous].
Qed.
Theorem grade G V H W R n D E i index c T j (m:derives G(TypingProgram.model V R(Succ W)H))(r:derives G(model W R(Succ W)))
 (z:derives G(fact R(Succ W)Natural[index;Zero]))(body:derives G(typed V H n D(TypingProgram.extend E i)c(var index)T j)):
 derives G(Eq j i).
Proof.
 pose(p:=fun a=>nth a[V;H;R;W;index]Zero).
 pose(x:=fun a=>nth a[c;n;D;TypingProgram.extend E i;var index;T;j]Zero).
 pose proof(TypingInduction.over_typing schema(setup Var) ltac:(apply bounded_imp;[constructor|apply fact_bounded])cases G p x m
  ltac:(rewrite setup_sub;exact(and_intro _ _ _ r z))body)as row;rewrite value in row.
 exact(VariableContext.head_grade _ _ _ _ _ _ _ _ m (imp_elim _ _ _ row(eq_reflexivity _ _))).
Qed.
Print Assumptions grade.
