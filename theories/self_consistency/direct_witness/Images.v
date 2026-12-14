(** The admissible HOAS families are folds of genuine source bodies. The
    following equality is in the original target syntax, also under binders. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRStructural.
Import DirectRStructural.Structural.
From PTSrk.SelfInterpreter Require Import ChurchSyntax ChurchSyntaxFold.
Import ChurchSyntax.ChurchSyntax ChurchSyntaxFold.ChurchSyntaxFold.

Lemma input_renaming m (t : Term nat m) :
 forall k (r : Fin m -> Fin k) n (X z s u p l a : Term nat n) env,
 ast_fold X z s u p l a env (rename r t) =
 ast_fold X z s u p l a (fun i => env (r i)) t.
Proof.
 induction t; intros; cbn [rename ast_fold]; try reflexivity;
 rewrite ?IHt1, ?IHt2; try reflexivity;
 f_equal; f_equal; apply ast_fold_environment_ext; intro i;
 dependent elimination i; reflexivity.
Qed.

Lemma input_substitution m (t : Term nat m) :
 forall k (r : Fin m -> Term nat k) n (X z s u p l a : Term nat n) env,
 ast_fold X z s u p l a env (replace r t) =
 ast_fold X z s u p l a (fun i => ast_fold X z s u p l a env (r i)) t.
Proof.
 induction t; intros; cbn [replace ast_fold]; try reflexivity;
 rewrite ?IHt1, ?IHt2; try reflexivity;
 f_equal; f_equal; apply ast_fold_environment_ext; intro i;
 dependent elimination i; cbn [transpose fin_match ast_fold]; try reflexivity;
 unfold shift; rewrite input_renaming,ast_fold_rename; reflexivity.
Qed.
Definition body {m n} (X z s u p l a : Term nat n) (env : Fin m -> Term nat n)
 (B : Term nat (S m)) :=
 lam X (ast_fold (shift X) (shift z) (shift s) (shift u) (shift p)
    (shift l) (shift a) (transpose env) B).

Theorem body_image m n (X z s u p l a : Term nat n) env (B : Term nat (S m)) v :
 step nat n (app (body X z s u p l a env B) (ast_fold X z s u p l a env v))
   (ast_fold X z s u p l a env (subst B v)).
Proof.
 unfold body,subst. rewrite input_substitution.
 eapply eq_ind with (x := _) (P := fun t => step nat n _ t).
 - apply step_beta.
 - unfold subst. rewrite ast_fold_replace.
   repeat rewrite replace_shift_substitution.
   apply ast_fold_environment_ext. intro i. dependent elimination i;
   cbn [transpose fin_match replace ast_fold]; [reflexivity|apply replace_shift_substitution].
Qed.
Print Assumptions input_substitution.
Print Assumptions body_image.
