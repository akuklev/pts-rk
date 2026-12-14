(** Evaluate a lambda body by consuming its indexed source syntax. The
    substitution argument is represented by an ordinary low syntax code.
    The application clause runs the function on the recursively read operand. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectREval.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape Cursor Fields SyntaxFold Expressions.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Definition endo := nArrow C C.
Definition state := nArrow endo endo.
Definition motive := close (NLam 0 C state) eq_refl.
Definition identity := close (NLam 0 C (v 0)) eq_refl.
Definition finish value := nlams [(4,endo);(5,C)] value.
Definition sort_case := close (NLam 0 C (finish (SyntaxFold.un TSort (v 0)))) eq_refl.
Definition var_case := close (NLam 0 C (finish (v 5))) eq_refl.
Definition inputs := [(0,C);(1,C);(2,state);(3,state)].
Definition prod_case := close (nlams inputs (finish (SyntaxFold.bin TPi (v 0) (v 1)))) eq_refl.
Definition lam_case := close (nlams inputs (v 3)) eq_refl.
Definition app_case := close (nlams inputs (finish (napps (v 2) [v 4;napps (v 3) [v 4;v 5]]))) eq_refl.
Definition eval {n} (g x:Term nat n) :=
 app (table_apply g (map (@lift_closed n) [motive;sort_case;var_case;var_case;var_case;var_case;prod_case;lam_case;app_case;identity])) x.
Definition evaluator := lam Run.cell (lam (SyntaxFold.E V0) (lam Run.cell_at (eval (var (fsucc fzero)) V0))).
Definition evaluator_type := Π Run.cell (Arrow (SyntaxFold.E V0) (Arrow Run.cell_at Run.cell_at)).
Theorem evaluator_typed : Typed ε evaluator evaluator_type.
Proof. Retained.check_term. Qed.

Definition instantiate {n} (f:Fin n->Term nat 0) (a b:Term nat n) (p:a =ᵝ b) := replace_equiv f a b p.
Definition atom {n} (r:Term nat n) := app (lift_closed sort_term) r.
Definition index {n} k (r:Term nat n) := app (lift_closed (var_term k)) r.
Lemma sort_beta r x : eval (atom r) x =ᵝ @unary 0 TSort r.
Proof.
 assert (P:eval (atom Cursor.X) Cursor.Y =ᵝ unary TSort Cursor.X)
 by (apply (RkEval.convert_equal_sound 512); vm_compute; reflexivity).
 pose (f:=fin_match x (fin_match x (fin_match x (fin_match r (fun i:Fin 0=>match i with end))))).
 pose proof (instantiate f _ _ P) as H. unfold eval,table_apply,atom,unary,Run.combine in *.
 all: cbn [map fold_left] in *; structural_substitution_in H; exact H.
Qed.
Lemma var_beta k r x : eval (index k r) x =ᵝ (x:closed_term).
Proof.
 assert (P:eval (index k Cursor.X) Cursor.Y =ᵝ Cursor.Y)
 by (destruct k; apply (RkEval.convert_equal_sound 512); vm_compute; reflexivity).
 pose (f:=fin_match x (fin_match x (fin_match x (fin_match r (fun i:Fin 0=>match i with end))))).
 pose proof (instantiate f _ _ P) as H. unfold eval,table_apply,index in *; destruct k.
 all: cbn [map fold_left] in *; structural_substitution_in H; exact H.
Qed.
Definition left {n} : Term nat (S(S(S(S(S n))))) := var (fsucc (fsucc (fsucc (fsucc fzero)))).
Definition right {n} : Term nat (S(S(S(S n)))) := var (fsucc (fsucc (fsucc fzero))).
Definition lhs {n} k (l r gl gr x:Term nat n) := eval (SyntaxFold.intro k l r gl gr) x.
Definition rhs {n} k (l r gl gr x:Term nat n) := match k with
 | product=>SyntaxFold.binary product l r | lambda=>eval gr x
 | apply_node=>eval gl (eval gr x) end.
Lemma branch k l r gl gr x : @lhs 0 k l r gl gr x =ᵝ rhs k l r gl gr x.
Proof.
 pose (a:=@left 0); pose (b:=@right 1); pose (c:=@var nat 5 (fsucc (fsucc fzero)));
 pose (d:=@var nat 5 (fsucc fzero)); pose (z:=@V0 4).
 assert (P:lhs k a b c d z =ᵝ rhs k a b c d z)
 by (destruct k; apply (RkEval.convert_equal_sound 512); vm_compute; reflexivity).
 pose (f:=fin_match x (fin_match gr (fin_match gl (fin_match r (fin_match l
  (fun i:Fin 0=>match i with end)))))).
 pose proof (instantiate f _ _ P) as H; unfold lhs,rhs,eval,table_apply,SyntaxFold.intro,
 SyntaxFold.binary,unary,Run.combine in *; destruct k; cbn [map fold_left] in *;
 structural_substitution_in H; exact H.
Qed.
Theorem hereditary e {n} j :
 eval (SyntaxFold.generate (@term n e)) (SyntaxFold.literal (@𝓤 nat 0 j)) =ᵝ
 SyntaxFold.literal (@𝓤 nat 0 (result e j)).
Proof.
 revert n j; induction e as [|r|b B a A]; intros n j.
 - exact (var_beta zero Run.empty _).
 - apply sort_beta.
 - cbn [term SyntaxFold.generate result].
   etransitivity; [apply (branch apply_node)|]. cbn [rhs].
   etransitivity; [apply (branch lambda)|]. cbn [rhs].
   etransitivity; [eapply beta_app; [reflexivity|apply A]|apply B].
Qed.
Print Assumptions evaluator_typed.
Print Assumptions hereditary.
