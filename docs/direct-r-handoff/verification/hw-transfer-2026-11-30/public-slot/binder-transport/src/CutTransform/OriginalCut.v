From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitProofChecker
 ExplicitRuleCodes ExplicitProofReconstruction StructuralCodes.
Module E := ExplicitJudgments.ExplicitJudgments.
Module C := ExplicitProofChecker.ExplicitProofChecker.
Module K := ExplicitRuleCodes.ExplicitRuleCodes.
Module R := ExplicitProofReconstruction.ExplicitProofReconstruction.
Scheme wf_rect' := Induction for E.wf Sort Type
 with ty_rect' := Induction for E.typ Sort Type
 with eq_rect' := Induction for E.equal Sort Type.

Fixpoint ctx_of {n} {G:Ctx nat n} {t A} (p:E.typ G t A) {struct p}:E.wf G.
Proof.
 destruct p; first [assumption|eapply ctx_of; eassumption].
Defined.

Section Replay.
Variable Env : forall {n m}, Ctx nat n -> Ctx nat m -> (Fin n -> Term nat m) -> Type.
Inductive Frames : forall {n m}, Ctx nat n -> Ctx nat m -> (Fin n -> Term nat m) -> Type :=
| base {n m} (G:Ctx nat n) (D:Ctx nat m) s : E.wf D -> Env G D s -> Frames G D s
| lift {n m} (G:Ctx nat n) (D:Ctx nat m) s A :
    Frames G D s -> Frames (G & A) (D & replace s A) (transpose s).
Derive Signature for Frames.

Variable up_env : forall n m (G:Ctx nat n) (D:Ctx nat m) s A,
 Env G D s -> Env (G & A) (D & replace s A) (transpose s).
Variable get : forall n m (G:Ctx nat n) (D:Ctx nat m) s,
 Env G D s -> E.wf D -> forall i,E.typ D (s i) (replace s (G !! i)).
Fixpoint current {n m G D s} (F:@Frames n m G D s) : Env G D s :=
 match F with base _ _ _ _ en => en | lift _ _ _ _ old => up_env _ _ _ _ _ _ (current old) end.
Local Definition W {n} (G:Ctx nat n) := forall m (D:Ctx nat m) s,Frames G D s -> E.wf D.
Local Definition T {n} (G:Ctx nat n) t A := forall m (D:Ctx nat m) s,Frames G D s ->
 E.typ D (replace s t) (replace s A).
Local Definition Q {n} (G:Ctx nat n) t u A := forall m (D:Ctx nat m) s,Frames G D s ->
 E.equal D (replace s t) (replace s u) (replace s A).

Local Ltac replay :=
  intros; unfold W,T,Q in *; intros; cbn [replace];
  repeat rewrite replace_subst;
  first [
    match goal with h:Frames ε _ _ |- _ => dependent elimination h; assumption end
  | match goal with h:Frames (_ & _) _ _ |- _ =>
       dependent elimination h; [assumption|eapply E.wf_extend; eauto] end
  | solve [eapply get; eauto using current]
  | match goal with F : Frames ?G ?D ?s |- _ =>
      repeat multimatch goal with
        H : forall m D0 s0, Frames _ _ _ -> _ |- _ =>
        first [specialize (H _ _ _ F) | specialize (H _ _ _ (lift _ _ _ _ F))]
      end
    end; solve [eauto 3 using E.typ_sort, E.typ_product, E.typ_lambda, E.typ_application, E.typ_conversion,
      E.equal_reflexive, E.equal_symmetric, E.equal_transitive, E.equal_beta, E.equal_product,
      E.equal_lambda, E.equal_application, E.equal_conversion, lift] ].

Definition map_wf {n G} (p:@E.wf n G): W G.
Proof. apply (wf_rect' (fun _ G _=>W G) (fun _ G t A _=>T G t A) (fun _ G t u A _=>Q G t u A));first [exact p|replay]. Defined.
Definition map_typ {n G t A} (p:@E.typ n G t A): T G t A.
Proof. apply (ty_rect' (fun _ G _=>W G) (fun _ G t A _=>T G t A) (fun _ G t u A _=>Q G t u A));first [exact p|replay]. Defined.
Definition map_eq {n G t u A} (p:@E.equal n G t u A): Q G t u A.
Proof. apply (eq_rect' (fun _ G _=>W G) (fun _ G t A _=>T G t A) (fun _ G t u A _=>Q G t u A));first [exact p|replay]. Defined.
End Replay.
Definition Names {n m} (G:Ctx nat n) (D:Ctx nat m) (s:Fin n->Term nat m) :=
 forall i, sigT (fun j:Fin m => ((s i=var j)/\(replace s (G !! i)=D !! j))%type).
Definition names_up n m (G:Ctx nat n) (D:Ctx nat m) s A (e:Names G D s):
 Names (G & A) (D & replace s A) (transpose s).
Proof.
 intro i;dependent elimination i as [fzero|fsucc i].
 - exists fzero;split;[reflexivity|apply replace_lift_shift].
 - destruct (e i) as [j [x a]]. exists (fsucc j);split.
   + change (shift (s i)=var (fsucc j));rewrite x;reflexivity.
   + change (replace (transpose s) (shift (G !! i))=shift (D !! j)).
     rewrite replace_lift_shift,a;reflexivity.
Defined.
Definition names_get n m (G:Ctx nat n) (D:Ctx nat m) s (e:Names G D s) (wd:E.wf D) i:
 E.typ D (s i) (replace s (G !! i)).
Proof. destruct (e i) as [j [-> ->]];exact (E.typ_variable _ j wd). Defined.
Definition weaken {n} {G:Ctx nat n} {t B} (p:E.typ G t B) A (wd:E.wf (G & A)):
 E.typ (G & A) (shift t) (shift B).
Proof.
 pose (s:=fun i:Fin n=>@var nat (S n) (fsucc i)).
 assert (names:Names G (G & A) s).
 { intro i;exists (fsucc i);split;[reflexivity|apply replace_as_rename]. }
 pose (v:=map_typ (@Names) names_up names_get p _ _ s (base _ _ _ _ wd names)).
 unfold s in v;rewrite !replace_as_rename in v;exact v.
Defined.
Definition Images {n m} (G:Ctx nat n) (D:Ctx nat m) (s:Fin n->Term nat m) :=
 forall i,E.wf D -> E.typ D (s i) (replace s (G !! i)).
Definition pred_wf {n} {G:Ctx nat n} {A} (w:E.wf (G & A)):E.wf G.
Proof. dependent elimination w as [E.wf_extend G A a p]; exact (ctx_of p). Defined.
Definition images_up n m (G:Ctx nat n) (D:Ctx nat m) s A (e:Images G D s):
 Images (G & A) (D & replace s A) (transpose s).
Proof.
 intros i wd;dependent elimination i as [fzero|fsucc i].
 - change (E.typ (D & replace s A) (var fzero) (replace (transpose s) (shift A))).
   rewrite replace_lift_shift;exact (E.typ_variable _ fzero wd).
 - change (E.typ (D & replace s A) (shift (s i)) (replace (transpose s) (shift (G !! i)))).
   rewrite replace_lift_shift;exact (weaken (e i (pred_wf wd)) _ wd).
Defined.
Definition images_get n m (G:Ctx nat n) (D:Ctx nat m) s (e:Images G D s) (wd:E.wf D) i:=e i wd.
Definition singleton {n} {G:Ctx nat n} {u A} (q:E.typ G u A):
 Images (G & A) G (fin_match u (fun i=>var i)).
Proof.
 intros i wd;dependent elimination i as [fzero|fsucc i];
 cbn [index ctx_top ctx_pred fin_match];unfold shift;rewrite replace_rename;cbn [fin_match];rewrite replace_var.
 - exact q.
 - exact (E.typ_variable G i wd).
Defined.
Definition cut_t {n} {G:Ctx nat n} {u A t B} (q:E.typ G u A) (p:E.typ (G & A) t B):
 E.typ G (subst t u) (subst B u):=map_typ (@Images) images_up images_get p _ _ _
  (base _ _ _ _ (ctx_of q) (singleton q)).
Definition cut_e {n} {G:Ctx nat n} {u A t t' B} (q:E.typ G u A) (p:E.equal (G & A) t t' B):
 E.equal G (subst t u) (subst t' u) (subst B u):=map_eq (@Images) images_up images_get p _ _ _
  (base _ _ _ _ (ctx_of q) (singleton q)).
