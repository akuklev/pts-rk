(** Open the literal diagram classifier with fresh variables. All seven
    binders are original products. Applying a witness below a binder uses
    weakening and application; it needs no eta conversion. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation Reduction
  AbstractRewriting DefEq SN.
From PTSrk.Combinatory Require NativeCanonicity.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalFormulaLogic.
From CutTransfer Require Transfer.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes DirectRStructural.Structural DirectRLogic.NegativeLogic NativeCanonicity.NativeCanonicity.
Unset Implicit Arguments.

Lemma move_or_normal {n} (t:Term nat n) : Normal t \/ exists u,step nat n t u.
Proof.
 induction t;try solve[left;intros u H;inversion H].
 all: destruct IHt1 as [N|[u step1]];
   [|right;eexists;constructor;exact step1].
 all: destruct IHt2 as [M|[v step2]];
   [|right;eexists;constructor;exact step2].
 - left;intros u H;inversion H;subst;[eapply N|eapply M];eassumption.
 - left;intros u H;inversion H;subst;[eapply N|eapply M];eassumption.
 - destruct t1;try solve[left;intros u H;inversion H;subst;[eapply N|eapply M];eassumption].
   right;eexists;apply step_beta.
Qed.

Lemma normalize {n} (G:Ctx nat n) t C (w:@wf nat RankSorts n G) (typed:Typed G t C):
 exists u,Normal u /\ Typed G u C.
Proof.
 pose proof (strong_normalization G t C w typed) as acc. revert typed.
 induction acc as [t below ih];intro typed.
 destruct(move_or_normal t) as [N|[u red]];[now exists t|].
 apply (ih u red). eapply subject_reduction;eassumption.
Qed.

Lemma fresh {n} (G:Ctx nat n) t A B (typed:Typed G t (Π A B)) :
 Typed (G&A) (app (shift t) V0) B.
Proof.
 pose proof (tApp (weakening RankSorts _ _ A typed) (tV (G&A) fzero)) as body.
 change (Typed (G&A) (app (shift t) V0) (subst (rename (weak fsucc) B) V0)) in body.
 replace (subst (rename (weak fsucc) B) V0) with B in body;[exact body|].
 symmetry;unfold subst;rewrite replace_rename. rewrite <-(replace_var B) at 2.
 apply replace_ext;intro i;dependent elimination i;reflexivity.
Qed.

Definition family := forall n,Ctx nat n->Term nat n->Prop.
Fixpoint under (last:family) count {n} (G:Ctx nat n) (T:Term nat n) : Prop :=
 match count with
 | 0=>last n G T
 | S k=>match T with Π A B=>under last k (G&A) B | _=>False end
 end.
Definition has_body : family := fun n G T=>exists b,Normal b /\ Typed G b T.
Definition seven phi m b last := under last 7 ε (Transfer.classifier phi m b).

Lemma telescope last count {n} (G:Ctx nat n) (T:Term nat n)
    (last_rule:forall n (G:Ctx nat n) T,@wf nat RankSorts n G->formed G T->
                      (inhabited G T <-> last n G T)):
 @wf nat RankSorts n G->formed G T->under (fun _ _ _=>True) count G T->
 (inhabited G T <-> under last count G T).
Proof.
 revert n G T;induction count as [|k ih];intros n G T w [s formedT] shape.
 - apply last_rule;[exact w|now exists s].
 - destruct T as [|A B| | |];try contradiction.
   destruct (Π_inversion RankSorts A _ B formedT) as [a [b [c [_ [domain [codomain _]]]]]].
   specialize(ih _ (G&A) B (wf_cons _ w domain) (ex_intro _ _ codomain) shape).
   split;[intros [t typed];apply ih;exists(app(shift t)V0);apply fresh,typed|].
   intros opened;destruct(proj2 ih opened) as [body typed];exists(lam A body);exact(tLam domain typed).
Qed.

Theorem seven_bodies phi m b :
 inhabited ε (Transfer.classifier phi m b) <-> seven phi m b has_body.
Proof.
 apply telescope.
 - intros n G T w formedT;split;[intros [t h];exact(normalize G t T w h)|].
   intros [t [_ typed]];now exists t.
 - constructor.
 - apply FunctionalFormulaLogic.formula_formed. intro i;dependent elimination i.
 - exact I.
Qed.

(** At any open leaf an explicit denial and a fresh type variable turn
    the selected body into a normal proof of an atomic type. *)
Definition atomic : family := fun n G T=>
 let C:=(G & Neg T) & 𝓤 0 in
 exists t, Normal t /\ Typed C t V0.
Lemma probe {n} (G:Ctx nat n) T (w:@wf nat RankSorts n G) (formation:formed G T)
    (body:inhabited G T) : atomic n G T.
Proof.
 destruct body as [t typed];destruct formation as [s formT].
 assert (no:Typed (G&Neg T) V0 (Neg (shift T))).
 { rewrite <-shift_neg;exact(tV _ fzero). }
 pose proof (arrow_application _ _ _ _ _ no (weakening RankSorts _ _ (Neg T) typed)) as bottom.
 pose proof (fresh _ _ _ _ bottom) as leaf.
 refine (normalize _ _ _ _ leaf).
 apply (wf_cons _ (wf_cons _ w (neg_formation G T s formT)) (tU _ 0)).
Qed.

Fixpoint head {n} (t:Term nat n) : option (Fin n) :=
 match t with var i=>Some i | app f _=>head f | _=>None end.
Definition active_head {n} (G:Ctx nat n) (t:Term nat n) := exists i,
 head t=Some i /\ forall r,~((G !! i) =ᵝ 𝓤 r).

Lemma function_head {n} (t:Term nat n) : forall G A B,
 Normal t -> (forall X b,t<>lam X b) -> Typed G t (Π A B) -> active_head G t.
Proof.
 induction t;intros G A B normal inert typed.
 - destruct (𝓤_inversion RankSorts _ _ typed) as [? [_ eq]];exfalso;eapply product_not_sort;exact eq.
 - destruct (Π_inversion RankSorts _ _ _ typed) as [? [? [? [_ [_ [_ eq]]]]]];
   exfalso;eapply product_not_sort;exact eq.
 - exists f;split;[reflexivity|]. intros r sort;apply (product_not_sort A B r).
   transitivity (G!!f);[exact (var_inversion RankSorts _ _ typed)|exact sort].
 - exfalso;eapply inert;reflexivity.
 - destruct (app_inversion RankSorts _ _ _ typed) as [X [Y [ft _]]].
   apply (IHt1 G X Y);[| |exact ft].
   + intros u red;apply(normal(app u t2));constructor;exact red.
   + intros D body eq;subst;apply(normal(subst body t2));constructor.
Qed.

Lemma variable_head {n} (t:Term nat n) G (i:Fin n):
 Normal t -> Typed G t (var i) -> active_head G t.
Proof.
 intros normal typed;destruct t.
 - destruct(𝓤_inversion RankSorts _ _ typed)as [? [_ eq]];exfalso;eapply var_not_sort;exact eq.
 - destruct(Π_inversion RankSorts _ _ _ typed)as [? [? [? [_ [_ [_ eq]]]]]];
   exfalso;eapply var_not_sort;exact eq.
 - exists f;split;[reflexivity|]. intros r sort;apply(var_not_sort i r).
   transitivity(G!!f);[exact (var_inversion RankSorts _ _ typed)|exact sort].
 - destruct(λ_inversion RankSorts _ _ _ typed)as [? [? [_ [_ eq]]]];
   exfalso;eapply product_not_var;symmetry;exact eq.
 - destruct(app_inversion RankSorts _ _ _ typed)as [A [B [ft _]]].
   apply(function_head t1 G A B);[| |exact ft].
   + intros u red;apply(normal(app u t2));constructor;exact red.
   + intros X body eq;subst;apply(normal(subst body t2));constructor.
Qed.

Definition neutral : family := fun n G T=>
 let C:=(G & Neg T) & 𝓤 0 in
 exists t, Normal t /\ Typed C t V0 /\ active_head C t.

Theorem from_witness phi m b (value:Transfer.closed_at(Transfer.classifier phi m b)):
 seven phi m b neutral.
Proof.
 assert (go:forall count n (G:Ctx nat n) T,@wf nat RankSorts n G->formed G T->
   under (fun _ _ _=>True) count G T->inhabited G T->under neutral count G T).
 { induction count as [|k ih];intros n G T w formT shape body.
   - destruct (probe G T w formT body) as [t [N h]]. exists t;split;[exact N|].
     split;[exact h|exact(variable_head t _ fzero N h)].
   - destruct T;try contradiction. destruct formT as [s h].
     destruct(Π_inversion RankSorts _ _ _ h) as [a [b' [c [_ [dom [cod _]]]]]].
     apply ih;[exact(wf_cons _ w dom)|now exists b'|exact shape|].
     destruct body as [t typed];eexists;apply fresh,typed. }
 apply go;[constructor| |exact I|destruct value as [t h];now exists t].
 apply FunctionalFormulaLogic.formula_formed;intro i;dependent elimination i.
Qed.
Print Assumptions seven_bodies.
Print Assumptions from_witness.
