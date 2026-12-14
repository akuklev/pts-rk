From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptFormationDepth Require Import Transform.
Definition bounded_name n m (G:Ctx nat n) (D:Ctx nat m) s (e:Names G D s) (wd:E.wf D) i:
 {p:E.typ D (s i) (replace s (G !! i))|ht p<=hw wd+1}.
Proof. destruct (e i) as [j [-> ->]];exists (E.typ_variable _ _ wd);cbn [ht];lia. Defined.
Definition thin {n m} (G:Ctx nat n) (D:Ctx nat m) rho:=forall i,rename rho (G !! i)=D !! (rho i).
Definition rename_paid {n m} {G:Ctx nat n} {D:Ctx nat m} {u A} (q:E.typ G u A) (rho:Fin n->Fin m)
 (e:thin G D rho) (wd:E.wf D):{q':E.typ D (rename rho u) (rename rho A)|ht q'<=hw wd+ht q}.
Proof.
 pose (s:=fun i=>@var nat m (rho i)).
 assert (names:Names G D s) by (intro i;exists (rho i);split;[reflexivity|unfold s;rewrite replace_as_rename;apply e]).
 pose (out:=bounded_t (@Names) names_up 1 ltac:(lia) bounded_name _ _ _ _ q _ _ s (base _ _ _ _ wd names)).
 unfold s in out;cbn [charge Nat.mul] in out;rewrite !replace_as_rename,Nat.add_0_r in out;exact out.
Defined.
Section Single.
Context {n} {G:Ctx nat n} {u A} (q:E.typ G u A).
Inductive image {m} (D:Ctx nat m) (x B:Term nat m):Type:=
| kept (j:Fin m): x=var j -> B=D !! j -> image D x B
| picked (rho:Fin n->Fin m):thin G D rho->x=rename rho u->B=rename rho A->image D x B.
Definition slots {l m} (S:Ctx nat l) (D:Ctx nat m) (s:Fin l->Term nat m):=
 forall i,image D (s i) (replace s (S !! i)).
Definition up l m (S:Ctx nat l) (D:Ctx nat m) s X (e:slots S D s): slots (S & X) (D & replace s X) (transpose s).
Proof.
 intro i;dependent elimination i as [fzero|fsucc i].
 - apply (kept _ _ _ fzero);[reflexivity|apply replace_lift_shift].
 - change (image (D & replace s X) (shift (s i)) (replace (transpose s) (shift (S !! i)))).
   rewrite replace_lift_shift. destruct (e i) as [j -> ->|rho embed -> ->].
   + apply (kept _ _ _ (fsucc j));reflexivity.
   + apply (picked _ _ _ (fun j=>fsucc (rho j))).
     * intro j;change (rename (fun i=>fsucc (rho i)) (G !! j)=shift (D !! rho j)).
       unfold shift;rewrite <-embed,rename_comp;reflexivity.
     * unfold shift;apply rename_comp.
     * unfold shift;apply rename_comp.
Defined.
Definition rate:=S (ht q).
Definition fetch l m (S:Ctx nat l) (D:Ctx nat m) s (e:slots S D s) (wd:E.wf D) i:
 {p:E.typ D (s i) (replace s (S !! i))|ht p<=hw wd+rate}.
Proof.
 destruct (e i) as [j -> ->|rho embed -> ->].
 - exists (E.typ_variable _ _ wd);cbn [ht];unfold rate;lia.
 - destruct (rename_paid q rho embed wd) as [p h];exists p;unfold rate;lia.
Defined.
Definition single: slots (G & A) G (fin_match u (fun i=>var i)).
Proof.
 intro i;dependent elimination i as [fzero|fsucc i];
 cbn [index ctx_top ctx_pred fin_match];unfold shift;rewrite replace_rename;cbn [fin_match];rewrite replace_var.
 - apply (picked _ _ _ (fun i=>i));[intro j;apply rename_id|symmetry;apply rename_id|symmetry;apply rename_id].
 - apply (kept _ _ _ i);reflexivity.
Defined.
Definition ty {t B} (p:E.typ (G & A) t B):
 {v:E.typ G (subst t u) (subst B u)|ht v<=hw (ctx_of q)+rate*ht p}:=
 bounded_t (@slots) up rate (Nat.lt_0_succ _) fetch _ _ _ _ p _ _ _ (base _ _ _ _ (ctx_of q) single).
Definition eq {t v B} (p:E.equal (G & A) t v B):
 {o:E.equal G (subst t u) (subst v u) (subst B u)|he o<=hw (ctx_of q)+rate*he p}:=
 bounded_e (@slots) up rate (Nat.lt_0_succ _) fetch _ _ _ _ _ p _ _ _ (base _ _ _ _ (ctx_of q) single).
End Single.
Print Assumptions ty.
Print Assumptions eq.
