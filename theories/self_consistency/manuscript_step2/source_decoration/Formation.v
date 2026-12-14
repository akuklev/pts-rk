(** Proof-relevant formation and change of declaration for the original
    sixteen rules. All output proofs are quotable. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptSourceDecoration Require Import SourceCut.
Record formation {n}(G:Ctx nat n)(A:Term nat n):Type:=form {
 grade:nat; proof:E.typ G A(𝓤 grade) }.
Arguments form {_ _ _} _ _.
Arguments grade {_ _ _} _.
Arguments proof {_ _ _} _.
Definition split_for {n}(G:Ctx nat n)(t:Term nat n):Type:=
 match t with Π A B=>(formation G A*formation(G&A)B)%type|_=>unit end.
Fixpoint apart {n G t T}(p:@E.typ n G t T):split_for G t.
Proof. destruct p;cbn;try exact tt;[exact(form _ p1,form _ p2)|apply (apart _ _ _ _ p)]. Defined.

Definition weaken_e {n}{G:Ctx nat n}{t u T}(p:E.equal G t u T) A (wd:E.wf(G&A)):
 E.equal(G&A)(shift t)(shift u)(shift T).
Proof.
 pose (s:=fun i:Fin n=>@var nat(S n)(fsucc i)).
 assert (env:Names G(G&A)s) by (intro i;exists(fsucc i);split;[reflexivity|apply replace_as_rename]).
 pose (q:=map_eq (@Names) names_up names_get p _ _ s(base _ _ _ _ wd env)).
 unfold s in q;rewrite !replace_as_rename in q;exact q.
Defined.
Definition change {n}{G:Ctx nat n}{A A' a t T}(d:E.equal G A A'(𝓤 a))
 (form':E.typ G A'(𝓤 a))(p:E.typ(G&A)t T):E.typ(G&A')t T.
Proof.
 pose(w:=E.wf_extend G A' a form').
 assert(env:Images(G&A)(G&A')(@var nat(S n))).
 { intros i wd;rewrite replace_var;dependent elimination i as [fzero|fsucc j].
   - apply(E.typ_conversion _ _ (shift A')(shift A) a (E.typ_variable _ fzero wd)).
     exact(weaken_e (E.equal_symmetric _ _ _ _ d) A' wd).
   - exact(E.typ_variable _ (fsucc j) wd). }
 pose(q:=map_typ (@Images) images_up images_get p _ _ _ (base _ _ _ _ w env)).
 rewrite !replace_var in q;exact q.
Defined.
Definition instance_eq {n}{G:Ctx nat n}{A B u v a b}
 (d:E.typ G A(𝓤 a))(f:E.typ(G&A)B(𝓤 b))(x:E.typ G u A)(y:E.typ G v A)(e:E.equal G u v A):
 E.equal G(subst B u)(subst B v)(𝓤 b).
Proof.
 pose(s:=E.typ_sort (G&A)b(E.wf_extend G A a d)).
 pose(h:=E.typ_lambda G A (𝓤 b) B a 0 d s f).
 pose(l:=E.equal_beta G A(𝓤 b)B u a 0 d s f x).
 pose(r:=E.equal_beta G A(𝓤 b)B v a 0 d s f y).
 pose(m:=E.equal_application G A(𝓤 b)_ _ u v(E.equal_reflexive _ _ _ h)e).
 exact(E.equal_transitive _ _ _ _ _ (E.equal_symmetric _ _ _ _ l)(E.equal_transitive _ _ _ _ _ m r)).
Defined.
Definition lookup_formed {n}{G:Ctx nat n}(w:E.wf G):forall i,formation G(G!!i).
Proof.
 induction n as [|n ih];intros i;[dependent elimination i|].
 dependent elimination w as [E.wf_extend G A a p];dependent elimination i as [fzero|fsucc j].
 - exact(form a(weaken p A (E.wf_extend G A a p))).
 - destruct (ih G(ctx_of p)j)as [b q];exact(form b(weaken q A (E.wf_extend G A a p))).
Defined.
