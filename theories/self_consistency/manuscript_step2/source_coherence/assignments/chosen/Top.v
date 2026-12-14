(** Substitution below any number of binders. A captured operand uses the
    chosen measured thinning, including its full tag. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
From ManuscriptSourceDecoration Require Import SourceCut SourceEquations Coherence.
From ManuscriptSourceDecoration Require Substitution.
From ManuscriptFormationDepth Require Import Transform Cut.
From ManuscriptChosenAssignments Require ReplayTags Thinning.
Section Input.
Context {n G u A}(arg:@E.typ n G u A).
Inductive image {m} (D:Ctx nat m):Term nat m -> Term nat m -> expr m -> Type:=
| kept (i:Fin m):image D(var i)(D!!i)(variable i)
| active (rho:Fin n->Fin m):Cut.thin G D rho ->
    image D(rename rho u)(rename rho A)(ren rho(tag arg)).
Record slots {l m}(L:Ctx nat l)(D:Ctx nat m)(s:Fin l->Term nat m):={
 tags:Fin l->expr m;
 slots_at:forall i,image D(s i)(replace s(L!!i))(tags i)
}.
Arguments tags {_ _ _ _ _} _ _.
Arguments slots_at {_ _ _ _ _} _ _.
Definition extend l m (L:Ctx nat l)(D:Ctx nat m)s X(e:slots L D s):
 slots(L & X)(D & replace s X)(transpose s).
Proof.
 refine {|tags:=TaggedSyntax.lift(tags e)|};intro i;dependent elimination i as [fzero|fsucc i].
 - change(image (D & replace s X) (var fzero)(replace(transpose s)(shift X))(variable fzero)).
   rewrite replace_lift_shift;exact(kept (D & replace s X) fzero).
 - change(image (D & replace s X) (shift(s i))(replace(transpose s)(shift(L!!i)))(ren fsucc(tags e i))).
   rewrite replace_lift_shift;destruct(slots_at e i)as [j|rho th].
   + exact(kept (D & replace s X) (fsucc j)).
   + unfold shift;rewrite !rename_comp,ren_ren. apply active.
     intro j;change(rename(fun i=>fsucc(rho i))(G!!j)=shift(D!!rho j)).
     unfold shift;now rewrite <-th,rename_comp.
Defined.
Definition values l m (L:Ctx nat l)(D:Ctx nat m)s(e:slots L D s):=tags e.
Lemma lifted l m L D s X(e:@slots l m L D s)i:
 values _ _ _ _ _(extend _ _ _ _ _ X e)i=TaggedSyntax.lift(values _ _ _ _ _ e)i.
Proof. reflexivity. Qed.
Definition lookup l m (L:Ctx nat l)(D:Ctx nat m)s(e:slots L D s)(w:E.wf D)i:
 {v:E.typ D(s i)(replace s(L!!i))|ht v<=hw w+S(ht arg) /\ tag v=tags e i}.
Proof.
 destruct(slots_at e i)as [j|rho th].
 - exists(E.typ_variable _ _ w);split;[cbn[ht];lia|reflexivity].
 - destruct(Thinning.choose arg rho th w)as [p [b t]];exists p;split;[lia|exact t].
Defined.
Definition root:slots(G & A)G(fin_match u (@var nat n)).
Proof.
 refine {|tags:=fin_match(tag arg)(@variable n)|};intro i;dependent elimination i as [fzero|fsucc i].
 - change(image G u (subst(shift A)u)(tag arg));rewrite Substitution.replace_top_shift.
   pose proof(active G (fun i=>i)(fun j=>rename_id (G!!j)))as id.
   rewrite !rename_id,Substitution.ren_id in id;exact id.
 - change(image G (var i)(subst(shift(G!!i))u)(variable i));rewrite Substitution.replace_top_shift.
   exact(kept G i).
Defined.
Definition choose {t B}(body:E.typ(G & A)t B):
 {v:E.typ G(subst t u)(subst B u)|
   ht v<=hw(ctx_of arg)+(1+ht arg)*ht body /\ tag v=TaggedSyntax.single(tag body)(tag arg)}.
Proof.
 exact(ReplayTags.transformed (@slots) extend values lifted (S(ht arg)) ltac:(lia) lookup
 _ _ _ _ body _ _ _(base _ _ _ _ (ctx_of arg)root)).
Defined.
Theorem beta_tags {t B}(body:E.typ(G & A)t B)T(q:E.typ G(subst t u)T):
 (same(subst B u)T * (TaggedSyntax.single(tag body)(tag arg)=tag q))%type.
Proof.
 destruct(choose body)as [p [cost t0]].
 destruct(Coherence.compare _ _ _ _ p _ _ q(fun i=>identical _))as [eq tagq].
 exact(eq,eq_trans(eq_sym t0)tagq).
Defined.
End Input.
Print Assumptions choose.
Print Assumptions beta_tags.
