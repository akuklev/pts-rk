(** One relation for a standard Hw formula on the selected bank; the source
    valuation and the assignment code are supplied only after that choice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Binder Compiler Encode.
From ModelTruth Require Bridge Translate.
From TableHierarchy Require Check Language.
Import ListNotations FirstOrder FunctionalSyntax.
Module L := Translate.
Module C := TableHierarchy.Check.
Module HLang := TableHierarchy.Language.

Definition actual {n} (v:nat->term n) names := map (fun i=>v(Bridge.reg i)) names.
Lemma lookup {n} (v:nat->term n) names i (inside:In i names) :
 at_slot(actual v names)(L.index names i)=v(Bridge.reg i).
Proof.
 induction names as [|j rest ih];[contradiction|].
 cbn [L.index]. destruct(i=?j)eqn:eqn;[apply Nat.eqb_eq in eqn;subst;reflexivity|].
 change (at_slot(actual v rest)(L.index rest i)=v(Bridge.reg i)).
 apply ih;destruct inside as [eq|ok];[apply Nat.eqb_neq in eqn;congruence|exact ok].
Qed.
Definition represents w names q (r:term(dim w)) :=
 forall j(f:move w j)e rho v, length rho=length names ->
 proves j(cap j 1 e)->Syntax.layout j e rho->
 Bridge.fields(bank j)v->Bridge.match_names names rho v (L.free q)->
 proves j(FunctionalSyntax.iff(inc j(trename(ren f)r)e)(fm v(C.expand q))).

Theorem choose w names q Z (ok:L.supported q)(cover:List.incl (L.free q) names)
 (cert:proves w(literal w Physical.certificate))
 (width:room w(length names+Syntax.depth(L.lower names q)))
 (use:forall j(f:move w j)r,proves j(cap j 2 r)->represents j names q r->
                            proves j(frename(ren f)Z)) : proves w Z.
Proof.
 apply(Compiler.run (L.lower names q) w (length names) Z (L.scoped q names cover) cert width).
 intros j f r small selected;apply(use j f r small).
 intros k g e rho v size fit env fields bind.
 eapply Compiler.compose;[exact(selected k g e rho size fit env)|].
 apply Connectives.internal,Bridge.exchange;assumption.
Qed.

Theorem run w p fresh vars names Z (cover:List.incl(L.parameters p fresh vars)names)
 (cert:proves w(literal w Physical.certificate))
 (width:room w(length names+Syntax.depth(L.query names p fresh vars)))
 (use:forall j(f:move w j)r,proves j(cap j 2 r)->represents j names (HLang.interpret p fresh vars) r->
                            proves j(frename(ren f)Z)) : proves w Z.
Proof. exact(choose w names _ Z (L.source_supported p fresh vars) cover cert width use). Qed.

(** Allocate the assignment for an arbitrary admitted vector of named
    parameters, keeping the very same relation witness. *)
Theorem at_parameters w names q r v Z (cover:List.incl(L.free q)names)
 (selected:represents w names q r)(fields:Bridge.fields(bank w)v)
 (cert:proves w(literal w Physical.certificate))(width:room w(length names))
 (admitted:forall i,In i names->proves w(cap w 0(v(Bridge.reg i))))
 (use:forall j(f:move w j)e,proves j(cap j 1 e)->
   proves j(FunctionalSyntax.iff(inc j(trename(ren f)r)e)(frename(ren f)(fm v(C.expand q))))->
   proves j(frename(ren f)Z)) : proves w Z.
Proof.
 apply(Encode.run w(actual v names)Z cert).
 - intros x inside;apply in_map_iff in inside as [i [<- hi]];now apply admitted.
 - unfold actual;rewrite length_map;exact width.
 - intros j f e fit env;apply(use j f e fit).
   set (v':=fun i=>trename(ren f)(v i)).
   rewrite (Cut.template_ren _ _ v v' (fun _=>eq_refl)).
   apply (selected j f e (map(trename(ren f))(actual v names)) v');auto.
   + unfold actual;now rewrite !length_map.
   + destruct fields as [d [p [m h]]];unfold Bridge.fields,v'.
     rewrite d,p,m,h,!World.fields;auto.
   + intros i inside;unfold v';rewrite <-Syntax.nth_map by reflexivity.
     rewrite lookup by (apply cover,inside);reflexivity.
Qed.
Print Assumptions run.
Print Assumptions at_parameters.
