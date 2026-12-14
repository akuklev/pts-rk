(** A fixed interpretation of even two EA base schemes cannot be the
    finite reservoir for a proof-local simulation. The carrier, its size,
    and its successor relation are arbitrary. Finite choice below is
    proved by recursion on the enumeration. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require DirectRStructural.
From PTSrk.Combinatory Require NativeCanonicity.
From Hw Require Import Theories Syntax Hilbert HOrdinalGraphs HSetoidSemantics HSetoidScopedSemantics.
From AppendixA Require FiniteModel.
From CutTransfer Require Transfer.
From ModelTruth Require Assignment.
Import ListNotations.
Module F := FiniteModel.
Unset Implicit Arguments.

Section Finite.
Context {X:Type} (step:X->X->Prop).
Lemma outputs xs : (forall x,In x xs -> exists y,step x y) ->
 exists ys,Forall2 step xs ys.
Proof.
 induction xs as [|x xs ih];intros total;[exists [];constructor|].
 destruct (total x (or_introl eq_refl)) as [y edge].
 destruct (ih (fun u present=>total u (or_intror present))) as [ys rest].
 exists (y::ys);constructor;assumption.
Qed.
Lemma origin xs ys (edges:Forall2 step xs ys) y : In y ys -> exists x, In x xs /\ step x y.
Proof.
 induction edges as [|x z xs ys one tail ih];cbn;[contradiction|].
 intros [<-|inside];[exists x;auto|destruct (ih inside) as [u [? ?]];exists u;auto].
Qed.
Lemma distinct xs ys (edges:Forall2 step xs ys)
 (inject:forall x u y,step x y -> step u y -> x=u) : NoDup xs -> NoDup ys.
Proof.
 induction edges as [|x y xs ys one tail ih];intros nd;[constructor|].
 inversion nd;subst;constructor;[|auto]. intro inside.
 destruct (origin _ _ tail y inside) as [u [belongs other]].
 now replace u with x in belongs by (eapply inject;eassumption).
Qed.
Lemma lengths xs ys (edges:Forall2 step xs ys) : length xs=length ys.
Proof. induction edges;cbn;congruence. Qed.
End Finite.

Theorem no_finite_successor {X:Type} (xs:list X) (zero:X) (step:X->X->Prop)
 (nd:NoDup xs) (z:In zero xs)
 (total:forall x,In x xs -> exists y,In y xs /\ step x y)
 (inject:forall x u y,In x xs -> In u xs -> In y xs -> step x y -> step u y -> x=u)
 (avoid:forall x,In x xs -> ~step x zero) : False.
Proof.
 set (edge:=fun x y=>In x xs /\ In y xs /\ step x y).
 destruct (outputs edge xs) as [ys chosen].
 { intros x belongs. destruct (total x belongs) as [y hy]. exists y;split;auto. }
 assert (inj:forall x u y,edge x y -> edge u y -> x=u) by
   (unfold edge;intros x u y [? [? ?]] [? [? ?]];eapply inject;eassumption).
 assert (nodup:NoDup (zero::ys)).
 { constructor;[|exact (distinct edge _ _ chosen inj nd)]. intro contains.
   destruct (origin edge _ _ chosen zero contains) as [u [_ [dom [_ hit]]]];exact (avoid _ dom hit). }
 assert (contained:incl (zero::ys) xs).
 { intros y [<-|has];[exact z|]. destruct (origin edge _ _ chosen y has) as [u [_ [_ [inside _]]]];exact inside. }
 pose proof (NoDup_incl_length nodup contained) as bound.
 pose proof (lengths edge _ _ chosen) as len.
 cbn in bound;lia.
Qed.

Definition dom d i := h_instance d [Var i].
Definition graph s i j := h_instance s [Var i;Var j].
Definition total d s := All (Imp (dom d 0) (Ex (And (dom d 0)(graph s 1 0)))).
Definition omit d s := All (Imp (dom d 0)(Not (graph s 0 1))).
Definition injective d s := All(All(All(Imp (dom d 2)(Imp (dom d 1)(Imp (dom d 0)
 (Imp (graph s 2 0)(Imp (graph s 1 0)(Eq (Var 2)(Var 1))))))))).
Definition fragment d s := Ex (And (dom d 0) (And (total d s)(And (omit d s)(injective d s)))).

Lemma base_indices :
 axiom_formula TEA (EABase 1 (Var 0)(Var 1))=Some(Not(Eq (succ (Var 0)) zero)) /\
 axiom_formula TEA (EABase 2 (Var 0)(Var 1))=
 Some(Imp (Eq (succ (Var 0))(succ (Var 1))) (Eq (Var 0)(Var 1))).
Proof. split;reflexivity. Qed.

Theorem excluded k d s (dc:scoped 1 d=true) (sc:scoped 2 s=true) rho :
 ~hs_formula_denote (F.model k) rho (fragment d s).
Proof.
 set (member:=fun x=>hs_template_denote (F.model k) [x] d).
 set (step:=fun x y=>hs_template_denote (F.model k) [x;y] s).
 set (keep:=fun x=>if F.sat_dec k d (hs_slots (F.model k) [x]) then true else false).
 set (xs:=filter keep (F.elements k)).
 assert (inside:forall x, In x xs <-> member x).
 { intro x. unfold xs;rewrite filter_In. unfold keep,member,hs_template_denote.
   pose proof (F.elements_cover k x) as covered. destruct (F.sat_dec k d _);intuition congruence. }
 unfold fragment,total,omit,injective,dom,graph. rewrite F.den_ex.
 intros [z rest]. apply F.den_and in rest as [dz laws]. apply F.den_and in laws as [out guards].
 apply F.den_and in guards as [skips unique].
 apply (no_finite_successor xs z step).
 - apply NoDup_filter,F.elements_nodup.
 - apply inside. exact (proj1 (hs_instance_slots_denote _ _ d [Var 0] dc) dz).
 - intros x hx. apply inside in hx.
   specialize (out x (proj2 (hs_instance_slots_denote _ _ d [Var 0] dc) hx)).
   apply F.den_ex in out as [y both]. apply F.den_and in both as [dy xy].
   exists y;split;[apply inside;exact (proj1 (hs_instance_slots_denote _ _ d [Var 0] dc) dy)
   |exact (proj1 (hs_instance_slots_denote _ _ s [Var 1;Var 0] sc) xy)].
 - intros x u y hx hu hy xy uy. apply inside in hx,hu,hy.
   apply (unique x u y);rewrite hs_instance_slots_denote by (exact dc || exact sc);assumption.
 - intros x hx xy. apply inside in hx. apply (skips x).
   + exact (proj2 (hs_instance_slots_denote _ _ d [Var 0] dc) hx).
   + exact (proj2 (hs_instance_slots_denote _ _ s [Var 0;Var 1] sc) xy).
Qed.

Theorem no_guarded_h guard k rho d s (dc:scoped 1 d=true) (sc:scoped 2 s=true)
 (real:hs_formula_denote (F.model k) rho guard) :
 ~Provable TH (Imp guard (fragment d s)).
Proof.
 intro proof. exact (excluded k d s dc sc rho
  (hs_provable_sound _ (F.base_model k) _ proof rho real)).
Qed.
Theorem no_stage b d s (dc:scoped 1 d=true) (sc:scoped 2 s=true) :
 ~inhabited (Transfer.closed_at (Transfer.diagram_type b (fragment d s))).
Proof.
 intros [[t yes]]. destruct (@Transfer.refute b _ 0 (excluded 0 d s dc sc _)) as [u no].
 exact (NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)
   (DirectRStructural.Structural.arrow_application _ _ _ _ _ no yes)).
Qed.
Theorem no_guarded_stage b k guard d s (dc:scoped 1 d=true) (sc:scoped 2 s=true)
 (real:hs_formula_denote (F.model k) (Assignment.get k 0) guard) :
 ~inhabited (Transfer.closed_at (Transfer.diagram_type b (Imp guard (fragment d s)))).
Proof.
 intros [[t yes]].
 assert (bad:~hs_formula_denote (F.model k) (Assignment.get k 0) (Imp guard (fragment d s)))
 by (intro conditional;exact (excluded k d s dc sc _ (conditional real))).
 destruct (@Transfer.refute b (Imp guard (fragment d s)) k bad) as [u no].
 exact (NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)
   (DirectRStructural.Structural.arrow_application _ _ _ _ _ no yes)).
Qed.
Print Assumptions excluded.
Print Assumptions no_guarded_h.
Print Assumptions no_stage.
Print Assumptions no_guarded_stage.
