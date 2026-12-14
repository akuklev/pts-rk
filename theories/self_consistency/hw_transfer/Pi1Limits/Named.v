(** Open a particular named tuple directly in a finite diagram.  This needs
    accuracy at that tuple only, and uses decidability of the finite diagram. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HFiniteMarginSemantics
 FullNATInterpretation HSetoidScopedSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From EqualityPatterns Require Ordinals Countertuple FiniteTruth.
From FiniteArithmetic Require GraphTable.
From CutTransfer Require Transfer.
Import ListNotations.
Module F:=FiniteModel.
Unset Implicit Arguments.

Theorem tuple n p m b k (v:nat->nat)
 (room:forall i,v i+m<=k)(tail:forall i,v(n+i)=0)(scope:scoped n p=true)
 (typed:Transfer.closed_at(Transfer.classifier(hfm_prefix n p)m b)):
 hs_formula_denote (F.model k)(fun i=>GraphTable.slot k(v i))(full_nat_translation m p).
Proof.
 pose proof(@FiniteTruth.every_level (hfm_prefix n p) m b typed k) as den.
 apply(Countertuple.open_prefix k m p n(fun _=>F.base k)(fun i=>GraphTable.slot k(v i))).
 - intro i;apply F.ext;rewrite tail;apply GraphTable.named;lia.
 - intros i _ env same. apply(Ordinals.ordinal_in_domain k m env (v i) ltac:(specialize(room i);lia) (room i)).
   rewrite same;apply F.ext;apply GraphTable.named;specialize(room i);lia.
 - assert(cl:scoped 0(full_nat_translation m(hfm_prefix n p))=true).
   { apply full_nat_translation_scoped;rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;exact scope. }
   exact(proj1(hfm_h_ext_scoped _ _ 0 _ _ cl ltac:(intros;lia))den).
Qed.
Print Assumptions tuple.
