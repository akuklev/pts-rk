From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The next field is returned first. Give it the innermost binder,
    so that forwarding its wire leaves the remaining bindings in order. *)
Fixpoint slots {S A:Set} (k:nat)
 (body:forall B:Set,(term@{Set Set} S A -> term S B) -> list (term S B) -> graph@{Set Set Set Set} S B) : graph S A :=
 match k with
 | 0 => body A (fun x=>x) []
 | Datatypes.S n => fresh (@slots S (option A) n
    (fun B lift holes => body B (fun t=>lift (raise t)) (holes ++ [lift (var None)])))
 end.
