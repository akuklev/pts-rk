(** Inserting the identity for F in lambda y. F y exposes a redex under
    the binder. Use the existing rank-indexed normal-form worker. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import NormalFormAlgebra.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
Import Core.
Definition U {n} : Term nat n := 𝓤 0.
Definition identity {n} : Term nat n := lam U (var fzero).
Definition arrow {n} : Term nat n := Π U U.
Definition spine {n} : Term nat (S n) := lam U (app (var (fsucc fzero)) (var fzero)).
Definition input {n} : Term nat n := app (lam arrow spine) identity.
Theorem hereditary_body n : NormalFormAlgebra.subst_nf 2 0 n spine identity = Some identity.
Proof. reflexivity. Qed.
Theorem hereditary_application n : NormalFormAlgebra.apply_nf 3 n (lam arrow spine) identity = Some identity.
Proof. reflexivity. Qed.
Theorem input_typed : Typed ε input arrow.
Proof. RkCheck.certify_with 256. Qed.
Theorem result_typed : Typed ε identity arrow.
Proof. RkCheck.certify_with 256. Qed.
Print Assumptions hereditary_body.
Print Assumptions hereditary_application.
Print Assumptions input_typed.
Print Assumptions result_typed.
