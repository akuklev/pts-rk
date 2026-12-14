(** A fixed fragment of the literal sixteen-rule checker, in original syntax. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require ExplicitJudgments ExplicitBinaryProofs NativeProofCodes.
Import ListNotations.
Module E := ExplicitJudgments.ExplicitJudgments.
Module Binary := ExplicitBinaryProofs.ExplicitBinaryProofs.

Local Abbreviation z := (var fzero).
Local Abbreviation s i := (var (fsucc i)).
Definition arrow {n} (A B : Term nat n) := Π A (shift B).
Definition ground {n} : Term nat n := 𝓤 0.
Definition first {n} : Term nat n := Π ground ground.
Definition second {n} : Term nat n := Π ground first.
Definition Bot := NativeProofCodes.NativeProofCodes.Bottom.
Definition types : Ctx nat 1 := ε & 𝓤 1.
Definition points : Ctx nat 2 := types & z.
Definition functions : Ctx nat 2 := types & (Π ground (s fzero)).
Definition next_type : Term nat 1 := Π ground (s fzero).
Definition constant_point : Term nat 2 := lam ground (s fzero).
Definition projection : Term nat 0 := lam ground (lam ground (s fzero)).
Definition lifted : Term nat 2 :=
  lam ground (lam ground (app (s (fsucc fzero)) (s fzero))).
Definition identity_family : Term nat 0 := lam (𝓤 1) (lam z z).
Definition identity_type : Term nat 1 := Π z (s fzero).

(** All ranks below are calculated from the term and its literal context. *)
Ltac rank_of G A :=
  let a := eval hnf in A in
  lazymatch a with
  | 𝓤 _ => constr:(0)
  | var ?i => let ty := eval cbv in (G !! i) in
              lazymatch ty with 𝓤 ?r => constr:(r) end
  | Π ?T ?U =>
      let p := rank_of G T in let q := rank_of (G & T) U in
      let r := eval compute in (Nat.max (S p) q) in constr:(r)
  end.
Ltac certify :=
  lazymatch goal with
  | |- E.wf ε => exact E.wf_empty
  | |- E.wf (?G & ?A) => let r := rank_of G A in apply (E.wf_extend G A r); certify
  | |- E.typ ?G (𝓤 ?r) _ => apply E.typ_sort; certify
  | |- E.typ ?G (var ?i) _ => apply (E.typ_variable G i); certify
  | |- E.typ ?G (Π ?A ?B) _ =>
      let a := rank_of G A in let b := rank_of (G & A) B in
      apply (E.typ_product G A B a b); certify
  | |- E.typ ?G (lam ?A ?t) (Π _ ?B) =>
      let a := rank_of G A in let b := rank_of (G & A) B in
      apply (E.typ_lambda G A B t a b); certify
  | |- E.typ ?G (app (var ?i) ?u) _ =>
      let ty := eval cbv in (G !! i) in lazymatch ty with Π ?A ?B =>
        apply (E.typ_application G A B (var i) u); certify end
  end.

Definition zero_sort : E.typ ε ground (𝓤 0).
Proof. unfold ground; certify. Defined.
Definition one_sort : E.typ ε (𝓤 1) ground.
Proof. unfold ground; certify. Defined.
Definition bottom_type : E.typ ε Bot (𝓤 1).
Proof. unfold Bot, NativeProofCodes.NativeProofCodes.Bottom; certify. Defined.
Definition first_type : E.typ ε first (𝓤 1).
Proof. unfold first, ground; certify. Defined.
Definition product_step : E.typ types next_type (𝓤 1).
Proof. unfold types, next_type, ground; certify. Defined.
Definition constants : E.typ points constant_point (Π ground (s (fsucc fzero))).
Proof. unfold points, types, constant_point, ground; certify. Defined.
Definition projections : E.typ ε projection second.
Proof. unfold projection, second, first, ground; certify. Defined.
Definition lift_function : E.typ functions lifted
  (Π ground (Π ground (s (fsucc (fsucc fzero))))).
Proof. unfold functions, types, lifted, ground; certify. Defined.
Definition inner_projection : E.typ (ε & ground) (lam ground (s fzero)) first.
Proof. unfold first, ground; certify. Defined.
Definition inner_lift : E.typ (functions & ground)
    (lam ground (app (s (fsucc fzero)) (s fzero)))
    (Π ground (s (fsucc (fsucc fzero)))).
Proof. unfold functions, types, ground; certify. Defined.
Definition family : E.typ ε identity_family (Π (𝓤 1) identity_type).
Proof. unfold identity_family, identity_type; certify. Defined.
Definition second_type : E.typ ε second (𝓤 1).
Proof. unfold second, first, ground; certify. Defined.

Definition at_first : E.typ ε (app identity_family first) (arrow first first) :=
  E.typ_application ε (𝓤 1) identity_type identity_family first family first_type.
Definition at_second : E.typ ε (app identity_family second) (arrow second second) :=
  E.typ_application ε (𝓤 1) identity_type identity_family second family second_type.

(** Package the actual certificate without homogenizing its scope. *)
Record test := Test { scope : nat; context : Ctx nat scope;
                      subject : Term nat scope; classifier : Term nat scope;
                      derivation : E.typ context subject classifier }.
Arguments Test {scope context subject classifier} derivation.
Definition suite := [Test zero_sort; Test one_sort; Test bottom_type; Test first_type;
  Test product_step; Test constants; Test projections; Test lift_function;
  Test inner_projection; Test inner_lift; Test family; Test second_type; Test at_first; Test at_second].

Theorem suite_checked : Forall (fun t => Binary.proof_check (Binary.quote (derivation t)) = true) suite.
Proof. apply Forall_forall; intros; apply Binary.quoted_proof_checked. Qed.
Theorem suite_original : Forall (fun t => @typ nat RankSorts _ (context t) (subject t) (classifier t)) suite.
Proof. apply Forall_forall; intros; apply E.typing_original, derivation. Qed.

(** A single erased simple function has one result type. Arrow depth is
    already sufficient to refute such an exact operand-independent typing. *)
Theorem no_fixed_simple_result
    (depth : Term nat 0 -> nat)
    (arr : forall A B, depth (arrow A B) = S (Nat.max (depth A) (depth B))) :
  depth (classifier (Test at_first)) <> depth (classifier (Test at_second)).
Proof.
  change (depth (arrow first first) <> depth (arrow second second)).
  change (depth (arrow first first) <> depth (arrow (arrow ground first) (arrow ground first))).
  rewrite !arr, !Nat.max_id; lia.
Qed.

Print Assumptions suite_checked.
Print Assumptions suite_original.
Print Assumptions no_fixed_simple_result.
