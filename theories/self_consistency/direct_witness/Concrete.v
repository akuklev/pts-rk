(** Evaluate the same two beta edges and contextual step on checked raw
    evidence. Every scoped input, including a family under a binder, uses
    the original de Bruijn syntax and its capture-avoiding substitution. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateEqualityOperations InvariantObstructions.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations.

Definition under_app {n} (f : Term nat n) (e : EqualityCode n) :=
  lift_equality (app f) (AppRight f) e.
Lemma under_app_ok n (f u w : Term nat n) e :
  witnessed e u w -> witnessed (under_app f e) (app f u) (app f w).
Proof. apply lift_witnessed; reflexivity. Qed.

Definition back_image {n} (A : Term nat n) B u w e :=
  Symmetry (Transitivity (Symmetry (Reduce (Contract A B u)))
    (Transitivity (under_app (lam A B) e) (Reduce (Contract A B w)))).
Lemma back_image_ok n (A : Term nat n) B u w e :
  witnessed e u w -> witnessed (back_image A B u w e) (B ◁ w) (B ◁ u).
Proof.
  intro H. apply symmetry_witnessed.
  eapply trans_witnessed with (u := app (lam A B) u).
  - apply symmetry_witnessed. repeat split; reflexivity.
  - eapply trans_witnessed with (u := app (lam A B) w).
    + exact (under_app_ok n (lam A B) u w e H).
    + repeat split; reflexivity.
Qed.

Record Answer {n} (G : Ctx nat n) (s x T : Term nat n) := {
  typed : CertificateFor G x T;
  edge : EqualityCode n;
  signed : witnessed edge s x
}.
Arguments typed {n G s x T} _.
Arguments edge {n G s x T} _.
Arguments signed {n G s x T} _.

Definition apply_answer {n G f A B u w} (op : @TypedPacket n G f (Π A B))
    (old : CertificateFor G u A) (child : Answer G u w A)
    : Answer G (app f u) (app f w) (B ◁ u).
Proof.
  destruct (product_parts (classifier_certificate op)) as [a [b [dom cod]]].
  refine {| typed := conversion_certificate
      (application_certificate (term_certificate op) (typed child))
      (substitution_certificate cod old) (back_image A B u w (edge child)) _;
    edge := under_app f (edge child) |}.
  - apply back_image_ok, signed.
  - apply under_app_ok, signed.
Defined.

Definition apply_again {n G f A B u w g D}
    (inner : @TypedPacket n G f (Π A B)) (old : CertificateFor G u A)
    (child : Answer G u w A) (outer : TypedPacket G g (Π (B ◁ u) D)) :=
  apply_answer outer (application_certificate (term_certificate inner) old)
    (apply_answer inner old child).

(** Even this signed input, with a non-normalizing intermediate, traverses
    the family comparison. Neither middle term is normalized here. *)
Example detour_readback (B : Term nat 1) :
  witnessed (back_image (𝓤 0) B (𝓤 0) (𝓤 0) InvariantObstructions.detour)
    (B ◁ 𝓤 0) (B ◁ 𝓤 0).
Proof. apply back_image_ok, InvariantObstructions.detour_equality_accepted. Qed.

Print Assumptions back_image_ok.
Print Assumptions apply_again.
Print Assumptions detour_readback.
