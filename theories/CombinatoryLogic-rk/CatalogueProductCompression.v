From PTSrk Require Import Syntax Context Typing Ranks Reduction Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core Hilbert HilbertAbstraction
  ProductCatalogue ConstantCatalogue SubstitutionCatalogue
  CatalogueHilbert CatalogueEconomy CatalogueCompact CatalogueFreshening.

(** A rank-only subcatalogue of 49 shapes. A product at the root of a
    catalogue subject can be assembled by applying P to its domain and its
    exposed family. The previously derived P4, K13 and K14 are the three
    lambda-rooted shapes that can also be omitted. *)
Module CatalogueProductCompression.

Definition keep l :=
  match l with
  | CatalogueHilbert.Product (ProductCatalogue.P4 _ _)
  | CatalogueHilbert.Constant (ConstantCatalogue.K13 _ _ _)
  | CatalogueHilbert.Constant (ConstantCatalogue.K14 _ _ _) => false
  | _ => match CatalogueHilbert.subject l with lam _ _ => true | _ => false end
  end.

Lemma keep_depends_only_on_shape ρ l : keep (CatalogueFreshening.label ρ l) = keep l.
Proof. destruct l as [s|s|s|[s a b c d]]; destruct s; reflexivity. Qed.

Definition Label := {l | keep l = true}.
Definition subject (l : Label) := CatalogueHilbert.subject (proj1_sig l).
Definition declared_type (l : Label) := CatalogueHilbert.declared_type (proj1_sig l).
Definition Derives := Hilbert.Derives subject declared_type.

Lemma retained l (h : keep l = true) :
  Derives (CatalogueHilbert.subject l) (CatalogueHilbert.declared_type l).
Proof. exact (Hilbert.derive_scheme subject declared_type (exist _ l h)). Qed.

(** Every universe has rank zero. Two applications of P followed by the
    original beta reductions reconstruct the exact annotated product. *)
Lemma assemble a q (B : Term nat 1) :
  Derives (lam (𝓤 a) B) (Π (𝓤 a) (𝓤 q)) ->
  Derives (Π (𝓤 a) B) (𝓤 (Nat.max 1 q)).
Proof.
  intro family.
  pose proof (retained (CatalogueHilbert.Product (ProductCatalogue.P1 0 q))
    eq_refl) as p.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ p
    (Hilbert.derive_universe subject declared_type a)) as pa.
  change (Derives (Core.product 0 q $ 𝓤 a)
    (Π (Π (𝓤 a) (𝓤 q)) (𝓤 (Nat.max 1 q)))) in pa.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ pa family) as pf.
  eapply Hilbert.derive_subject_reduction; [exact pf |].
  transitivity (Π (𝓤 a) (shift (lam (𝓤 a) B) $ var fzero)).
  - apply Core.product_beta.
  - apply Π_cong_r, HilbertAbstraction.shifted_lambda_beta.
Qed.

(** Resolve the ranks and the exposed label using the existing catalogue.
    The finite case split below instantiates just this one assembly lemma. *)
Local Ltac translate_atom :=
  lazymatch goal with
  | |- Derives (CatalogueHilbert.subject ?l) (CatalogueHilbert.declared_type _) =>
    first [exact (retained l eq_refl) |
      let next := eval cbv in (CatalogueHilbert.exposure l) in
      lazymatch next with Some ?e =>
        let family := constr:(retained e eq_refl) in
        let t := eval cbn - [Nat.max] in (CatalogueHilbert.declared_type e) in
        lazymatch t with Π (𝓤 ?a) (𝓤 ?q) =>
          exact (assemble a q _ family)
        end
      end]
  end.

Theorem compact_atom l :
  Derives (CatalogueCompact.subject l) (CatalogueCompact.declared_type l).
Proof.
  unfold CatalogueCompact.subject, CatalogueCompact.declared_type,
    CatalogueEconomy.subject, CatalogueEconomy.declared_type.
  destruct l as [p|i|k|[s a b c d]];
    [destruct p | destruct i | destruct k | destruct s]; translate_atom.
Qed.

Theorem full_derives_iff M A : Derives M A <-> CatalogueHilbert.Derives M A.
Proof.
  split.
  - apply CatalogueEconomy.simulate_catalogue. intro l.
    exact (CatalogueHilbert.derive_scheme (proj1_sig l)).
  - intro h. apply (proj2 (CatalogueCompact.full_derives_iff M A)) in h.
    exact (CatalogueEconomy.simulate_catalogue _ _ _ _ compact_atom M A h).
Qed.

Corollary applicative_recovery M A : CatalogueHilbert.Derives M A ->
  exists c : @Hilbert.Code Label, @typ nat RankSorts 0 ε (Hilbert.expand subject c) A /\
    Hilbert.expand subject c ↠ᵝ M.
Proof.
  intro h.
  apply (Hilbert.derivation_extract subject declared_type
    (fun l => CatalogueHilbert.atom_sound (proj1_sig l))).
  exact (proj2 (full_derives_iff M A) h).
Qed.

Print Assumptions full_derives_iff.
Print Assumptions applicative_recovery.
End CatalogueProductCompression.
