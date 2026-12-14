(** A canonical reading of every intermediate predicate claim cannot implement
    ordinary-EA transfer, even on certificates with an accepted final claim. *)
From Stdlib Require Import Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext LogicalCertificates
  CertifiedProofSearch FullNATInterpretation.
From EqualityPatterns Require Logic LanguageBoundary.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.

Lemma two_in_ea : Provable TEA (StandardPart.flat LanguageBoundary.two).
Proof.
  change (Provable TEA (Not (All (All (Eq (Var 0) (Var 1)))))).
  apply theory_context_empty_provable, Logic.deny; [reflexivity|].
  pose proof (Logic.top TEA [] (All (All (Eq (Var 0) (Var 1)))) eq_refl) as all.
  pose proof (theory_context_all_elim zero all eq_refl) as outer.
  pose proof (theory_context_all_elim one outer eq_refl) as equal.
  apply (Logic.contra TEA _ (Eq one zero)); [exact equal|].
  apply TC_theorem; exact (D_Ax (EABase 1 zero zero) eq_refl).
Qed.

Definition two_proof := certificate (certified_single_proof two_in_ea).
Definition major p proof := logical_weaken p (StandardPart.flat LanguageBoundary.two) proof.
Definition detour p proof := mp_certificate (major p proof) two_proof p.

Theorem checked_detour p proof (ok : check_proof TEA proof p = true) :
  check_proof TEA (detour p proof) p = true /\
  exists i j, last (detour p proof) (Line p (MP 0 0)) = Line p (MP i j) /\
    nth_error (map claim (detour p proof)) j = Some (StandardPart.flat LanguageBoundary.two).
Proof.
  pose proof (certificate_ok (certified_single_proof two_in_ea)) as two_ok.
  change (check_proof TEA two_proof (StandardPart.flat LanguageBoundary.two) = true) in two_ok.
  split.
  - unfold detour; eapply check_mp; [apply check_logical_weaken; [reflexivity|exact ok]|exact two_ok].
  - exists (length (major p proof)-1), (length (major p proof)+(length two_proof-1)).
    unfold detour, mp_certificate. split.
    + now rewrite last_last.
    + rewrite map_app, append_proofs_claims, <- app_assoc.
      replace (length (major p proof) + (length two_proof - 1)) with
        (length (map claim (major p proof)) + (length two_proof - 1)) by now rewrite length_map.
      rewrite nth_error_app_offset, nth_error_app1.
      * exact (check_last _ _ _ two_ok).
      * rewrite length_map. pose proof (@check_nonempty _ _ _ _ two_ok).
        destruct two_proof; cbn in *; congruence || lia.
Qed.

Theorem no_intermediate_family :
  ~ (exists m b, inhabited (Transfer.closed_at (Transfer.classifier LanguageBoundary.two m b))).
Proof. intros (m & b & term); exact (LanguageBoundary.empty_at_every_stage m b term). Qed.

Theorem no_intermediate_h m : ~ Provable TH (full_nat_translation m LanguageBoundary.two).
Proof.
  intro derivation. pose (out := certified_single_proof derivation).
  destruct (@Transfer.from_certificate (certificate out) _ (certificate_ok out)) as [b compile].
  apply no_intermediate_family. exists m,b. constructor; apply compile; lia.
Qed.

Print Assumptions two_in_ea.
Print Assumptions checked_detour.
Print Assumptions no_intermediate_h.

(** This necessary condition uses only the minor premise actually referenced
    by the final MP. The line translation may choose its margin separately. *)
Theorem final_premise_barrier phi (syntax : pi1_pred_sentenceb phi = true)
    (source : Provable TEA (StandardPart.flat phi)) :
  exists cert i j,
    check_proof TEA cert (StandardPart.flat phi) = true /\
    last cert (Line (StandardPart.flat phi) (MP 0 0)) = Line (StandardPart.flat phi) (MP i j) /\
    ~ (forall psi, nth_error (map claim cert) j = Some (StandardPart.flat psi) ->
                   formula_wf TPred psi = true -> closed psi = true ->
                   exists m, Provable TH (full_nat_translation m psi)).
Proof.
  destruct (object_checker_complete source) as [c yes].
  destruct (checked_detour _ _ yes) as [ok [i [j [mp premise]]]].
  exists (detour (StandardPart.flat phi) c),i,j. repeat split; try assumption.
  intro transfer; destruct (transfer LanguageBoundary.two premise eq_refl eq_refl) as [m bad].
  exact (no_intermediate_h m bad).
Qed.
Print Assumptions final_premise_barrier.
