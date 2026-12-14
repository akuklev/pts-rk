From Stdlib Require Import Lists.List Arith.PeanoNat PArith.PArith Lia.
From Hw Require Syntax Hilbert Theories ProofCode.
From Fragments Require CodedFragments.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language GroundLogic.
From SelectedModel Require Certificate.
From ModelChoice Require Selected.
From ModelData Require Extensional.
From TableHierarchy Require Language.
From SeparationTest Require Source Admission OrdinalRows Control Failure.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := TableHierarchy.Language.
Local Abbreviation tag := (Theories.HSep (H.Var 0) (H.Eq (H.Var 0) (H.Var 2))).
Local Abbreviation law := (H.Ex (H.All (H.Iff (Theories.mem (H.Var 0) (H.Var 1))
 (H.And (Theories.mem (H.Var 0) (H.Var 2)) (H.Eq (H.Var 0) (H.Var 3)))))).
Local Abbreviation claim := (H.All (H.All law)).
Local Abbreviation lines := (Hilbert.gen_certificate (Hilbert.gen_certificate
 (Hilbert.ax_certificate tag law) law) (H.All law)).
Local Abbreviation score2 := (Selected.ground_env (Admission.fields 2)).
Local Abbreviation at2 := (fun j => OrdinalRows.tuple 2 (S j)).

Lemma original_checkers T (lang : T = Theories.TH \/ T = Theories.THFinite) :
 Theories.axiom_formula T tag = Some law /\
 Theories.check_proof T lines claim = true /\
 ProofCode.check_code_for T claim (ProofCode.encode_packet_code (ProofCode.Packet T claim lines)) = true.
Proof.
 destruct (Source.accepted T lang) as [ax [_ checks]].
 exact (conj ax checks).
Qed.

Lemma first_bad_ordinal_seed :
 length (Admission.fields 2) = 10 /\ score2 0 = 2 /\
 derives [] (@fm 0 (names score2) Certificate.check) /\
 derives [] (@fm 0 (names at2) (L.sentence (H.All (H.All
   (Theories.extensionality_formula (H.Var 0) (H.Var 1)))))) /\
 derives [] (@fm 0 (names at2) (L.sentence (H.All (H.All
   (Theories.hierarchy_formula (H.Var 0) (H.Var 1)))))) /\
 (forall i, i <= 2 -> derives [] (@fm 0 (names at2) (L.sentence (H.Ex (Theories.numeral i))))) /\
 derives [] (neg (@fm 0 (names at2) (L.sentence claim))).
Proof.
 destruct (Admission.named 2) as [arity [score adm]].
 destruct (Control.separation_control 2 (Nat.le_refl 2)) as [_ [ext [hier [ord fail]]]].
 exact (conj arity (conj score (conj (adm 0 []) (conj (ext 0 []) (conj (hier 0 [])
   (conj (fun i fit => ord i fit 0 []) (fail 0 []))))))).
Qed.

Lemma physical_implication_fails :
 ~ derives [] (implication (@fm 0 (names (OrdinalRows.tuple 2)) Certificate.check)
                           (fm (names at2) (L.sentence claim))).
Proof. exact (Failure.underivable 2 (Nat.le_refl 2)). Qed.

Lemma actual_index : CodedFragments.axiom_at
 (Nat.pred (Pos.to_nat (CodedFragments.code_of_tag tag))) = Some law.
Proof. exact Failure.indexed. Qed.

Print Assumptions first_bad_ordinal_seed.
Print Assumptions original_checkers.
Print Assumptions physical_implication_fails.
Print Assumptions actual_index.
