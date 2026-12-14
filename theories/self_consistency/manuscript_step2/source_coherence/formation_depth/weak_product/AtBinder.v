(** The first premise of product or lambda congruence is a typed equality
    of declarations. Recover its left endpoint, then use that very proof
    for the new context. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker CodeSubstitution
 ArithmeticCheckerOperations ArithmeticCheckerScopeCoverage ArithmeticCheckerCoverageBase
 ArithmeticCallArguments ArithmeticEquality ArithmeticOrderDeductions.
From FiniteSoundness Require DemandStage.
From ManuscriptWeakHead Require Import CheckedEquations TaggedSyntax PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence Substitution Regular.
From ManuscriptFormationDepth Require Transform Replay Chosen.
From ManuscriptArithmeticDecoration Require OriginalRows Storage SubjectTags.
From ManuscriptArithmeticEquations Require AgreementNames.
From ManuscriptWeakProduct Require Graded Formation Literal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation wire p := (literal (OriginalRows.wire p)).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Section Binder.
Context {n} {G : Ctx nat n} {X X' i A B g}
 (edge : E.equal G X X' (𝓤 i)) (old : E.typ G (Π A B) (𝓤 g)).
Local Abbreviation dst := (Context.cons G X).
Definition declaration := Regular.left (proj1_sig (Chosen.ends edge)).
Lemma declaration_height : Transform.ht declaration <= encode (ExplicitProofChecker.quote_equality edge).
Proof. exact (proj1 (proj2_sig (Chosen.ends edge))). Qed.
Definition selection := Graded.selected G A B X i g old declaration.
Definition chosen : E.typ dst (shift (Π A B)) (𝓤 g) := projT1 selection.
Definition bound := S (Transform.ht declaration) + Transform.ht old.
Lemma measured : Replay.receipt chosen bound.
Proof. exact (fst (projT2 selection)). Qed.
Lemma paid : bound <= S (encode (ExplicitProofChecker.quote_equality edge)) + Transform.ht old.
Proof. unfold bound; pose proof declaration_height; lia. Qed.

Local Abbreviation source := (PassMachine.full (Coherence.tag old)).
Lemma moved T (other : E.typ dst (shift (Π A B)) T) :
 OriginalRows.wire other = encode_term (shift source).
Proof.
 pose (agreement := Substitution.compare_renaming _ _ _ _ old _ dst fsucc
    (fun j => identical _) _ _ other eq_refl).
 unfold OriginalRows.wire; rewrite <-(snd agreement),full_ren; reflexivity.
Qed.
Local Abbreviation xs := [0;encode (encode_term source);encode (encode_term (shift source))].
Lemma operation : ArithmeticCheckerCoverageBase.computes Shift xs.
Proof.
 eapply ArithmeticCheckerScopeCoverage.shift_coverage; [apply encoded_scoped|].
 rewrite (ArithmeticCheckerOperations.rename_agreement _ _ S ArithmeticCheckerOperations.shift_zero).
 apply raw_shift_encode.
Qed.
Definition trace := DemandStage.receipt Shift xs operation.
Definition price := Literal.sum [Formation.price declaration;Formation.price old;
                                  Formation.price chosen;numeral (proj1_sig trace)].
Theorem install J W R H (raw : derives J (model W R (Succ W)))
 (room : derives J (Le price W)) (tags : derives J (SubjectTags.model (Storage.ceiling W) H)) :
 derives J (And (Formation.packet declaration W R H) (And (Formation.packet old W R H)
   (And (Formation.packet chosen W R H) (row W R Shift [Zero;wire old;wire chosen])))).
Proof.
 pose (fees := [Formation.price declaration;Formation.price old;Formation.price chosen;
                numeral (proj1_sig trace)]).
 pose (pay := fun j => transitive _ _ _ _ (Literal.field J fees j) room).
 apply and_intro; [exact (Formation.install declaration J W R H raw (pay 0) tags)|].
 apply and_intro; [exact (Formation.install old J W R H raw (pay 1) tags)|].
 apply and_intro; [exact (Formation.install chosen J W R H raw (pay 2) tags)|].
 rewrite (moved _ chosen).
 exact (ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)
   (ArithmeticEquality.symmetry _ _ _ (AgreementNames.named_literal J (encode_term source)))
   (ArithmeticEquality.symmetry _ _ _ (AgreementNames.named_literal J (encode_term (shift source))))
   (DemandStage.replay J Shift xs (proj1_sig trace) W R (proj2_sig trace) (pay 3) raw)).
Qed.
End Binder.
Print Assumptions measured.
Print Assumptions paid.
Print Assumptions install.
