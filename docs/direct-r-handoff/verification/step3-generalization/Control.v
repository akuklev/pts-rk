(** Two real generalized lines, with the older variable retrieved after both
    extensions. Changing the first reference selects a different formula. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert ProofCode.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual.
From Algebraic Require Selection.
From ClosedCut Require Stopped.
From ClosedGen Require Lookup Physical Meaning.
From ClosedLine Require Wire Checker.
From GenRule Require Binder Environment Rule Endpoint Occurrence.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Local Abbreviation L := Selection.law.
Local Abbreviation tr := (trename fsucc).
Local Abbreviation x0 := (variable fzero).
Local Abbreviation identity_atom := (Eq (V 0) (V 1)).
Local Abbreviation sig m g := (Meaning.Sig identity_atom m g).
Local Abbreviation refl i := (H.Eq (H.Var i)(H.Var i)).

Definition other {n} i (w x:term n) := existential(conjunction(Physical.guard L x0)
 (conjunction(Lookup.slot i (tr w) x0)(equal (tr x) x0))).
Lemma other_sub {n k} (f:Fin n->term k) i w x :
 fsubst f(other i w x)=other i(tsubst f w)(tsubst f x).
Proof. unfold other,Physical.guard;cbn [fsubst tsubst lift_sub fin_match];
 rewrite Virtual.test_sub,Lookup.slot_sub,!lift_tm;reflexivity. Qed.

Definition diagonal {n} i (w:term n) := existential(conjunction(Physical.guard L x0)
 (conjunction(Lookup.slot i (tr w) x0)(other i (tr w) x0))).
Lemma diagonal_ren {n k} (r:Fin n->Fin k) i w :
 frename r(diagonal i w)=diagonal i(trename r w).
Proof. unfold diagonal,other,Physical.guard;cbn [frename trename weak fin_match];
 rewrite !Virtual.test_ren,!Lookup.slot_ren,!UniformTarget.Cut.lift_rename;reflexivity. Qed.

Theorem stored_reflexivity {n} G (bank:nat->term n) m g i d (live:i<d) :
 derives G(Rule.valid L (sig m g) bank d (refl i)).
Proof.
 apply universal_intro,implication_intro.
 set (ctx:=Environment.word L d x0::map(frename fsucc)G).
 assert (word:derives ctx(Environment.word L d x0)) by apply here_rule.
 pose proof(Environment.member_at L ctx d x0 i live (conjunction_right _ _ _ _ word)) as hit.
 change (derives ctx (diagonal i x0)).
 eapply existential_elim;[exact hit|]. rewrite diagonal_ren. unfold diagonal.
 apply (existential_intro _ _ _ x0).
 unfold instantiate,Physical.guard;cbn [fsubst];rewrite Virtual.test_sub,Lookup.slot_sub,other_sub,instance_shift_term.
 apply conjunction_intro;[exact(conjunction_left _ _ _ _ (here_rule _ _))|].
 apply conjunction_intro;[exact(conjunction_right _ _ _ _ (here_rule _ _))|].
 apply (existential_intro _ _ _ x0).
 unfold instantiate,Physical.guard;cbn [fsubst tsubst lift_sub fin_match];
 rewrite Virtual.test_sub,Lookup.slot_sub,!instance_shift_term.
 apply conjunction_intro;[exact(conjunction_left _ _ _ _ (here_rule _ _))|].
 apply conjunction_intro;[exact(conjunction_right _ _ _ _ (here_rule _ _))|apply equality_refl].
Qed.

Definition initial := [Hilbert.Line (refl 1)(Hilbert.Ax(Theories.LEqRefl(H.Var 1)));
                       Hilbert.Line (refl 0)(Hilbert.Ax(Theories.LEqRefl(H.Var 0)))].
Definition first i := initial++[Wire.line(H.All(refl 1))i].
Definition last := H.All(H.All(refl 1)).
Definition proofcode i := ProofCode.encode_packet_code(ProofCode.Packet Theories.THFinite
 last (first i++[Wire.line last 2])).
Theorem checks :
 ProofCode.check_code_for Theories.THFinite last (proofcode 0)=true /\
 ProofCode.check_code_for Theories.THFinite last (proofcode 1)=false /\
 ProofCode.check_code_for Theories.THFinite last (proofcode 2)=false.
Proof. unfold proofcode;rewrite !Checker.packet_check;repeat split;reflexivity. Qed.

Theorem replay m g :
 @derives 0 [] (implication(Virtual.closed Stopped.law)(Rule.valid L (sig m g) empty 0 last)).
Proof.
 apply implication_intro.
 eapply (Rule.from_line L _ _ _ 0 (map Hilbert.claim(first 0)) 2);[apply here_rule|reflexivity|].
 intros p lookup;injection lookup as <-.
 eapply (Rule.from_line L _ _ _ 1 (map Hilbert.claim initial) 0);[apply here_rule|reflexivity|].
 intros p lookup;injection lookup as <-;apply stored_reflexivity;lia.
Qed.
Print Assumptions stored_reflexivity.
Print Assumptions checks.
Print Assumptions replay.
