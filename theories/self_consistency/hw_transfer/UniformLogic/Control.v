(** A literal Hilbert certificate exercising both MP and Gen. Its first,
    unused R-equality leaf is checked by Hw, but incurs no interpretation
    obligation. The open test atom contains an existential and a free index. *)
From Stdlib Require Import List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From UniformLogic Require Import Branch Replay.
Import ListNotations FirstOrder FunctionalSyntax.
Module T := Hw.Theories.
Definition a := H.Ex (H.Rel2 0 (H.Var 1) (H.Var 0)).
Definition ident := H.Imp a a.
Definition k p q := H.Imp p (H.Imp q p).
Definition s p q r := H.Imp (H.Imp p (H.Imp q r)) (H.Imp (H.Imp p q) (H.Imp p r)).
Definition lines : P.proof_data T.axiom_tag :=
 [P.Line (H.Eq (H.Var 0) (H.Var 0)) (P.Ax (T.LEqRefl (H.Var 0)));
  P.Line (s a ident a) (P.Ax (T.LS a ident a));
  P.Line (k a ident) (P.Ax (T.LK a ident));
  P.Line (H.Imp (H.Imp a ident) ident) (P.MP 1 2);
  P.Line (k a a) (P.Ax (T.LK a a));
  P.Line ident (P.MP 3 4);
  P.Line (H.All ident) (P.Gen 5)].
Theorem accepted : T.check_proof T.TH lines (H.All ident) = true.
Proof. reflexivity. Qed.

Lemma k_rule {n} G (p q : formula n) : derives G (implication p (implication q p)).
Proof. apply implication_intro, implication_intro, under, here. Qed.
Lemma s_rule {n} G (p q r : formula n) :
 derives G (implication (implication p (implication q r))
             (implication (implication p q) (implication p r))).
Proof.
 apply implication_intro, implication_intro, implication_intro.
 eapply implication_elim; [eapply implication_elim|eapply implication_elim].
 - exact (under _ _ _ (under _ _ _ (here G (implication p (implication q r))))).
 - apply here.
 - exact (under _ _ _ (here (implication p (implication q r)::G) (implication p q))).
 - apply here.
Qed.
Lemma paid I n (env : nat -> term n) G : needed I lines n env G.
Proof.
 change ((derives (Replay.extend I G) (translate I (bind env) (s a ident a)) /\
          derives (Replay.extend I G) (translate I (bind env) (k a ident))) /\
          derives (Replay.extend I G) (translate I (bind env) (k a a))).
 repeat split; [apply s_rule|apply k_rule|apply k_rule].
Qed.
Theorem deduction (selector : formula 0) (finite henkin : scheme) :
 derives [] (translate (mix selector finite henkin) (fun _ => @zero 0) (H.All ident)).
Proof.
 eapply (checked (T.axiom_formula T.TH) selector finite henkin lines _ 0 _ [] accepted);
 apply paid.
Qed.
Print Assumptions accepted.
Print Assumptions deduction.
