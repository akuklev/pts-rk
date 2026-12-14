(** Pay the hidden product reserve once at the physical deletion root.
    The active full operand keeps its original, independently measured height. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptRetainedRoot Require Cuts Fund.
From ManuscriptRetainedGeneral Require Initial Readback.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptApplicationPrice Require Clocks.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition padded:=Storage.steps 136.
Definition payload d h:=Double.score(padded d)h.
Definition price d h:=Readback.price(padded d)h.
Lemma ledger G a d h (old:Ledger.inputs G a d h):Ledger.inputs G a(padded d)h.
Proof. destruct old;constructor;first[assumption|eapply transitive;[eassumption|apply(Double.bump 136)]]. Qed.
Lemma outputs G a d h (old:Cuts.paid G a(Ledger.payload d h)):Cuts.paid G a(Ledger.payload(padded d)h).
Proof.
 assert(increase:derives G(Le(Ledger.payload d h)(Ledger.payload(padded d)h))).
 { apply Double.mono,ArithmeticAdditionOrder.left_monotone,Physical.steps_grow. }
 destruct old;constructor; (eapply transitive;[eassumption|exact increase]).
Qed.
Theorem initialize G p a M d h (bank:Fund.data G p a(price d h))
 (old:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h)):
 (Step.prices G(Initial.params p M)(Layout.coords a)(Layout.request p a)(payload d h)h *
  derives G(Clocks.extra(Layout.request p a)d(payload d h)h))%type.
Proof.
 split.
 - apply(Initial.prices G p a M(padded d)h bank(ledger _ _ _ _ old)(outputs _ _ _ _ out)).
 - exact(and_intro _ _ _ (Ledger.operand_full _ _ _ _ old)(Clocks.start G d h)).
Qed.
Print Assumptions initialize.
