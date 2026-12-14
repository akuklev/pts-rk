(** Feed the real child substitution and its correct replacement to the
    smaller-key hypothesis for every contextual parent. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionCarrier ArithmeticBinaryConstructors
 ArithmeticSubstitutionBinaryConstructors ArithmeticFactTransport ArithmeticCallBounds.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassSignedCut Require Import ParentView ContextParent PaidStep.
From ManuscriptPassSignedWalk Require Import Frame History OffsetOperand Composition.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup
 ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term.
Lemma change_operand G P n d u l (eq:derives G (Eq u l)) (s:derives G (OffsetOperand.state P n d u)):
 derives G (OffsetOperand.state P n d l).
Proof.
 pose (rest:=and_right _ _ _ s);apply and_intro;[exact (and_left _ _ _ s)|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ rest)];exact (eq_reflexivity _ _,(eq,tt)).
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ rest)];exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Lemma under_side G p side e n k d u l (m:derives G (services e)) (s:derives G (live e n k d u))
 (b:derives G (Le (Succ n) (source_bound (params e)))) (row:derives G
 (ArithmeticSubstitutionBinaryConstructors.link (kind p) (e 20) (Succ(e 19)) u l)):
 derives G (live e (index_at (kind p) side n) (index_at (kind p) side k) (index_at (kind p) side d) (choose side u l)).
Proof.
 destruct side;[exact s|];destruct p;apply and_intro;first [exact (and_left _ _ _ s)|
   exact (ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ s))|
   exact (OffsetOperand.enter _ _ _ _ _ _ (and_left _ _ _ m) b (and_right _ _ _ s) row)|
   exact (change_operand _ _ _ _ _ _ row (and_right _ _ _ s))].
Qed.
Lemma child_key G p side d c : derives G (Le (Succ d) (key p side d c)).
Proof. destruct side;[apply ArithmeticBinaryConstructors.first_bound|apply ArithmeticBinaryConstructors.second_bound]. Qed.

Theorem parent G p side e root n k d u i c s t x y (m:derives G (services e))
 (h:derives G (history e root)) (lt:derives G (Le (Succ i) root)) (v:derives G (input e false n (key p side i c) (node_at (kind p) side s c) (node_at (kind p) side t c)))
 (child:derives G (input e false (index_at (kind p) side n) i s t))
 (state:derives G (live e n k d u)) (sub:derives G (substitutions e k u (node_at (kind p) side s c) (node_at (kind p) side t c) x y)):
 derives G (answer e false n (key p side i c) x y).
Proof.
 pose (sc:=and_left _ _ _ (Frame.original_scopes _ _ _ _ _ _ _ m v)).
 pose (nb:=ArithmeticRawSubstitutionCarrier.source_context G (params e) n _ sc).
 pose (lhs:=and_left _ _ _ sub). pose (rhs:=and_right _ _ _ sub).
 pose (sx:=Frame.output_scope _ _ _ _ _ _ _ _ m state sc lhs).
 assert (raw:derives G (model(e 5)(e 6)(Succ(e 5)))).
 { exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m))). }
 pose (allfit:=History.fits _ _ _ _ _ _ _ _ _ _ _ _ m v state sub).
 eapply (ContextParent.route G p side (e 19) (e 20) (e 7) (e 8) (e 5) (e 6) (e 0) (e 9) n i c k u s t x y
   (target_model _ _ (and_left _ _ _ m)) (Composition.receiver _ _ m) raw (Composition.room _ _ m)
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 child) (Composition.top _ _ m))
   (allfit 0 ltac:(lia)) (allfit 6 ltac:(lia)) (allfit 7 ltac:(lia)) sx lhs rhs).
 intros J f a b l mv lift from_s from_t.
 pose proof (mv _ h) as prior;unfold history in prior;rewrite BoundedWalk.past_ren in prior.
 pose proof (mv _ m) as fixed;rewrite services_ren in fixed.
 pose proof (mv _ state) as current;rewrite live_ren in current.
 pose proof (mv _ child) as ch;unfold input in ch;rewrite fact_rename in ch;cbn [map rename_term] in ch;rewrite index_ren in ch.
 pose (e':=RoundLogic.mapped (rn f) e).
 exact (History.prior J e' _ fixed prior false (rn f i) _ _ _ _ _ _ a b
   (mv _ lt) ch (under_side J p side e' _ _ _ _ l fixed current (mv _ nb) lift)
   (and_intro _ _ _ from_s from_t)).
Qed.
Print Assumptions parent.
