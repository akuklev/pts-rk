(** Transport two actual erased substitutions to the one fixed walk machine. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticSubstitutionCrossModel ArithmeticFactTransport.
From ManuscriptPassSignedWalk Require Frame Walk OffsetOperand.
From ManuscriptArithmeticTyping Require Import TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term.
Lemma take_cut G e W R n k d u t x (fixed:derives G(Frame.services e))(state:derives G(Frame.live e n k d u))
 (term_scope:derives G(source(Frame.params e)n t))(M:derives G(model W R(Succ W)))(row:derives G(fact R(Succ W)Substitute[k;u;t;x])):
 derives G(output(Frame.params e)k u t x).
Proof.
 pose(machine:=and_left _ _ _ fixed).
 eapply(OffsetOperand.at_offset G(Frame.params e)n k d u t _ machine(and_left _ _ _ state)(and_right _ _ _ state)term_scope).
 intros J f z mv fit candidate;rewrite output_rename.
 pose proof(mv _ machine)as bank;rewrite conditions_rename in bank.
 pose proof(mv _ M)as m';rewrite model_rename in m'.
 pose proof(mv _ row)as given;rewrite fact_rename in given.
 pose(eq:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ _ _ _ z(rn f x)(target_model _ _ bank)m' candidate given).
 eapply ArithmeticFactTransport.transport;[|exact candidate].
 exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Theorem signed G e b key n k d u s t x y Wl Rl Wr Rr (fixed:derives G(Frame.services e))
 (old:derives G(Frame.input e b n key s t))(state:derives G(Frame.live e n k d u))
 (ml:derives G(model Wl Rl(Succ Wl)))(mr:derives G(model Wr Rr(Succ Wr)))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;u;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;u;t;y])):
 derives G(Frame.answer e b n key x y).
Proof.
 pose(ends:=Frame.original_scopes G e b n key s t fixed old).
 apply(Walk.walk G e b key n k d u s t x y fixed old state).
 exact(and_intro _ _ _(take_cut G e Wl Rl n k d u s x fixed state(and_left _ _ _ ends)ml left)
 (take_cut G e Wr Rr n k d u t y fixed state(and_right _ _ _ ends)mr right)).
Qed.
Print Assumptions signed.
