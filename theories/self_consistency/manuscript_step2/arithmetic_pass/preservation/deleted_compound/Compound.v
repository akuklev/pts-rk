(** At the deleted slot consume the same bounded proof produced by the
    six-rule insertion walk. Insertion and deletion have independent cutoffs. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptOperandWeakening Require Result.
From ManuscriptOperandWalk Require WalkState Six.
From ManuscriptDeletedOperand Require Selected.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W T := (fact T (Succ W)).
Theorem selected G p n D E c s h A g j F L u v U B R M T C k idx H x y Z
 (services:WalkState.support G p)(path:derives G(WalkState.frame p n D E j F L))
 (operand:derives G(CertificateLabels.paired(p 12)(p 13)(p 0)(p 1)n D E c s h A g))
 (subject_shift:derives G(graph(p 6)(p 7)j s u))(label_shift:derives G(graph(p 6)(p 7)j h v))
 (type_shift:derives G(graph(p 6)(p 7)j A U))
 (model0:derives G(model M T(Succ M)))(cut:derives G(SelectedLookup.invariant B R M T k C U))
 (lookup:derives G(row B R Lookup[C;k;H]))(index:derives G(row M T Natural[idx;k]))
 (subject:derives G(row M T Substitute[k;u;var idx;x]))(label:derives G(row M T Substitute[k;v;var idx;y]))
 (classifier:derives G(row M T Substitute[k;u;H;Z])):
 derives G(Result.proof_at(p 14)(p 15)(p 10)(p 11)(Succ n)F L c x y Z g).
Proof.
 pose (weakened:=Six.insert G p n D E c s h A g j F L u v U services path operand subject_shift label_shift type_shift).
 exact(Selected.reuse G B R M T (p 14)(p 15)(p 10)(p 11)(Succ n)F L C k idx c u v U H x y Z g
   model0 cut lookup index subject label classifier weakened).
Qed.
Print Assumptions selected.
