(** One younger declaration, with no insertion frame supplied by the
    deletion caller. Funded.weaken constructs that frame from the receiving WF. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticPairSquaring.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptOperandWeakening Require Result Install.
From ManuscriptOperandInsertion Require TelescopePrice.
From ManuscriptOperandWalk Require Funded.
From ManuscriptDeletedOperand Require Selected.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W T := (fact T (Succ W)).
Local Abbreviation ext := TypingProgram.extend.
Theorem selected G a LV LH X O z b n D E C j c s h A g u v U B R M T C0 k idx H x y Z
 (fund:derives G(funded a))(lm:derives G(CertificateLabels.model LV LH))(out:derives G(CertificateLabels.model X O))
 (lr:derives G(Le(Workspace.price(a 6))X))(rr:derives G(Le(Workspace.price(a 6))(a 8)))
 (sz:derives G(Le(a 0)z))(cx:derives G(Le(TelescopePrice.ceiling z)b))(sq:derives G(Le(ArithmeticPairSquaring.square z)b))
 (room:derives G(Le(Workspace.price b)(a 6)))(fields:Install.fit G z[C;j;ext D C;ext E j])
 (wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)(ext E j)))
 (operand:derives G(CertificateLabels.paired LV LH(a 0)(a 1)n D E c s h A g))
 (subject_shift:derives G(graph(a 2)(a 3)Zero s u))(label_shift:derives G(graph(a 2)(a 3)Zero h v))
 (type_shift:derives G(graph(a 2)(a 3)Zero A U))
 (model0:derives G(model M T(Succ M)))(cut:derives G(SelectedLookup.invariant B R M T k C0 U))
 (lookup:derives G(row B R Lookup[C0;k;H]))(index:derives G(row M T Natural[idx;k]))
 (subject:derives G(row M T Substitute[k;u;var idx;x]))(label:derives G(row M T Substitute[k;v;var idx;y]))
 (classifier:derives G(row M T Substitute[k;u;H;Z])):
 derives G(Result.proof_at X O(a 10)(a 11)(Succ n)(ext D C)(ext E j)c x y Z g).
Proof.
 pose(q:=Funded.weaken G a LV LH X O z b n D E C j c s h A g u v U fund lm out lr rr sz cx sq room fields wf
   operand subject_shift label_shift type_shift).
 exact(Selected.reuse G B R M T X O(a 10)(a 11)(Succ n)(ext D C)(ext E j)C0 k idx c u v U H x y Z g
   model0 cut lookup index subject label classifier q).
Qed.
Print Assumptions selected.
