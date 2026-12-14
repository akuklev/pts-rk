(** Original cut and weakening requests use the same physical dispatcher. *)
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules Dispatch Inputs.
From ManuscriptFundedStructural Require Empty Extend Sort Logical.
From ManuscriptFundedVariable Require Endpoint.
From ManuscriptFundedBinders Require Endpoint.
From ManuscriptFundedChange Require Conversion.
From ManuscriptFundedAppEquality Require Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.

Theorem remaining : Dispatch.remaining.
Proof.
 intros k outside_application outside_beta. destruct k.
 - exact Empty.rule.
 - exact Extend.rule.
 - exact Sort.rule.
 - exact ManuscriptFundedVariable.Endpoint.rule.
 - exact ManuscriptFundedBinders.Endpoint.product.
 - exact ManuscriptFundedBinders.Endpoint.abstraction.
 - exfalso; apply outside_application; reflexivity.
 - exact (Conversion.rule false).
 - exact Logical.refl.
 - exact Logical.sym.
 - exact Logical.trans.
 - exfalso; apply outside_beta; reflexivity.
 - exact ManuscriptFundedBinders.Endpoint.product_equality.
 - exact ManuscriptFundedBinders.Endpoint.lambda_equality.
 - exact ManuscriptFundedAppEquality.Endpoint.rule.
 - exact (Conversion.rule true).
Qed.

Definition adapters : CutWalk.adapters Frame.rel (Inputs.ambient Var) :=
 Dispatch.adapters remaining.

Print Assumptions remaining.
Print Assumptions adapters.
