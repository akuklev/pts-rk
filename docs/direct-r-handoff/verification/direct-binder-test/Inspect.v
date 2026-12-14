From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitProofChecker NativeProofCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Run Example Observation.
From DirectBinder Require Import Endpoint Second Reuse Control Decode Expressions Changed Cursor SyntaxFold Boundary.
Import Core CommonCodes.
Definition exact_motive : ~Typed ε (lam Run.cell (lift_closed Example.result_type)) (Arrow Run.cell (𝓤 1))
 := Boundary.motive_rejected.
Theorem integrated j e :
 let c:=Expressions.tree j e in
 ExplicitProofChecker.check c=true /\
 Endpoint.execute (Observation.Check.quote (Expressions.original j e)) (Second.next j e)=
 Some (Endpoint.source_call j e (Second.next j e)) /\
 Typed ε (Endpoint.source_call j e (Second.next j e)) Run.cell /\
 Second.stage c Second.maker=Some (Second.specialized j e) /\
 Second.specialized j e =ᵝ
 Run.combine (SyntaxFold.literal (app (var fzero) (Reuse.fresh j e)))
             (SyntaxFold.literal (app (Reuse.old j e) (var (fsucc fzero)))) /\
 Typed (Reuse.ctx j e) (app (var fzero) (Reuse.fresh j e)) (app (Reuse.old j e) (var (fsucc fzero))).
Proof.
 destruct (Second.address_specialization j e) as [decode eqn]. split; [apply Expressions.checked|].
 split; [apply Endpoint.from_original|]. split; [apply Second.typed|].
 split; [exact decode|]. split; [etransitivity; [symmetry;exact eqn|apply Second.outputs]|exact (proj1 (Reuse.reused j e))].
Qed.
Definition conversion_control j e :
 (exists w,Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote (Control.application j e)) w=true) /\
 Decode.from_number (Observation.Check.quote (Control.application j e))=None :=
 Control.accepted_but_unread j e.
Print Assumptions exact_motive.
Print Assumptions integrated.
Print Assumptions conversion_control.
