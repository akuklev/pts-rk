(** The formula used at the call to BoundedWalk.all in OuterWalk.Driver.run.
    Its ten local parameters and both methods remain literal in the instance. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptOuterWalk Require Schema.
From DirectWindow Require Import Course Window Fold.
Import Core CommonCodes.
Definition invariant e := BoundedWalk.prop (BoundedWalk.both 10 Schema.schema) e.
Definition observation r e v q (fits:q<=r) := specialize_row r (invariant e) v q fits.
Theorem selected r e v q (fits:q<=r) :
 Typed ε (run (read r v (I.progressive (invariant e))) (rows (invariant e) r v q)
   (proj1_sig(observation r e v q fits)))
 (Arrow (truth (read r v (I.progressive (invariant e))))
        (truth (rows (invariant e) r v q))).
Proof. exact(Course.selected r (invariant e) v q fits). Qed.
Print Assumptions selected.
