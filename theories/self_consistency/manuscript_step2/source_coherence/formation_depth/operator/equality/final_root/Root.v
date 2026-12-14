(** Compose the checked physical typing fold with the whole-source
    formation theorem at the original Bottom occurrence. *)
From ManuscriptFinalRoot Require Endpoint.
From ManuscriptWholePair Require Walk.
From ManuscriptWholeStart Require Formation.
From ManuscriptFormationJoin Require TraceEndpoint.

Theorem elaborate (writers:forall k,Walk.writer k):TraceEndpoint.elaborates.
Proof. exact(Formation.elaborate(Endpoint.at_occurrence writers)). Qed.
Print Assumptions elaborate.
