(** Caller-supplied receiving models and a fully allocated common-model
    specialization. The scoped operand and the two literal substitutions
    can be read from independent raw models in the first entry point. *)
From ManuscriptConversionSigned Require Endpoint Service.
Definition at_receiver:=Service.at_receiver Endpoint.bounded_rows.
Definition construct:=Service.allocated Endpoint.bounded_rows.
Print Assumptions at_receiver.
Print Assumptions construct.
