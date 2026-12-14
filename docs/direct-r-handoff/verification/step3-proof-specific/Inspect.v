(** Diagnostic plugin invocation, separate from the four audited logical units. *)
From Hw Require Hilbert Theories Syntax.
From RankCountermodel Require Certificate.
From ProofSpecific Require Direct.
Declare ML Module "hw_proof_producer.runtime".

Definition control (classic : forall P:Prop, ~~P -> P) : exists i:nat, i=0 :=
  classic _ (fun reject => reject (ex_intro _ 0 eq_refl)).
Definition hierarchy (_ : forall P:Prop, ~~P -> P) :
    Theories.Provable Theories.TH Certificate.claim :=
  Hilbert.D_Gen (Hilbert.D_Gen (Hilbert.D_Ax
    (Theories.HV (Hw.Syntax.Var 0) (Hw.Syntax.Var 1)) eq_refl)).
RunProofProducer.
