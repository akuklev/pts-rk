From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Uniform Require Selector.
From UniformLogic Require Branch.
From UniformEmpty Require Carrier.
From HierarchyTest Require Language Names.
From RankCountermodel Require Endpoint.
From RepresentativeReplay Require Specimen.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Definition a := Theories.hierarchy_formula (H.Var 0) (H.Var 1).
Local Definition closed_law := H.All (H.All a).
Local Definition source :=
 [Hilbert.Line a (Hilbert.Ax (Theories.HV (H.Var 0) (H.Var 1)));
  Hilbert.Line (H.All a) (Hilbert.Gen 0);
  Hilbert.Line closed_law (Hilbert.Gen 1)].
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Local Definition stopped : formula 0 :=
 existential (conjunction (Selector.boundary v0)
   (existential (conjunction (Selector.level v1 v0)
     (Language.sentence (Carrier.segment v0) closed_law)))).
Theorem counterexample : (forall p : Prop, ~~p -> p) ->
 Theories.check_proof Theories.TH source closed_law = true /\
 ProofCode.check_code_for Theories.TH closed_law
   (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH closed_law source)) = true /\
 ~ derives [] (Branch.choose Selector.finite_branch stopped
                (conjunction Selector.closed_branch (Names.sentence closed_law))).
Proof. exact Endpoint.hierarchy_test. Qed.

Theorem stopped_persists (other : formula 0) : (forall p : Prop, ~~p -> p) ->
 ~ derives [] (Branch.choose Selector.finite_branch stopped other).
Proof. exact (Endpoint.stopped_obstruction other). Qed.

Local Definition x := H.Var 1.
Local Definition v := H.Fn1 0 (H.Var 0).
Local Definition replayed := H.All (H.All (H.Imp (H.Eq v x)
 (H.Iff (H.Rel2 0 x v) (H.Rel2 0 x x)))).
Theorem both_binders {n} (G : list (formula n)) (b : term n) :
 derives G (Language.sentence (Carrier.segment b) replayed).
Proof. exact (Specimen.at_capacity G b). Qed.

Print Assumptions counterexample.
Print Assumptions stopped_persists.
Print Assumptions both_binders.
