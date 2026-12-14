(** Install the readers under the current classifier's exact telescope.
    The actual checker output (12) and the proposed positive output use
    separate proofs (69 and 70). Their agreement is still to be proved. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Observation Retained.
From DirectBinder Require Import Shape Cursor Source.
From DirectAlgebra Require Import Algebra Raise.
From DirectBinary Require Import Dictionary Parse Classifier.
From DirectPremise Require Import Hybrid.
From DirectLoops Require Import Target.
From DirectSymbolic Require Import Words Compare Address AddressLaws Laws Log Success Subtree.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition fields := Hybrid.cells(Hybrid.static++Hybrid.ports)++Target.fields.
Definition selected t := napps(NClosed Address.read)[v 150;v 151;t].
Definition actual := Run.nodeN(v 2)(Run.nodeN(Classifier.raw(v 5)(v 6))(v 12)).
Definition parser := Run.nodeN(v 7)(Run.nodeN(v 10)(v 8)).
Definition io := [(150,Run.C);(151,Shape.gen(v 150));(152,nArrow(NSort 1)
 (fold_right nArrow Run.C(repeat Run.C 4)))].
Definition consumer := close(nlams(fields++io)(napps(v 152)[
 napps(NClosed Compare.term)[v 4;v 61;v 3;v 60];
 selected(napps(NClosed Raise.term)[v 8;v 67]);
 selected(napps(NClosed Log.term)[parser;v 68]);
 selected(napps(NClosed Log.term)[actual;v 69]);
 selected(napps(NClosed Success.term)[napps(NClosed Raise.term)[Target.claimN;v 72];v 70])]))eq_refl.
Definition result := close(npis(fields++io)Run.C)eq_refl.
Theorem inside : Typed ε consumer result. Proof. Retained.check_term. Qed.
Definition rawstep := let a:=AddressLaws.slot 0 in let b:=AddressLaws.slot 1 in
 let c:=AddressLaws.slot 2 in let d:=AddressLaws.slot 3 in
 law(Address.raw · a · b · c · d)(Address.read · a · b · (Raise.term · c · d)).
Lemma expose : rawstep. Proof. unfold rawstep;calc. Qed.
Infix "∙" := app (at level 29, left associativity).
Definition source_field p addr :=
 let t:=run Parse.parser(Dictionary.number p) in Address.raw ∙ word addr ∙ Words.generated addr ∙ Run.quote t ∙ Shape.provide t.
Theorem accepted_field bottom p w (H:accepts(Source.query bottom)p w=true) :
 exists c,Source.Binary.decode p=Some c /\ ExplicitProofChecker.ExplicitProofChecker.check c=true /\
 forall addr (X z h:closed_term),source_field p addr ∙ X ∙ z ∙ h =ᵝ
 Subtree.eval z h(pick addr(Cursor.raw c)).
Proof.
 destruct(Source.accepted_source _ _ _ H) as [c [C T]]. exists c;split;[exact C|split;[exact T|]].
 intros addr X z h;unfold source_field;rewrite(Parse.parse_selected p c C).
 pose proof(Subtree.selected X z h addr (Cursor.raw c)) as S;rewrite !lift_closed_zero in S.
 etransitivity;[|exact S]. do 3 (apply beta_app;[|reflexivity]).
 pose proof(expose 0(fun i=>nth(Run.number i)[word addr;Words.generated addr;Run.quote(Cursor.raw c);Shape.provide(Cursor.raw c)]Run.empty)) as E.
 unfold Laws.interpret in E;rewrite !lift_closed_zero in E.
 etransitivity;[exact E|]. apply beta_app;[reflexivity|]. pose proof(Raise.canonical(Cursor.raw c)) as P;unfold Raise.promote in P;rewrite lift_closed_zero in P;exact P.
Qed.
Print Assumptions inside.
Print Assumptions accepted_field.
