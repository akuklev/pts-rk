From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ProofBinaryCodec.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Observation Run Machine.
From DirectBinder Require Import Shape Cursor Fields.
From DirectAdmission Require Import Neutral.
From DirectBinary Require Import Language Formula Evaluate Dictionary Parse Standard Second Reuse Control.
Import Core CommonCodes.
Definition exact_query : forall p w, run (Evaluate.compiler (Formula.query Op.BottomQuery))(input p w)=
 num(encode_bool(Observation.accepts Observation.Published.A p w)) := Evaluate.published Op.BottomQuery.
Definition literal_decoder : forall p c, ProofBinaryCodec.decode p=Some c ->
 run Parse.parser(Dictionary.number p)=Cursor.raw c := Parse.parse_selected.
Local Opaque Machine.run Run.quote Shape.provide BC.encode Second.Ck.quote_typing Dictionary.number.
Definition second_application : forall j,
 let src:=run Parse.parser(Dictionary.number(Observation.Check.quote(Second.before j))) in
 app(app Reuse.build (Run.quote src))(Shape.provide src) =ᵝ
 Fields.encode (ExplicitProofChecker.quote_typing (Second.apply_type j (Neutral.reconstructed j)))
 := Reuse.same_source.
Definition every_input : forall p w, {u:Term nat 0 | Typed ε u
 (Arrow (Standard.observed Op.BottomQuery p w)(Arrow(Standard.classifier Op.BottomQuery)Bottom))}
 := Control.standard_pair.
Definition positive : forall j, {w|Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote(Second.before j))w=true} := Control.witness.
Print Assumptions exact_query.
Print Assumptions literal_decoder.
Print Assumptions second_application.
Print Assumptions every_input.
Print Assumptions positive.
