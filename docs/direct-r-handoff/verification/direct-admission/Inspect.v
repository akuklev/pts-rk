From Stdlib Require Import NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ElementaryArithmeticSyntax.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Observation Reading Run.
From DirectBinder Require Import Source Cursor Shape Fields.
From DirectAdmission Require Import Neutral Formation Flat Wire Prefix Ground.
Import Core CommonCodes.
Definition no_existing_row : forall d, Source.occurs (ExplicitProofChecker.quote_typing (Neutral.source 3)) d ->
  ExplicitProofChecker.claim d <> Neutral.row 3 := Neutral.missing_formation.
Definition builds_the_row : forall j,
 app (app Formation.program (Fields.encode (ExplicitProofChecker.quote_typing (Neutral.source j))))
     (Shape.provide (Cursor.raw (ExplicitProofChecker.quote_typing (Neutral.source j))))
 =ᵝ Fields.encode (ExplicitProofChecker.quote_typing (Neutral.reconstructed j)) := Formation.produces.
Definition sizes :
 (18665715602247599846246989980039593112817464793 <= Wire.bytes Reading.direct_classifier)%N /\
 (106095582193 <= Wire.bytes (Ground.Kc Observation.Published.A))%N :=
 conj Prefix.original_floor Prefix.compact_floor.
Definition literal_attacker : forall p w, Observation.accepts Observation.Published.A p w=true ->
 {u:Term nat 0 | Typed ε u (Arrow (Ground.Kc Observation.Published.A) Bottom)} := Ground.bottom_attack.
Print Assumptions no_existing_row.
Print Assumptions builds_the_row.
Print Assumptions sizes.
Print Assumptions literal_attacker.
