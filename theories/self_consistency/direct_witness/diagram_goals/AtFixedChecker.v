(** Two checks at the published proof checker. A genuine success need not
    traverse the proposed address. On the two-use source the parser really
    does supply the literal subtree to an annotated reader in the telescope. *)
From Stdlib Require Import Lists.List Bool.Bool Logic.ConstructiveEpsilon.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Observation Retained.
From DirectBinder Require Cursor Shape Source Decode.
From DirectBinary Require Dictionary Language Evaluate Formula Parse.
From DirectPremise Require Hybrid.
From DirectCounted Require Physical Control Binder Execute Checker Trace.
From DirectDiagramGoals Require Lookup.
Import Core CommonCodes Structural ListNotations.
Module E := Lookup.E.
Module C := Physical.C.
Module R := Physical.R.
Definition sort_proof := E.typ_sort ε 0 E.wf_empty.
Definition sort_code := Check.quote sort_proof.
Lemma other_source : Physical.field Lookup.product_child (C.quote_typing sort_proof)=None.
Proof. unfold sort_proof,Lookup.product_child;reflexivity. Qed.
Definition genuine_trace : {w | accepts Published.ProofTrace sort_code w=true}.
Proof.
 apply constructive_indefinite_ground_description_nat;[intro w;apply Bool.bool_dec|].
 destruct(proj2(Published.proof_trace_exact(ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.extend sort_code(fun _=>0)))
 (Check.quoted_proof_checked _ _ _ _ sort_proof))as [w ok].
 exists w;apply exact_eval;exact ok.
Defined.
Definition original_ports :=
 let w:=proj1_sig genuine_trace in
 (Execute.compiled (Evaluate.compiler (Formula.query Language.Op.ProofQuery)) (Machine.input sort_code w),
  Execute.accepted Language.Op.ProofQuery sort_code w (proj2_sig genuine_trace)).
Theorem success_does_not_select :
 ~ (forall p w c, accepts Published.ProofTrace p w=true -> Source.Binary.decode p=Some c ->
                 exists u, Physical.field Lookup.product_child c=Some u).
Proof.
 intro choose;destruct(choose sort_code _ _ (proj2_sig genuine_trace)(Source.Binary.roundtrip _))as [u found].
 rewrite other_source in found;discriminate.
Qed.
Print Assumptions original_ports.
Print Assumptions success_does_not_select.

Definition child_bits i := [true;true]++repeat true i++[false].
Definition address := flat_map child_bits Lookup.product_child.
Definition fields := Hybrid.cells(Hybrid.static++Hybrid.ports)++Checker.conditions.
Definition reader := close(nlams fields(napps(NClosed(Cursor.reader address))[NVar 8;NVar 67]))eq_refl.
Definition signature := close(npis fields Run.C)eq_refl.
Lemma at_checker : Typed ε reader signature.
Proof. Retained.check_term. Qed.
Lemma transitions : Cursor.certified address.
Proof. vm_compute;reflexivity. Qed.
Lemma signed_position h j :
 Decode.slice address (C.quote_typing(Control.twice h j))=Some(C.quote_equality(Binder.equation E.wf_empty h)).
Proof. reflexivity. Qed.
Definition reading p := Cursor.observe address 0 (Shape.provide(run Parse.parser(Dictionary.number p))).
Lemma derived_read c child (position:Decode.slice address c=Some child) :
 reading (Source.Binary.encode c) =ᵝ Run.quote(Cursor.raw child).
Proof.
 unfold reading;rewrite (Parse.parse_encoded c).
 apply(Cursor.suffix address 0 address);[apply transitions|reflexivity|discriminate|].
 exact(Decode.seek_slice _ _ _ position).
Qed.
Theorem parsed_signed h j :
 reading(Control.code h j) =ᵝ Run.quote(Cursor.raw(C.quote_equality(Binder.equation E.wf_empty h))).
Proof.
 unfold Control.code,Check.quote.
 exact(derived_read _ _ (signed_position h j)).
Qed.
Print Assumptions at_checker.
Print Assumptions parsed_signed.
Theorem reader_application h j :
 let input:=run Parse.parser(Dictionary.number(Control.code h j)) in
 Decode.project address (Run.quote input)(Shape.provide input) =ᵝ
 Run.quote(Cursor.raw(C.quote_equality(Binder.equation E.wf_empty h))).
Proof.
 intro input;etransitivity;[apply Decode.project_beta|exact(parsed_signed h j)].
Qed.
Print Assumptions reader_application.
