From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import ProofBinaryCodec.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Machine Run Observation.
From DirectBinder Require Import Cursor Source.
From DirectBinary Require Import Dictionary Language Standard Second Control.
From DirectWord Require Import Alias Telescope Presence Normalize Admission Fixed Trace.
Import Core CommonCodes.
Local Opaque Machine.run Run.quote Standard.package Second.Ck.quote_typing Dictionary.number.

Definition old_fails : ~ (forall p w word src,
 Telescope.witnesses(Telescope.domains (Telescope.registers Op.ProofQuery p w word src)) ->
 forall c, ProofBinaryCodec.decode p=Some c -> src=Cursor.raw c) := Telescope.no_uniform_alignment.
Definition old_nonempty : {r : Term nat 0 | Typed ε r (Arrow (Presence.task Op.ProofQuery) Bottom)} :=
 Presence.refuter 3.
Definition repaired_read : forall word c, ProofBinaryCodec.decode (Normalize.value word)=Some c ->
 run Normalize.read_source word=Cursor.raw c := Normalize.source_at.
Definition all_words : forall bottom word bound,
 Admission.test bottom word bound=num (encode_bool (accepts (Source.query bottom) (Normalize.value word) (Normalize.value bound))) :=
 Admission.agrees.
Definition every_pair : forall p w, {u : Term nat 0 | Typed ε u
 (Arrow (Standard.observed Op.BottomQuery p w)(Arrow (Fixed.classifier Op.BottomQuery) Bottom))} :=
 Fixed.instance Op.BottomQuery.
Definition literal_use : forall p w (H:accepts Published.A p w=true) t,
 Typed ε t (Fixed.classifier Op.BottomQuery) ->
 Typed ε (app(proj1_sig(Fixed.bottom_attack p w H))t) Bottom := Fixed.use_bottom.
Definition graph_read : Typed ε Trace.read (Π Run.cell (Arrow (Run.proof_at (var fzero)) Run.cell_at)) := Trace.typed.
Definition comp_children : Trace.from_parent =ᵝ Trace.from_children := Trace.opens_both.
Definition rank_boundary : ~ Typed ε Trace.generation (Trace.returns 1) := Trace.low_generation_impossible.
Print Assumptions graph_read.
Print Assumptions comp_children.
Print Assumptions rank_boundary.
Print Assumptions old_fails.
Print Assumptions old_nonempty.
Print Assumptions repaired_read.
Print Assumptions all_words.
Print Assumptions every_pair.
Print Assumptions literal_use.
