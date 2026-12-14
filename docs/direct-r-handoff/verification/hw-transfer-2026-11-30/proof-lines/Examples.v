From Stdlib Require Import Lists.List PArith.PArith.
From Hw Require Import Syntax Hilbert Theories ProofCode.
From ProofLines Require Import FormulaTable AxiomLookup Replay PinnedReplay.
Import ListNotations.
Local Open Scope positive_scope.

(** An actual H extensionality instance, then K, MP, and generalization. *)
Definition ext_tag := HExt (Var 0) (Var 1).
Definition p := extensionality_formula (Var 0) (Var 1).
Definition graph : list (positive * node) :=
  [(1,Leaf p); (2,ImpIds 1 1); (3,ImpIds 1 2); (4,AllId 2)].
Definition proof_rows :=
  [Row 1 (ByAx (LiteralTag ext_tag)); Row 3 (ByAx (Schema (K 1 1)));
   Row 2 (ByMP 2 1); Row 4 (ByGen 3)].
Definition target := All (Imp p p).
Definition ordinary : proof_data axiom_tag :=
  [Line p (Ax ext_tag); Line (Imp p (Imp p p)) (Ax (LK p p));
   Line (Imp p p) (MP 1 0); Line target (Gen 2)].

Example accepts_shared : verify TH graph proof_rows 4 = true.
Proof. vm_compute. reflexivity. Qed.
Example agrees_with_written_proof :
  match build TH graph with
  | None => False
  | Some db => value db 4 = target /\ map (expand_line db) proof_rows = ordinary
  end.
Proof. vm_compute; auto. Qed.
Example accepts_written : Hilbert.check (axiom_formula TH) ordinary target = true.
Proof. vm_compute. reflexivity. Qed.
Example accepts_v1 :
  check_code_for TH target (encode_packet_code (Packet TH target ordinary)) = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_wrong_target : verify TH graph proof_rows 2 = false.
Proof. reflexivity. Qed.
Example rejects_reversed_mp : verify TH graph
  (firstn 2 proof_rows ++ [Row 2 (ByMP 1 2); Row 4 (ByGen 3)]) 4 = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_future_line : verify TH graph
  (Row 4 (ByGen 2) :: proof_rows) 4 = false.
Proof. reflexivity. Qed.
Example rejects_future_node : verify TH ((9,AllId 1)::graph) proof_rows 4 = false.
Proof. reflexivity. Qed.
Example rejects_overwrite : verify TH (graph ++ [(1,AllId 2)]) proof_rows 4 = false.
Proof. reflexivity. Qed.
Example rejects_bad_theory : verify TEA graph proof_rows 4 = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_numeral_as_H : verify TH [(1,Leaf (Ex (numeral 0)))]
  [Row 1 (ByAx (LiteralTag (HNumeral 0)))] 1 = false.
Proof. reflexivity. Qed.
Example accepts_numeral_in_HFinite : verify THFinite [(1,Leaf (Ex (numeral 0)))]
  [Row 1 (ByAx (LiteralTag (HNumeral 0)))] 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example rejects_ill_formed_K : verify TH
  [(1,Leaf (Eq zero zero)); (2,ImpIds 1 1); (3,ImpIds 1 2)]
  [Row 3 (ByAx (Schema (K 1 1)))] 3 = false.
Proof. reflexivity. Qed.
Example rejects_mismatched_K : verify TH graph [Row 2 (ByAx (Schema (K 1 1)))] 2 = false.
Proof. reflexivity. Qed.
Example rejects_missing_parameter : verify TH graph [Row 2 (ByAx (Vacuous 8))] 2 = false.
Proof. reflexivity. Qed.
Example rejects_empty : verify TH graph [] 1 = false.
Proof. reflexivity. Qed.

(** Each layer of the side formula references the previous layer twice. *)
Fixpoint double_layers (depth : nat) (id : positive) :=
  match depth with
  | O => []
  | S d => (Pos.succ id,ImpIds id id)::double_layers d (Pos.succ id)
  end.
Definition large_graph : list (positive * node) :=
  (1,Leaf (Eq (Var 0) (Var 0))) :: double_layers 40 1 ++
  [(42,ImpIds 41 1); (43,ImpIds 1 42); (44,AllId 42)].
Definition large_rows :=
  [Row 1 (ByAx (LiteralTag (LEqRefl (Var 0)))); Row 43 (ByAx (Schema (K 1 41)));
   Row 42 (ByMP 2 1); Row 44 (ByGen 3)].
Example accepts_shared_depth40 : verify TH large_graph large_rows 44 = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_bad_v1 :
  let bad := firstn 2 ordinary ++ [Line (Imp p p) (MP 0 1); Line target (Gen 2)] in
  check_code_for TH target (encode_packet_code (Packet TH target bad)) = false.
Proof. vm_compute. reflexivity. Qed.

Example target_cannot_be_replaced : verify_for TH graph 4 [(4, Leaf p)] proof_rows = false.
Proof. reflexivity. Qed.
Example target_must_be_in_prefix : verify_for TH [] 4 graph proof_rows = false.
Proof. reflexivity. Qed.

Print Assumptions accepts_shared.
Print Assumptions agrees_with_written_proof.
Print Assumptions accepts_written.
Print Assumptions accepts_v1.
Print Assumptions rejects_reversed_mp.
Print Assumptions rejects_numeral_as_H.
Print Assumptions accepts_shared_depth40.
