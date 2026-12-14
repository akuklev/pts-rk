(** Execute the retained application twice with an actual six-row source.
    Only input judgments occur in the initial list. The intermediate
    classifier has to be opened before it can enter the second operation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From DirectWitness Require Import Specimen Delayed Machine Run Retained.
From PTSrk.SelfConsistency Require Import CertificatePackets NativeProofCodes.
Import CommonCodes Core ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Local Abbreviation node := Run.nodeN.
Definition depth := tag 2.
Definition U := sort (tag 0).
Definition X := index 0.
Definition red := ap (abs U X) U.
Definition fun1 := index 1. Definition fun2 := index 0.
Definition E := ext (ext (NClosed Run.empty) (prod U X)) (prod red X).
Definition row := ty_key depth E.
Definition family D := ty_key (up depth) (ext E D) X U.
Definition source := [row fun1 (prod U X); family U; row fun2 (prod red X);
                      family red; row red U; row U U].
Definition cells xs := fold_right node (NClosed Run.empty) xs.
Fixpoint position i (xs:list named) := match xs with
 | [] => NClosed Run.empty
 | b::bs => match i with 0 => call 31 [b;cells bs]
           | S j => call 32 [nth j bs b;b;cells bs;position j bs] end end.
Definition take i n e x T := call 33 [n;e;x;T;position i source].
(** The only free occurrence of 59 in the observer signature indexes
    the two source-import rules. Specialize those definitions directly. *)
Definition local_laws := map (fun fld=>match fst fld with
 | 33 => (33,rule [0;1;2;3] [member (ty_key (v 0) (v 1) (v 2) (v 3)) (cells source)] (ty (v 0) (v 1) (v 2) (v 3)))
 | 34 => (34,rule [0;1;2] [member (eq_key (v 0) (v 1) (v 2)) (cells source)] (edge (v 0) (v 1) (v 2)))
 | _ => fld end) laws.
Definition pack_op i D h := nlams (local_laws ++ answer ++ [(80,npis (operator_data E depth h h D X) (v 40))])
 (let t:=take i depth E h (prod D X) in
  call 80 [tag 0;t;t;call 35 [depth;h];take (S i) (up depth) (ext E D) X U]).
Definition zero_cut x := call 36 [depth;x].
Definition beta_edge := call 23 [depth;red;cut X U;U;call 26 [depth;U;X;U];zero_cut U].
Definition pack_arg := nlams (local_laws ++ answer ++ [(80,npis (data E depth red U U) (v 40))])
 (call 80 [take 4 depth E red U;take 5 depth E U U;beta_edge]).
Definition apply_here h D u w op arg := napps (NClosed Retained.step)
 [cells source;depth;E;D;X;h;h;u;w;op;arg].
Definition first := apply_here fun1 U red U (pack_op 0 U fun1) pack_arg.
Definition old1 := ap fun1 red. Definition new1 := ap fun1 U.
Definition cast_row s t := call 29 [depth;E;s;cut X red;red;tag 0;t;take 4 depth E red U;zero_cut red].
Definition opened := nlams (local_laws ++ answer ++ [(80,npis (data E depth old1 new1 red) (v 40))])
 (napps first (methods ++ [v 40;nlams (data E depth old1 new1 (cut X red))
 (call 80 [cast_row old1 (v 51);cast_row new1 (v 52);v 53])])).
Definition term := close (apply_here fun2 red old1 new1 (pack_op 2 red fun2) opened) eq_refl.
Definition result_type := close (npis (local_laws ++ answer)
 (nArrow (npis (data E depth (ap fun2 old1) (ap fun2 new1) (cut X old1)) (v 40)) (v 40))) eq_refl.
Theorem checked : Typed ε term result_type. Proof. Retained.check_term. Qed.

(** Cross-check every input wire against an actual original certificate. *)
Import CertificatePackets.CertificatePackets NativeProofCodes.NativeProofCodes.
Fixpoint ctx_code {n} (G:Ctx nat n) : Machine.tree := match G with
 | ε=>tip | G' & D=>Delayed.binary 4 (ctx_code G') (encode (literal D)) end.
Definition source_key {n} (G:Ctx nat n) (s T:Term nat n) := Delayed.unary 6
 (fork (fork (num n) (ctx_code G)) (fork (encode (literal s)) (encode (literal T)))).
Definition genuine (k:Machine.tree) := exists n (G:Ctx nat n) (s T:Term nat n),
 inhabited (CertificateFor G s T) /\ k=source_key G s T.
Definition entries := [
 source_key Specimen.ctx Specimen.op (Π Specimen.U Specimen.X);
 source_key (Specimen.ctx & Specimen.U) Specimen.X Specimen.U;
 source_key Specimen.ctx Specimen.outer (Π Specimen.red Specimen.X);
 source_key (Specimen.ctx & Specimen.red) Specimen.X Specimen.U;
 source_key Specimen.ctx Specimen.red Specimen.U;
 source_key Specimen.ctx Specimen.U Specimen.U].
Lemma original_input n (G:Ctx nat n) s T (c:CertificateFor G s T) : genuine (source_key G s T).
Proof. exists n,G,s,T; split; [constructor; exact c|reflexivity]. Qed.
Lemma intake : Forall genuine entries.
Proof.
 unfold entries; repeat (apply Forall_cons; [apply original_input|]); try apply Forall_nil.
 - exact (term_certificate Specimen.operator_packet).
 - exact (variable_certificate _ fzero).
 - exact (term_certificate Specimen.outer_packet).
 - exact Specimen.outer_family.
 - exact (Specimen.old_arg _).
 - exact (sort_certificate _ 0).
Qed.
Example same_basis : close (cells source) eq_refl = Run.quote (fold_right fork tip entries).
Proof. reflexivity. Qed.
Example final_classifier : read (suspension (Delayed.variable fzero) (literal (app Specimen.op Specimen.red))) =
 type (raw Specimen.result.(Concrete.typed)).
Proof. rewrite (proj1 (proj2 (proj2 Specimen.actual_rows))); apply read_literal. Qed.
Print Assumptions checked.
Print Assumptions intake.
Print Assumptions same_basis.
Print Assumptions final_classifier.
