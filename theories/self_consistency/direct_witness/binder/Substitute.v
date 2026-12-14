(** The replacement function is made from the operand's actual syntax
    fold. Run the same traversal on the original body and on its family. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run.
From DirectBinder Require Import Changed Expressions SyntaxFold Evaluate Traverse.
Import CommonCodes Core Structural ListNotations.
Definition action {n} (g:Term nat n) := table_apply g (map (@lift_closed n)
 [Evaluate.motive;Evaluate.sort_case;Evaluate.var_case;Evaluate.var_case;Evaluate.var_case;
  Evaluate.var_case;Evaluate.prod_case;Evaluate.lam_case;Evaluate.app_case;Evaluate.identity]).
Definition at_body {n} (t:Term nat n) h := Traverse.run (SyntaxFold.generate t) h false false Run.empty.

Definition ground j := literal (@𝓤 nat 0 j).
Definition head := literal (@var nat 1 fzero).
Lemma bin_cong k (s t u w:closed_term) : s =ᵝ t -> u =ᵝ w ->
 binary k s u =ᵝ binary k t w.
Proof. unfold binary,unary,Run.combine; intros P Q; repeat first [reflexivity|assumption|apply beta_app]. Qed.
Lemma sort_read {n} j h d : Traverse.run (generate (@𝓤 nat n j)) h d false Run.empty =ᵝ ground j.
Proof. apply (Traverse.sort_beta (numeral j) h d false). Qed.
Lemma under j n h : Traverse.run (generate (Changed.image j (@fsucc (S n) fzero))) h true false Run.empty
 =ᵝ app h (ground j).
Proof.
 cbn [Changed.image generate]. etransitivity; [apply (Traverse.branch apply_node)|].
 cbn [reduct apply_if]. etransitivity; [apply (Traverse.var_beta one Run.empty)|].
 apply beta_app; [reflexivity|apply (@sort_read 0)].
Qed.
Lemma annotation j h : at_body (Changed.binder j (@fzero 0)) h =ᵝ
 binary product (ground 0) (app h (ground j)).
Proof.
 unfold at_body. cbn [Changed.binder generate].
 etransitivity; [apply (Traverse.branch product)|]. apply bin_cong; [apply (@sort_read 0)|apply (@under _ 0)].
Qed.
Lemma neutral j h :
 Traverse.run (generate (app (@var nat 2 fzero) (Changed.image j (fsucc fzero)))) h true false Run.empty =ᵝ
 binary apply_node head (app h (ground j)).
Proof.
 cbn [generate]. etransitivity; [apply (Traverse.branch apply_node)|].
 cbn [reduct apply_if]. etransitivity; [apply (Traverse.var_beta zero Run.empty)|].
 apply bin_cong; [reflexivity|apply (@under _ 0)].
Qed.
Definition read_value g {n} (t:Term nat n) := at_body t (action g).
Theorem both j e :
 let g:=generate (@term 0 e) in let rank:=Some (result e j) in
 read_value g (Changed.body j) =ᵝ literal (Changed.normal j rank) /\
 read_value g (Changed.family j) =ᵝ literal (Changed.normal_type j rank).
Proof.
 cbn zeta. set (g:=generate (@term 0 e)). set (h:=@action 0 g).
 assert (actual:app h (ground j) =ᵝ ground (result e j)) by apply Evaluate.hereditary.
 assert (ann:at_body (Changed.binder j (@fzero 0)) h =ᵝ
    binary product (ground 0) (ground (result e j))).
 { etransitivity; [apply annotation|apply bin_cong; [reflexivity|exact actual]]. }
 split; unfold read_value,at_body; cbn [Changed.body Changed.family generate].
 - etransitivity; [apply (Traverse.branch lambda)|]. apply bin_cong; [exact ann|].
   etransitivity; [apply neutral|apply bin_cong; [reflexivity|exact actual]].
 - etransitivity; [apply (Traverse.branch product)|]. apply bin_cong; [exact ann|].
   etransitivity; [apply (@under _ 0)|exact actual].
Qed.
Print Assumptions under.
Print Assumptions both.
