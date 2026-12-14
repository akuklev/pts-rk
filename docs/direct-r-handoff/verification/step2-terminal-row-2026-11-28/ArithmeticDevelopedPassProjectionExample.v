(** A typed, normal original application and a typed, normal replacement
    for its free operator. Two genuine greedy passes change the address
    of the argument. *)
From Stdlib Require Import Lia.
From PTSrk Require Import Syntax Context Typing Ranks Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import WorkerBodySuperdevelopment WorkerBodyRankInequalityObstruction WorkerBodyLabelledDescent StructuralCodes.
Module ArithmeticDevelopedPassProjectionExample.
Definition U {n}:Term nat n := 𝓤 0.
Definition base {n}:Term nat n := Π U U.
Definition A {n}:Term nat n := Π base base.
Definition B {n}:Term nat n := Π A A.
Definition C {n}:Term nat n := Π B B.
Definition F {n}:Term nat n := Π C B.
Definition inner {n}:Term nat n := lam A (var fzero).
Definition outer {n}:Term nat n := lam B (var fzero).
Definition replacement {n}:Term nat n := lam C (app (var fzero) inner).
Definition original :Term nat 1 := app (var fzero) outer.
Definition launch :Term nat 0 := subst original replacement.
Definition middle :Term nat 0 := app outer inner.

Local Lemma sort_base n (G:Ctx nat n):typ G base (𝓤 1).
Proof. apply (typ_Π 0 0);[apply typ_𝓤|apply typ_𝓤|];reflexivity. Qed.
Local Lemma sort_A n (G:Ctx nat n):typ G A (𝓤 2).
Proof. apply (typ_Π 1 1);[apply sort_base|apply sort_base|reflexivity]. Qed.
Local Lemma sort_B n (G:Ctx nat n):typ G B (𝓤 3).
Proof. apply (typ_Π 2 2);[apply sort_A|apply sort_A|reflexivity]. Qed.
Local Lemma sort_C n (G:Ctx nat n):typ G C (𝓤 4).
Proof. apply (typ_Π 3 3);[apply sort_B|apply sort_B|reflexivity]. Qed.
Local Lemma id_A n (G:Ctx nat n):typ G inner B.
Proof. apply (typ_λ 2);[apply sort_A|exact (typ_var fzero)]. Qed.
Local Lemma id_B n (G:Ctx nat n):typ G outer C.
Proof. apply (typ_λ 3);[apply sort_B|exact (typ_var fzero)]. Qed.

Lemma typed_source : typ (cons ε F) original B /\ typ ε replacement F /\ typ ε launch B.
Proof.
 assert(fn:forall n (G:Ctx nat n),typ G replacement F).
 { intros n G;apply (typ_λ 4);[apply sort_C|].
   change (typ (cons G C) (app (var fzero) inner) (subst (@B (S (S n))) inner)).
   apply (typ_app B);[exact (typ_var fzero)|apply id_A]. }
 split;[|split].
 - change (typ (cons ε F) (app (var fzero) outer) (subst (@B 2) outer)).
   apply (typ_app C);[exact (typ_var fzero)|apply id_B].
 - apply fn.
 - change (typ ε (app replacement outer) (subst (@B 1) outer)).
   apply (typ_app C);[apply fn|apply id_B].
Qed.

Lemma two_passes : normalb original=true /\ normalb (@replacement 0)=true /\
 greedy launch=middle /\ greedy middle=inner /\ launch<>middle /\ middle<>inner.
Proof. repeat split;discriminate. Qed.

(** The later operator is the former argument. The later argument is
    the literal right child of the earlier lambda body. Both are normal. *)
Theorem right_projection_fails : ~ reduces_to nat 0 outer inner.
Proof.
 intro path;pose proof (WorkerBodySuperdevelopment.normal_rigid 0 outer inner eq_refl path) as same;discriminate.
Qed.
Import WorkerBodyLabelledDescent.WorkerBodyLabelledDescent.
Local Abbreviation erase:=WorkerBodyRankInequalityObstruction.erase.
Definition lbl_base:=product 0 (sort 0) (sort 0).
Definition lbl_A:=product 1 lbl_base lbl_base.
Definition lbl_B:=product 2 lbl_A lbl_A.
Definition lbl_C:=product 3 lbl_B lbl_B.
Definition small_id:=abstraction 3 2 lbl_A (variable 0 2).
Definition big_id:=abstraction 4 3 lbl_B (variable 0 3).
Definition call_body:=application 3 (variable 0 4) small_id.
Definition call_fn:=abstraction 5 4 lbl_C call_body.
Definition call0:=application 3 call_fn big_id.
Definition call1:=application 3 big_id small_id.
Theorem labelled_source : erase call0=StructuralCodes.encode_term launch /\
 erase call1=StructuralCodes.encode_term middle /\ ranked (fun _=>0) call0 /\ safe 5 call0.
Proof. cbn[call0 call1 call_fn call_body big_id small_id lbl_A lbl_B lbl_C lbl_base ranked safe extend lambda grade];repeat split;intros;first[reflexivity|lia]. Qed.
Theorem labelled_passes : pass (fun _=>0) call0 call1 /\ pass (fun _=>0) call1 small_id.
Proof.
 split.
 - change (pass (fun _=>0) call0 (WorkerBodyLabelledDescent.replace (single (fun _=>0) big_id) call_body)).
   apply pass_beta with (g:=5)(a:=4)(A:=lbl_C);repeat constructor.
 - change (pass (fun _=>0) call1 (WorkerBodyLabelledDescent.replace (single (fun _=>0) small_id) (variable 0 3))).
   apply pass_beta with (g:=4)(a:=3)(A:=lbl_B);repeat constructor.
Qed.
Definition source_stamp:=application 3 (variable 0 5) big_id.
Theorem original_copy : erase source_stamp=StructuralCodes.encode_term original /\
 erase call_fn=StructuralCodes.encode_term (@replacement 0) /\
 ranked (extend 5 (fun _=>0)) source_stamp /\ ranked (fun _=>0) call_fn /\
 WorkerBodyLabelledDescent.replace (single (fun _=>0) call_fn) source_stamp=call0.
Proof. cbn[source_stamp call_fn call_body big_id small_id lbl_A lbl_B lbl_C lbl_base ranked grade extend];repeat split;first[reflexivity|lia]. Qed.
Definition prices t:=match t with abstraction _ dom _ body=>Some (dom,grade body)|_=>None end.
Theorem right_prices : prices big_id=Some (3,3) /\ prices small_id=Some (2,2) /\ prices big_id<>prices small_id.
Proof. repeat split;discriminate. Qed.
End ArithmeticDevelopedPassProjectionExample.
Print Assumptions ArithmeticDevelopedPassProjectionExample.typed_source.
Print Assumptions ArithmeticDevelopedPassProjectionExample.two_passes.
Print Assumptions ArithmeticDevelopedPassProjectionExample.right_projection_fails.
Print Assumptions ArithmeticDevelopedPassProjectionExample.labelled_source.
Print Assumptions ArithmeticDevelopedPassProjectionExample.labelled_passes.
Print Assumptions ArithmeticDevelopedPassProjectionExample.original_copy.
Print Assumptions ArithmeticDevelopedPassProjectionExample.right_prices.
