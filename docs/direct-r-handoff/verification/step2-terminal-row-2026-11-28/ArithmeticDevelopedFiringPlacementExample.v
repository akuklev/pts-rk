(** A positive placement test and a non-adjacent chronological route.
    The later input is identified through marked passes; the later result
    and the issued prices are never hypotheses of these checks. *)
From Stdlib Require Import Lia.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks.
From PTSrk.SelfConsistency Require Import WorkerBodyLabelledDescent WorkerBodyRankInequalityObstruction WorkerBodyOriginalLabels
 StructuralCodes ArithmeticDevelopedPassProjectionExample.
Module ArithmeticDevelopedFiringPlacementExample.
Import WorkerBodyLabelledDescent.WorkerBodyLabelledDescent ArithmeticDevelopedPassProjectionExample.ArithmeticDevelopedPassProjectionExample.
Local Abbreviation closed_env := (fun _:nat=>0).
Local Abbreviation erased := WorkerBodyRankInequalityObstruction.erase.
Fixpoint sweep (G:nat->nat) t :=
 match t with
 | sort s => sort s | variable i g => variable i g
 | product a A b => product a (sweep G A) (sweep (extend a G) b)
 | abstraction g a A b => abstraction g a (sweep G A) (sweep (extend a G) b)
 | application h f u =>
   let argument:=sweep G u in
   match sweep G f with
   | abstraction _ _ _ body => WorkerBodyLabelledDescent.replace (single G argument) body
   | head => application h head argument
   end
 end.
Local Lemma computed G t v (step:pass G t v):sweep G t=v.
Proof.
 induction step;cbn[sweep];try congruence.
 - rewrite IHstep1,IHstep2;match goal with HH:lambda ?head=false |- _ => destruct head;cbn[lambda] in *;congruence end.
 - rewrite IHstep1,IHstep2;reflexivity.
Qed.
Local Lemma lambda_closed G k t v (path:rounds G k t v):lambda t=true->lambda v=true.
Proof.
 induction path;[auto|intros L;apply IHpath].
 inversion H;subst;cbn[lambda] in *;congruence.
Qed.

Theorem projection_at_second mid k h f u out
 (first:pass closed_env call0 mid)
 (suffix:rounds closed_env k mid (application h f u))
 (last:pass closed_env (application h f u) out):
 mid=call1 /\ k=0 /\ h=3 /\ f=big_id /\ u=small_id /\ out=small_id.
Proof.
 pose proof(computed _ _ _ first) as E;change(call1=mid) in E;subst mid.
 inversion suffix;subst.
 - pose proof(computed _ _ _ last) as W;repeat split;first[reflexivity|symmetry;exact W].
 - match goal with P:pass _ call1 ?z, R:rounds _ _ ?z _ |- _ =>
   pose proof(computed _ _ _ P) as Q;change(small_id=z) in Q;subst z;
   pose proof(lambda_closed _ _ _ _ R eq_refl) as impossible;discriminate end.
Qed.

(** K takes a function f of type F and calls it on the closed literal J.
    P is the callee of call0 in the existing example. The stamped sequence is
       K P  ->  P J  ->  J I  ->  I .
    The first and third arrows are both root betas. *)
Definition Htype {n}:Term nat n := Π F B.
Definition Kfn {n}:Term nat n := lam F (app (var fzero) outer).
Definition source0 : Term nat 1 := app (var fzero) replacement.
Definition start0 : Term nat 0 := subst source0 Kfn.
Definition lbl_F:=product 4 lbl_C lbl_B.
Definition k_body:=application 3 (variable 0 5) big_id.
Definition k_label:=abstraction 6 5 lbl_F k_body.
Definition start_label:=application 3 k_label call_fn.
Definition source_label:=application 3 (variable 0 6) call_fn.

Local Lemma sort_A0 n(G:Ctx nat n):typ G A (𝓤 2).
Proof. apply (typ_Π 1 1);try reflexivity;apply (typ_Π 0 0);try reflexivity;apply typ_𝓤;reflexivity. Qed.
Local Lemma sort_B0 n(G:Ctx nat n):typ G B (𝓤 3).
Proof. apply (typ_Π 2 2);[apply sort_A0|apply sort_A0|reflexivity]. Qed.
Local Lemma sort_C0 n(G:Ctx nat n):typ G C (𝓤 4).
Proof. apply (typ_Π 3 3);[apply sort_B0|apply sort_B0|reflexivity]. Qed.
Local Lemma typed_P n(G:Ctx nat n):typ G replacement F.
Proof. apply (typ_λ 4);[apply sort_C0|].
 change(typ (cons G C) (app (var fzero) inner) (subst (@B (S(S n))) inner)).
 apply (typ_app B);[exact(typ_var fzero)|apply(typ_λ 2);[apply sort_A0|exact(typ_var fzero)]].
Qed.
Theorem original_typing:
 typ (cons ε Htype) source0 B /\ typ ε Kfn Htype /\ typ ε start0 B /\
 normalb source0=true /\ normalb (@Kfn 0)=true /\ greedy start0=launch.
Proof.
 assert(fn:typ ε Kfn Htype).
 {apply(typ_λ 5);[apply(typ_Π 4 3);[apply sort_C0|apply sort_B0|reflexivity]|].
  change(typ(cons ε F)(app(var fzero)outer)(subst(@B 2)outer)).
  apply(typ_app C);[exact(typ_var fzero)|apply(typ_λ 3);[apply sort_B0|exact(typ_var fzero)]]. }
 split;[|split;[exact fn|split;[|repeat split;reflexivity]]].
 - change(typ(cons ε Htype)(app(var fzero)replacement)(subst(@B 2)replacement)).
   apply(typ_app F);[exact(typ_var fzero)|apply typed_P].
 - change(typ ε(app Kfn replacement)(subst(@B 1)replacement)).
   apply(typ_app F);[exact fn|apply typed_P].
Qed.
Theorem original_marks:
 erased source_label=StructuralCodes.encode_term source0 /\
 erased k_label=StructuralCodes.encode_term (@Kfn 0) /\
 erased start_label=StructuralCodes.encode_term start0 /\
 ranked (extend 6 closed_env) source_label /\ ranked closed_env k_label /\
 WorkerBodyLabelledDescent.replace(single closed_env k_label)source_label=start_label /\
 ranked closed_env start_label /\ safe 6 start_label.
Proof.
 cbn[source_label start_label k_label k_body call0 call_fn call_body small_id big_id lbl_F lbl_C lbl_B lbl_A lbl_base ranked safe lambda grade extend];
 repeat split;intros;first[reflexivity|lia].
Qed.
Theorem three_root_betas:
 pass closed_env start_label call0 /\ pass closed_env call0 call1 /\ pass closed_env call1 small_id.
Proof.
 split;[|exact labelled_passes].
 change(pass closed_env start_label (WorkerBodyLabelledDescent.replace(single closed_env call_fn)k_body)).
 apply pass_beta with(g:=6)(a:=5)(A:=lbl_F);repeat constructor.
Qed.
Theorem separated_placement:
 rounds closed_env 1 call0 call1 /\ call0<>call1 /\
 erased call0<>erased call1 /\ prices big_id=Some(3,3) /\
 prices small_id=Some(2,2) /\ prices big_id<>prices small_id.
Proof.
 split;[eapply next_round;[exact(proj1 labelled_passes)|constructor]|repeat split;discriminate].
Qed.
(** Exactly two root firings. The pass between them keeps the root and
    changes its operator; the literal right stamp is the same throughout. *)
Definition tiny {n}:Term nat n:=lam base (var fzero).
Definition use_arg {n}:Term nat n:=lam B (app (var fzero) tiny).
Definition tiny_id:=abstraction 2 1 lbl_base (variable 0 1).
Definition use_body:=application 2 (variable 0 3) tiny_id.
Definition use_label:=abstraction 4 3 lbl_B use_body.
Definition keep_start:=application 2 use_label start_label.
Definition first_output:=application 2 call0 tiny_id.
Definition second_input:=application 2 call1 tiny_id.
Theorem kept_source:
 typ ε (app use_arg start0) A /\
 erased keep_start=StructuralCodes.encode_term(app use_arg start0) /\
 ranked closed_env keep_start /\ safe 6 keep_start.
Proof.
 split.
 - change(typ ε (app use_arg start0)(subst(@A 1)start0)).
   apply(typ_app B);[apply(typ_λ 3);[apply sort_B0|]|exact(proj1(proj2(proj2 original_typing)))].
   change(typ(cons ε B)(app(var fzero)tiny)(subst(@A 2)tiny)).
   apply(typ_app A);[exact(typ_var fzero)|apply(typ_λ 1);[apply(typ_Π 0 0);try reflexivity;apply typ_𝓤;reflexivity|exact(typ_var fzero)]].
 - cbn[keep_start use_label use_body tiny_id start_label k_label k_body call0 call_fn call_body small_id big_id lbl_F lbl_C lbl_B lbl_A lbl_base ranked safe lambda grade extend];
   repeat split;intros;first[reflexivity|lia].
Qed.
Theorem two_root_firings_with_keep:
 pass closed_env keep_start first_output /\
 pass closed_env first_output second_input /\
 lambda(sweep closed_env call0)=false /\
 pass closed_env second_input tiny_id /\
 first_output<>second_input /\ erased first_output<>erased second_input.
Proof.
 split;[|split;[|split;[reflexivity|split;[|split;discriminate]]]].
 - change(pass closed_env keep_start(WorkerBodyLabelledDescent.replace(single closed_env call0)use_body)).
   apply pass_beta with(g:=4)(a:=3)(A:=lbl_B);[repeat constructor|exact(proj1 three_root_betas)|reflexivity|reflexivity].
 - apply pass_neutral;[exact(proj1 labelled_passes)|repeat constructor|reflexivity].
 - change(pass closed_env second_input(WorkerBodyLabelledDescent.replace(single closed_env tiny_id)(variable 0 2))).
   apply pass_beta with(g:=3)(a:=2)(A:=lbl_A);[exact(proj2 labelled_passes)|repeat constructor|reflexivity|reflexivity].
Qed.
(** Check the numerical labels on the kept example against the original PTS
    typing rules, also at the two distinct intermediate marked addresses. *)
Local Abbreviation marks:=WorkerBodyOriginalLabels.marks.
Local Lemma sort_base0 n(G:Ctx nat n):typ G base (𝓤 1).
Proof. apply(typ_Π 0 0);try reflexivity;apply typ_𝓤;reflexivity. Qed.
Local Lemma sort_F0 n(G:Ctx nat n):typ G F (𝓤 5).
Proof. apply(typ_Π 4 3);[apply sort_C0|apply sort_B0|reflexivity]. Qed.
Local Lemma sort_H0 n(G:Ctx nat n):typ G Htype (𝓤 6).
Proof. apply(typ_Π 5 3);[apply sort_F0|apply sort_B0|reflexivity]. Qed.
Local Ltac universe := apply typ_𝓤;reflexivity.
Local Lemma mark_base n(G:Ctx nat n):marks G base lbl_base.
Proof. cbn[base lbl_base marks];split;[exists(𝓤 1);split;[apply sort_base0|universe]|split;[universe|split;reflexivity]]. Qed.
Local Lemma mark_A n(G:Ctx nat n):marks G A lbl_A.
Proof. split;[exists(𝓤 2);split;[apply sort_A0|universe]|split;[apply sort_base0|split;apply mark_base]]. Qed.
Local Lemma mark_B n(G:Ctx nat n):marks G B lbl_B.
Proof. split;[exists(𝓤 3);split;[apply sort_B0|universe]|split;[apply sort_A0|split;apply mark_A]]. Qed.
Local Lemma mark_C n(G:Ctx nat n):marks G C lbl_C.
Proof. split;[exists(𝓤 4);split;[apply sort_C0|universe]|split;[apply sort_B0|split;apply mark_B]]. Qed.
Local Lemma mark_F n(G:Ctx nat n):marks G F lbl_F.
Proof. split;[exists(𝓤 5);split;[apply sort_F0|universe]|split;[apply sort_C0|split;[apply mark_C|apply mark_B]]]. Qed.
Local Ltac mark_id T rank dom W :=
 split;[exists T;split;[apply(typ_λ dom);[apply W|exact(typ_var fzero)]|apply rank]|
 split;[apply W|split;[assumption|split;[reflexivity|eexists;split;[exact(typ_var fzero)|apply W]]]]].
Local Lemma mark_tiny n(G:Ctx nat n):marks G tiny tiny_id.
Proof. pose proof(mark_base n G);mark_id (@A n) sort_A0 1 sort_base0. Qed.
Local Lemma mark_small n(G:Ctx nat n):marks G inner small_id.
Proof. pose proof(mark_A n G);mark_id (@B n) sort_B0 2 sort_A0. Qed.
Local Lemma mark_big n(G:Ctx nat n):marks G outer big_id.
Proof. pose proof(mark_B n G);mark_id (@C n) sort_C0 3 sort_B0. Qed.
Local Lemma mark_P n(G:Ctx nat n):marks G replacement call_fn.
Proof.
 split;[exists F;split;[apply typed_P|apply sort_F0]|split;[apply sort_C0|split;[apply mark_C|]]].
 split;[exists B;split;[change(typ(cons G C)(app(var fzero)inner)(subst(@B(S(S n)))inner));
 apply(typ_app B);[exact(typ_var fzero)|apply(typ_λ 2);[apply sort_A0|exact(typ_var fzero)]]|apply sort_B0]|].
 split;[split;[reflexivity|exists (@C(S n));split;[exact(typ_var fzero)|apply sort_C0]]|apply mark_small].
Qed.
Local Lemma mark_K:marks ε Kfn k_label.
Proof.
 split;[exists Htype;split;[exact(proj1(proj2 original_typing))|apply sort_H0]|split;[apply sort_F0|split;[apply mark_F|]]].
 split;[exists B;split;[change(typ(cons ε F)(app(var fzero)outer)(subst(@B 2)outer));apply(typ_app C);
 [exact(typ_var fzero)|apply(typ_λ 3);[apply sort_B0|exact(typ_var fzero)]]|apply sort_B0]|].
 split;[split;[reflexivity|exists F;split;[exact(typ_var fzero)|apply sort_F0]]|apply mark_big].
Qed.
Local Lemma mark_start:marks ε start0 start_label.
Proof.
 split;[exists B;split;[exact(proj1(proj2(proj2 original_typing)))|apply sort_B0]|split;[exact mark_K|apply mark_P]].
Qed.
Local Lemma mark_call0:marks ε launch call0.
Proof. split;[exists B;split;[exact(proj2(proj2 typed_source))|apply sort_B0]|split;[apply mark_P|apply mark_big]]. Qed.
Local Lemma mark_call1:marks ε middle call1.
Proof.
 split;[exists B;split;[change(typ ε(app outer inner)(subst(@B 1)inner));apply(typ_app B);
 [apply(typ_λ 3);[apply sort_B0|exact(typ_var fzero)]|apply(typ_λ 2);[apply sort_A0|exact(typ_var fzero)]]|apply sort_B0]
 |split;[apply mark_big|apply mark_small]].
Qed.
Local Lemma typed_use:typ ε use_arg (Π B A).
Proof.
 apply(typ_λ 3);[apply sort_B0|change(typ(cons ε B)(app(var fzero)tiny)(subst(@A 2)tiny))].
 apply(typ_app A);[exact(typ_var fzero)|apply(typ_λ 1);[apply sort_base0|exact(typ_var fzero)]].
Qed.
Local Lemma mark_use:marks ε use_arg use_label.
Proof.
 split;[exists(Π B A);split;[exact typed_use|apply(typ_Π 3 2);[apply sort_B0|apply sort_A0|reflexivity]]|].
 split;[apply sort_B0|split;[apply mark_B|]].
 split;[exists A;split;[change(typ(cons ε B)(app(var fzero)tiny)(subst(@A 2)tiny));apply(typ_app A);
 [exact(typ_var fzero)|apply(typ_λ 1);[apply sort_base0|exact(typ_var fzero)]]|apply sort_A0]|].
 split;[split;[reflexivity|exists B;split;[exact(typ_var fzero)|apply sort_B0]]|apply mark_tiny].
Qed.
Local Lemma marked_with_tiny f head (ok:typ ε f B)(actual:marks ε f head):
 marks ε (app f tiny)(application 2 head tiny_id).
Proof.
 split;[exists A;split;[change(typ ε(app f tiny)(subst(@A 1)tiny));apply(typ_app A);
 [exact ok|apply(typ_λ 1);[apply sort_base0|exact(typ_var fzero)]]|apply sort_A0]|split;[exact actual|apply mark_tiny]].
Qed.
Theorem actual_marks:
 marks ε (app use_arg start0) keep_start /\
 marks ε (app launch tiny) first_output /\ marks ε (app middle tiny) second_input /\ marks ε tiny tiny_id.
Proof.
 split;[split;[exists A;split;[exact(proj1 kept_source)|apply sort_A0]|split;[apply mark_use|exact mark_start]]|].
 split;[apply marked_with_tiny;[exact(proj2(proj2 typed_source))|exact mark_call0]|].
 split;[apply marked_with_tiny;[|exact mark_call1]|apply mark_tiny].
 change(typ ε (app outer inner)(subst(@B 1)inner));apply(typ_app B).
 - apply(typ_λ 3);[apply sort_B0|exact(typ_var fzero)].
 - apply(typ_λ 2);[apply sort_A0|exact(typ_var fzero)].
Qed.
End ArithmeticDevelopedFiringPlacementExample.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.projection_at_second.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.original_typing.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.original_marks.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.three_root_betas.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.separated_placement.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.kept_source.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.two_root_firings_with_keep.
Print Assumptions ArithmeticDevelopedFiringPlacementExample.actual_marks.
