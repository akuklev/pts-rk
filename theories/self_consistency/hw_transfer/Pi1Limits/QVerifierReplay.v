(** Interpret the finite predecessor derivation in every EA model. The last
    step of its actual derivation can be replayed wherever the table cites
    the fixed header. Thus each cell of even a nonstandard source table has
    a genuine target inference, with premises in the header or earlier cells. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticSemantics HSetSemantics
 EARelationalSemantics EARelationalModelLaws EAInterpretation EANativeCodingSyntax
 EAAckermannNumerals EANativeFiniteSemantics.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierSplice
 QVerifierMatrix QVerifierReadback QVerifierTransfer.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma numeral_wf n : term_wf TEA (numeral n)=true.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma numeral_value rho n : term_denote rho (numeral n)=N.of_nat n.
Proof. induction n;[reflexivity|cbn [numeral succ term_denote arithmetic_fn1];now rewrite IHn,Nat2N.inj_succ]. Qed.
Lemma code_wf p : term_wf TEA (code p)=true.
Proof. induction p;cbn [code QVerifierMatrix.pairing succ add mul term_wf];
 rewrite ?IHp,?IHp1,?IHp2,?numeral_wf;reflexivity. Qed.
Lemma code_value rho p : term_denote rho (code p)=number rho p.
Proof.
 induction p;cbn [code number QVerifierMatrix.pairing add mul succ term_denote arithmetic_fn1 arithmetic_fn2];
 rewrite ?IHp,?IHp1,?IHp2,?numeral_value;try reflexivity.
 unfold QVerifierPrefix.pairing;lia.
Qed.
Section Replay.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.
Definition named (n:N) (x:er_carrier M):=eaa_index_value M (N.to_nat n) x.
Definition contains (history:list N) (x:er_carrier M):=exists n,In n history /\ named n x.
Definition certified_cell prior n:=forall x,named n x -> legal M target (contains prior) x.

Lemma names args:exists rho,enfs_values M rho (fun i=>nth i args 0%N).
Proof.
 induction args as [|a args [rho names]].
 - destruct(er_zero_total M A) as [z hz];exists(fun _=>z);intros [|i];exact hz.
 - destruct(eaa_index_value_total M hm (N.to_nat a)) as [x hx].
   exists(er_extend M x rho);intros [|i];[exact hx|apply names].
Qed.
Lemma pattern_denotes rho nu p x (values:enfs_values M rho nu):
 er_term_denote M rho (code p) x <-> named (number nu p) x.
Proof. rewrite <-code_value;apply(enfs_term_denote M hm);[exact values|apply code_wf]. Qed.
Lemma ground_denotes p rho x (ground:scoped_term 0 (code p)=true):
 er_term_denote M rho (code p) x <-> named (closed_number p) x.
Proof.
 destruct(er_zero_total M A) as [z hz].
 assert (same:subst_term (fun _=>zero)(code p)=code p).
 { transitivity (subst_term Var (code p));[apply(subst_term_ext_scoped 0);[intros;lia|exact ground]|apply subst_term_id]. }
 rewrite <-same at 1. rewrite(er_term_denote_subst M A rho (fun _=>z) (fun _=>zero) (code p) ltac:(intro;exact hz)).
 apply(pattern_denotes _ (fun _=>0%N));intro;exact hz.
Qed.
Lemma test_reads rho nu g (values:enfs_values M rho nu):
 testb nu g=true -> er_formula_denote M rho (guard g).
Proof.
 destruct g as [a b|a b];cbn [testb guard];intro ok.
 - change (~er_formula_denote M rho (le (code b)(code a))).
   rewrite(enfs_order M classic hm rho nu _ _ values (code_wf b)(code_wf a)),!code_value.
   apply N.ltb_lt in ok;lia.
 - apply(proj2(enfs_order M classic hm rho nu _ _ values (code_wf a)(code_wf b))).
   rewrite !code_value;now apply N.leb_le.
Qed.

Lemma executed prior l n : execute target prior l=Some n -> certified_cell prior n.
Proof.
 destruct l as [i args];unfold execute.
 set(nu:=fun j=>nth j args 0%N).
 destruct(nth_error target i) as [r|] eqn:idx;[|discriminate].
 destruct (_ && _ && _) eqn:gate;[|discriminate]. intro finished;inversion finished;subst n.
 apply andb_true_iff in gate as [one pre];apply andb_true_iff in one as [_ checks].
 intros x hx;destruct(names args) as [rho values];exists r,rho.
 split;[apply nth_error_In in idx;exact idx|]. split.
 - intros g inside;apply(test_reads rho nu g values),(proj1(forallb_forall _ _)checks g inside).
 - split;[|exact(proj2(pattern_denotes rho nu _ x values)hx)].
   intros p member. apply(proj1(forallb_forall _ _)pre p) in member.
   apply existsb_exists in member as [m [present eqn]];apply N.eqb_eq in eqn;subst m.
   destruct(eaa_index_value_total M hm (N.to_nat(number nu p))) as [v hv].
   exists v;split;[exact(proj2(pattern_denotes rho nu p v values)hv)|].
   exists(number nu p);auto.
Qed.

Inductive checked : list N -> Prop :=
 | checked_nil : checked []
 | checked_push n prior : checked prior -> certified_cell prior n -> checked (n::prior).
Lemma running prior lines out: run target prior lines=Some out -> checked prior -> checked out.
Proof.
 revert prior;induction lines as [|l ls IH];intros prior;cbn [run].
 - intros eqn ok;injection eqn as eqn;now subst out.
 - destruct(execute target prior l) as [n|] eqn:cell;[|discriminate].
   intros suffix earlier;apply(IH _ suffix),checked_push;[exact earlier|apply(executed _ _ _ cell)].
Qed.

Theorem header : exists rest,
 run target [] prefix=Some(closed_number(thm q7)::rest) /\
 checked rest /\ certified_cell rest (closed_number(thm q7)).
Proof.
 destruct(accepted_last _ _ _ _ predecessor_proof) as [rest run_ok].
 pose proof(running [] prefix _ run_ok checked_nil) as ok.
 inversion ok;subst;exists rest;auto.
Qed.

Lemma widen rules (a b:er_carrier M -> Prop) x : (forall p,a p -> b p) ->
 legal M rules a x -> legal M rules b x.
Proof.
 intros include (r & rho & member & tests & premises & head);exists r,rho;repeat split;try assumption.
 intros p hp;destruct(premises p hp) as [v [den earlier]];exists v;auto.
Qed.
Definition before c d i rest f := previous M c d i f \/ contains rest f.

Theorem from_table rho (source_ok:er_formula_denote M rho (refutes false)) :
 exists rest,run target [] prefix=Some(closed_number(thm q7)::rest) /\ checked rest /\
 (forall i,er_order M i (rho 2) -> exists f,
    beta M (rho 0)(rho 1)i f /\ legal M target (before (rho 0)(rho 1)i rest) f) /\
 (exists f,beta M (rho 0)(rho 1)(rho 2) f /\ named (closed_number contradiction) f).
Proof.
 destruct(header) as [rest [run_ok [valid replay]]];exists rest;split;[exact run_ok|].
 split;[exact valid|]. unfold refutes,trace in source_ok.
 destruct(proj1(er_and_denote M classic _ _ _)source_ok) as [last rows].
 split.
 - intros i hi. pose proof(proj1(enc_bounded_forall_denote M A rho (Var 2) _ _ (er_var_eval M A _ 2)) rows i hi) as at_i.
   destruct(line_read M classic hm source (er_extend M i rho) at_i)
    as (r & xs & f & member & arity & fits & cell & head & tests & earlier).
   exists f;split;[exact cell|]. apply in_app_iff in member as [shared|[eqr|[]]].
   + exists r,(enter M xs (er_extend M i rho));split;[apply in_or_app;left;exact shared|].
     split;[exact tests|]. split;[|exact head].
     intros p hp;destruct(earlier p hp) as [v [read old]];exists v;split;[exact read|left;exact old].
   + subst r. eapply widen;[intros v member;right;exact member|].
     exact(replay f (proj1(ground_denotes (thm q7) (enter M xs (er_extend M i rho)) f eq_refl)head)).
 - destruct(er_term_total M A rho (code contradiction)) as [f val].
   exists f;split;[|exact(proj1(ground_denotes contradiction rho f eq_refl)val)].
   exact(proj1(row_read M classic hm _ _ _ _ _ _ _ _ _
     (er_var_eval M A _ 0)(er_var_eval M A _ 1)(er_var_eval M A _ 2)val)last).
Qed.
End Replay.
Print Assumptions header.
Print Assumptions from_table.
