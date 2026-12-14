(** Henkin binary predicates with bounded EA definitions and arbitrary
    parameters. Free slots zero and one are the index and value. *)
From Hw Require Import Theories Syntax TraceFormulas EARelationalSemantics
 EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers EANativeInduction.
Unset Implicit Arguments.

Definition allowed M (P:er_carrier M->er_carrier M->Prop) :=
 exists p rho, delta0b TEA p=true /\ forall i t,
 er_formula_denote M (er_extend M i (er_extend M t rho)) p <-> P i t.
Definition pow M a b := forall P:er_carrier M->er_carrier M->Prop,
 allowed M P ->
 (forall z o,er_zero M z -> er_successor M z o -> P z o) ->
 (forall i t j u,P i t -> er_successor M i j -> er_addition M t t u -> P j u) ->
 P a b.

(** Substituting [exp2 (Var 0)] consumes the value slot and keeps all
    parameters in their original order. *)
Definition along i := match i with 0=>Var 0 | 1=>exp2(Var 0) | S(S j)=>Var(S j) end.
Section Model.
Variable M:ea_rel_structure.
Variable HM:er_model M.
Let A:=er_model_algebra M HM.

Lemma formula_along p rho i t (value:er_exponent M i t):
 er_formula_denote M(er_extend M i rho)(subst along p) <->
 er_formula_denote M(er_extend M i(er_extend M t rho))p.
Proof.
 apply(er_formula_denote_subst M A);intros [|[|j]].
 - apply er_eq_refl,A.
 - exact(er_fn1_eval M _ 1 (Var 0) i t (er_eq_refl M A i) value).
 - apply er_eq_refl,A.
Qed.
Lemma bounded_along p (bd:delta0b TEA p=true):delta0b TEA(subst along p)=true.
Proof.
 apply delta0b_correct in bd as [wf bounds];apply delta0b_correct;split.
 - apply formula_wf_subst;[intros [|[|j]];reflexivity|exact wf].
 - apply bounded_subst,bounds.
Qed.
Lemma exponent_allowed : allowed M (er_exponent M).
Proof.
 exists(Eq(exp2(Var 0))(Var 1)),(fun _=>er_default M);split;[reflexivity|].
 intros i t;pose(rho:=er_extend M i(er_extend M t(fun _=>er_default M))).
 fold rho;destruct(er_unary_total M A 1 i)as [y exp].
 rewrite(er_eq_values M A rho (exp2(Var 0))(Var 1)y t
   (er_fn1_eval M rho 1 (Var 0)i y(er_var_eval M A rho 0)exp)(er_var_eval M A rho 1)).
 split;[intro eq;exact(er_unary_output M A 1 i y t eq exp)|intro h;exact(er_unary_unique M A 1 i y t exp h)].
Qed.
Lemma exp_zero z o (zero_row:er_zero M z): er_exponent M z o <-> er_successor M z o.
Proof.
 pose(rho:=fun _:nat=>z).
 destruct(er_unary_total M A 1 z)as[e hit];destruct(er_unary_total M A 0 z)as[s step].
 pose proof(proj1(er_eq_values M A rho (exp2 zero)(succ zero)e s
    (er_fn1_eval M rho 1 zero z e zero_row hit)(er_fn1_eval M rho 0 zero z s zero_row step))
    (er_model_base M HM 7 _ eq_refl rho))as eq.
 split;intro h.
 - apply(er_unary_output M A 0 z s o);[eapply er_eq_trans;[exact A|apply er_eq_sym;[exact A|exact eq]|exact(er_unary_unique M A 1 z e o hit h)]|exact step].
 - apply(er_unary_output M A 1 z e o);[eapply er_eq_trans;[exact A|exact eq|exact(er_unary_unique M A 0 z s o step h)]|exact hit].
Qed.
Lemma exp_step i t j u (step:er_successor M i j)(value:er_exponent M i t):
 er_exponent M j u <-> er_addition M t t u.
Proof.
 pose(rho:=fun _:nat=>i).
 destruct(er_unary_total M A 1 j)as[e hit];destruct(er_binary_total M A 0 t t)as[s sum].
 pose proof(er_fn1_eval M rho 1 (Var 0)i t(er_var_eval M A rho 0)value)as et.
 pose proof(proj1(er_eq_values M A rho (exp2(succ(Var 0)))(add(exp2(Var 0))(exp2(Var 0)))e s
    (er_fn1_eval M rho 1 (succ(Var 0))j e(er_fn1_eval M rho 0 (Var 0)i j(er_var_eval M A rho 0)step)hit)
    (er_fn2_eval M rho 0 (exp2(Var 0))(exp2(Var 0))t t s et et sum))
    (er_model_base M HM 8 _ eq_refl rho))as eq.
 split;intro h.
 - apply(er_binary_output M A 0 t t s u);[eapply er_eq_trans;[exact A|apply er_eq_sym;[exact A|exact eq]|exact(er_unary_unique M A 1 j e u hit h)]|exact sum].
 - apply(er_unary_output M A 1 j e u);[eapply er_eq_trans;[exact A|exact eq|exact(er_binary_unique M A 0 t t s u sum h)]|exact hit].
Qed.

Lemma induction p (bd:delta0b TEA p=true): er_formula_induction M p.
Proof.
 intros rho base step i;apply (er_model_induction M HM p bd rho).
 intro reject;apply reject.
 - destruct(er_zero_total M A)as[z hz];apply(proj2(er_subst0_value M A rho p zero z hz));exact(base z hz).
 - intros j prev;destruct(er_unary_total M A 0 j)as[u hu].
   apply(proj2(er_succ_subst_value M A rho p j u hu));exact(step j u hu prev).
Qed.

Theorem exp_agreement a b: pow M a b <-> er_exponent M a b.
Proof.
 split.
 - intro closure;apply(closure (er_exponent M) exponent_allowed).
   + intros z o hz ho;exact(proj2(exp_zero z o hz)ho).
   + intros i t j u ht step sum;exact(proj2(exp_step i t j u step ht)sum).
 - intros value P (p & rho & bd & represents) base step.
   assert(replay:forall i t,er_exponent M i t ->
      (er_formula_denote M (er_extend M i rho)(subst along p)<->P i t)).
   { intros i t exp;rewrite(formula_along p rho i t exp);exact(represents i t). }
   apply(proj1(replay a b value));apply(induction _ (bounded_along p bd)rho).
   + intros z hz;destruct(er_unary_total M A 1 z)as[t ht];apply(proj2(replay z t ht)).
     exact(base z t hz (proj1(exp_zero z t hz)ht)).
   + intros i j ij ih;destruct(er_unary_total M A 1 i)as[t ht];destruct(er_unary_total M A 1 j)as[u hu].
     apply(proj2(replay j u hu));exact(step i t j u (proj1(replay i t ht)ih) ij (proj1(exp_step i t j u ij ht)hu)).
Qed.
End Model.
Print Assumptions exponent_allowed.
Print Assumptions induction.
Print Assumptions exp_agreement.

(** This presentation is definitionally the value-first predicate class
    used in ClosureTower.  Renaming interchanges the first two slots. *)
Definition value_first M (P:er_carrier M->er_carrier M->Prop) :=
 exists f rho, delta0b TEA f=true /\ forall i x,
  er_formula_denote M (er_extend M x (er_extend M i rho)) f <-> P i x.

Definition swap i := match i with 0=>1 | 1=>0 | S(S j)=>S(S j) end.
Lemma bounded_swap p : delta0b TEA p=true -> delta0b TEA(ren swap p)=true.
Proof.
 intros h;apply delta0b_correct in h as [wf bd];apply delta0b_correct;split.
 - now rewrite formula_wf_ren.
 - apply bounded_ren,bd.
Qed.
Lemma read_swap M (A:er_algebra M) p rho i t :
 er_formula_denote M(er_extend M i(er_extend M t rho))(ren swap p) <->
 er_formula_denote M(er_extend M t(er_extend M i rho))p.
Proof.
 rewrite(er_formula_denote_ren M A);apply(er_formula_valuation_proper M A);
 intros [|[|j]];apply er_eq_refl,A.
Qed.
Theorem allowed_value_first M (A:er_algebra M) P : allowed M P <-> value_first M P.
Proof.
 split;intros (p & rho & bd & row);exists(ren swap p),rho;split;[now apply bounded_swap| |now apply bounded_swap|];
 intros i t;rewrite(read_swap M A);apply row.
Qed.
Theorem exp_agreement_value_first M (HM:er_model M) a b :
 (forall P:er_carrier M->er_carrier M->Prop,value_first M P ->
  (forall z o,er_zero M z -> er_successor M z o -> P z o) ->
  (forall i t j u,P i t -> er_successor M i j -> er_addition M t t u -> P j u) -> P a b)
 <-> er_exponent M a b.
Proof.
 rewrite <-(exp_agreement M HM a b);unfold pow.
 split;intros use P ok;apply use;apply(allowed_value_first M (er_model_algebra M HM));exact ok.
Qed.
Print Assumptions allowed_value_first.
Print Assumptions exp_agreement_value_first.
