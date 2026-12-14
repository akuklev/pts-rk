(** Internal transport with the tower, radix, word limit, period and payload
    in one object-language witness. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import EANativeTowerSemantics EANativeFieldSemantics EASumSemantics
 EAAckermannModelCarrier EAAckermannModel EAAckermannCutModels EAAckermannInterpretation
 EAAckermannInterpretationSyntax EAInterpretation EAPredicateCut HFiniteMarginSemantics
 EAPredicateFinitePrefix FullNATInterpretation HInterpretation RelationalInterpretation SuperexponentialCut SumRelationalSemantics HRelationalSemantics EACutSumSemantics.
From Pi1Limits Require Export FiniteCostPackTower.
From Pi1Limits Require FiniteCostEA FiniteCostDiagram FiniteCostRows.
From FiniteReflection Require Inference.
From CutTransfer Require Prefix.
Open Scope nat_scope.
Unset Implicit Arguments.

Fixpoint word_term slots D:=match slots with O=>one|S i=>mul D(word_term i D) end.
Definition body g p:=
 let s:=slots_of g p in let xs:=FiniteCostDiagram.vocabulary g p in
 And(Eq(Var 0)(word_term s(Var 2)))(And(Eq(exp2(Var 4))(Var 2))
   (And(ren S(FiniteCostEA.matrix g p))(FiniteCostPackDiagram.matrix s xs))).
Definition denial g p:=Ex(Ex(Ex(Ex(Ex(body g p))))).

Lemma formed g p:formula_wf TEA(denial g p)=true /\ closed(denial g p)=true.
Proof.
 set(s:=slots_of g p);set(xs:=FiniteCostDiagram.vocabulary g p).
 destruct(FiniteCostEA.formed g p)as [small sc].
 pose proof(proj1(proj1(delta0b_correct _ _)small))as wf.
 assert(ww:term_wf TEA(word_term s(Var 2))=true /\ scoped_term 5(word_term s(Var 2))=true).
 { induction s as [|i [w k]];cbn;auto. }
 assert(sr:scoped 5(ren S(FiniteCostEA.matrix g p))=true)by(eapply scoped_ren with(n:=3);[intros;lia|exact sc]).
 pose proof(FiniteCostPackDiagram.scope s xs)as ss;change(scoped 5(FiniteCostPackDiagram.matrix s xs)=true)in ss.
 pose proof(FiniteCostPackDiagram.language s xs)as sw;change(formula_wf TEA(FiniteCostPackDiagram.matrix s xs)=true)in sw.
 change (formula_wf TEA(body g p)=true /\ scoped 5(body g p)=true).
 unfold body,And;fold s xs;cbn [scoped scoped_term formula_wf term_wf exp2];
 rewrite formula_wf_ren,wf,sw,sr,ss,(proj1 ww),(proj2 ww);reflexivity||auto.
Qed.

Lemma write M (classic:h_classical)(hm:er_model M) g p rho c D n (z:eah_carrier M D)
 width (radix:er_exponent M width D)(hz:er_zero M(eah_value M D z))
 (head:ean_field M c D(eah_value M D z)D)(trace:ent_tower_trace M c D n D)
 (auth:Inference.genuine g)(wf:formula_wf TH p=true)
 (bad:~er_formula_denote (eah_structure M c D n D D z)(fun _=>z)p):
 er_formula_denote M rho(denial g p).
Proof.
 pose(A:=er_model_algebra M hm);unfold denial.
 apply(proj2(er_ex_denote M classic _ _));exists width.
 apply(proj2(er_ex_denote M classic _ _));exists n.
 apply(proj2(er_ex_denote M classic _ _));exists D.
 apply(proj2(er_ex_denote M classic _ _));exists c.
 set(t:=er_extend M c(er_extend M D(er_extend M n(er_extend M width rho)))).
 set(s:=slots_of g p);destruct(total hm(words s(lit D)))as [L value].
 apply(proj2(er_ex_denote M classic _ _));exists L;set(r:=er_extend M L t).
 assert(word:er_term_denote M r(word_term s(Var 2))L).
 { apply(proj1(interpretation hm (fun j=>lit(r j))r ltac:(intro;apply er_eq_refl,A) _ _)).
   assert(w:interpret(fun j=>lit(r j))(word_term s(Var 2))=words s(lit D)).
   { generalize s;intro k;induction k;[reflexivity|cbn;now rewrite IHk]. }
   rewrite w;exact value. }
 unfold body;rewrite !(er_and_denote M classic);split.
 - exact(proj2(er_eq_values M A r _ _ L L(er_var_eval M A r 0)word)(er_eq_refl M A L)).
 - split.
   + assert(power:er_term_denote M r(exp2(Var 4))D)by(exists width;split;[apply er_var_eval,A|exact radix]).
     exact(proj2(er_eq_values M A r _ _ D D power(er_var_eval M A r 2))(er_eq_refl M A D)).
   + split;[|apply(FiniteCostPackDiagram.construct M classic hm _ _ rho width n D c L)].
     rewrite er_formula_denote_ren by exact A.
     set(v:=fun i=>r(S i));change(er_formula_denote M v(FiniteCostEA.matrix g p)).
     assert(read:forall q,formula_wf TH q=true -> er_formula_denote M v(FiniteCostEA.read q) <->
        er_formula_denote (eah_structure M c D n D D z)(fun _=>z)q).
     { intros q lang;apply(eai_formula_denote M classic hm c D n D D z q lang);try(apply er_var_eval,A);intro;exact hz. }
     unfold FiniteCostEA.matrix;rewrite !(er_and_denote M classic);split.
     * exact(proj2(ent_tower_trace_denote M classic A v _ _ _ _ c D n D
          (er_var_eval M A v 0)(er_var_eval M A v 1)(er_var_eval M A v 2)(er_var_eval M A v 1))trace).
     * split;[exact(proj2(ean_field_denote M classic A v _ _ zero _ c D(eah_value M D z)D
           (er_var_eval M A v 0)(er_var_eval M A v 1)hz(er_var_eval M A v 1))head)|].
       split;[apply(proj2(read _ (FiniteCostEA.genuine_language _ auth))),FiniteCostEA.genuine;
         [exact classic|exact(eah_tower_model M classic hm c D n D D z hz head trace)|exact auth]|].
       intro yes;exact(bad(proj1(read p wf)yes)).
Qed.

Theorem transport (classic:h_classical) b margin phi (accept:pi1_pred_sentenceb phi=true):
 Provable TEA(Imp(Not(ea_superexp_translation phi))(denial(Prefix.stage b)(full_nat_translation margin phi))).
Proof.
 pose proof accept as tests;unfold pi1_pred_sentenceb in tests;repeat rewrite andb_true_iff in tests.
 destruct tests as [[wf cls] _];apply(@ea_model_semantic_completeness classic).
 - change(formula_wf TEA(ea_superexp_translation phi) && formula_wf TEA(denial(Prefix.stage b)(full_nat_translation margin phi))=true).
   rewrite ea_superexp_translation_language by exact wf;apply formed.
 - change(scoped 0(ea_superexp_translation phi) && closed(denial(Prefix.stage b)(full_nat_translation margin phi))=true).
   rewrite ea_superexp_translation_scoped by exact cls;apply formed.
 - intros M hm rho no;pose(A:=er_model_algebra M hm).
   assert(counter:~sum_rel_denote M(eas_domain M superexp_cut_template)rho phi).
   { intro yes;apply no,(proj2(eas_interpretation_denote M A superexp_cut_template phi
       (superexp_cut_formula_scoped 1(Var 0)eq_refl)wf rho)),yes. }
   destruct(hfm_accepted_decompose phi accept)as(arity & q & pos & eqn & bd & wq & sq).
   rewrite eqn in counter,cls;destruct(eapf_prefix_counterexample M classic _ _ _ _ counter)
     as [parameters [cut bad]].
   destruct(eacm_finite_cut_bound M classic hm arity parameters cut)as [x [inside below]].
   destruct(FiniteCostEA.from_tuple M classic hm margin arity q bd wq sq cls x inside parameters below bad)
      as(l & n & D & c & z & span & sn & hz & head & trace & fail).
   destruct(FiniteCostRows.radix_from_head M classic hm c D n l _ sn hz head trace)as [width radix].
   apply(write M classic hm _ _ rho c D n z width radix hz head trace (Prefix.genuine b)
      (full_nat_translation_language margin phi wf));now rewrite eqn.
Qed.
Print Assumptions formed.
Print Assumptions transport.

Lemma bounded_table s xs:bounded(FiniteCostPackDiagram.matrix s xs).
Proof.
 unfold FiniteCostPackDiagram.matrix;apply bounded_exists_bounded,bounded_exists_bounded.
 assert(cols:bounded(columns s xs)).
 { induction xs as [|p qs ih];[constructor|].
   assert(test:bounded(ren place(FiniteCostRows.test s p))).
   { apply bounded_ren;apply(proj2(proj1(delta0b_correct _ _)
       (FiniteCostRows.bounded_unpack s (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)
           p eq_refl eq_refl eq_refl eq_refl eq_refl(fun _=>eq_refl)))). }
   assert(entry:bounded(formula_of(query(Var 2)(Var 1)(Hw.EAProofSyntaxAtoms.eap_small(ModelTruth.Table.id p))(Var 0))))
     by(apply bounded_exists_bounded;constructor).
   assert(col:bounded(cell s p))by(apply bounded_forall_bounded;unfold Iff,And;repeat(first [assumption|constructor])).
   change(bounded(And(cell s p)(columns s qs)));unfold And;repeat(first [assumption|constructor]). }
 unfold And;repeat(first [assumption|constructor]).
Qed.
Theorem bounded_matrix g p:delta0b TEA(body g p)=true.
Proof.
 apply delta0b_correct;split;[exact(proj1(formed g p))|].
 assert(tab:=bounded_table(slots_of g p)(FiniteCostDiagram.vocabulary g p)).
 assert(old:bounded(ren S(FiniteCostEA.matrix g p))).
 { apply bounded_ren;exact(proj2(proj1(delta0b_correct _ _)(proj1(FiniteCostEA.formed g p)))) . }
 unfold body,And;repeat(first [assumption|constructor]).
Qed.
Print Assumptions bounded_matrix.
