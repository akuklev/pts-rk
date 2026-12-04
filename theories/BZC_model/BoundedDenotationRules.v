(** The complete positive bounded denotation operator on the original
    scope/context/valuation/annotated-term/value codes. Semantic operations,
    uniform ranks and original typing are checked bounded guards. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy CodeHierarchyBounds HierarchyBounds
  SuppliedHierarchy BoundedModelData CardinalClassification CountableDichotomy
  GlobalCodeChoice GlobalOperations BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding
  BoundedDenotationFamily BoundedDenotationLeaves BoundedSemanticOperations
  BoundedDenotationGuards BoundedScoping BoundedTyping.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationRules.
Module DG := BoundedDenotationGuards.BoundedDenotationGuards.
Import DG.
Module DC := DenotationCoding.DenotationCoding.
Module SC := BoundedScoping.BoundedScoping.
Module BT := BoundedTyping.BoundedTyping.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Abbreviation v8 := (fsucc v7).
Local Abbreviation v9 := (fsucc v8).
Local Abbreviation v10 := (fsucc v9).
Local Abbreviation v11 := (fsucc v10).
Local Abbreviation v12 := (fsucc v11).
Local Abbreviation v13 := (fsucc v12).
Local Abbreviation v14 := (fsucc v13).
Local Abbreviation v15 := (fsucc v14).
Local Abbreviation v16 := (fsucc v15).
Local Abbreviation v17 := (fsucc v16).
Local Abbreviation v18 := (fsucc v17).
Fixpoint up k {q} (i : Fin q) : Fin (k + q) :=
  match k with 0 => i |S k => fsucc (up k i) end.

Definition sortF {q} (p : Fin 14 -> Fin q) t v :=
  rename_formula (fin_match t (fin_match v (fin_match (p zslot)
    (fin_match (p tripleslot) (fin_match (p oslot)
      (fun i : Fin 0 => match i with end)))))) DL.sort_certificate.
Definition variableF {q} (p : Fin 14 -> Fin q) rho t v :=
  rename_formula (fin_match t (fin_match (p twoslot) (fin_match v (fin_match rho
    (fin_match (p hslot) (fin_match (p tailslot) (fin_match (p oslot)
      (fin_match (p lookupslot) (fin_match (p zslot)
        (fun i : Fin 0 => match i with end)))))))))) DL.variable_certificate.
Definition typingF {q} (p : Fin 14 -> Fin q) n G t T :=
  WF.typingF (p hslot) (p oslot) (p poslot) (p phslot) (p zslot) n G t T.
Definition scopedF {q} f (p : Fin 14 -> Fin q) n t :=
  TR.scopedF f (p hslot) (p oslot) (p poslot) (p phslot) (p zslot) n t.
Definition scopesF {q} (p : Fin 14 -> Fin q) n G rho t :=
  conj (scopedF SC.context_formula p n G)
    (conj (scopedF SC.valuation_formula p n rho) (scopedF SC.term_formula p n t)).
Definition nodeF {q} (H j n G rho t v : Fin q) :=
  DC.tuple_formula (List.cons n (List.cons G (List.cons rho
    (List.cons t (List.cons v nil))))) (fun i => i) H j.
Definition recursiveR {q} (H n G rho t v : Fin q) : BC.Rule q :=
  BC.some H (BC.both (BC.guard (nodeF (fsucc H) v0 (fsucc n) (fsucc G)
    (fsucc rho) (fsucc t) (fsucc v))) (BC.recursive v0)).
Definition familyR {q} (H A b n G rho t : Fin q) : BC.Rule q :=
  BW.rename_rule (fin_match H (fin_match A (fin_match b (fin_match n
    (fin_match G (fin_match rho (fin_match t (fun i : Fin 0 => match i with end)))))))) BF.family_rule.

Lemma sort_instance {q} H s (r : Fin q -> Ens) p t v : model_parameters H s r p ->
  (holds (sortF p t v) r <-> holds DL.sort_certificate (DL.sort_env (r t) (r v))).
Proof.
  intro EP; unfold sortF; rewrite holds_rename; apply holds_extensional; intro i.
  do 5 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; apply EQ_refl |]); dependent elimination i.
Qed.
Lemma variable_instance {q} H s (r : Fin q -> Ens) p rho t v : model_parameters H s r p ->
  (holds (variableF p rho t v) r <->
    holds DL.variable_certificate (DL.variable_env H (r t) (r rho) (r v))).
Proof.
  intro EP; unfold variableF; rewrite holds_rename; apply holds_extensional; intro i.
  do 9 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; apply EQ_refl |]); dependent elimination i.
Qed.
Lemma typing_instance {q} H s (r : Fin q -> Ens) p n G t T : model_parameters H s r p ->
  (holds (typingF p n G t T) r <-> holds BT.typing_formula (BT.formula_env H (r n) (r G) (r t) (r T))).
Proof.
  intro EP; unfold typingF; rewrite WF.typing_instance; apply holds_extensional; intro i.
  do 9 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; apply EQ_refl |]); dependent elimination i.
Qed.
Lemma scoped_instance {q} f H s (r : Fin q -> Ens) p n t : model_parameters H s r p ->
  (holds (scopedF f p n t) r <-> holds f (SC.formula_env H (r n) (r t))).
Proof.
  intro EP; unfold scopedF; rewrite TR.scoped_instance; apply holds_extensional; intro i.
  do 7 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; apply EQ_refl |]); dependent elimination i.
Qed.
Lemma family_instance {q} (r : Fin q -> Ens) H A b n G rho t R :
  BC.rule_holds (familyR H A b n G rho t) r R <->
  BC.rule_holds BF.family_rule (BF.family_env (r H) (r A) (r b) (r n) (r G) (r rho) (r t)) R.
Proof.
  unfold familyR; rewrite BW.rename_rule_correct; apply BC.rule_extensional; [|apply EQ_refl]; intro i.
  do 7 (dependent elimination i as [fzero |fsucc i]; [apply EQ_refl |]); dependent elimination i.
Qed.

Section NodeCorrectness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma node_formula_correct {q} (r : Fin q -> Ens) h j n G rho t v :
  EQ (r h) H -> IN (r n) H -> IN (r G) H -> IN (r rho) H -> IN (r t) H -> IN (r v) H ->
  (holds (nodeF h j n G rho t v) r <-> EQ (r j) (BF.node (r n) (r G) (r rho) (r t) (r v))).
Proof.
  intros EH Hn HG Hr Ht Hv; apply (DC.tuple_formula_correct W H HW HO HH); [exact EH |].
  intros i Hi; cbn in Hi; destruct Hi as [<-|[<-|[<-|[<-|[<-|[]]]]]]; assumption.
Qed.
Lemma recursive_correct {q} (r : Fin q -> Ens) h n G rho t v R :
  EQ (r h) H -> IN (r n) H -> IN (r G) H -> IN (r rho) H -> IN (r t) H -> IN (r v) H ->
  (BC.rule_holds (recursiveR h n G rho t v) r R <->
    IN (BF.node (r n) (r G) (r rho) (r t) (r v)) R).
Proof.
  intros EH Hn HG Hr Ht Hv; unfold recursiveR; cbn [BC.rule_holds].
  assert (E : forall j,
    holds (nodeF (fsucc h) v0 (fsucc n) (fsucc G) (fsucc rho) (fsucc t) (fsucc v))
      (fin_match j r) <-> EQ j (BF.node (r n) (r G) (r rho) (r t) (r v))).
  { intro j; exact (node_formula_correct (fin_match j r) (fsucc h) v0 (fsucc n)
      (fsucc G) (fsucc rho) (fsucc t) (fsucc v) EH Hn HG Hr Ht Hv). }
  setoid_rewrite E; cbn [fin_match eq_rect]; split.
  - intros [j [_ [Ej Hj]]]; eapply IN_sound_left; eassumption.
  - intro HX; exists (BF.node (r n) (r G) (r rho) (r t) (r v)); split.
    + eapply IN_sound_right; [apply EQ_sym; exact EH |].
      apply (BF.node_bound W H HW HO HH); assumption.
    + split; [apply EQ_refl |exact HX].
Qed.
End NodeCorrectness.

(** Each witness bound is independent of the evolving relation. *)
Definition product_case {q} (p : Fin 14 -> Fin q) n G rho t v : BC.Rule q :=
  BC.some (p hslot) (BC.some (up 1 (p hslot)) (BC.some (up 2 (p hslot))
    (BC.some (up 3 (p hslot)) (BC.some (up 4 (p fslot))
      (BC.some (up 5 (p oslot)) (BC.some (up 6 (p hslot))
        (BC.both (BC.guard (conj (BW.binaryF 1 (up 7 t) v6 v5)
          (conj (singletonF v1 (up 7 n)) (conj (coupleF v0 (up 7 G) v6)
            (DG.productF (fun i => up 7 (p i)) v4 v2 v3 (up 7 v))))))
          (BC.both (recursiveR (up 7 (p hslot)) (up 7 n) (up 7 G) (up 7 rho) v6 v4)
            (familyR (up 7 (p hslot)) v3 v2 v1 v0 (up 7 rho) v5))))))))).

(** Witnesses: annotation A, body t, type B, domain value a, decoded domain,
    family graph, body graph, successor scope, extended context. *)
Definition lambda_case {q} (p : Fin 14 -> Fin q) n G rho t v : BC.Rule q :=
  BC.some (p hslot) (BC.some (up 1 (p hslot)) (BC.some (up 2 (p hslot))
    (BC.some (up 3 (p hslot)) (BC.some (up 4 (p hslot))
      (BC.some (up 5 (p fslot)) (BC.some (up 6 (p fslot))
        (BC.some (up 7 (p oslot)) (BC.some (up 8 (p hslot))
          (BC.both (BC.guard (conj (BW.binaryF 3 (up 9 t) v8 v7)
            (conj (singletonF v1 (up 9 n)) (conj (coupleF v0 (up 9 G) v8)
              (conj (typingF (fun i => up 9 (p i)) v1 v0 v7 v6)
                (DG.lambdaF (fun i => up 9 (p i)) v5 v3 v4 v2 (up 9 v)))))))
            (BC.both (recursiveR (up 9 (p hslot)) (up 9 n) (up 9 G) (up 9 rho) v8 v5)
              (BC.both (familyR (up 9 (p hslot)) v4 v3 v1 v0 (up 9 rho) v6)
                (familyR (up 9 (p hslot)) v4 v2 v1 v0 (up 9 rho) v7)))))))))))).

(** Witnesses: function, argument, annotation A, codomain B, product type,
    domain value, decoded domain, family graph, function value, argument value,
    successor scope, extended context. *)
Definition application_case {q} (p : Fin 14 -> Fin q) n G rho t v : BC.Rule q :=
  BC.some (p hslot) (BC.some (up 1 (p hslot)) (BC.some (up 2 (p hslot))
    (BC.some (up 3 (p hslot)) (BC.some (up 4 (p hslot)) (BC.some (up 5 (p hslot))
      (BC.some (up 6 (p hslot)) (BC.some (up 7 (p fslot))
        (BC.some (up 8 (p hslot)) (BC.some (up 9 (p hslot))
          (BC.some (up 10 (p oslot)) (BC.some (up 11 (p hslot))
            (BC.both (BC.guard (conj (BW.binaryF 4 (up 12 t) v11 v10)
              (conj (BW.binaryF 1 v7 v9 v8) (conj (singletonF v1 (up 12 n))
                (conj (coupleF v0 (up 12 G) v9)
                  (conj (typingF (fun i => up 12 (p i)) (up 12 n) (up 12 G) v11 v7)
                    (DG.applicationF (fun i => up 12 (p i)) v6 v4 v5 v3 v2 (up 12 v))))))))
              (BC.both (recursiveR (up 12 (p hslot)) (up 12 n) (up 12 G) (up 12 rho) v9 v6)
                (BC.both (familyR (up 12 (p hslot)) v5 v4 v1 v0 (up 12 rho) v8)
                  (BC.both (recursiveR (up 12 (p hslot)) (up 12 n) (up 12 G) (up 12 rho) v11 v3)
                    (recursiveR (up 12 (p hslot)) (up 12 n) (up 12 G) (up 12 rho) v10 v2)))))))))))))))).

Definition cases {q} (p : Fin 14 -> Fin q) n G rho t v : BC.Rule q :=
  BC.both (BC.guard (scopesF p n G rho t))
    (BC.either (BC.guard (sortF p t v)) (BC.either (BC.guard (variableF p rho t v))
      (BC.either (product_case p n G rho t v)
        (BC.either (lambda_case p n G rho t v) (application_case p n G rho t v))))).
Definition cases_env H s n G rho t v :=
  fin_match v (fin_match t (fin_match rho (fin_match G (fin_match n (parameters H s))))).
Definition rule : BC.Rule 15 :=
  BC.some (up 1 oslot) (BC.some (up 2 hslot) (BC.some (up 3 hslot)
    (BC.some (up 4 hslot) (BC.some (up 5 hslot)
      (BC.both (BC.guard (nodeF (up 6 hslot) v5 v4 v3 v2 v1 v0))
        (cases (fun i => up 6 i) v4 v3 v2 v1 v0)))))).
Definition relation H s := BC.least H rule (parameters H s).

Definition family H R A b n G rho t := forall x, IN x A ->
  exists y, IN y H /\ EQ y (apply_set b x) /\ IN (BF.node n G (Couple x rho) t y) R.
Definition product_step H s R n G rho t v :=
  exists A, IN A H /\ exists B, IN B H /\ exists a, IN a H /\
  exists D, IN D H /\ exists b, IN b (global_graph_bound H) /\
  exists ns, IN ns omega_codes /\ exists E, IN E H /\
    (EQ t (BW.node (numeral 1) A B) /\ EQ ns (Sing n) /\ EQ E (Couple G A) /\
      (bounded_family H a b D /\ EQ v (semantic_product H s a (apply_set b)))) /\
    IN (BF.node n G rho A a) R /\ family H R D b ns E rho B.
Definition lambda_step H s R n G rho t v :=
  exists A, IN A H /\ exists body, IN body H /\ exists B, IN B H /\
  exists a, IN a H /\ exists D, IN D H /\ exists b, IN b (global_graph_bound H) /\
  exists g, IN g (global_graph_bound H) /\ exists ns, IN ns omega_codes /\ exists E, IN E H /\
    (EQ t (BW.node (numeral 3) A body) /\ EQ ns (Sing n) /\ EQ E (Couple G A) /\
      holds BT.typing_formula (BT.formula_env H ns E body B) /\
      (bounded_family H a b D /\ IN g (global_graph_bound H) /\
        (forall x, IN x D -> IN (apply_set g x) H) /\
        EQ v (semantic_lambda H s a (apply_set b) (apply_set g)))) /\
    IN (BF.node n G rho A a) R /\ family H R D b ns E rho B /\ family H R D g ns E rho body.
Definition application_step H s R n G rho t v :=
  exists f, IN f H /\ exists x, IN x H /\ exists A, IN A H /\ exists B, IN B H /\
  exists P, IN P H /\ exists a, IN a H /\ exists D, IN D H /\
  exists b, IN b (global_graph_bound H) /\ exists u, IN u H /\ exists y, IN y H /\
  exists ns, IN ns omega_codes /\ exists E, IN E H /\
    (EQ t (BW.node (numeral 4) f x) /\ EQ P (BW.node (numeral 1) A B) /\
      EQ ns (Sing n) /\ EQ E (Couple G A) /\
      holds BT.typing_formula (BT.formula_env H n G f P) /\
      (bounded_family H a b D /\ EQ v (semantic_application H s a (apply_set b) u y))) /\
    IN (BF.node n G rho A a) R /\ family H R D b ns E rho B /\
    IN (BF.node n G rho f u) R /\ IN (BF.node n G rho x y) R.
Definition scoped_inputs H n G rho t :=
  holds SC.context_formula (SC.formula_env H n G) /\
  holds SC.valuation_formula (SC.formula_env H n rho) /\
  holds SC.term_formula (SC.formula_env H n t).
Definition step_cases H s R n G rho t v := scoped_inputs H n G rho t /\
  (holds DL.sort_certificate (DL.sort_env t v) \/
   holds DL.variable_certificate (DL.variable_env H t rho v) \/
   product_step H s R n G rho t v \/ lambda_step H s R n G rho t v \/
   application_step H s R n G rho t v).
Definition step_condition H s R j := exists n, IN n omega_codes /\
  exists G, IN G H /\ exists rho, IN rho H /\ exists t, IN t H /\ exists v, IN v H /\
    EQ j (BF.node n G rho t v) /\ step_cases H s R n G rho t v.

Lemma scopes_instance {q} H s (r : Fin q -> Ens) p n G rho t :
  model_parameters H s r p ->
  (holds (scopesF p n G rho t) r <-> scoped_inputs H (r n) (r G) (r rho) (r t)).
Proof.
  intro EP; unfold scopesF; cbn [holds].
  rewrite (scoped_instance SC.context_formula H s r p n G EP),
    (scoped_instance SC.valuation_formula H s r p n rho EP),
    (scoped_instance SC.term_formula H s r p n t EP); reflexivity.
Qed.

Lemma bounded_exists_congr A (P Q : Ens -> Prop) :
  (forall x, IN x A -> (P x <-> Q x)) ->
  ((exists x, IN x A /\ P x) <-> exists x, IN x A /\ Q x).
Proof.
  intro E; split; intros [x [Hx HP]]; exists x; split; [exact Hx |apply E; assumption |
    exact Hx |apply E; assumption].
Qed.
Lemma guarded_iff (P Q R : Prop) : (P -> (Q <-> R)) -> ((P /\ Q) <-> (P /\ R)).
Proof. intros E; split; intros [HP HX]; split; [exact HP |apply E; assumption |exact HP |apply E; assumption]. Qed.

Section CaseCorrectness.
Local Opaque DG.productF DG.lambdaF DG.applicationF typingF scopesF sortF variableF recursiveR familyR.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Hypothesis HS : selects_global_witnesses H s.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.

Lemma family_domain_bound a b D : bounded_family H a b D -> INC D H.
Proof.
  intros [Hb [m [k [Ha [ED HF]]]]] x Hx.
  apply (envelope_transitive W H HW HH (decode a) (envelope_decode W H m a HO HH Ha)).
  eapply IN_sound_right; [exact ED |exact Hx].
Qed.

Theorem product_case_correct {q} (r : Fin q -> Ens) p n G rho t v R :
  model_parameters H s r p -> IN (r n) H -> IN (r G) H -> IN (r rho) H ->
  (BC.rule_holds (product_case p n G rho t v) r R <-> product_step H s R (r n) (r G) (r rho) (r t) (r v)).
Proof.
  intros EP Hn HG Hr; unfold product_case, product_step; cbn [BC.rule_holds up fin_match eq_rect].
  rewrite !EP; cbn [parameters hslot fslot oslot fin_match eq_rect].
  apply bounded_exists_congr; intros A HA; apply bounded_exists_congr; intros B HB.
  apply bounded_exists_congr; intros a Ha; apply bounded_exists_congr; intros D HD.
  apply bounded_exists_congr; intros b Hb; apply bounded_exists_congr; intros ns Hns.
  apply bounded_exists_congr; intros E HE.
  set (er := fin_match E (fin_match ns (fin_match b (fin_match D
    (fin_match a (fin_match B (fin_match A r))))))).
  assert (EP' : model_parameters H s er (fun i => up 7 (p i))) by (intro i; exact (EP i)).
  cbn [holds]; rewrite BW.binary_formula_correct, singleton_correct, couple_correct.
  pose proof (DG.product_formula_correct W H s HW HO HH HS classical_logic comparison gap choice
    er (fun i => up 7 (p i)) v4 v2 v3 (up 7 v) EP') as EOp.
  cbv [er up] in EOp; rewrite EOp.
  assert (EH : EQ (er (up 7 (p hslot))) H).
  { change (EQ (r (p hslot)) H); rewrite EP; apply EQ_refl. }
  pose proof (recursive_correct W H HW HO HH er (up 7 (p hslot)) (up 7 n) (up 7 G)
    (up 7 rho) v6 v4 R EH Hn HG Hr HA Ha) as ERec.
  cbv [er up] in ERec; rewrite ERec, family_instance.
  cbv [er up fin_match eq_rect]; apply guarded_iff; intro HC.
  destruct HC as [Et [Es [EE [HF Ev]]]].
  rewrite EP.
  rewrite (BF.family_rule_correct W H HW HO HH D b ns E (r rho) B R
    (family_domain_bound a b D HF) Hb (omega_subset_envelope W H HO HH ns Hns) HE Hr HB).
  reflexivity.
Qed.
Theorem lambda_case_correct {q} (r : Fin q -> Ens) p n G rho t v R :
  model_parameters H s r p -> IN (r n) H -> IN (r G) H -> IN (r rho) H ->
  (BC.rule_holds (lambda_case p n G rho t v) r R <-> lambda_step H s R (r n) (r G) (r rho) (r t) (r v)).
Proof.
  intros EP Hn HG Hr; unfold lambda_case, lambda_step; cbn [BC.rule_holds up fin_match eq_rect].
  rewrite !EP; cbn [parameters hslot fslot oslot fin_match eq_rect].
  apply bounded_exists_congr; intros A HA; apply bounded_exists_congr; intros body Hbody.
  apply bounded_exists_congr; intros B HB; apply bounded_exists_congr; intros a Ha.
  apply bounded_exists_congr; intros D HD; apply bounded_exists_congr; intros b Hb.
  apply bounded_exists_congr; intros g Hg; apply bounded_exists_congr; intros ns Hns.
  apply bounded_exists_congr; intros E HE.
  set (er := fin_match E (fin_match ns (fin_match g (fin_match b (fin_match D
    (fin_match a (fin_match B (fin_match body (fin_match A r))))))))).
  assert (EP' : model_parameters H s er (fun i => up 9 (p i))) by (intro i; exact (EP i)).
  cbn [holds]; rewrite BW.binary_formula_correct, singleton_correct, couple_correct.
  pose proof (typing_instance H s er (fun i => up 9 (p i)) v1 v0 v7 v6 EP') as ET.
  pose proof (DG.lambda_formula_correct W H s HW HO HH HS classical_logic comparison gap choice
    er (fun i => up 9 (p i)) v5 v3 v4 v2 (up 9 v) EP') as EOp.
  cbv [er up] in ET, EOp; rewrite ET, EOp.
  assert (EH : EQ (er (up 9 (p hslot))) H).
  { change (EQ (r (p hslot)) H); rewrite EP; apply EQ_refl. }
  pose proof (recursive_correct W H HW HO HH er (up 9 (p hslot)) (up 9 n) (up 9 G)
    (up 9 rho) v8 v5 R EH Hn HG Hr HA Ha) as ERec.
  cbv [er up] in ERec; rewrite ERec, !family_instance.
  cbv [er up fin_match eq_rect]; apply guarded_iff; intro HC.
  destruct HC as [Et [Es [EE [HT [HF [HGb [HV Ev]]]]]]].
  rewrite !EP.
  rewrite (BF.family_rule_correct W H HW HO HH D b ns E (r rho) B R
    (family_domain_bound a b D HF) Hb (omega_subset_envelope W H HO HH ns Hns) HE Hr HB).
  rewrite (BF.family_rule_correct W H HW HO HH D g ns E (r rho) body R
    (family_domain_bound a b D HF) Hg (omega_subset_envelope W H HO HH ns Hns) HE Hr Hbody).
  reflexivity.
Qed.

Theorem application_case_correct {q} (r : Fin q -> Ens) p n G rho t v R :
  model_parameters H s r p -> IN (r n) H -> IN (r G) H -> IN (r rho) H ->
  (BC.rule_holds (application_case p n G rho t v) r R <-> application_step H s R (r n) (r G) (r rho) (r t) (r v)).
Proof.
  intros EP Hn HG Hr; unfold application_case, application_step; cbn [BC.rule_holds up fin_match eq_rect].
  rewrite !EP; cbn [parameters hslot fslot oslot fin_match eq_rect].
  apply bounded_exists_congr; intros f Hf; apply bounded_exists_congr; intros x Hx.
  apply bounded_exists_congr; intros A HA; apply bounded_exists_congr; intros B HB.
  apply bounded_exists_congr; intros P HP; apply bounded_exists_congr; intros a Ha.
  apply bounded_exists_congr; intros D HD; apply bounded_exists_congr; intros b Hb.
  apply bounded_exists_congr; intros u Hu; apply bounded_exists_congr; intros y Hy.
  apply bounded_exists_congr; intros ns Hns; apply bounded_exists_congr; intros E HE.
  set (er := fin_match E (fin_match ns (fin_match y (fin_match u (fin_match b
    (fin_match D (fin_match a (fin_match P (fin_match B (fin_match A
      (fin_match x (fin_match f r)))))))))))).
  assert (EP' : model_parameters H s er (fun i => up 12 (p i))) by (intro i; exact (EP i)).
  cbn [holds]; rewrite !BW.binary_formula_correct, singleton_correct, couple_correct.
  pose proof (typing_instance H s er (fun i => up 12 (p i)) (up 12 n) (up 12 G) v11 v7 EP') as ET.
  pose proof (DG.application_formula_correct W H s HW HO HH HS classical_logic comparison gap choice
    er (fun i => up 12 (p i)) v6 v4 v5 v3 v2 (up 12 v) EP') as EOp.
  cbv [er up] in ET, EOp; rewrite ET, EOp.
  assert (EH : EQ (er (up 12 (p hslot))) H).
  { change (EQ (r (p hslot)) H); rewrite EP; apply EQ_refl. }
  pose proof (recursive_correct W H HW HO HH er (up 12 (p hslot)) (up 12 n) (up 12 G)
    (up 12 rho) v9 v6 R EH Hn HG Hr HA Ha) as ERA.
  pose proof (recursive_correct W H HW HO HH er (up 12 (p hslot)) (up 12 n) (up 12 G)
    (up 12 rho) v11 v3 R EH Hn HG Hr Hf Hu) as ERf.
  pose proof (recursive_correct W H HW HO HH er (up 12 (p hslot)) (up 12 n) (up 12 G)
    (up 12 rho) v10 v2 R EH Hn HG Hr Hx Hy) as ERx.
  cbv [er up] in ERA, ERf, ERx; rewrite ERA, ERf, ERx, family_instance.
  cbv [er up fin_match eq_rect]; apply guarded_iff; intro HC.
  destruct HC as [Et [EPi [Es [EE [HT [HF Ev]]]]]].
  rewrite EP.
  rewrite (BF.family_rule_correct W H HW HO HH D b ns E (r rho) B R
    (family_domain_bound a b D HF) Hb (omega_subset_envelope W H HO HH ns Hns) HE Hr HB).
  reflexivity.
Qed.

Theorem cases_correct {q} (r : Fin q -> Ens) p n G rho t v R :
  model_parameters H s r p -> IN (r n) H -> IN (r G) H -> IN (r rho) H ->
  (BC.rule_holds (cases p n G rho t v) r R <-> step_cases H s R (r n) (r G) (r rho) (r t) (r v)).
Proof.
  intros EP Hn HG Hr; unfold cases; cbn [BC.rule_holds].
  rewrite (scopes_instance H s r p n G rho t EP), (sort_instance H s r p t v EP),
    (variable_instance H s r p rho t v EP),
    (product_case_correct r p n G rho t v R EP Hn HG Hr),
    (lambda_case_correct r p n G rho t v R EP Hn HG Hr),
    (application_case_correct r p n G rho t v R EP Hn HG Hr); reflexivity.
Qed.

Theorem step_correct R j : BC.step rule (parameters H s) R j <-> step_condition H s R j.
Proof.
  unfold BC.step, rule, step_condition; cbn [BC.rule_holds up hslot oslot parameters fin_match eq_rect].
  apply bounded_exists_congr; intros n Hn; apply bounded_exists_congr; intros G HG.
  apply bounded_exists_congr; intros rho Hr; apply bounded_exists_congr; intros t Ht.
  apply bounded_exists_congr; intros v Hv.
  set (er := fin_match v (fin_match t (fin_match rho (fin_match G
    (fin_match n (fin_match j (parameters H s))))))).
  assert (HnH : IN n H) by exact (omega_subset_envelope W H HO HH n Hn).
  assert (EP : model_parameters H s er (fun i => up 6 i)) by (intro i; reflexivity).
  pose proof (node_formula_correct W H HW HO HH er (up 6 hslot) v5 v4 v3 v2 v1 v0
    (EQ_refl _) HnH HG Hr Ht Hv) as EN.
  pose proof (cases_correct er (fun i => up 6 i) v4 v3 v2 v1 v0 R EP HnH HG Hr) as EC.
  cbv [er up hslot oslot parameters fin_match eq_rect] in EN, EC.
  rewrite EN, EC; reflexivity.
Qed.

Theorem relation_unfold j : IN j (relation H s) <->
  IN j H /\ step_condition H s (relation H s) j.
Proof. unfold relation at 1; rewrite BW.least_unfold, step_correct; reflexivity. Qed.

Theorem original_cases_correct {n} (G : Ctx nat n) (rho : Fin n -> Ens) (t : Term nat n) v R :
  (forall i, IN (rho i) H) ->
  (BC.rule_holds (cases (fun i => up 5 i) v4 v3 v2 v1 v0)
    (cases_env H s (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v) R <->
    (exists k, t = 𝓤 k /\ EQ v (repr (sort k))) \/
    (exists i, t = var i /\ EQ v (rho i)) \/
    product_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v \/
    lambda_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v \/
    application_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v).
Proof.
  intro Hr.
  set (r := cases_env H s (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v).
  assert (EP : model_parameters H s r (fun i => up 5 i)) by (intro i; reflexivity).
  rewrite (cases_correct r (fun i => up 5 i) v4 v3 v2 v1 v0 R EP
    (DC.numeral_bound W H HO HH n) (DC.context_code_bound W H HW HO HH G)
    (DC.valuation_code_bound W H HW HO HH rho Hr)).
  cbv [r cases_env fin_match eq_rect].
  assert (HC : scoped_inputs H (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t)).
  { split.
    - apply (SC.original_context_formula_correct W H HW HO HH); exists G; apply EQ_refl.
    - split.
      + apply (SC.original_valuation_formula_correct W H HW HO HH); exists rho; split;
          [exact Hr |apply EQ_refl].
      + apply (SC.original_term_formula_correct W H HW HO HH); exists t; apply EQ_refl. }
  unfold step_cases; rewrite DL.sort_leaf_correct, (DL.variable_leaf_correct W H HW HO HH t rho v Hr).
  tauto.
Qed.
End CaseCorrectness.

(** The relation is defined by a certified positive least closure, not by
    assuming a set of native denotation derivations. *)
Theorem relation_closed H s : BC.closed H rule (parameters H s) (relation H s).
Proof. exact (BC.least_closed H rule (parameters H s)). Qed.
Theorem relation_minimal H s R : INC R H -> BC.closed H rule (parameters H s) R -> INC (relation H s) R.
Proof. exact (BC.least_minimal H rule (parameters H s) R). Qed.
Definition relation_certificate : Formula 16 :=
  BW.least_setF rule (fun i => up 2 i) (up 2 hslot) (up 2 phslot) v0.
Definition judgment_formula : Formula 15 :=
  ex (up 1 phslot) (conj relation_certificate (member v1 v0)).
Definition judgment_env H s j := fin_match j (parameters H s).
Lemma relation_certificate_correct H s j D :
  holds relation_certificate (fin_match D (judgment_env H s j)) <-> EQ D (relation H s).
Proof.
  exact (BW.least_set_correct_params rule (fun i => up 2 i) (up 2 hslot) (up 2 phslot) v0
    (fin_match D (judgment_env H s j)) (parameters H s) (EQ_refl _) (fun i => EQ_refl _)).
Qed.
Theorem judgment_formula_correct H s j :
  holds judgment_formula (judgment_env H s j) <-> IN j (relation H s).
Proof.
  unfold judgment_formula; cbn [holds]; split.
  - intros (D & HD & EC & HX); apply relation_certificate_correct in EC.
    eapply IN_sound_right; [exact EC |exact HX].
  - intro HX; exists (relation H s); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply relation_certificate_correct, EQ_refl |exact HX].
Qed.
Theorem denotation_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 16 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions product_case_correct.
Print Assumptions lambda_case_correct.
Print Assumptions application_case_correct.
Print Assumptions cases_correct.
Print Assumptions step_correct.
Print Assumptions relation_unfold.
Print Assumptions original_cases_correct.
Print Assumptions relation_closed.
Print Assumptions relation_minimal.
Print Assumptions judgment_formula_correct.
Print Assumptions denotation_candidate_exists_in_BZC.

End BoundedDenotationRules.
