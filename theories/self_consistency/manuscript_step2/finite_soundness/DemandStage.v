(** From a standard original Horn computation to its guarded fact in an
    arbitrary original EA model above a constructively selected numeral. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia Logic.ConstructiveEpsilon.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticTreeCodes ArithmeticClauseFormula ArithmeticFormulaScopes ArithmeticProgramScopes
  ArithmeticProgramTrace ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerCoverageBase
  ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticOrderDeductions
  ArithmeticTraceFiniteModel ArithmeticBoundedTraceInvariant ArithmeticHornInstanceSyntax
  ArithmeticHornClosureLaws ArithmeticFiniteLeastRelation ArithmeticOriginalModelExistence
  ArithmeticModelCarrier ArithmeticNumeralDeductions ArithmeticEquality ArithmeticLogicalDeductions.
From FiniteSoundness Require DemandNumerals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaScopes.ArithmeticFormulaScopes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.

Definition fields xs := map numeral xs.
Definition query op xs := invoke op (fields xs).
Definition trace op xs := ArithmeticProgramTrace.predicate_trace ArithmeticCheckerRules.program (query op xs).
Definition assignment w := extend w (fun _=>0).
Definition witnessed op xs w := holds (assignment w) (embed (trace op xs)).
Lemma query_value op xs v : term_value v (query op xs)=call op xs.
Proof. unfold query,fields; rewrite invoke_value,map_map; f_equal; induction xs; cbn [map]; congruence || now rewrite numeral_value,IHxs. Qed.
Lemma num_scope n : term_bound (numeral n)=0.
Proof. induction n;cbn [term_bound numeral];assumption || reflexivity. Qed.
Lemma pair_scope x y : term_bound x=0 -> term_bound y=0 -> term_bound (pair_term x y)=0.
Proof. intros X Y; unfold pair_term; cbn [term_bound];rewrite X,Y; reflexivity. Qed.
Lemma query_scope op xs : term_bound (query op xs)=0.
Proof. unfold query,invoke;apply pair_scope;[apply num_scope|]. induction xs;cbn [fields map tuple_term];[reflexivity|apply pair_scope;[apply num_scope|exact IHxs]]. Qed.
Lemma term_agree t : forall n s r,term_bound t<=n -> (forall i,i<n->s i=r i) ->
    subst_term s t=subst_term r t.
Proof. induction t;intros k s r H E;cbn [term_bound subst_term] in *;try reflexivity.
  1: apply E;lia.
  all: f_equal; (first [apply (IHt k)|apply (IHt1 k)|apply (IHt2 k)]; [lia|exact E]).
Qed.
Lemma formula_agree A : forall n s r,formula_scope n A -> (forall i,i<n->s i=r i) ->
    subst_formula s A=subst_formula r A.
Proof. induction A;intros k s r H E;cbn [formula_scope subst_formula] in *;try reflexivity.
  1,2: destruct H;f_equal;eapply term_agree;eassumption.
  1-3: destruct H;f_equal;[eapply IHA1|eapply IHA2];eassumption.
  all: f_equal;apply (IHA (S k));[exact H|intros [|i] Hi;cbn [lift_subst];[reflexivity|f_equal;apply E;lia]].
Qed.
Definition receipt op xs (D:ArithmeticCheckerCoverageBase.computes op xs) : {w | witnessed op xs w}.
Proof.
  apply constructive_indefinite_ground_description_nat.
  - intro w; apply DemandNumerals.decide.
  - apply (proj2 (ArithmeticProgramTrace.predicate_trace_exact _ _ (fun _=>0))).
    rewrite query_value;exact D.
Defined.
Definition trace_proof G op xs w (H:witnessed op xs w) :
    derives G (inst (numeral w) (embed (trace op xs))).
Proof.
  unfold inst;rewrite (formula_agree _ 1 _ (fun i=>numeral (assignment w i))).
  - apply (fst (DemandNumerals.bounded_report _ G _ (assignment w) (fun _=>eq_reflexivity _ _)));exact H.
  - apply predicate_embed_scope,ArithmeticProgramScopes.predicate_trace_scope;rewrite query_scope;lia.
  - intros [|i] Hi; [reflexivity|lia].
Defined.
Lemma fields_rename xs f : map (rename_term f) (fields xs)=fields xs.
Proof. unfold fields;rewrite map_map;induction xs;cbn [map];[reflexivity|rewrite ArithmeticCallSyntax.numeral_rename,IHxs;reflexivity]. Qed.
Lemma fields_subst xs s : map (subst_term s) (fields xs)=fields xs.
Proof. unfold fields;rewrite map_map;induction xs;cbn [map];[reflexivity|rewrite ArithmeticCallSyntax.numeral_subst,IHxs;reflexivity]. Qed.

Definition fixed_model G op xs w T (H:witnessed op xs w)
    (M:derives G (model (numeral w) T (Succ (numeral w)))) :
    derives G (fact T (Succ (numeral w)) op (fields xs)).
Proof.
  let w0 := constr:(Var 0) in
  assert (U:derives G (All (Imp (model w0 (shift_term T) (Succ w0))
    (Imp (embed (trace op xs)) (fact (shift_term T) (Succ w0) op (fields xs)))))).
  { apply all_intro,imp_intro,imp_intro.
    match goal with |- derives ?C _ =>
      pose (hc:=ArithmeticFiniteLeastRelation.least_closed C _ _ _
         (under _ _ _ (here _ (model (Var 0) (shift_term T) (Succ (Var 0)))))) end.
    pose proof (ArithmeticBoundedTraceInvariant.predicate_trace_eliminate _ _ _ (query op xs)
      (ArithmeticTraceFiniteModel.predicate_bounded (shift_term T) (Succ (Var 0)))
      (ArithmeticHornClosureLaws.program_laws _ _ _ _ hc) (here _ (embed (trace op xs)))) as F.
    rewrite ArithmeticHornInstanceSyntax.predicate_inst in F.
    assert (E:shift_term (query op xs)=query op xs).
    { unfold shift_term,query;rewrite ArithmeticCallSyntax.invoke_rename,fields_rename;reflexivity. }
    rewrite E in F;exact F. }
  pose proof (all_elim _ _ (numeral w) U) as P.
  change (derives G (Imp (inst (numeral w) (model (Var 0) (shift_term T) (Succ (Var 0))))
       (Imp (inst (numeral w) (embed (trace op xs)))
            (inst (numeral w) (fact (shift_term T) (Succ (Var 0)) op (fields xs)))))) in P.
  unfold inst at 1 3 in P;rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst,
    instantiate_shift_term,fields_subst in P.
  exact (imp_elim _ _ _ (imp_elim _ _ _ P M) (trace_proof G op xs w H)).
Defined.

Definition replay G op xs w V T (H:witnessed op xs w)
    (L:derives G (Le (numeral w) V)) (M:derives G (model V T (Succ V))) :
    derives G (fact T (Succ V) op (fields xs)).
Proof.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (numeral w) (Succ (numeral w)))|].
  unfold shift_formula;rewrite fact_rename,fields_rename.
  pose proof (renaming _ _ S L) as L'.
  pose proof (renaming _ _ S M) as M'.
  cbn [rename_formula] in L';rewrite ArithmeticCallSyntax.numeral_rename in L'.
  rewrite model_rename in M'.
  match goal with |- derives ?C _ => assert (small:derives C (model (numeral w) (Var 0) (Succ (numeral w)))) end.
  { match goal with |- derives (?A::?J) _ =>
      refine (eq_rect _ (derives (A::J)) (and_right _ _ _ (here J A)) _ _) end.
    unfold shift_term;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. }
  eapply ArithmeticModelCarrier.original_fact; [apply under;exact L'|exact small|apply under;exact M'|exact (fixed_model _ op xs w _ H small)].
Defined.
Print Assumptions receipt.
Print Assumptions fixed_model.
Print Assumptions replay.
