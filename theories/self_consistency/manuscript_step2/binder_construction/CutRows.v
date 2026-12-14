(** Initialize the completed original cut from two physical Tree rows.
    The operand can be a converted destination variable. *)
From SubstitutionBinders Require Import Ops.
From OperandFrameWork Require Tables Fixed External Internal.
From CompletedOffset Require Table.
From AnchoredCut Require Origin Block Advance AtBeta Induction.
From CutPort Require NamedRoot OriginClassifier RootFromBeta Anchor.
From CutLocal Require OperandRoot TypedOrigin.
From CutTransform Require FrameRoot CutFrames CallConversion.
From BlockVariable Require Site.
From ProjectedWF Require SameW.
From BinderConstruction Require Weakening.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation policy := (Block.saved Site.state).
Local Abbreviation route := (Advance.next_frame Site.state Fixed.template Fixed.small Fixed.destination
    Fixed.classification Table.fixed_rules Site.external).
Local Abbreviation root e ds := (FrameRoot.base_frame ds (e 20) (e 21) (e 22) (e 19)).
Local Abbreviation mem e := (Projected.member (e 4) (Succ (e 2))).
Section Cut.
Variables (G : list formula) (e : nat -> term) (ds arg : term).
Let d := e 20. Let D := e 21. Let A := e 22. Let u := e 19. Let n := e 18.
Hypotheses (w : derives G (World.ready e)) (stamp : e 10 = CutFrames.origin d D A u)
  (fund : derives G (Tables.rows (e 6) (Tables.aux e)))
  (dn : derives G (old e Natural [d;n])) (sn : derives G (old e Natural [ds;Succ n]))
  (ctx : derives G (old e Context [n;D])) (ext : derives G (old e Context [Succ n;dom D A]))
  (scope : derives G (old e Scope [n;A])) (operand : derives G (source e arg (tj d D u A))).
Lemma seed : derives G (fr policy (root e ds) e).
Proof.
  pose (cfg := and_left _ _ _ w).
  pose (su := ArithmeticRawSubstitutionSetup.replacement_scope _ (LiveFrames.config e) cfg).
  pose (mv := fun op xs => ArithmeticRawSubstitutionCarrier.original_fact G (LiveFrames.config e) op xs cfg).
  pose (prior := install G RootFromBeta.trivial e (Succ arg) arg (tj d D u A)
    (reflexive _ _) operand (eq_reflexivity _ Zero)).
  pose (typed := Weakening.project_tree _ _ _ _ w operand).
  pose (wf := SameW.typing_wf G (e 2) (e 3) (e 4) d D u A ltac:(slot 2 w) ltac:(slot 3 w) typed).
  assert (fields : SubstRules.fields G (e 5) [d;D;A;u;ds;n]).
  { intros [|[|[|[|[|[|i]]]]]]; first [exact (Internal.idx _ _ _ _ 0 w dn)|
      exact (Internal.idx _ _ _ _ 1 w ctx)|exact (Internal.idx _ _ _ _ 1 w scope)|
      exact (Internal.idx _ _ _ _ 1 w su)|exact (Internal.idx _ _ _ _ 0 w sn)|
      exact (Internal.idx _ _ _ _ 1 w dn)|destruct i; apply zero]. }
  change (derives G (And (fr Origin.template (root e ds) e) (fr Site.state (root e ds) e))).
  apply and_intro; [rewrite Origin.at_frame|rewrite Site.view; exact (External.initial _ _ _ _ w fund dn ctx wf)].
  apply and_intro; [exact (OperandRoot.start _ _ _ _ ds d D A w stamp fields (mv _ _ dn) (mv _ _ sn) ext prior)|].
  unfold Origin.payload; apply and_intro.
  - unfold Origin.at_root; cbn [formulas]. unfold TypedOrigin.stamp; rewrite stamp.
    apply and_intro; [|repeat first [exact dn|exact ctx|exact scope|apply eq_reflexivity|apply and_intro]].
    pose (earned := TypedOrigin.earn G RootFromBeta.trivial e (Succ arg) w
      ltac:(unfold TypedOrigin.stamp;rewrite stamp;apply eq_reflexivity) prior).
    unfold ArithmeticSourceTreeInduction.assumptions,TypedOrigin.package in earned; cbn [subst_formula] in earned.
    rewrite TypedOrigin.operand_sub in earned. exact (and_right _ _ _ (and_right _ _ _ earned)).
  - eapply (Origin.pick _ _ _ A A); [exact (fields 2)|].
    apply and_intro; [exact (OriginClassifier.initial _ _ _ _ w scope)|exact (NamedRoot.selected _ _ _ _ w ext)].
Qed.

(** Signed and typing bodies use the same initialized frame and all sixteen
    original cases. Raw substitutions determine each output term. *)
Theorem apply_rows (q : bool) body t v B y z Y
  (input : derives G (source e body (Children.label q ds (dom D A) t v B)))
  (subject : derives G (raw e Substitute [Zero;u;t;y]))
  (other : derives G (raw e Substitute [Zero;u;v;z]))
  (classifier : derives G (raw e Substitute [Zero;u;B;Y])) :
  derives G (mem e (Children.label q d D y z Y)).
Proof.
  pose (cfg := and_left _ _ _ w).
  pose (m := ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) cfg).
  pose (bank := Induction.bank policy (Block.small _ Site.small) (Block.forget _) route
    G e body _ w m input).
  pose (kid := install G (Calls.motive policy) e (Succ body) body _
    (reflexive _ _) input ltac:(rewrite Calls.result_eq; exact bank)).
  eapply (CutConversion.Children.child G policy q e (root e ds) (Succ body) t v B y z Y w kid seed).
  - intros i hi. do 6 (destruct i as [|i]; [first [exact (Internal.idx _ _ _ _ 0 w sn)|
      exact (Internal.idx _ _ _ _ 1 w ext)|exact (Internal.idx _ _ _ _ 0 w dn)|
      exact (Internal.idx _ _ _ _ 1 w ctx)|apply zero|exact (CutConversion.Children.raw_field _ _ _ _ 1 w subject)]|]);lia.
  - exact subject.
  - exact other.
  - exact classifier.
Qed.
End Cut.
Print Assumptions seed.
Print Assumptions apply_rows.
