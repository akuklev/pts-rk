(** Replay the two-premise cut in freshly allocated bounded original tables. *)
From SubstitutionBinders Require Import Ops.
From OriginalCutAllocation Require Root AtRoot Price.
From OperandFrameWork Require Tables Funding.
From BinderConstruction Require CutRows.
From TreePilot Require Complete Steps.
From RetainedCut Require Cut.
From CutTransform Require CutFrames.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionCarrier ArithmeticModelCarrier
  ArithmeticDomainSyntax ArithmeticFiniteSetActions ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rn := rename_term.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation rel R Q := (fact R (Succ Q)).
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lab := CutConversion.Children.label.
Local Opaque Price.destination.

(** Source depths, destination context, operand/domain, old and new subject,
    second endpoint and classifier occupy twelve fixed slots. *)
Definition sites (v:nat->term) := [(Natural,[v 0;v 1]);(Natural,[v 2;Succ (v 1)]);
  (Context,[v 1;v 3]);(Context,[Succ(v 1);dom (v 3) (v 4)]);
  (Scope,[v 1;v 4]);(Scope,[v 1;v 5]);
  (Substitute,[Zero;v 5;v 6;v 7]);(Substitute,[Zero;v 5;v 8;v 9]);
  (Substitute,[Zero;v 5;v 10;v 11])].
Definition guards R Q v := formulas (map (fun p => rel R Q (fst p) (snd p)) (sites v)).
Definition operand v := tj (v 0) (v 3) (v 5) (v 4).
Definition before q v := lab q (v 2) (dom (v 3) (v 4)) (v 6) (v 8) (v 10).
Definition after q v := lab q (v 0) (v 3) (v 7) (v 9) (v 11).
Lemma guards_ren R Q v f : rename_formula f (guards R Q v) = guards (rn f R) (rn f Q) (acted f v).
Proof. unfold guards,sites; cbn [map fst snd formulas rename_formula];rewrite !fact_rename;
  cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma operand_ren v f : rn f (operand v) = operand (acted f v).
Proof. apply ArithmeticTypedSourceTreeViews.tj_rename. Qed.
Lemma before_ren q v f : rn f (before q v) = before q (acted f v).
Proof. unfold before;rewrite CutConversion.Children.label_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma after_ren q v f : rn f (after q v) = after q (acted f v).
Proof. apply CutConversion.Children.label_ren. Qed.
Lemma copy_guards G R Q S W v (small:derives G (model Q R (Succ Q)))
 (large:derives G (model W S (Succ W))) (inc:derives G (Le Q W))
 (g:derives G (guards R Q v)) : derives G (guards S W v).
Proof. unfold guards in *;generalize dependent (sites v);induction l as [|[op xs] tail ih];
 cbn [map fst snd formulas];intro h;[apply eq_reflexivity|apply and_intro].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc small large (and_left _ _ _ h)).
 - exact (ih (and_right _ _ _ h)).
Qed.

Theorem from_codes G Q R q v arg body
  (m:derives G (model Q R (Succ Q))) (g:derives G (guards R Q v))
  (ar:derives G (rel R Q Tree [arg;operand v]))
  (br:derives G (rel R Q Tree [body;before q v])) :
  derives G (AtRoot.returned Q (after q v)).
Proof.
  eapply (Root.allocate G Q R (v 1)(v 0)(v 3)(v 4)(v 5) _ m
    ltac:(slot 5 g) (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Tree _ 1 ar))).
  intros J f O X S0 C T W H P e mv world fits.
  rewrite AtRoot.returned_ren,after_ren.
  eapply (Funding.unpack J e); intros K h tables mw funds.
  rewrite AtRoot.returned_ren,after_ren.
  pose (ee := Funding.place (acted h e) tables).
  pose (vv := acted h (acted f v)).
  assert (ww : derives K (World.ready ee)) by (pose proof (mw _ world) as z;rewrite World.ready_ren in z;exact z).
  assert (site : derives K (guards (ee 1)(ee 0) vv)).
  { pose proof (mv _ g) as z; rewrite guards_ren in z;pose proof (mw _ z) as z';rewrite guards_ren in z';exact z'. }
  Ltac leaf mv mw h := let z := fresh in pose proof (mv _ h) as z; rewrite fact_rename in z;
    cbn [map] in z;rewrite ?operand_ren,?before_ren in z;let t:=fresh in pose proof (mw _ z) as t;
    rewrite fact_rename in t;cbn [map] in t;rewrite ?operand_ren,?before_ren in t;exact t.
  assert (ar' : derives K (old ee Tree [rn h (rn f arg);operand vv])) by (leaf mv mw ar).
  assert (br' : derives K (old ee Tree [rn h (rn f body);before q vv])) by (leaf mv mw br).
  unfold AtRoot.returned.
  eapply (Complete.regenerate K (ee 2) (ee 3) (ee 4)); [slot 2 ww|slot 3 ww|].
  eapply (CutRows.apply_rows K ee (vv 2) _ ww eq_refl funds
    ltac:(slot 0 site) ltac:(slot 1 site) ltac:(slot 2 site) ltac:(slot 3 site)
    ltac:(slot 4 site) ar' q _ _ _ _ _ _ _ br').
  all: apply (ArithmeticRawSubstitutionCarrier.original_fact K (LiveFrames.config ee) Substitute _ (and_left _ _ _ ww)); first [slot 6 site|slot 7 site|slot 8 site].
Qed.
Print Assumptions from_codes.

Lemma open_code G V W R h j goal (row : derives G (Steps.has V W R h j))
  (use : forall J f c, ext G J f -> derives J (rel (rn f R) (rn f W) Tree [c;rn f j]) ->
    derives J (rename_formula f goal)) : derives G goal.
Proof.
  eapply ex_elim;[exact row|].
  match goal with |- derives (?H::?C) _ => eapply (use _ S (Var 0));
    [apply ArithmeticSourceModelWitnesses.under_binder|exact (and_right _ _ _ (and_right _ _ _ (here C H)))] end.
Qed.

Theorem in_table G Q R q v h
  (m:derives G (model Q R (Succ Q))) (g:derives G (guards R Q v))
  (ar:derives G (Steps.has h Q R (Complete.ceiling h) (operand v)))
  (br:derives G (Steps.has h Q R (Complete.ceiling h) (before q v))) :
  derives G (AtRoot.returned Q (after q v)).
Proof.
  eapply (open_code _ _ _ _ _ _ _ ar); intros J f a mv source_a.
  rewrite operand_ren in source_a; rewrite AtRoot.returned_ren,after_ren.
  pose proof (mv _ br) as b;rewrite Steps.has_ren,before_ren in b.
  eapply (open_code _ _ _ _ _ _ _ b);intros K h' c mw source_b.
  rewrite before_ren in source_b;rewrite AtRoot.returned_ren,after_ren.
  eapply from_codes.
  - pose proof (mw _ (mv _ m)) as z;rewrite !model_rename in z;exact z.
  - pose proof (mw _ (mv _ g)) as z;rewrite !guards_ren in z;exact z.
  - pose proof (mw _ source_a) as z;rewrite fact_rename in z;cbn [map] in z;rewrite operand_ren in z;exact z.
  - exact source_b.
Qed.

Theorem from_members G V R M q v (m : derives G (model V R (Succ V)))
  (pm : derives G (Projected.model V R M)) (g : derives G (guards R V v))
  (arg : derives G (Projected.member M (Succ V) (operand v)))
  (body : derives G (Projected.member M (Succ V) (before q v))) :
  derives G (AtRoot.returned (Complete.carrier V) (after q v)).
Proof.
  eapply (Cut.open_model G (Complete.carrier V));intros J f S mv big.
  rewrite Complete.carrier_ren in big. rewrite AtRoot.returned_ren,after_ren,Complete.carrier_ren.
  pose proof (mv _ m) as sm;rewrite model_rename in sm.
  pose proof (mv _ pm) as sp;rewrite Complete.projected_ren in sp.
  pose proof (mv _ g) as gg;rewrite guards_ren in gg.
  eapply (in_table _ _ S q (acted f v) (rn f V)); [exact big| | |].
  - eapply copy_guards; [exact sm|exact big|unfold Complete.carrier;apply ArithmeticAdditionCancellation.extend_right|exact gg].
  - pose proof (mv _ arg) as p;rewrite Complete.member_ren,operand_ren in p.
    exact (Complete.expand_table _ _ _ _ _ _ sm sp p big).
  - pose proof (mv _ body) as p;rewrite Complete.member_ren,before_ren in p.
    exact (Complete.expand_table _ _ _ _ _ _ sm sp p big).
Qed.
Print Assumptions from_members.
