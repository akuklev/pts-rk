(** Insert the new declaration below the original body's binder.  The old
    declaration formation is recovered as a proper subtree of that very body. *)
From SubstitutionBinders Require Import Ops.
From OperandFrameWork Require Internal UnderDomain Fixed Resources.
From OperandOffset Require Original OffsetFacts BetaNode Caller.
From CompletedOffset Require Table.
From OriginalContext Require Descent.
From BinderConstruction Require Weakening.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).
Local Abbreviation out e := (Projected.member (e 4) (Succ (e 2))).

Lemma lift_from_body G e a q c ds n A X ds2 t u B
  (w : derives G (World.ready e)) (frame : derives G (fr Fixed.template a e))
  (pay : forall i, i<6 -> derives G (Le (a i) (e 5)))
  (dn : derives G (old e Natural [a 0;n])) (sn : derives G (old e Natural [ds;Succ n]))
  (ctx : derives G (old e Context [n;a 1])) (ext : derives G (old e Context [Succ n;dom (a 1) A]))
  (scope : derives G (old e Scope [n;A])) (image : derives G (OffsetFacts.hit e a A X))
  (next : derives G (dst e Natural [ds2;Succ (Add n (a 5))])) (bound : derives G (Le ds2 (e 5)))
  (body : derives G (source e c (CutConversion.Children.label q ds (dom (a 1) A) t u B))) :
  derives G (UnderDomain.next_of Fixed.template e a ds A X ds2).
Proof.
  pose (m := ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) (and_left _ _ _ w)).
  pose (found := Descent.from_tree G (e 0) (e 1) c (Descent.kind q t u B) (a 0) n ds (a 1) A
    m dn sn ltac:(rewrite <-Descent.label;exact body)).
  eapply (Descent.open_found _ _ _ _ _ _ _ _ found); intros J f sub gr gv mv strict physical grade.
  rewrite UnderDomain.next_ren.
  pose (ee := acted f e). pose (aa := acted f a).
  assert (ww : derives J (World.ready ee)) by (pose proof (mv _ w) as h;rewrite World.ready_ren in h;exact h).
  assert (ff : derives J (fr Fixed.template aa ee)) by (pose proof (mv _ frame) as h;rewrite Hidden.frame_ren in h;exact h).
  pose (paid := fun i hi => mv _ (pay i hi)).
  Ltac carry mv row := let h := fresh in pose proof (mv _ row) as h;
    unfold OffsetFacts.hit in *; rewrite fact_rename in h;cbn [map rename_term] in h;
    rewrite ?ArithmeticBinaryConstructors.binary_rename in h;exact h.
  assert (dn' : derives J (old ee Natural [aa 0;rn f n])) by (carry mv dn).
  assert (im : derives J (OffsetFacts.hit ee aa (rn f A) (rn f X))) by (carry mv image).
  pose (classification := Fixed.classification _ _ _ _ ww ff dn').
  pose (cost := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Tree _ 1 physical)).
  pose (sort_bound := transitive _ _ _ _ (Ops.typed_last J (aa 0) (aa 1) (rn f A) (U gr)) cost).
  pose (sort_image := OffsetFacts.fixed_sort _ _ _ _ _ _ ww classification grade
    (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 dn')) sort_bound).
  pose (shifted := Original.operand J Fixed.template ee sub aa _ _ _ _ Fixed.small Fixed.destination
    Fixed.classification Table.fixed_rules ww physical ff paid im sort_image).
  eapply (Internal.at_code _ ee aa (rn f n) _ _ _ gr gv _ ww ff paid dn');
    first [exact grade|exact im|exact shifted|exact (mv _ bound)|carry mv sn|carry mv ctx|carry mv ext|carry mv scope|carry mv next].
Qed.

Lemma renamed_body G e a q c t u B x y Y (w : derives G (World.ready e))
  (frame : derives G (fr Fixed.template a e))
  (pay : forall i, i<6 -> derives G (Le (a i) (e 5)))
  (body : derives G (source e c (CutConversion.Children.label q (a 0) (a 1) t u B)))
  (st : derives G (OffsetFacts.hit e a t x)) (su : derives G (OffsetFacts.hit e a u y))
  (sb : derives G (OffsetFacts.hit e a B Y)) :
  derives G (out e (CutConversion.Children.label q (a 2) (a 3) x y Y)).
Proof.
  destruct q.
  - exact (Weakening.signed _ _ _ _ _ _ _ _ _ _ w body frame pay st su sb).
  - exact (Original.operand _ Fixed.template e c a _ _ _ _ Fixed.small Fixed.destination
      Fixed.classification Table.fixed_rules w body frame pay st sb).
Qed.
Print Assumptions lift_from_body.
Print Assumptions renamed_body.
