(** Above the local contraction cap, an unmarked ranked occurrence of
    positive grade must have a variable head. The argument children need
    no normality or head-shape hypothesis. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticFactTransport
 ArithmeticRankedGradeFunctionality ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows
 ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticLiftedPassRows.
Module ArithmeticDevelopedClassifierOperatorCap.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation inert := ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation carrier := ArithmeticFusedOccurrenceCopySpineDemand.carrier.

Definition alternatives D d t g h :=
 Or (Not (Eq h Zero)) (Or (inert D t) (Le g d)).
Local Definition motive := ArithmeticRankedOccurrenceInduction.Motive
 (fun p d _ t _ g h => alternatives (p 4) d t g h)
 (fun _ _ _ _ _ _ _ => ltac:(repeat first [apply bounded_or|apply bounded_imp|apply bounded_eq|apply bounded_bot|apply bounded_le|apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded]))
 (fun _ _ _ _ _ _ _ _ eqp => ltac:(cbn beta;rewrite (eqp 4);reflexivity))
 (fun _ _ _ _ _ _ _ _ => ltac:(unfold alternatives,Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;reflexivity))
 (fun _ _ _ _ _ _ _ _ => ltac:(unfold alternatives,Not;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub;reflexivity)).

Lemma ranked G p d n t l g h (model:derives G(model_at p))
 (room:derives G(Le(p 0)(p 4))) (row:derives G(entry p d n t l g h)):
 derives G(alternatives (p 4) d t g h).
Proof.
 eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact model| |exact row].
 intros J f mv kind s age depth src lab cost flag box ed en et el eg eh guards kids ih current.
 pose (D:=ren f p 4).
 assert (size:derives J(Le (source kind s) D)).
 { eapply left_equality;[apply symmetry;exact et|].
   eapply transitive;[exact (ArithmeticRankedCompactRows.field J(ren f p)_ _ _ _ _ _ 2 current)|exact(mv _ room)]. }
 change (derives J(alternatives D age src cost flag)).
 destruct kind as [[]|[]|[]].
 - apply or_right,or_left;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact et|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.variable;exact size.
 - apply or_right,or_right;eapply left_equality;[exact eg|apply zero].
 - apply or_left,imp_intro;eapply imp_elim;[apply arithmetic,successor_nonzero|].
   eapply transitivity;[apply under;exact eh|apply here].
 - apply or_right,or_right;eapply left_equality;[exact eg|apply zero].
 - apply or_right,or_right;eapply left_equality;[exact eg|];eapply right_equality;[exact ed|].
   eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ guards))|
    exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ guards)))].
 - apply or_right. pose(left:=fst ih).
   eapply or_elim;[exact left|apply false_elim;eapply imp_elim;[apply here|apply eq_reflexivity]|].
   eapply or_elim;[apply here|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[do 2 apply under;exact et|].
     apply ArithmeticFusedOccurrenceCopySpineClosed.application;[do 2 apply under;exact size|apply here].
   + eapply left_equality;[do 2 apply under;exact eg|];eapply right_equality;[do 2 apply under;exact ed|].
     eapply transitive;[do 2 apply under;exact(and_left _ _ _ (and_right _ _ _ guards))|apply here].
Qed.

Definition fields p i := match i with 0|1|2|3 => pars p i | _ => carrier p end.
Theorem unmarked G p d n t l g (model:derives G(model_at(pars p)))
 (row:derives G(entry(pars p)d n t l g Zero)):
 derives G(Or (inert (carrier p) t) (Le g d)).
Proof.
 eapply or_elim;[exact(ranked G (fields p) d n t l g Zero model (ArithmeticLiftedPassRows.rank_room G p) row)|
 apply false_elim;eapply imp_elim;[apply here|apply eq_reflexivity]|apply here].
Qed.
(** The three comparisons use the *same* physical rows as the operator
    question. The first price is strict and the second one is weak. *)
Definition window cap fg ag price := And (Le (Succ ag) fg) (And (Le price fg) (Le fg cap)).
Lemma window_ren cap fg ag price f : rename_formula f (window cap fg ag price) =
 window (rename_term f cap) (rename_term f fg) (rename_term f ag) (rename_term f price).
Proof. reflexivity. Qed.

Lemma match_grade G p q d n e m t l u a g h v w
 (model:derives G(model_at p))(other:derives G(model_at q))
 (src:derives G(entry p d n t l g h))(dst:derives G(entry q e m u a v w))
 (et:derives G(Eq t u))(el:derives G(Eq l a)):derives G(Eq g v).
Proof.
 eapply ArithmeticRankedGradeFunctionality.unique;[exact model|exact other| |exact dst].
 eapply ArithmeticFactTransport.transport;[|exact src];repeat first[split|exact tt|apply eq_reflexivity|assumption].
Qed.

Theorem application G p d n fn arg fl al price fg fh ag ah
 (model:derives G(model_at(pars p)))
 (top:derives G(entry(pars p)d n(binary TApp fn arg)(app_stamp price fl al)price Zero))
 (left:derives G(entry(pars p)d n fn fl fg fh))(right:derives G(entry(pars p)d n arg al ag ah)):
 derives G(Or(inert(carrier p)fn)(window d fg ag price)).
Proof.
 eapply (invert G (fields p) _ _ _ _ _ _ _ model top).
 intros J f mv kind z box ed en et el eg eh tests kids.
 cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,window_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct kind as [[]|[]|v];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose (md:=ArithmeticRankedOccurrenceInduction.lift_model _ (fields p) _ _ mv model).
 pose proof(mv _ left)as L;pose proof(mv _ right)as R.
 unfold entry in L,R;rewrite ArithmeticRankedRedexProgram.fact_rename in L,R.
 unfold app_stamp in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 pose (labs:=ArithmeticPairDeductions.second _ _ _ _ _ el).
 pose (p':=ren f(fields p)).
 pose (eqf:=match_grade J p' p' _ _ _ _ _ _ _ _ _ _ _ _ md md (fst kids) L
    (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et)(ArithmeticPairDeductions.first _ _ _ _ _ labs)).
 pose (eqa:=match_grade J p' p' _ _ _ _ _ _ _ _ _ _ _ _ md md (snd kids) R
    (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et)(ArithmeticPairDeductions.second _ _ _ _ _ labs)).
 assert (bounds:derives J(Imp(Le(z 6)(z 0))(window(rename_term f d)(rename_term f fg)(rename_term f ag)(rename_term f price)))).
 { apply imp_intro,and_intro;[|apply and_intro].
   - eapply right_equality;[apply under;exact eqf|];eapply left_equality;[apply successor,under;exact eqa|apply under;exact(and_left _ _ _ tests)].
   - eapply right_equality;[apply under;exact eqf|];eapply left_equality;[apply under;exact eg|apply under;exact(and_left _ _ _ (and_right _ _ _ tests))].
   - eapply right_equality;[apply under;exact ed|];eapply left_equality;[apply under;exact eqf|apply here]. }
 destruct v.
 - apply or_right;eapply imp_elim;[exact bounds|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tests)))].
 - pose proof(ranked J p' _ _ _ _ _ _ md (mv _ (ArithmeticLiftedPassRows.rank_room G p)) (fst kids)) as cases0.
   eapply or_elim;[exact cases0|apply false_elim;eapply imp_elim;[apply here|apply eq_reflexivity]|].
   eapply or_elim;[apply here|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;
      [do 2 apply under;exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et)|apply here]|
      apply or_right;eapply imp_elim;[do 2 apply under;exact bounds|apply here]].
Qed.
End ArithmeticDevelopedClassifierOperatorCap.
Print Assumptions ArithmeticDevelopedClassifierOperatorCap.ranked.
Print Assumptions ArithmeticDevelopedClassifierOperatorCap.unmarked.
Print Assumptions ArithmeticDevelopedClassifierOperatorCap.application.
