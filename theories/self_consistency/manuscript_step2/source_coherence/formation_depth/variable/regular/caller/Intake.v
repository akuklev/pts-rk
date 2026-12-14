(** Recover the decoded index and its lookup from the original variable
    certificate. The decoded index is absent from the certificate's key. *)
From Stdlib Require Import List PeanoNat.
From ManuscriptLookupCaller Require ContextChild.
From ManuscriptComparisonNodes Require ClauseView NodeView TaggedNode.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptSourceTyping Require VariableLift.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallArguments
 ArithmeticPairDeductions ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation vk := SubjectTags.variable_case.
Local Abbreviation k := RuleGraph.variable.

Lemma node_ren a b f : rn f (ContextChild.node a b) = ContextChild.node (act f a) (rn f b).
Proof.
  change (rn f (NodeView.node vk a (codes [b])) = NodeView.node vk (act f a) (codes [rn f b])).
  rewrite TaggedNode.node_ren, ArithmeticTypedSourceApplicationRules.codes_rename. reflexivity.
Qed.

Theorem lookup G W R a b Z (raw : derives G (model W R (Succ W)))
 (old : derives G (fact R (Succ W) Tree [ContextChild.node a b;RuleGraph.label k a]))
 (use : forall J f, mv G J f -> forall i,
   derives J (fact (rn f R) (Succ (rn f W)) Natural [rn f (a 4);i]) ->
   derives J (fact (rn f R) (Succ (rn f W)) Lookup [rn f (a 1);i;rn f (a 6)]) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (NodeView.from_tree G W R _ (a 0) (a 1) (unary TVar (a 4)) (a 6) Z raw old).
  intros t J f v cs m fits shape judgment children tests premises.
  rewrite node_ren in shape.
  pose (keys := ArithmeticPairDeductions.first _ _ _ _ _
    (ArithmeticPairDeductions.second _ _ _ _ _ shape)).
  rewrite TaggedNode.rule_key in keys.
  pose (numbers := ArithmeticPairDeductions.first _ _ _ _ _ keys).
  destruct (Nat.eq_dec (SubjectTags.number t) 3) as [same|different].
  2:{ apply false_elim. eapply (TaggerView.different J (encode_nat (SubjectTags.number t)) (encode_nat 3));
      [destruct t; cbn [SubjectTags.number] in different; first [contradiction|discriminate]|exact numbers]. }
  assert (t = vk) by (destruct t; cbn [SubjectTags.number] in same; first [reflexivity|discriminate]). subst t.
  destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ judgment)
    as [ed [eD [subject eX]]].
  rewrite ArithmeticArgumentPruning.unary_rename in subject.
  pose (index := ArithmeticPairDeductions.second _ _ _ _ _ subject).
  pose (rows := VariableLift.lookup_inputs J (rn f W) (rn f R) v premises).
  apply (use J f m (v 5)).
  - eapply two_equal; [exact index|apply eq_reflexivity|exact (and_left _ _ _ rows)].
  - eapply ArithmeticCallArguments.three_equal; [exact eD|apply eq_reflexivity|exact eX|exact (and_right _ _ _ rows)].
Qed.
Print Assumptions lookup.
