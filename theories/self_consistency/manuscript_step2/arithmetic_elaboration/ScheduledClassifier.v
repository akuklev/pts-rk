(** One caller of the sixteen-rule source scheduler, with the same source
    proof and serialization, produces the classifier and numerical grade. *)
From ManuscriptArithmeticElaboration Require Export Scheduled Classifier.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticHornModelSubstitution.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Definition resources (a:nat->term):=And (model(a 0)(a 1)(Succ(a 0)))
 (And (SubjectTags.model(Storage.ceiling(a 0))(a 2))
 (And (model(a 8)(a 9)(Succ(a 8))) (And (Le(ArithmeticScopeCarrier.scope_limit(a 0))(a 8))
 (And (TypingProgram.model(a 10)(a 9)(Succ(a 8))(a 11))
 (And (NumericFormation.telescope(a 10)(a 11)(a 12)(a 13)(a 14))
 (And (Le(a 12)(a 8)) (And (Le(a 13)(a 8)) (And (Le(a 14)(a 8)) (Le(NumericFormation.width TypingProgram.ax_sort(a 8))(a 10)))))))))).
Lemma resources_ren a f:rename_formula f(resources a)=resources(acted f a).
Proof. unfold resources,NumericFormation.telescope,acted;cbn[rename_formula].
 rewrite !model_rename,TagInductionRules.model_ren,TypingViews.model_ren,fact_rename,
 ArithmeticScopeCarrier.scope_limit_rename,NumericFormation.width_ren;reflexivity. Qed.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let y:=constr:(and_right _ _ _ h) in take y].
Theorem assemble G e a p l (original:certificate G e)(seg:derives G(PacketSchedule.frame e))
 (src:derives G(source e (a 3)(tj(a 4)(a 5)(a 6)(a 7))))
 (binary:derives G(SourceLengths.binary_row(e 0)(e 1)(a 3)p l))
 (height:derives G(Le(SourceLengths.index 814(e 6)l)(e 2)))
 (cap:derives G(Le(e 3)(a 0)))(world:derives G(resources a)):derives G(Classifier.result a).
Proof.
 eapply (Scheduled.scheduled _ e (a 3)(a 4)(a 5)(a 6)(a 7) p l _ original seg src binary height).
 intros J f m q b saved. rewrite Classifier.result_ren.
 pose proof(m _ world)as w;rewrite resources_ren in w.
 eapply (Classifier.from_packet _ (acted f a) q);[exact saved|eapply transitive;[exact b|exact(m _ cap)]|..];take w.
Qed.
Print Assumptions assemble.
