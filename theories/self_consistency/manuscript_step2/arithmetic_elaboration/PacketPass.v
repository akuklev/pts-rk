(** Run the same degree in the same pass table at the common decoded depth
    of the original subject and its physically reconstructed classifier. *)
From ManuscriptArithmeticElaboration Require Export SourcePass.
From ManuscriptArithmeticElaboration Require SourcePacket.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets TagInductionRules.
From ManuscriptArithmeticPass Require Import PassInduction TotalPass.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticBoundedDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition frame p i a y Q R H := And(model Q R(Succ Q))(And(SubjectTags.model(Storage.ceiling Q)H)
 (And(TotalPass.background p)(And(Le(ArithmeticScopeCarrier.scope_limit(Storage.ceiling Q))(seed p))
 (PassUse.layer p i a y (Storage.ceiling Q))))).
Lemma frame_ren p i a y Q R H f:rename_formula f(frame p i a y Q R H)=
 frame(act(rn f)p)(rn f i)(rn f a)(rn f y)(rn f Q)(rn f R)(rn f H).
Proof. unfold frame;cbn[rename_formula];rewrite model_rename,TagInductionRules.model_ren,TotalPass.bg_ren,
 ArithmeticScopeCarrier.scope_limit_rename,TagPackets.ceiling_ren,SourcePass.layer_ren,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma compose_act p f h:act(rn h)(act(rn f)p)=act(rn(fun i=>h(f i)))p.
Proof. unfold act;cbn [width history service raw seed source degree ceiling ledger bits height];rewrite !rename_term_comp;reflexivity. Qed.
Definition rows p a y Q R H c d D t A g pf n :=
 And (SourcePacket.formation Q R H c d D t A g pf)
 (And (fact R(Succ Q)Natural[d;n]) (And(SourcePass.packet p Q H a y c n)(SourcePass.packet p Q H a y pf n))).
Theorem at_formation G p i a y Q R H c d D t A g pf n
 (fr:derives G(frame p i a y Q R H))(orig:derives G(SourcePacket.formation Q R H c d D t A g pf))
 (depth:derives G(fact R(Succ Q)Natural[d;n])):derives G(rows p a y Q R H c d D t A g pf n).
Proof.
 apply and_intro;[exact orig|apply and_intro;[exact depth|apply and_intro]].
 all:eapply SourcePass.one_degree;
 [exact(and_left _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ fr))|
 first[exact(and_left _ _ _ orig)|exact(and_left _ _ _ (and_right _ _ _ orig))]|
 exact depth|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fr)))|
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fr))))|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fr))))].
Qed.

Theorem completed G p i a y Q R H q c d D t A Z
 (fr:derives G(frame p i a y Q R H))(fits:derives G(Le q Q))
 (saved:derives G(OriginalPackets.completed q c(tj d D t A)))
 (use:forall J f,extends G J f->forall g pf n,derives J(rows(act(rn f)p)(rn f a)(rn f y)(rn f Q)(rn f R)(rn f H)
  (rn f c)(rn f d)(rn f D)(rn f t)(rn f A)g pf n)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (SourcePacket.parse _ q c d D t A Q R H _ saved fits (and_left _ _ _ fr)(and_left _ _ _ (and_right _ _ _ fr))).
 intros J f move g pf formed.
 pose proof(move _ fr)as jfr;rewrite frame_ren in jfr.
 pose(depth:=PassDepth.from_tree _ _ _ _ _ _ _ _ (and_left _ _ _ jfr)(and_left _ _ _ formed)).
 eapply(Classifier.with_value _ _ _ _ _ depth);intros K h more n number.
 pose proof(more _ formed)as orig;rewrite SourcePacket.formation_ren,!rename_term_comp in orig.
 pose proof(more _ jfr)as f0;rewrite frame_ren,compose_act,!rename_term_comp in f0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K (fun j=>h(f j)) _ (rn h g)(rn h pf)n).
 rewrite !rename_term_comp in number. eapply at_formation;[|exact orig|exact number].
 exact f0.
 Unshelve. intros F D0;pose proof(more _ (move _ D0))as out;now rewrite ArithmeticDomainSyntax.rename_formula_comp in out.
Qed.
Print Assumptions at_formation.
Print Assumptions completed.
