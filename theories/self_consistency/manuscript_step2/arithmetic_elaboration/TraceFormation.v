(** The original checker trace pays for formation at the exact digit reached
    after the source pass. That digit and the remaining tower are available
    together to the subsequent marked passes. *)
From ManuscriptArithmeticElaboration Require Import FundedRoot.
From SourceInduction Require Import Certificate.
From ManuscriptArithmeticElaboration Require Funded.
From ManuscriptPassSize Require TraceWindow TraceRoot RankReserve RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticFundedSourceTrees ArithmeticTypedSourceTreeViews
 ArithmeticDomainSyntax ArithmeticCutCheckerTrace ArithmeticDoubleTowerDomain ArithmeticCheckerArithmetization
 ArithmeticBoundedDigitSubstitution ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation claim := ArithmeticTypedSourceTreeViews.bottom_claim.
Local Abbreviation bottom := ArithmeticTypedSourceTreeViews.bottom_type.
Definition stop i l := Add i (TraceWindow.source_levels l).
Definition records q c t := And (OriginalPackets.completed q c (claim t))
 (Funded.packet q c (nc 0) (atom GEmpty) t bottom).
Definition after W R p c t l h M b T i v q :=
 And (RankWindow.input W R p c t l h M b T i v)
 (And (Le q M) (And (digit T b (stop i l) q) (records q c t))).

Lemma at_input G W R p c t l h M b T i v Z
 (given : derives G (RankWindow.input W R p c t l h M b T i v))
 (use : forall J f, extends G J f -> forall q, derives J (after (rn f W) (rn f R) (rn f p)
   (rn f c) (rn f t) (rn f l) (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) (rn f v) q) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (env:=fun k=>nth k [W;R;h;M;b;T;i;v] Zero).
 pose (raw:=and_left _ _ _ given).
 pose (point:=and_left _ _ _ (and_right _ _ _ given)).
 pose (frame:=and_right _ _ _ (and_right _ _ _ given)).
 assert (room:derives G (Le (stop i l) h)) by
   (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionCancellation.extend_right|
     exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))]).
 assert (granted:derives G (Certificate.output M T b (stop i l) c (claim t))).
 { eapply (Certificate.scheduled_root 814 ltac:(lia) G env c (claim t) p l).
   - exact raw.
   - apply and_intro;[exact (and_left _ _ _ frame)|]. apply and_intro;
       [exact (and_left _ _ _ (and_right _ _ _ frame))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))].
   - exact (and_right _ _ _ point).
   - exact (and_left _ _ _ point).
   - exact room. }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact granted].
 match goal with |-derives (?F::?C) _ => pose (data:=here C F); pose (move:=under_block 1 G M F) end.
 unfold ArithmeticQuantifierBlocks.raise; apply (use _ _ move (Var 0)).
 apply and_intro.
 - pose proof (move _ given) as P;unfold RankWindow.input in P;cbn [rename_formula] in P;
     rewrite model_rename,ArithmeticTypedSourceTreeViews.root_point_rename,RankWindow.fields_ren in P;exact P.
 - apply and_intro;[apply under,here|]. apply and_intro;[exact (and_left _ _ _ data)|].
   pose proof (and_right _ _ _ data) as old;unfold ArithmeticClauseFormula.up in old.
   rewrite ArithmeticTypedSourceTreeViews.claim_rename in old.
   apply and_intro;[exact old|]. eapply Funded.build;[exact old|apply reflexive].
Qed.

Theorem from_matrix G Z (cut:derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted:derives G (embed ArithmeticCheckerArithmetization.A))
 (use:forall J f, extends G J f -> forall R c t l h M b T i v q,
   derives J (after (rn f (Var 0)) R (rn f (Var 1)) c t l h M b T i v q) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply RankWindow.from_matrix;[exact cut|exact accepted|]. intros J f first R c t l h M b T i v row.
 eapply at_input;[exact row|]. intros K j second q out;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun k=>j(f k)) _ _ _ _ _ _ _ _ _ _ _ q);exact out.
 Unshelve. intros A d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (second _ (first _ d)).
Qed.
Print Assumptions at_input.
Print Assumptions from_matrix.
