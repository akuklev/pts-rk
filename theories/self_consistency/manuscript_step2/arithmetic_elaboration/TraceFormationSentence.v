(** The positive intermediate consequence of the same two cut premises as
    the consistency target. It retains the physical proof and all eleven
    allocated witnesses, including the exact digit used for formation. *)
From ManuscriptTraceFormation Require Import TraceFormation.
From ManuscriptArithmeticElaboration Require Import FundedRoot.
From SourceInduction Require Certificate.
From ManuscriptPassSize Require TraceWindow RankReserve RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace ArithmeticDoubleTowerDomain
 ArithmeticCheckerArithmetization ArithmeticTypedSourceTreeViews ArithmeticBoundedBlockSubstitution
 ArithmeticTowerRowSyntax ArithmeticBoundedDigitSubstitution ArithmeticGroundHornSyntax ArithmeticScopeCarrier
 ArithmeticHornModelSubstitution ArithmeticSubstitutionComposition ArithmeticLocalAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainSyntax.ArithmeticDomainSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation st := subst_term.
Local Abbreviation rn := rename_term.
Lemma packet_sub q c d D t A s:subst_formula s (Funded.packet q c d D t A)=
 Funded.packet (st s q) (st s c) (st s d) (st s D) (st s t) (st s A).
Proof.
 unfold Funded.packet;rewrite ArithmeticGroundHornSyntax.block_subst,Funded.named_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold Allocation.store,OriginalPackets.capacity,ArithmeticFiniteSetActions.capacity;cbn [st];
 rewrite TagPackets.ceiling_sub,Funded.six_sub;unfold Allocation.raw_width;rewrite ArithmeticScopeCarrier.scope_limit_subst.
 reflexivity.
Qed.
Definition body W p := after (up 11 W) (Var 10) (up 11 p) (Var 9) (Var 8) (Var 7)
 (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Definition stage W p:=ArithmeticQuantifierBlocks.exists_block 11 (body W p).
Lemma after_sub W R p c t l h M b T i v q s : subst_formula s (after W R p c t l h M b T i v q)=
 after (st s W) (st s R) (st s p) (st s c) (st s t) (st s l) (st s h) (st s M) (st s b) (st s T) (st s i) (st s v) (st s q).
Proof.
 unfold after,RankWindow.input,RankWindow.fields,records;cbn [subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticTypedSourceTreeViews.root_point_subst,
 ArithmeticTowerRowSyntax.segment_subst,!ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 OriginalPackets.completed_sub,packet_sub. reflexivity.
Qed.
Lemma after_ren W R p c t l h M b T i v q f:rename_formula f (after W R p c t l h M b T i v q)=
 after (rn f W) (rn f R) (rn f p) (rn f c) (rn f t) (rn f l) (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) (rn f v) (rn f q).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,after_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma stage_ren W p f:rename_formula f (stage W p)=stage (rn f W) (rn f p).
Proof. unfold stage,body;cbn [ArithmeticQuantifierBlocks.exists_block rename_formula];rewrite after_ren.
 unfold up;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Local Lemma enter n : forall G A s,derives G (subst_formula s A)->
 derives G (subst_formula (ArithmeticBoundedBlockSubstitution.tail n s) (ArithmeticQuantifierBlocks.exists_block n A)).
Proof. induction n;intros G A s P;[exact P|]. cbn [ArithmeticQuantifierBlocks.exists_block subst_formula].
 apply (ex_intro _ _ (s n));rewrite ArithmeticBoundedBlockSubstitution.body_inst,ArithmeticBoundedBlockSubstitution.tail_cons.
 apply IHn;exact P. Qed.
Lemma pack G W R p c t l h M b T i v q (P:derives G (after W R p c t l h M b T i v q)):derives G(stage W p).
Proof.
 pose (xs:=fun k=>nth k [q;v;i;T;b;M;h;l;t;c;R] Zero). unfold stage.
 rewrite <-(ArithmeticLocalAssignments.tail_formula 11 xs (ArithmeticQuantifierBlocks.exists_block 11 _)).
 apply enter;unfold body;rewrite after_sub,!ArithmeticLocalAssignments.assign_up;exact P.
Qed.
Definition sentence := All (Imp (domain_at ArithmeticDoubleTowerDomain.domain 0)
 (All (Imp (domain_at ArithmeticDoubleTowerDomain.domain 0) (Imp
 (relativize ArithmeticDoubleTowerDomain.domain (embed ArithmeticCheckerArithmetization.A)) (stage (Var 0) (Var 1)))))).
Theorem restricted : derives [] sentence.
Proof.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro;eapply TraceFormation.from_matrix;[apply under,here| |].
 - eapply backward;[eapply ArithmeticCutCheckerTrace.matrix_equivalence;[apply under,here|]|apply here].
   apply assumption;cbn [In map];right;right;left;unfold shift_formula;rewrite at_rename;reflexivity.
 - intros J f mv R c t l h M b T i v q P. rewrite stage_ren;eapply pack;exact P.
Qed.
Print Assumptions pack.
Print Assumptions restricted.
