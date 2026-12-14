(** The filtered grant at an actual copied application. A zero-cap ranked
    tree can contain lambda descendants, whose self response is canonical.
    Every application in such a tree has an unmarked, zero-cap operator. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepNormal ArithmeticUniformSweepSite
 ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepWitness ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticDevelopedNormalDemand ArithmeticDevelopedQueryInclusion ArithmeticDevelopedFilteredDeadline
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticDevelopedReturnCases ArithmeticDevelopedReturnPrices
 ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticDevelopedNormalClass ArithmeticDevelopedRigidReturn ArithmeticTreeCodes.
Module ArithmeticDevelopedClassifierBinary.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs := (nat -> term).
Local Abbreviation seed := ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation lex := ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested lex Q) Q).
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation head := (ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key Q true).
Local Abbreviation good := (ArithmeticFusedOccurrenceCopyTreeLive.good Q).
Local Abbreviation cap_zero := (ArithmeticRankedOccurrenceInduction.Motive
 (fun (_:fs) d _ _ _ _ _ => Eq d Zero)
 (fun _ _ _ _ _ _ _ => bounded_eq _ _) (fun _ _ _ _ _ _ _ _ _ => eq_refl)
 (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)).
Lemma unmarked G p d n t l g (M : derives G (model_at (pars p)))
 (row : derives G (entry (pars p) d n t l g Zero)) : derives G (Not (head t)).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
 unfold ArithmeticQuantifierBlocks.raise.
 pose (m:=ArithmeticSourceModelWitnesses.under_block 2 (head t::G) t
         (ArithmeticFusedOccurrenceCopyHead.point true (ArithmeticClauseFormula.up 2 t) (Var 1) (Var 0))).
 pose (model:=ArithmeticRankedOccurrenceInduction.lift_model _ (pars p) _ _ m (under _ _ _ M)).
 pose proof (m _ (under _ _ _ row)) as rr;unfold entry in rr;rewrite ArithmeticRankedRedexProgram.fact_rename in rr.
 eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry].
 eapply (ArithmeticUniformSweepNormal.lambda_flag _ _ _ _ (Var 1) (Var 0) _ _ Zero model).
 eapply ArithmeticFactTransport.transport;[|exact rr];repeat first[split|exact tt|apply eq_reflexivity|apply here].
Qed.
Section NormalTrees.
Variable initial : ArithmeticRankedOccurrenceInduction.motive.
Local Notation fixed_initial := (ArithmeticFusedOccurrenceCopyShiftQuery.motive (ArithmeticDevelopedFilteredDeadline.grant initial)).
Lemma normal_offer_for G p n t l g h i j (row : derives G (entry (pars p) Zero n t l g h))
 (no : derives G (Not (head t))) : derives G (ArithmeticFusedOccurrenceCopyRequests.key fixed_initial true p n t l i j).
Proof.
 apply (ArithmeticDevelopedQueryInclusion.lift (ArithmeticDevelopedNormalDemand.motive initial)
          (ArithmeticDevelopedFilteredDeadline.grant initial) ltac:(intros J z a b c e f H;apply or_left;exact H)).
 exact (ArithmeticDevelopedNormalDemand.offer G initial p n t l g h i j row no).
Qed.
Theorem zero_tree_for G p n t l g h (M : derives G (model_at (pars p)))
 (row : derives G (entry (pars p) Zero n t l g h)) : derives G (ArithmeticFusedOccurrenceCopyTreeLive.good fixed_initial p n t l).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyInduction.run G fixed_initial cap_zero 0 p (fun _=>Zero) Zero n t l g h M row);
 [|apply eq_reflexivity].
 intros K f b v z more;cbn zeta;intros top bounds children clock.
 split;[apply and_intro;apply or_right;exact clock|].
 destruct b,v.
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.response.
 - exact tt.
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[|apply zero];eapply right_equality;[exact clock|].
   eapply transitive;[exact (and_left _ _ _ bounds)|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bounds)))].
 - pose (left:=fst children).
   assert (rm:derives K (model_at (pars (ren f p)))).
   { pose proof (more _ M) as mm;unfold model_at,pars in *;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in mm;exact mm. }
   eapply normal_offer_for;[|eapply unmarked;[exact rm|exact left]].
   eapply ArithmeticFactTransport.transport;[|exact left];repeat first[split|exact tt|apply eq_reflexivity|exact clock].
Qed.
Theorem normal_tree_for G p n t l (M:derives G(model_at(pars p)))
 (ranked:derives G(ArithmeticDevelopedNormalClass.normal (ArithmeticUniformStampObservers.rank_size p)(p 4)n t l)):
 derives G(ArithmeticFusedOccurrenceCopyTreeLive.good fixed_initial p n t l).
Proof.
 eapply ArithmeticDevelopedNormalClass.open_normal;[exact ranked|].
 intros J f g h more row;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 eapply zero_tree_for.
 - pose proof(more _ M)as md;unfold model_at,pars in *;
   rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in md;exact md.
 - unfold ArithmeticDevelopedNormalClass.row in row;rewrite ArithmeticUniformStampObservers.rank_ren in row;exact row.
Qed.
End NormalTrees.
Definition normal_offer := normal_offer_for seed.
Definition zero_tree := zero_tree_for seed.
Definition normal_tree := normal_tree_for seed.

Section Firing.
Context {G P p q d old s r L C a h}
 (S : ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P)
        p q d (Application old) s (r 9))
 (E : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V : derives G (ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p d old s r))
 (F : ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp : derives G (ArithmeticUniformContractumSupply.certified (ArithmeticUniformSweepBetaSource.worker p s r d) C a h))
 (N : derives G (ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation S0 := (ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
Local Notation V0 := (ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
Local Notation result := (ArithmeticUniformSweepWitness.transition core p (s 1) (ArithmeticUniformSweepBetaSource.app s)
      (ArithmeticUniformSweepBetaSource.label s) (s 10) Zero (r 9) a h).
Local Lemma flat_from_tree (tree : derives G (good p (s 1) (r 9) a)) (flat : derives G (Not (head (r 9)))) : derives G result.
Proof.
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G Q p q d old s r L C a h S0 V0 F cp N tree).
 eapply ArithmeticDevelopedReturnPrices.returns;[exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
   exact (and_left _ _ _ N)|apply ArithmeticDevelopedReturnCases.nonlambda;exact flat].
Qed.
Theorem zero_firing (last : derives G (Eq d Zero)) (unmarked_result : derives G (Eq h Zero)) : derives G result.
Proof.
 pose (row:=and_left _ _ _ (and_left _ _ _ N)).
 pose (M:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 assert (zero_row : derives G (entry (pars p) Zero (s 1) (r 9) a (s 10) Zero)).
 { eapply ArithmeticFactTransport.transport;[|exact row];repeat first[split|exact tt|apply eq_reflexivity|assumption]. }
 apply flat_from_tree;[eapply zero_tree|eapply unmarked];eassumption.
Qed.
(** A literal application or product on the last sweep supplies the
    root shape directly. Both subterms and their descendants are arbitrary. *)
Theorem binary_from_tree (product:bool) x y
 (root:derives G(Eq(r 9)(binary (if product then TPi else TApp) x y)))
 (tree:derives G(good p(s 1)(r 9)a)):derives G result.
Proof.
 apply flat_from_tree;[exact tree|].
 eapply (ArithmeticDevelopedRigidReturn.not_lambda G (if product then TPi else TApp) (ArithmeticTreeCodes.pair_term x y));
   [destruct product;discriminate|exact root].
Qed.
Theorem zero_binary (product:bool) x y (last:derives G(Eq d Zero))
 (root:derives G(Eq(r 9)(binary (if product then TPi else TApp) x y))):derives G result.
Proof.
 pose(M:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 apply (binary_from_tree product x y root).
 eapply zero_tree;[exact M|]. eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ N))];
   repeat first[split|exact tt|apply eq_reflexivity|exact last].
Qed.
Theorem normal_binary (product:bool) x y
 (root:derives G(Eq(r 9)(binary (if product then TPi else TApp) x y)))
 (ranked:derives G(ArithmeticDevelopedNormalClass.normal (ArithmeticUniformStampObservers.rank_size p)(p 4)(s 1)(r 9)a)):
 derives G result.
Proof.
 apply (binary_from_tree product x y root).
 eapply normal_tree;[exact(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)))|exact ranked].
Qed.
Theorem normal_firing
 (ranked:derives G(ArithmeticDevelopedNormalClass.normal (ArithmeticUniformStampObservers.rank_size p)(p 4)(s 1)(r 9)a))
 (unmarked_result:derives G(Eq h Zero)):derives G result.
Proof.
 pose (M:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 apply flat_from_tree;[exact(normal_tree G p _ _ _ M ranked)|].
 eapply unmarked;[exact M|]. eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ N))];
   repeat first[split|exact tt|apply eq_reflexivity|exact unmarked_result].
Qed.
Theorem unmarked_at_operators (operators : ArithmeticFusedOccurrenceCopyRootedDeadline.operators G grant p L s r d C a)
 (unmarked_result : derives G (Eq h Zero)) : derives G result.
Proof.
 apply flat_from_tree.
 - exact (ArithmeticFusedOccurrenceCopyRootedDeadline.at_firing G grant p q old s d r L C a h S0 E V0 F cp N operators).
 - eapply unmarked;[exact (and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)))|].
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ N))];
     repeat first[split|exact tt|apply eq_reflexivity|exact unmarked_result].
Qed.
End Firing.
End ArithmeticDevelopedClassifierBinary.
Print Assumptions ArithmeticDevelopedClassifierBinary.zero_tree.
Print Assumptions ArithmeticDevelopedClassifierBinary.zero_firing.
Print Assumptions ArithmeticDevelopedClassifierBinary.unmarked_at_operators.
Print Assumptions ArithmeticDevelopedClassifierBinary.normal_tree.
Print Assumptions ArithmeticDevelopedClassifierBinary.normal_firing.
Print Assumptions ArithmeticDevelopedClassifierBinary.zero_binary.
Print Assumptions ArithmeticDevelopedClassifierBinary.normal_binary.
Print Assumptions ArithmeticDevelopedClassifierBinary.binary_from_tree.
