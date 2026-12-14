(** A constructor can consume evidence specific to its actual sweep.
    Transport this evidence when opening a physical pass, its returned
    lambda, and the two recursive child rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 EAProofTactics ArithmeticUniformSweepProvenance ArithmeticUniformSweepEffects ArithmeticUniformSweepCall ArithmeticUniformSweepChildren ArithmeticUniformSweepBinary
 ArithmeticUniformSweep ArithmeticDevelopedClockedSweep ArithmeticRankStampShiftFrame StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticUniformStampObservers ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStep ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepLeaves ArithmeticUniformSweepWitness ArithmeticUniformContractumSupply
 ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticRankedNormalCap ArithmeticUniformSweepFamily ArithmeticUniformLambdaView ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticUniformRankedNodes
 ArithmeticParallelPassObservation.
Module ArithmeticDevelopedLocalCall.
Import ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details. Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation ready:=ArithmeticUniformSweepFamily.ready. Local Abbreviation lam:=(binary TLam). Local Abbreviation parts:=ArithmeticUniformLambdaView.parts.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation keep:=ArithmeticUniformSweepNodeFrame.header. Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest. Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Record evidence:=Evidence { holds:list formula->fs->fs->term->Type;
 later:forall G p q d J f,ext G J f->holds G p q d->holds J(ren f p)(ren f q)(rn f d);
 weaken:forall G H p q d,holds G p q d->holds(H::G)p q d }.
Arguments later {_ G p q d J f} _ _. Arguments weaken {_ G} H {p q d} _.
Section Cases.
Context {support:evidence}.
Local Abbreviation ticket:=(holds support).
Record methods A:=Methods {
 retained:forall G p q d b v s u x y l r h j,ticket G p q d->site G A p q d(shape b v)s u->
 derives G(details q(node(shape b v))(s 1)(s 2)(s 3)u x y)->derives G(results A p d(shape b v)s x y l r h j)->
 derives G(keep b x)->derives G(Eq u(source(dest b v)(out b s d x y l r h j)))->derives G(answer A p d(shape b v)s u);
 firing:forall G p q d old s r P,ticket G p q d->site G A p q d(Application old)s(r 9)->
 derives G(ArithmeticUniformSweepProvenance.call_edges q old s r)->derives G(ArithmeticUniformSweepProvenance.call A p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G(answer A p d(Application old)s(r 9)) }.
Import EAProofTactics.ProjectGet.
Definition install G A p q d old s u an bod y l r h j ll rr x z c i k P (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)) (F:derives G (parts p d (s 1) an bod l (s 6) ll rr x z c i k)) (P0:derives G (ready p P)):
 derives G (answer A p d (Application old) s u).
Proof.
 pose (w:=ArithmeticUniformSweepCall.fields q an bod l h y r j u ll rr x z c i k).
 eapply (firing A laws G p q d old s w P paid S);[apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact D]]|exact V|constructor].
 - get (supplied0 S).
 - exact P0.
 - exact (clauses S).
 - eapply right_equality;[exact (cap S)|apply reflexive].
 - get (supplied0 S).
 - eapply and_left;eapply and_left;eapply and_right;exact (supplied0 S).
 - exact C.
 - eapply (right_scope _ _ _ _ _ false old _ _ _ S);get D.
 - exact (destination _ _ _ _ _ _ _ (supplied0 S) (source_scoped S) (real S)).
 - get (and_left _ _ _ V).
 - get (and_right _ _ _ V).
 - exact F.
Qed.
Definition with_parts G A p q d old s u an bod y l r h j ll rr x z c i k (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)) (F:derives G (parts p d (s 1) an bod l (s 6) ll rr x z c i k)):
 derives G (answer A p d (Application old) s u).
Proof.
 eapply (ArithmeticUniformSweepFamily.allocate G p);intros K f P m ready0;rewrite answer_ren.
 eapply (install K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) (rn f ll) (rn f rr) (rn f x) (rn f z) (rn f c) (rn f i) (rn f k) P laws(later m paid));first [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact ready0|pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H|pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H|pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H|pose proof (m _ F) as H;rewrite ArithmeticUniformLambdaView.parts_ren in H;exact H].
Qed.
Theorem apply_call G A p q d old s u an bod y l r h j (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)):derives G (answer A p d (Application old) s u).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ V))) as fn.
 eapply (ArithmeticUniformLambdaView.observe G p d (s 1) an bod l (s 6) h _ (and_left _ _ _ (supplied0 S)) fn).
 intros K f ll rr x z c i k m F;rewrite answer_ren.
 eapply (with_parts K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) ll rr x z c i k laws(later m paid));first [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact F|pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H|pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H|pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H].
Qed.
Definition beta_case G A p q d old s u x y l r h j (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u x y)) (V:derives G (results A p d (Application old) s x y l r h j))
 (B:derives G (beta q x y u)):derives G (answer A p d (Application old) s u).
Proof.
 eapply (ArithmeticUniformSweepEffects.open_beta _ q x y u _ B);intros K f a b m E C;rewrite answer_ren.
 pose proof (m _ D) as DD;rewrite ArithmeticParallelPassViewSyntax.details_rename in DD;pose proof (m _ V) as VV;rewrite results_ren in VV.
 eapply (apply_call K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) a b (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) laws(later m paid) (lift _ _ _ _ _ _ _ _ _ _ m S));[eapply ArithmeticUniformSweepEffects.details_left;[exact E|exact DD]|apply and_intro;[eapply ArithmeticUniformSweepEffects.payload_endpoint;[exact E|eapply and_left;exact VV]|eapply and_right;exact VV]|exact C].
Qed.
Theorem choose G A p q d b v s u x y l r h j (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (results A p d (shape b v) s x y l r h j)):
 derives G (answer A p d (shape b v) s u).
Proof.
 destruct b.
 - eapply (retained A laws G p q d true v s u x y l r h j paid S D V);[apply eq_reflexivity|destruct v;do 2 eapply and_right;exact D].
 - eapply or_elim;[exact (and_right _ _ _ (and_right _ _ _ D))| |].
   + eapply (retained A laws _ p q d false v s u x y l r h j (weaken _ paid) (ArithmeticUniformSweepEffects.under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|eapply and_left;apply here|eapply and_right;apply here].
   + eapply (beta_case _ A p q d v s u x y l r h j laws(weaken _ paid) (ArithmeticUniformSweepEffects.under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|apply here].
Qed.
End Cases.
End ArithmeticDevelopedLocalCall.
Print Assumptions ArithmeticDevelopedLocalCall.choose.
