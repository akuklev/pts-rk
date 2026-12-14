(** At a booked classifier chart the only open constructor is a physical
    beta. Carry the preceding sweep history and the strict ranked-source
    prefix through the existential openings for this very application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticUniformSweepInduction ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepChildren
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepLeaves ArithmeticUniformSweepStructural ArithmeticUniformSweepNodeFrame
 ArithmeticUniformSweepFamily ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticUniformSweepCall ArithmeticUniformSweepEffects ArithmeticUniformSweepBinary ArithmeticUniformLambdaView
 ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticUniformSweep
 ArithmeticUniformRankedNodes ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopySweepRows ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyUniform
 ArithmeticFusedOccurrenceCopyRetain ArithmeticFusedOccurrenceCopySweepClosure ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedSweepPredecessor ArithmeticDevelopedClassifierLaunch
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedDeclarationGate ArithmeticDevelopedBookedChart ArithmeticProjectedSweepWindow
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds.
Module ArithmeticDevelopedClassifierSites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectGet.
Local Abbreviation fs := (nat -> term).
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn := rename_term.
Local Abbreviation fixed := ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass := ArithmeticUniformSweepInduction.pass.
Local Abbreviation config := ArithmeticUniformSweepInduction.config.
Local Abbreviation prefix := ArithmeticDevelopedSweepPredecessor.prefix.
Local Abbreviation line := ArithmeticDevelopedHistoryClock.line.
Local Abbreviation shape := ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation app := ArithmeticUniformSweepBetaSource.app.
Local Abbreviation label := ArithmeticUniformSweepBetaSource.label.
Local Abbreviation worker := ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert := ArithmeticUniformContractumSupply.certified.
Local Abbreviation frame := ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation post := ArithmeticUniformSweepBeta.post.
Local Abbreviation edges := ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation call := ArithmeticUniformSweepProvenance.call.
Local Abbreviation step := ArithmeticUniformSweepWitness.transition.
Local Abbreviation details := ArithmeticParallelPassViewSyntax.details.
Local Abbreviation header := ArithmeticUniformSweepNodeFrame.header.
Local Abbreviation dest := ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out := ArithmeticUniformSweepNodeFrame.out.
Local Abbreviation released := ArithmeticFusedOccurrenceCopyPolicy.open_site.
Local Abbreviation unroll := ArithmeticFusedOccurrenceCopyPolicy.open_results.
Local Abbreviation lexical := ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation query := ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation core Q := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested lexical Q) Q).
Local Abbreviation clocked := ArithmeticFusedOccurrenceCopyPolicy.observed.

Section Chart.
Context (R P : ArithmeticRankedOccurrenceInduction.motive).
Local Notation Q := (query R).
Local Notation A := (clocked Q P).
Local Abbreviation previous e := (line A (fixed e) (e 5) (e 10) (e 4)).

(** All coordinates of the firing chart are images of the named chart.
    The clocked site and child call retain origin and both child payloads
    in the same contractum context as the history and strict prefix. *)
Definition firing G (root : fs) := forall J f e old s r L C a h,
 let p := fixed e in let q := pass e in let d := e 4 in
 mv G J f -> (forall j, e j = rn f (root j)) ->
 derives J (previous e) -> derives J (prefix A e (source (Application old) s)) ->
 derives J (allowed P p q) -> site J A p q d (Application old) s (r 9) ->
 derives J (edges q old s r) -> derives J (call A p d old s r) ->
 frame J p old s d r L -> derives J (ArithmeticUniformSweepBetaSource.align s r) ->
 derives J (cert (worker p s r d) C a h) -> derives J (post p s r d a h) ->
 derives J (step (core Q) p (s 1) (app s) (label s) (s 10) Zero (r 9) a h).

Section Actual.
Context (Root : list formula) (root : fs) (fire : firing Root root).
Record position G (e : fs) k s := Position {
 index : nat -> nat; context : mv Root G index; coordinates : forall i, e i = rn index (root i);
 history : derives G (previous e); smaller : derives G (prefix A e (source k s)) }.
Arguments Position {G e k s}.
Local Lemma move_position G e k s J f (m : mv G J f) (at0 : position G e k s) :
 position J (ren f e) k (ren f s).
Proof.
 destruct at0 as [j old same past prior].
 refine (Position (fun i => f (j i)) (ArithmeticSourceStageSelection.compose _ _ _ _ _ old m) _ _ _).
 - intro i;unfold ren;rewrite same;apply rename_term_comp.
 - pose proof (m _ past) as h;rewrite ArithmeticDevelopedHistoryClock.line_ren in h;exact h.
 - pose proof (m _ prior) as h;unfold prefix in h;rewrite ArithmeticInductionSyntax.before_rename,
     ArithmeticRankedOccurrenceInduction.property_rename,ArithmeticRankStampShiftFrame.source_rename in h;exact h.
Qed.
Local Lemma under_position G e k s F (at0 : position G e k s) : position (F::G) e k s.
Proof.
 destruct at0 as [j old same past prior]. refine (Position j _ same (under _ _ _ past) (under _ _ _ prior)).
 intros B b;apply under,old,b.
Qed.

Lemma leaf G p q d v s u (S : site G A p q d (Leaf v) s u) :
 derives G (ArithmeticUniformSweepWitness.edge A p (s 1) (source (Leaf v) s) (stamp (Leaf v) s)
   (grade (Leaf v) s) Zero (source (Leaf v) s) (stamp (Leaf v) s) Zero).
Proof.
 apply ArithmeticLiftedPassInvariant.trace_in;[apply ArithmeticFusedOccurrenceCopySweep.edge_in|eapply ArithmeticLiftedPassEdges.leaf;exact S].
 - apply ArithmeticFusedOccurrenceCopyPolicy.close_edge;eapply ArithmeticFusedOccurrenceCopyUniform.leaf;exact (released _ _ _ _ _ _ _ _ _ S).
 - apply ArithmeticFusedOccurrenceCopySweepRows.leaf.
Qed.
Lemma descend G p q d b v s u (S : site G A p q d (shape b v) s u) :
 derives G (ArithmeticUniformSweepChildren.origins A p (shape b v) s).
Proof.
 pose proof (ArithmeticFusedOccurrenceCopyUniform.descend G Q p q d b v s u (released _ _ _ _ _ _ _ _ _ S)) as children.
 apply and_intro;apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,
   ArithmeticFusedOccurrenceCopyPolicy.close_origin;[eapply and_left|eapply and_right];exact children.
Qed.
Lemma retained G p q d b v s u x y l r h j (S : site G A p q d (shape b v) s u)
 (D : derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (V : derives G (results A p d (shape b v) s x y l r h j)) (H : derives G (header b x))
 (E : derives G (Eq u (source (dest b v) (out b s d x y l r h j)))) :
 derives G (answer A p d (shape b v) s u).
Proof.
 pose proof (supplied0 S) as m;pose proof (and_left _ _ _ V) as left;pose proof (and_right _ _ _ V) as right.
 pose proof (destination G p q d _ _ _ m (source_scoped S) (real S)) as sc.
 assert (F:ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j).
 { constructor;[get m|exact (parent S)|exact (clauses S)|get m| |exact H|get left|get right].
   eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply eq_reflexivity|split;[exact E|exact tt]]. }
 eapply ArithmeticUniformSweepLeaves.endpoint;[apply symmetry;exact E|].
 eapply ArithmeticUniformSweepWitness.pack;[exact (ArithmeticUniformSweepStructural.advance _ _ _ _ _ _ _ _ _ _ _ _ F)|].
 pose (old:=released _ _ _ _ _ _ _ _ _ S). pose (kids:=unroll _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose (routes:=ArithmeticFusedOccurrenceCopySweepClosure.retained R P G p q d b v s u x y l r h j
   (ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ S) old kids F).
 pose (base:=ArithmeticFusedOccurrenceCopyUniform.retained G Q p q d b v s u x y l r h j old kids F
   (ArithmeticFusedOccurrenceCopyRetain.root G Q p q d b v s u x y l r h j old F routes)).
 pose (paid:=ArithmeticFusedOccurrenceCopyPolicy.close_step _ Q P _ _ _ _ _ _ _ _ _ base).
 pose (swept:=ArithmeticFusedOccurrenceCopySweep.move _ _ _ _ _ _ _ _ _ _ _ paid
   (ArithmeticFusedOccurrenceCopySweepRows.retain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S F)).
 apply and_intro;[apply ArithmeticLiftedPassInvariant.origin_in;eapply and_left;exact swept|].
 apply ArithmeticLiftedPassInvariant.trace_in;[eapply and_right;exact swept|exact (ArithmeticLiftedPassEdges.retained _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S D V F)].
Qed.

Lemma comparison G p q d old s r L
 (S : site G A p q d (Application old) s (r 9))
 (V : derives G (call A p d old s r)) (F : frame G p old s d r L) :
 derives G (ArithmeticUniformSweepBetaSource.align s r).
Proof.
 exact (ArithmeticFusedOccurrenceCopyMotive.compare _ _ _ _ _ _ _ _ _ _
   (released _ _ _ _ _ _ _ _ _ S) (unroll _ _ _ _ _ _ _ _ _ _ _ _ _ V) F).
Qed.

Local Lemma contracted G e old s r L (pos : position G e (Application old) s)
 (S : site G A (fixed e) (pass e) (e 4) (Application old) s (r 9))
 (D : derives G (edges (pass e) old s r)) (V : derives G (call A (fixed e) (e 4) old s r))
 (F : frame G (fixed e) old s (e 4) r L) : derives G (answer A (fixed e) (e 4) (Application old) s (r 9)).
Proof.
 pose (eq0:=comparison _ _ _ _ _ _ _ _ S V F).
 eapply (ArithmeticUniformSweepBeta.advance _ _ _ _ _ _ _ _ F eq0);intros K f C l h m cp N;rewrite answer_ren.
 eapply ArithmeticUniformSweepWitness.pack;[exact N|].
 pose (ss:=lift _ _ _ _ _ _ _ _ _ _ m S).
 pose proof (m _ V) as vv;rewrite ArithmeticLiftedPassEdges.call_ren in vv.
 pose proof (m _ D) as dd;rewrite ArithmeticLiftedPassEdges.call_edges_ren in dd.
 pose (ff:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m F).
 pose proof cp as copy;rewrite (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ f)) in copy.
 destruct (move_position _ _ _ _ _ _ m pos) as [idx ctx coords past prior].
 pose (base:=fire K idx (ren f e) old (ren f s) (ren f r) _ C l h ctx coords past prior
   (ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ ss) ss
   dd vv ff (m _ eq0) copy N).
 pose (paid:=ArithmeticFusedOccurrenceCopyPolicy.close_step _ Q P _ _ _ _ _ _ _ _ _ base).
 pose (swept:=ArithmeticFusedOccurrenceCopySweep.move _ _ _ _ _ _ _ _ _ _ _ paid (ArithmeticFusedOccurrenceCopySweepRows.beta K (fixed (ren f e)) (rn f (s 1)) old (ren f s) (rn f (r 9)) l)).
 apply and_intro;[apply ArithmeticLiftedPassInvariant.origin_in;eapply and_left;exact swept|].
 apply ArithmeticLiftedPassInvariant.trace_in;[eapply and_right;exact swept|exact (ArithmeticLiftedPassEdges.copied _ _ _ _ _ _ _ _ _ S D V F K f C l h m cp N)].
Qed.
Local Abbreviation lam := (binary TLam).
Local Abbreviation parts := ArithmeticUniformLambdaView.parts.
Local Abbreviation ready := ArithmeticUniformSweepFamily.ready.
Local Abbreviation beta := ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation payload := ArithmeticUniformSweepWitness.payload.
Local Abbreviation output := ArithmeticUniformSweepWitness.output.
Local Abbreviation outputs := ArithmeticUniformSweepChildren.outputs.
Local Abbreviation first_ren := ArithmeticUniformSweepBinary.first_ren.
Local Abbreviation second_ren := ArithmeticUniformSweepBinary.second_ren.
Local Abbreviation ih := ArithmeticUniformSweepBinary.ih.
(* The position follows the ranked source through the lambda view and frame allocation. *)
Local Lemma install G e old s u an bod y l r h j ll rr x z c i k setup (paid:position G e (Application old) s) (S:site G A (fixed e) (pass e) (e 4) (Application old) s u)
 (D:derives G (details (pass e) AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A (fixed e) (e 4) (Application old) s (lam an bod) y l r h j))
 (C:derives G (ArithmeticParallelPassViewSyntax.contracted (pass e) bod y u)) (F:derives G (parts (fixed e) (e 4) (s 1) an bod l (s 6) ll rr x z c i k)) (P0:derives G (ready (fixed e) setup)):
 derives G (answer A (fixed e) (e 4) (Application old) s u).
Proof.
 pose (w:=ArithmeticUniformSweepCall.fields (pass e) an bod l h y r j u ll rr x z c i k).
 eapply (contracted G e old s w setup paid S);[apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact D]]|exact V|constructor].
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
Local Lemma with_parts G e old s u an bod y l r h j ll rr x z c i k (paid:position G e (Application old) s) (S:site G A (fixed e) (pass e) (e 4) (Application old) s u)
 (D:derives G (details (pass e) AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A (fixed e) (e 4) (Application old) s (lam an bod) y l r h j))
 (C:derives G (ArithmeticParallelPassViewSyntax.contracted (pass e) bod y u)) (F:derives G (parts (fixed e) (e 4) (s 1) an bod l (s 6) ll rr x z c i k)):
 derives G (answer A (fixed e) (e 4) (Application old) s u).
Proof.
 eapply (ArithmeticUniformSweepFamily.allocate G (fixed e));intros K f setup m ready0;rewrite answer_ren.
 eapply (install K (ren f e) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) (rn f ll) (rn f rr) (rn f x) (rn f z) (rn f c) (rn f i) (rn f k) setup (move_position _ _ _ _ _ _ m paid));first
   [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact ready0
   |pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H
   |pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H
   |pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H
   |pose proof (m _ F) as H;rewrite ArithmeticUniformLambdaView.parts_ren in H;exact H].
Qed.
Local Lemma apply_call G e old s u an bod y l r h j (paid:position G e (Application old) s) (S:site G A (fixed e) (pass e) (e 4) (Application old) s u)
 (D:derives G (details (pass e) AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A (fixed e) (e 4) (Application old) s (lam an bod) y l r h j))
 (C:derives G (ArithmeticParallelPassViewSyntax.contracted (pass e) bod y u)):derives G (answer A (fixed e) (e 4) (Application old) s u).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ V))) as fn.
 eapply (ArithmeticUniformLambdaView.observe G (fixed e) (e 4) (s 1) an bod l (s 6) h _ (and_left _ _ _ (supplied0 S)) fn).
 intros K f ll rr x z c i k m F;rewrite answer_ren.
 eapply (with_parts K (ren f e) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) ll rr x z c i k (move_position _ _ _ _ _ _ m paid));first
   [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact F
   |pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H
   |pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H
   |pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H].
Qed.
Local Lemma beta_case G e old s u x y l r h j (paid:position G e (Application old) s) (S:site G A (fixed e) (pass e) (e 4) (Application old) s u)
 (D:derives G (details (pass e) AppNode (s 1) (s 2) (s 3) u x y)) (V:derives G (results A (fixed e) (e 4) (Application old) s x y l r h j))
 (B:derives G (beta (pass e) x y u)):derives G (answer A (fixed e) (e 4) (Application old) s u).
Proof.
 eapply (ArithmeticUniformSweepEffects.open_beta _ (pass e) x y u _ B);intros K f a b m E C;rewrite answer_ren.
 pose proof (m _ D) as DD;rewrite ArithmeticParallelPassViewSyntax.details_rename in DD;pose proof (m _ V) as VV;rewrite results_ren in VV.
 eapply (apply_call K (ren f e) old (ren f s) (rn f u) a b (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) (move_position _ _ _ _ _ _ m paid) (lift _ _ _ _ _ _ _ _ _ _ m S));[eapply ArithmeticUniformSweepEffects.details_left;[exact E|exact DD]|apply and_intro;[eapply ArithmeticUniformSweepEffects.payload_endpoint;[exact E|eapply and_left;exact VV]|eapply and_right;exact VV]|exact C].
Qed.
Local Lemma choose G e b v s u x y l r h j (paid:position G e (shape b v) s) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (results A (fixed e) (e 4) (shape b v) s x y l r h j)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 destruct b.
 - eapply (retained G (fixed e) (pass e) (e 4) true v s u x y l r h j S D V);[apply eq_reflexivity|destruct v;do 2 eapply and_right;exact D].
 - eapply or_elim;[exact (and_right _ _ _ (and_right _ _ _ D))| |].
   + eapply (retained _ (fixed e) (pass e) (e 4) false v s u x y l r h j (ArithmeticUniformSweepEffects.under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|eapply and_left;apply here|eapply and_right;apply here].
   + eapply (beta_case _ e v s u x y l r h j (under_position _ _ _ _ _ paid) (ArithmeticUniformSweepEffects.under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|apply here].
Qed.
(* Recurse on both mapped children while retaining the parent position for the final head test. *)
Local Lemma with_left G e b v s u x y l h (paid:position G e (shape b v) s) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (L:derives G (payload A (fixed e) (e 4) (s 1) (s 2) (s 4) (s 6) (first_flag (shape b v) s) x l h))
 (right_output:derives G (output A (fixed e) (e 4) (next (node (shape b v)) (s 1)) (s 3) (s 5) (s 7) (second_flag (shape b v) s) y)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact right_output|];intros K f rr j m right;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ L) as ll;rewrite ArithmeticUniformSweepWitness.payload_ren,first_ren in ll.
 rewrite next_rename,second_ren in right;eapply (choose K (ren f e) b v (ren f s) (rn f u) (rn f x) (rn f y) (rn f l) rr (rn f h) j (move_position _ _ _ _ _ _ m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) dd);apply and_intro;assumption.
Qed.
Local Lemma both G e b v s u x y (paid:position G e (shape b v) s) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (outputs A (fixed e) (e 4) (shape b v) s x y)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact (and_left _ _ _ V)|];intros K f l h m left;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ (and_right _ _ _ V)) as rr;rewrite ArithmeticUniformSweepWitness.output_ren,next_rename,second_ren in rr.
 rewrite first_ren in left;exact (with_left K (ren f e) b v (ren f s) (rn f u) (rn f x) (rn f y) l h (move_position _ _ _ _ _ _ m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) dd left rr).
Qed.
Local Lemma literal G e b v s u x y (paid:position G e (shape b v) s) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 eapply both;[exact paid|exact S|exact D|].
 eapply (ArithmeticUniformSweepChildren.recurse G A e b v s x y (and_left _ _ _ (supplied0 S)) (parent S) (checked S) (cap S) (source_scoped S) (descend _ _ _ _ _ _ _ _ S));[eapply and_left;exact D|eapply and_left;eapply and_right;exact D|eapply and_left;exact I|eapply and_right;exact I].
Qed.
Local Lemma node_case G e b v s u (paid:position G e (shape b v) s) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 pose (k:=shape b v);pose (z:=node k);pose proof (ArithmeticParallelPassNodeView.node G (pass e) z (s 1) (s 2) (s 3) u (and_left _ _ _ (and_right _ _ _ (supplied0 S))) ltac:(destruct b,v;exact (real S))) as view.
 eapply (ArithmeticParallelPassNodeAgreement.open_view _ _ _ _ _ _ _ _ view);intros K f m x y details0;rewrite answer_ren;pose proof (m _ I) as ii;rewrite ArithmeticUniformSweepBinary.ih_ren in ii.
 eapply (literal K (ren f e) b v (ren f s) (rn f u) x y (move_position _ _ _ _ _ _ m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) details0 ii).
Qed.

(** Specialize structural induction on an actual chart with its previous history. *)
Theorem sites (past : derives Root (previous root)) : ArithmeticDevelopedSweepPredecessor.sites Root A root.
Proof.
 intros J f e k s u more coords prior view kids.
 assert (h : derives J (previous e)).
 { pose proof (more _ past) as h;rewrite ArithmeticDevelopedHistoryClock.line_ren in h.
   rewrite (coords 5),(coords 10),(coords 4).
   erewrite (ArithmeticDevelopedHistoryClock.line_ext A (fixed e) (ren f (fixed root)));
   [exact h|intro j;apply coords]. }
 pose (pos:=Position f more coords h prior).
 destruct k as [v|v|v].
 - eapply (ArithmeticUniformSweepLeaves.advance J A (fixed e) (pass e) v s (e 4) u);
   [eapply and_left;exact (supplied0 view)|eapply and_left;eapply and_right;exact (supplied0 view)|
    exact (real view)|exact (parent view)| |exact (checked view)|
    apply and_intro;[exact (before view)|exact (leaf _ _ _ _ _ _ _ view)]].
   eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact (cap view)|
    apply ArithmeticOrderDeductions.successor_right,ArithmeticOrderDeductions.reflexive].
 - destruct kids as [left right]. apply (node_case J e true v s u pos view);apply and_intro;assumption.
 - destruct kids as [left right]. apply (node_case J e false v s u pos view);apply and_intro;assumption.
Qed.
End Actual.

Definition at_age G p q limit := forall J f d, mv G J f -> derives J (Le (Succ d) (rn f limit)) ->
 derives J (line A (ren f p) (rn f (q 0)) (rn f (q 5)) d) ->
 firing J (config (ren f p) (ren f q) d).
Theorem constructors G p q limit (hit : at_age G p q limit) :
 ArithmeticDevelopedSweepPredecessor.constructors G A p q limit.
Proof.
 intros J f d more time past. apply sites;[exact (hit J f d more time past)|].
 rewrite (ArithmeticDevelopedHistoryClock.line_ext A _ (ren f p) _ _ _
   (ArithmeticUniformSweep.fixed_slot (ren f p) (ren f q) d)). exact past.
Qed.
End Chart.

(** The launch supplies the table booking, installed permission and original marked tree. *)
Definition booked_firings G R X v pass0 n raw i := forall J f Z P w base Q U D V T oh th mark flag,
 let Y := ArithmeticSelectedStampWitness.ren f X in
 let p := ArithmeticFusedSelectedIndexedSupply.observer base Q U (ArithmeticFusedSelectedQuerySource.cap Y w) in
 let q := ArithmeticTypedSourceParallelContractum.shared (ArithmeticProjectedSweepWindow.end_value (rn f v)) (ArithmeticParallelPassBounds.acted f pass0) in
 let policy := ArithmeticDevelopedDeclarationGate.permit Y Z P w base Q U D V T oh th in mv G J f ->
 derives J (ArithmeticDevelopedBookedChart.booked p q (rn f i) (rn f n) (rn f raw) mark Zero flag) ->
 derives J (allowed policy p q) -> derives J (ArithmeticFusedOccurrenceCopyTreeLive.good (query R) p (rn f n) (rn f raw) mark) ->
 at_age R policy J p q (rn f i).
Theorem at_launch G R X v pass0 n raw i (hit : booked_firings G R X v pass0 n raw i) :
 ArithmeticDevelopedClassifierLaunch.constructors G R X v pass0 n raw i.
Proof.
 intros J f Z P w base Q U D V T oh th mark flag;cbn zeta;intros more book permit tree.
 apply constructors. exact (hit J f Z P w base Q U D V T oh th mark flag more book permit tree).
Qed.
End ArithmeticDevelopedClassifierSites.
Print Assumptions ArithmeticDevelopedClassifierSites.leaf.
Print Assumptions ArithmeticDevelopedClassifierSites.descend.
Print Assumptions ArithmeticDevelopedClassifierSites.retained.
Print Assumptions ArithmeticDevelopedClassifierSites.comparison.
Print Assumptions ArithmeticDevelopedClassifierSites.sites.
Print Assumptions ArithmeticDevelopedClassifierSites.constructors.
Print Assumptions ArithmeticDevelopedClassifierSites.at_launch.
