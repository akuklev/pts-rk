(** Run the structural induction at a fixed sweep clock. The same local
    evidence reaches both recursive children, and then the actual retained
    constructor or beta frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepWitness ArithmeticUniformSweepChildren ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepEffects ArithmeticUniformSweepInduction ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepBinary ArithmeticDevelopedLocalCall ArithmeticDevelopedClockedSweep ArithmeticUniformSweep ArithmeticUniformSweepLeaves ArithmeticOrderDeductions ArithmeticRankStampShiftFrame.
Module ArithmeticDevelopedLocalSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation first_ren:=ArithmeticUniformSweepBinary.first_ren. Local Abbreviation second_ren:=ArithmeticUniformSweepBinary.second_ren.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation payload:=ArithmeticUniformSweepWitness.payload.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation outputs:=ArithmeticUniformSweepChildren.outputs.
Local Abbreviation action:=ArithmeticUniformSweepInduction.action.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Section Constructors.
Context {support:ArithmeticDevelopedLocalCall.evidence}.
Local Abbreviation ticket:=(ArithmeticDevelopedLocalCall.holds support).
Local Abbreviation later:=ArithmeticDevelopedLocalCall.later.
Local Abbreviation motive:=ArithmeticUniformSweepInduction.motive.
Local Abbreviation ih:=ArithmeticUniformSweepBinary.ih.
Record methods A:=Methods {
 ends:ArithmeticDevelopedLocalCall.methods (support:=support) A;
 leaf:forall G p q d v s u,ticket G p q d->site G A p q d(Leaf v)s u->
 derives G(ArithmeticUniformSweepWitness.edge A p(s 1)(source(Leaf v)s)(stamp(Leaf v)s)(grade(Leaf v)s)Zero(source(Leaf v)s)(stamp(Leaf v)s)Zero);
 children:forall G p q d b v s u,ticket G p q d->site G A p q d(shape b v)s u->derives G(ArithmeticUniformSweepChildren.origins A p(shape b v)s) }.
Definition with_left G A p q d b v s u x y l h (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (L:derives G (payload A p d (s 1) (s 2) (s 4) (s 6) (first_flag (shape b v) s) x l h))
 (R:derives G (output A p d (next (node (shape b v)) (s 1)) (s 3) (s 5) (s 7) (second_flag (shape b v) s) y)):
 derives G (answer A p d (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact R|];intros K f rr j m right;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ L) as ll;rewrite ArithmeticUniformSweepWitness.payload_ren,first_ren in ll.
 rewrite next_rename,second_ren in right;eapply (ArithmeticDevelopedLocalCall.choose K A (ren f p) (ren f q) (rn f d) b v (ren f s) (rn f u) (rn f x) (rn f y) (rn f l) rr (rn f h) j (ends A laws)(later m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) dd);apply and_intro;assumption.
Qed.
Definition both G A p q d b v s u x y (laws:methods A)(paid:ticket G p q d) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (outputs A p d (shape b v) s x y)):
 derives G (answer A p d (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact (and_left _ _ _ V)|];intros K f l h m left;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ (and_right _ _ _ V)) as rr;rewrite ArithmeticUniformSweepWitness.output_ren,next_rename,second_ren in rr.
 rewrite first_ren in left;exact (with_left K A (ren f p) (ren f q) (rn f d) b v (ren f s) (rn f u) (rn f x) (rn f y) l h laws(later m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) dd left rr).
Qed.
Definition literal G A e b v s u x y (laws:methods A)(paid:ticket G(fixed e)(pass e)(e 4)) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 eapply both;[exact laws|exact paid|exact S|exact D|].
 eapply (ArithmeticUniformSweepChildren.recurse G A e b v s x y (and_left _ _ _ (supplied0 S)) (parent S) (checked S) (cap S) (source_scoped S) (children A laws _ _ _ _ _ _ _ _ paid S));[eapply and_left;exact D|eapply and_left;eapply and_right;exact D|eapply and_left;exact I|eapply and_right;exact I].
Qed.
Theorem node_case G A e b v s u (laws:methods A)(paid:ticket G(fixed e)(pass e)(e 4)) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 pose (k:=shape b v);pose (z:=node k);pose proof (ArithmeticParallelPassNodeView.node G (pass e) z (s 1) (s 2) (s 3) u (and_left _ _ _ (and_right _ _ _ (supplied0 S))) ltac:(destruct b,v;exact (real S))) as view.
 eapply (ArithmeticParallelPassNodeAgreement.open_view _ _ _ _ _ _ _ _ view);intros K f m x y details0;rewrite answer_ren;pose proof (m _ I) as ii;rewrite ArithmeticUniformSweepBinary.ih_ren in ii.
 eapply (literal K A (ren f e) b v (ren f s) (rn f u) x y laws(later m paid) (lift _ _ _ _ _ _ _ _ _ _ m S) details0 ii).
Qed.
Theorem sites G A root (laws:methods A)
 (available:forall J f e,ext G J f->(forall i,e i=rn f(root i))->ticket J(fixed e)(pass e)(e 4)):
 ArithmeticDevelopedClockedSweep.sites G A root.
Proof.
 intros J f e k s u more ids view rec.
 pose(paid:=available J f e more ids).
 destruct k as [v|v|v].
 - eapply(ArithmeticUniformSweepLeaves.advance J A(fixed e)(pass e)v s(e 4)u);
   [eapply and_left;exact(supplied0 view)|eapply and_left;eapply and_right;exact(supplied0 view)|exact(real view)|exact(parent view)| |exact(checked view)|
   apply and_intro;[exact(before view)|exact(leaf A laws _ _ _ _ _ _ _ paid view)]].
   eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact(cap view)|apply ArithmeticOrderDeductions.successor_right,ArithmeticOrderDeductions.reflexive].
 - destruct rec as [L R];eapply(node_case J A e true v s u laws paid view);apply and_intro;assumption.
 - destruct rec as [L R];eapply(node_case J A e false v s u laws paid view);apply and_intro;assumption.
Qed.
End Constructors.
End ArithmeticDevelopedLocalSweep.
Print Assumptions ArithmeticDevelopedLocalSweep.sites.
