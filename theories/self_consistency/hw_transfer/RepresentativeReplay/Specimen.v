(** Two real TH axiom instances, their modus ponens, and two generalizations.
    The older variable remains live across the inner binder; V uses the top
    coordinate of the younger variable. *)
From Stdlib Require Import List PArith.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Robinson Require FiniteFold.
From UniformLogic Require Branch.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Replay.
From ProofLines Require FormulaTable AxiomLookup Replay PinnedReplay.
From RepresentativeReplay Require Frame Trace.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module T := Hw.Theories.
Module P := Hw.Hilbert.
Module F := ProofLines.FormulaTable.
Module S := ProofLines.Replay.
Definition older := H.Var 1.
Definition hull := H.Fn1 0 (H.Var 0).
Definition first := H.Eq older older.
Definition second := H.Eq hull older.
Definition before := H.Rel2 0 older hull.
Definition after := H.Rel2 0 older older.
Definition body := H.Imp second (H.Iff before after).
Definition congruence := H.Imp first body.
Definition goal := H.All (H.All body).
Definition refl_tag := T.LEqRefl older.
Definition member_tag := T.LRel2 0 older older hull older.

Local Open Scope positive_scope.
Definition prefix : list (positive * F.node) :=
 [(1,F.Leaf second); (2,F.Leaf before); (3,F.Leaf after);
  (4,F.ImpIds 2 3); (5,F.ImpIds 3 2); (6,F.NotId 5);
  (7,F.ImpIds 4 6); (8,F.NotId 7); (9,F.ImpIds 1 8);
  (10,F.AllId 9); (11,F.AllId 10)].
Definition extra : list (positive * F.node) := [(12,F.Leaf first); (13,F.ImpIds 12 9)].
Definition lines :=
 [S.Row 12 (S.ByAx (AxiomLookup.LiteralTag refl_tag));
  S.Row 13 (S.ByAx (AxiomLookup.LiteralTag member_tag));
  S.Row 9 (S.ByMP 2 1); S.Row 10 (S.ByGen 3); S.Row 11 (S.ByGen 4)].
Definition target := 11.
Local Close Scope positive_scope.
Example target_value : PinnedReplay.target_value T.TH prefix target = Some goal.
Proof. reflexivity. Qed.
Example accepted : PinnedReplay.verify_for T.TH prefix target extra lines = true.
Proof. reflexivity. Qed.

Definition ordinary : P.proof_data T.axiom_tag :=
 [P.Line first (P.Ax refl_tag); P.Line congruence (P.Ax member_tag);
  P.Line body (P.MP 1 0); P.Line (H.All body) (P.Gen 2); P.Line goal (P.Gen 3)].
Lemma expansion base db : F.build T.TH prefix = Some base ->
 F.build_from T.TH base extra = Some db -> map (S.expand_line db) lines = ordinary.
Proof. intros [= <-] [= <-]; reflexivity. Qed.
Corollary packet_checked : ProofCode.check_code_for T.TH goal
 (ProofCode.encode_packet_code (ProofCode.Packet T.TH goal ordinary)) = true.
Proof.
 destruct (PinnedReplay.pinned_packet _ _ _ _ _ _ target_value accepted)
   as (base & db & pre & post & ok).
 now rewrite (expansion _ _ pre post) in ok.
Qed.

Local Definition paired {n} (p q : formula n) := neg (implication p (neg q)).
Local Lemma both {n} G (p q : formula n) :
 derives G p -> derives G q -> derives G (paired p q).
Proof.
 intros l r; apply implication_intro. eapply implication_elim; [|apply Branch.under;exact r].
 eapply implication_elim; [apply Branch.here | apply Branch.under;exact l].
Qed.
Local Opaque Graphs.member.
Local Lemma member_replace {n} G (x h y k z l : term n) :
 derives G (equal y z) -> derives G (equal k l) ->
 derives G (Graphs.member x h y k) -> derives G (Graphs.member x h z l).
Proof.
 intros code top edge.
 pose (A := Graphs.member (trename fsucc x) (trename fsucc h) (variable fzero) (trename fsucc k)).
 assert (Ia : forall u, instantiate A u = Graphs.member x h u k).
 { intro u; unfold instantiate,A; rewrite Language.edge_sub,!FiniteFold.instance_shift_term; reflexivity. }
 pose (B := Graphs.member (trename fsucc x) (trename fsucc h) (trename fsucc z) (variable fzero)).
 assert (Ib : forall u, instantiate B u = Graphs.member x h z u).
 { intro u; unfold instantiate,B; rewrite Language.edge_sub,!FiniteFold.instance_shift_term; reflexivity. }
 rewrite <- Ib; eapply equality_replace; [exact top|rewrite Ib,<-Ia].
 eapply equality_replace; [exact code|now rewrite Ia].
Qed.
Local Lemma member_leaf {n} G (x h y k : term n) :
 derives G (implication (paired (equal x x) (equal h h))
   (implication (paired (equal y x) (equal k h))
     (paired (implication (Graphs.member x h y k) (Graphs.member x h x h))
             (implication (Graphs.member x h x h) (Graphs.member x h y k))))).
Proof.
 apply implication_intro,implication_intro.
 destruct (HierarchyTest.Replay.split_negative_and _ _ _ (Branch.here (paired (equal x x) (equal h h) :: G) (paired (equal y x) (equal k h))))
   as [code top].
 apply both;apply implication_intro;eapply member_replace.
 - apply Branch.under;exact code.
 - apply Branch.under;exact top.
 - apply Branch.here.
 - apply Branch.under,FiniteFold.eq_sym_rule;exact code.
 - apply Branch.under,FiniteFold.eq_sym_rule;exact top.
 - apply Branch.here.
Qed.
Lemma leaves s : Trace.needed ordinary s.
Proof.
 set (v := Frame.descend (Frame.descend s)).
 change (Frame.proves v congruence /\ Frame.proves v first).
 set (x := Frame.valuation v (Frame.fresh s)).
 set (h := Frame.valuation v (S (Frame.fresh s))).
 set (k := Frame.valuation v (S (S (S (Frame.fresh s))))).
 split; [exact (member_leaf (Frame.context v) x h k k)|apply both;apply equality_refl].
Qed.
Theorem deduction s : Frame.proves s goal.
Proof.
 eapply Trace.pinned; [exact target_value|exact accepted|].
 intros base db pre post; rewrite (expansion base db pre post);apply leaves.
Qed.
Theorem at_capacity {n} (G : list (formula n)) (cap : term n) :
 derives G (Language.sentence (Carrier.segment cap) goal).
Proof. exact (deduction (Frame.root (Carrier.segment cap) G)). Qed.
Print Assumptions packet_checked.
Print Assumptions at_capacity.
