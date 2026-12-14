(** A tape for degrees c down to zero on the two tags of the actual binary
    source proof. The source frame, degree cap and original scopes are retained. *)
From ManuscriptArithmeticElaboration Require Export SourceRoundBudget.
From ManuscriptArithmeticElaboration Require Import SourceCapRoot.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassRounds Require RoundRun.
From ManuscriptPassSize Require RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticTypedSourceTreeViews
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerArithmetization ArithmeticDomainSyntax
 ArithmeticDoubleTowerDomain ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation env:=SourceCapInduction.env.
Local Abbreviation ceiling:=Storage.ceiling.
Definition wires (e:nat->term) H W S V D n:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (ceiling(e 0))
 (And(SourceCapPacket.joined (fun i=>up 2(env(e 0)(e 1)H W S V D(e 3)i))(up 2 n)(up 2(e 3))(Var 1)(Var 0))
     (RoundRun.result(job(act(up 2)e)(up 2 W)(up 2 S)(up 2 n)(Var 1)(Var 0)))).
Definition depth e H W S V D d:=BEx(e 0)(And(fact(sh(e 1))(Succ(sh(e 0)))Natural[sh d;Var 0])
 (wires(act sh e)(sh H)(sh W)(sh S)(sh V)(sh D)(Var 0))).
Definition graph e H W S V d:=BEx(cap(Succ V))(And(DegreeCaps.table(sh V)(sh W)(sh S)(Var 0))
 (depth(act sh e)(sh H)(sh W)(sh S)(sh V)(Var 0)(sh d))).
Definition original_table e H W V d:=BEx(cap(Succ W))(And(model(sh W)(Var 0)(Succ(sh W)))
 (graph(act sh e)(sh H)(sh W)(Var 0)(sh V)(sh d))).
Definition packet e d:=BEx(cap(Succ(ceiling(e 0))))(And(SubjectTags.model(sh(ceiling(e 0)))(Var 0))
 (original_table(act sh e)(Var 0)(sh(SourceCapRoot.raw_width(e 0)))(sh(SourceCapRoot.cap_width(e 0)))(sh d))).
Local Ltac retain G bound receipt:=
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact receipt];
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block 1 G bound F);pose(capPoint:=here J F)end;
 apply and_intro;[eapply and_left,here|].
Local Ltac move_frame mv frame0:=pose proof(mv _ frame0)as newFrame;rewrite SourceRoundBudget.frame_ren in newFrame.
Local Ltac move_model mv raw:=pose proof(mv _ raw)as newModel;rewrite model_rename in newModel.
Local Ltac move_fit mv fit:=pose proof(mv _ fit)as newFit;cbn[rename_formula]in newFit;rewrite SourceRoundBudget.width_ren in newFit.
Lemma on_wires G e H W S V D n (F:derives G(SourceRoundBudget.frame e))(raw:derives G(model W S(Succ W)))
 (width:derives G(Le W(SourceCapRoot.raw_width(e 0))))(bound:derives G(Le(e 3)W))
 (src:derives G(SourceCapPacket.packet(env(e 0)(e 1)H W S V D(e 3))n(e 3))):derives G(wires e H W S V D n).
Proof. eapply(ArithmeticBoundedBlockMapping.map_block 2);[|exact src].
 match goal with |-derives (?A::?J) _=>pose(mv:=under_block 2 G (ceiling(e 0))A);pose(p:=here J A)end.
 apply and_intro;[exact p|]. move_frame mv F. move_fit mv width. move_model mv raw.
 pose(pair:=and_right _ _ _ (and_left _ _ _ p)).
 eapply execute;[exact newFrame|exact newFit|exact(mv _ bound)|exact newModel|exact(and_left _ _ _ pair)|exact(and_right _ _ _ pair)].
Qed.
Lemma on_depth G e H W S V D d (F:derives G(SourceRoundBudget.frame e))(raw:derives G(model W S(Succ W)))
 (width:derives G(Le W(SourceCapRoot.raw_width(e 0))))(bound:derives G(Le(e 3)W))
 (src:derives G(SourceCapRoot.depth(e 0)(e 1)H W S V D(e 3)d)):derives G(depth e H W S V D d).
Proof. retain G (e 0) src. move_frame mv F. move_fit mv width. move_model mv raw.
 eapply on_wires;[exact newFrame|exact newModel|exact newFit|exact(mv _ bound)|exact(and_right _ _ _ capPoint)]. Qed.
Lemma on_graph G e H W S V d (F:derives G(SourceRoundBudget.frame e))(raw:derives G(model W S(Succ W)))
 (width:derives G(Le W(SourceCapRoot.raw_width(e 0))))(bound:derives G(Le(e 3)W))
 (src:derives G(SourceCapRoot.graph(e 0)(e 1)H W S V(e 3)d)):derives G(graph e H W S V d).
Proof. retain G (cap(Succ V)) src. move_frame mv F. move_fit mv width. move_model mv raw.
 eapply on_depth;[exact newFrame|exact newModel|exact newFit|exact(mv _ bound)|exact(and_right _ _ _ capPoint)]. Qed.
Lemma on_table G e H W V d (F:derives G(SourceRoundBudget.frame e))
 (width:derives G(Le W(SourceCapRoot.raw_width(e 0))))(bound:derives G(Le(e 3)W))
 (src:derives G(SourceCapRoot.original_table(e 0)(e 1)H W V(e 3)d)):derives G(original_table e H W V d).
Proof. retain G (cap(Succ W)) src. move_frame mv F. move_fit mv width.
 eapply on_graph;[exact newFrame|exact(and_left _ _ _ capPoint)|exact newFit|exact(mv _ bound)|exact(and_right _ _ _ capPoint)]. Qed.
Theorem from_packet G e d (F:derives G(SourceRoundBudget.frame e))(src:derives G(SourceCapRoot.packet(e 0)(e 1)(e 3)d)):
 derives G(packet e d).
Proof.
 pose(tree:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ F))).
 assert(degree:derives G(Le(e 3)(SourceCapRoot.raw_width(e 0)))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 tree)|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|apply ManuscriptArithmeticElaboration.Allocation.include_right]. }
 retain G (cap(Succ(ceiling(e 0)))) src. move_frame mv F.
 eapply on_table;[exact newFrame|unfold act,sh;rewrite SourceRoundBudget.width_ren;apply reflexive|exact(mv _ degree)|exact(and_right _ _ _ capPoint)].
Qed.
Definition joined e:=And(SourceRoundBudget.frame e)(packet e(nc 0)).
Theorem from_frame G e (F:derives G(SourceRoundBudget.frame e)):derives G(joined e).
Proof. apply and_intro;[exact F|]. eapply from_packet;[exact F|].
 eapply SourceCapRoot.from_original;[exact(and_left _ _ _ F)|exact(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ F)))]. Qed.
Definition slots W R p c t l h M b T i v j:=nth j[W;R;p;c;t;l;h;M;b;T;i;v] Zero.
Theorem from_matrix G Z (cut:derives G(ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted:derives G(embed ArithmeticCheckerArithmetization.A))
 (use:forall J f, extends G J f->forall R c t l h M b T i v,
 derives J(joined(slots(rn f(Var 0))R(rn f(Var 1))c t l h M b T i v))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply RankWindow.from_matrix;[exact cut|exact accepted|]. intros J f mv R c t l h M b T i v F.
 eapply(use _ _ mv R c t l h M b T i v),from_frame;exact F. Qed.
Print Assumptions from_packet.
Print Assumptions from_frame.
Print Assumptions from_matrix.

From ManuscriptPassRounds Require RoundRows RoundChain.
From ManuscriptArithmeticDecoration Require TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticBoundedDigits
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticQuantifierBlocks.
Lemma frame_bounded e:bounded(SourceRoundBudget.frame e).
Proof.
 unfold SourceRoundBudget.frame,RankWindow.input;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[unfold ArithmeticTypedSourceTreeViews.root_point;apply bounded_and;apply fact_bounded|].
 unfold RankWindow.fields;apply bounded_and;[apply ArithmeticTowerSyntax.segment_bounded|].
 apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and;constructor].
Qed.
Lemma packet_bounded e d:bounded(packet e d).
Proof.
 unfold packet;apply bounded_ex,bounded_and.
 - unfold SubjectTags.model,SubjectTags.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
 - unfold original_table;apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
   unfold graph;apply bounded_ex,bounded_and.
   { unfold DegreeCaps.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. }
   unfold depth;apply bounded_ex,bounded_and;[apply fact_bounded|].
   unfold wires;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and.
   { unfold SourceCapPacket.joined;apply bounded_and;[|apply fact_bounded].
     unfold PassScopePacket.fields;apply bounded_and.
     - unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
     - unfold PassScopes.pair;apply bounded_and;apply fact_bounded. }
   apply RoundChain.state_small;[apply RoundRows.edge_small|apply RoundRows.live_small].
Qed.
Definition inference e:=Imp(SourceRoundBudget.frame e)(joined e).
Lemma matrix e:bounded(inference e).
Proof. apply bounded_imp;[apply frame_bounded|apply bounded_and;[apply frame_bounded|apply packet_bounded]]. Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 12(inference(fun j=>Var(11-j))).
Theorem universal:derives [] sentence.
Proof. do 12 apply all_intro;apply imp_intro,from_frame,here. Qed.
Print Assumptions matrix.
Print Assumptions universal.
