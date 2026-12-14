(** Run the first literal degree on the very pair recovered by the source
    induction. The initial degree is the original proof code. *)
From ManuscriptArithmeticElaboration Require Export SourceCapRoot.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptFixedPass Require Endpoint.
From ManuscriptArithmeticPass Require Workspace Packets DegreeProgram.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticTypedSourceTreeViews
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation sh:=shift_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation env:=SourceCapInduction.env.
Local Abbreviation ceiling:=Storage.ceiling.
Definition wires Q R H W S V D c n:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (ceiling Q)
 (And(SourceCapPacket.joined (fun i=>up 2(env Q R H W S V D c i))(up 2 n)(up 2 c)(Var 1)(Var 0))
     (Endpoint.result(up 2 W)(up 2 c)(up 2 n)(Var 1)(Var 0))).
Definition measured Q R H W S V D c d:=BEx Q (And(fact(sh R)(Succ(sh Q))Natural[sh d;Var 0])
 (wires(sh Q)(sh R)(sh H)(sh W)(sh S)(sh V)(sh D)(sh c)(Var 0))).
Definition graph Q R H W S V c d:=BEx(cap(Succ V))(And(DegreeCaps.table(sh V)(sh W)(sh S)(Var 0))
 (measured(sh Q)(sh R)(sh H)(sh W)(sh S)(sh V)(Var 0)(sh c)(sh d))).
Definition table Q R H W V c d:=BEx(cap(Succ W))(And(model(sh W)(Var 0)(Succ(sh W)))
 (graph(sh Q)(sh R)(sh H)(sh W)(Var 0)(sh V)(sh c)(sh d))).
Definition result Q R c d:=BEx(cap(Succ(ceiling Q)))(And(SubjectTags.model(sh(ceiling Q))(Var 0))
 (table(sh Q)(sh R)(Var 0)(sh(SourceCapRoot.raw_width Q))(sh(SourceCapRoot.cap_width Q))(sh c)(sh d))).

Local Ltac retain k G bound source:=
 eapply(ArithmeticBoundedBlockMapping.map_block k);[|exact source];
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block k G bound F);pose(capPoint:=here J F) end;
 apply and_intro;[eapply and_left,here|].
Local Ltac lift_model mv raw H:=pose proof(mv _ raw)as H;rewrite model_rename in H.

Lemma run_wires G Q R H W S V D c n (raw:derives G(model W S(Succ W)))(degree:derives G(Le c W))
 (source:derives G(SourceCapPacket.packet(env Q R H W S V D c)n c)):derives G(wires Q R H W S V D c n).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 2);[|exact source].
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block 2 G (ceiling Q) F);pose(capPoint:=here J F) end.
 apply and_intro;[exact capPoint|]. eapply Endpoint.construct.
 apply and_intro;[exact(mv _ degree)|]. apply and_intro;[lift_model mv raw later;exact later|].
 exact(and_right _ _ _ (and_left _ _ _ capPoint)).
Qed.
Lemma run_depth G Q R H W S V D c d (raw:derives G(model W S(Succ W)))(degree:derives G(Le c W))
 (source:derives G(SourceCapRoot.depth Q R H W S V D c d)):derives G(measured Q R H W S V D c d).
Proof. retain 1 G Q source. lift_model mv raw later.
 eapply run_wires;[exact later|exact(mv _ degree)|exact(and_right _ _ _ capPoint)]. Qed.
Lemma run_graph G Q R H W S V c d (raw:derives G(model W S(Succ W)))(degree:derives G(Le c W))
 (source:derives G(SourceCapRoot.graph Q R H W S V c d)):derives G(graph Q R H W S V c d).
Proof. retain 1 G (cap(Succ V)) source. lift_model mv raw later.
 eapply run_depth;[exact later|exact(mv _ degree)|exact(and_right _ _ _ capPoint)]. Qed.
Lemma run_table G Q R H W V c d (degree:derives G(Le c W))
 (source:derives G(SourceCapRoot.original_table Q R H W V c d)):derives G(table Q R H W V c d).
Proof. retain 1 G (cap(Succ W)) source.
 eapply run_graph;[exact(and_left _ _ _ capPoint)|exact(mv _ degree)|exact(and_right _ _ _ capPoint)]. Qed.
Theorem from_packet G Q R c d (bound:derives G(Le c Q))(source:derives G(SourceCapRoot.packet Q R c d)):
 derives G(result Q R c d).
Proof.
 assert(degree:derives G(Le c(SourceCapRoot.raw_width Q))).
 { eapply transitive;[exact bound|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   apply ManuscriptArithmeticElaboration.Allocation.include_right. }
 retain 1 G (cap(Succ(ceiling Q))) source.
 eapply run_table;[exact(mv _ degree)|exact(and_right _ _ _ capPoint)].
Qed.
Theorem from_original G Q R c d E t A (raw:derives G(model Q R(Succ Q)))
 (tree:derives G(fact R(Succ Q)Tree[c;tj d E t A])):derives G(result Q R c d).
Proof. eapply from_packet;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 tree)|
 exact(SourceCapRoot.from_original _ _ _ _ _ _ _ _ raw tree)]. Qed.

Definition query Q R p:=ArithmeticBoundedQuantifierBlocks.exists_block 3 Q
 (And(ArithmeticTypedSourceTreeViews.root_point(up 3 Q)(up 3 R)(up 3 p)(Var 2)(Var 1)(Var 0))
     (result(up 3 Q)(up 3 R)(Var 2)(nc 0))).
Theorem from_query G Q R p (raw:derives G(model Q R(Succ Q)))(accepted:derives G(fact R(Succ Q)BottomQuery[p])):
 derives G(query Q R p).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 3);[|exact(ArithmeticTypedSourceTreeViews.source G Q R p raw accepted)].
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block 3 G Q F);pose(point:=here J F) end.
 apply and_intro;[exact point|]. lift_model mv raw initialChecker.
 exact(from_original _ _ _ _ _ _ _ _ initialChecker (and_right _ _ _ point)).
Qed.
Definition inference Q R p:=Imp(And(model Q R(Succ Q))(fact R(Succ Q)BottomQuery[p]))(query Q R p).
Lemma matrix Q R p:bounded(inference Q R p).
Proof.
 unfold inference;apply bounded_imp.
 - apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded].
 - unfold query;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and.
   + unfold ArithmeticTypedSourceTreeViews.root_point;apply bounded_and;apply fact_bounded.
   + unfold result;apply bounded_ex,bounded_and.
     * unfold SubjectTags.model,SubjectTags.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
     * unfold table;apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
       unfold graph;apply bounded_ex,bounded_and.
       { unfold DegreeCaps.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. }
       unfold measured;apply bounded_ex,bounded_and;[apply fact_bounded|].
       unfold wires;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and.
       { unfold SourceCapPacket.joined;apply bounded_and;[|apply fact_bounded].
         unfold PassScopePacket.fields;apply bounded_and.
         - unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
         - unfold PassScopes.pair;apply bounded_and;apply fact_bounded. }
       unfold Endpoint.result;apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
       unfold Endpoint.history;apply bounded_ex,bounded_and;[|apply Packets.packet_bounded].
       unfold DegreeProgram.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
Qed.
Definition sentence:=All(All(All(inference(Var 2)(Var 1)(Var 0)))).
Theorem closed:derives [] sentence.
Proof. do 3 apply all_intro;apply imp_intro.
 match goal with |-derives (?F::?J) _=>pose(input:=here J F) end.
 exact(from_query _ _ _ _ (and_left _ _ _ input)(and_right _ _ _ input)).
Qed.
Print Assumptions from_packet.
Print Assumptions from_original.
Print Assumptions from_query.
Print Assumptions matrix.
Print Assumptions closed.
