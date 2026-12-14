(** Spend the actual context key when the caller has already opened the
    original occurrence. Its height can be smaller than the operand height. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Intake Start Window Root Endpoint.
From ManuscriptMeasuredCut Require Planning Raw.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFundedEntrance Require Root.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutState MeasuredRow GraftBudget.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Start.raw_width.
Local Abbreviation X:=Start.depth_width.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma raw_room G W cap:le G W(Q W cap).
Proof.
 eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Theorem at_tables {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 {cap S T K}(models:derives G(Three.models(Q W cap)(X W cap)(Board.U W)S T K))
 (room:le G V(X W cap))(hu_room:le G hu(Q W cap))
 seed(ctx:derives G(fact R(Succ W)Tree[seed;cj(a 0)(a 1)]))(paid:le G(Intake.price seed hu hb)cap):
 derives G(MeasuredRow.pack(Q W cap)S(X W cap)T(Intake.result a)(Intake.price seed hu hb)).
Proof.
 pose(e:=Start.env_for W R cap cu hu a S T K).
 pose(b:=Window.physical W R(Planning.inflate W cap)cu a S T K).
 pose(dst:=and_left _ _ _ models). pose(dim:=and_left _ _ _(and_right _ _ _ models)).
 pose(wq:=raw_room G W cap).
 pose(key:=Workspace.field _ _ _ _ _ 0 ctx).
 pose(ht:=Original.from_tree _ _ _ _ _ _ _ (Intake.raw D)dim(ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)ctx).
 pose(row:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq(Intake.raw D)dst ctx).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 assert(seedrow:derives G(CutState.stored e(CutCodomain.context e)seed seed)).
 { apply and_intro;[apply GraftBudget.raw;exact(transitive _ _ _ _ key(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(Board.b W))))|
   exact(and_intro _ _ _ row ht)]. }
 destruct(Window.live D models)as [[link tape]target].
 refine(Raw.from_frame G e b cb hb(Intake.body a)(Intake.result a)(Root.tape b)seed(CutCodomain.context e)seed
   _ (Window.ambient D models)(Window.setup D models)(Start.real D models room)hu_room(Intake.subject D)
   (Carriers.height _ _ _ _ _ _ _ (Intake.dim D)dim room(Intake.subject_depth D))seedrow paid link target tape).
 intro i;symmetry;apply Start.same.
Qed.

Theorem publish {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 cap out (room:le G V(X W cap))(hu_room:le G hu(Q W cap)) seed
 (ctx:derives G(fact R(Succ W)Tree[seed;cj(a 0)(a 1)]))(paid:le G(Intake.price seed hu hb)cap)
 (fee:le G(Planning.allowance W cap)out):derives G(Side.saved out(Intake.result a)(Intake.price seed hu hb)).
Proof.
 eapply(Endpoint.at_fee _ _ _ _ _ _ fee);intros J f m S T K tables.
 pose proof(m _ room)as wide;cbn [rename_formula]in wide;rewrite ManuscriptMeasuredRoot.Root.v_ren in wide.
 pose proof(m _ hu_room)as u;cbn [rename_formula]in u;rewrite ManuscriptMeasuredRoot.Root.q_ren in u.
 pose proof(m _ ctx)as seedrow;rewrite fact_rename in seedrow;cbn [map]in seedrow.
 unfold cj in seedrow;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename in seedrow.
 rewrite Intake.result_ren.
 exact(at_tables (Intake.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)tables wide u(rn f seed)seedrow(m _ paid)).
Qed.

Lemma widened_fee G lo c (bound:le G c lo):
 le G(Planning.allowance(it 96 lo)c)(it 2442 lo).
Proof.
 set(s:=StagePrice.inputs lo c).
 change(Planning.allowance(it 96 lo)c)with(subst_term s(Planning.allowance(it 96(Var 0))(Var 1))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros [|i];[apply reflexive|exact bound]|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions at_tables.
Print Assumptions publish.
Print Assumptions widened_fee.
