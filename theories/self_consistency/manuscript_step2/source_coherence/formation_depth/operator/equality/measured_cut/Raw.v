(** Source tree, measured height, stored context and a physical frame are
    enough to run the measured deletion. The same key and height of the
    transformed proof are packed into the receiving raw and height tables. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCut Require Planning Walk.
From ManuscriptFormationGraph Require CutState CutCollect CutBranches CutPlan CutCredit
 CutRequests CutAppPorts MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaSubstitution ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation board := Planning.board.
Local Abbreviation frame e tape j y A := (CutRequests.match_frame Frame.rel true e tape j y A).
Local Abbreviation row e c j := (fact(e 2)(Succ(e 1))Tree[c;j]).
Lemma setup_ext e E (eqv:Across.agrees e E):CutBranches.setup e=CutBranches.setup E.
Proof.
 change(CutBranches.setup (fun i=>subst_term e(Var i))=CutBranches.setup(fun i=>subst_term E(Var i))).
 rewrite <-!CutBranches.setup_sub;apply ArithmeticFormulaSubstitution.subst_formula_ext,eqv.
Qed.
Lemma models_ext e E (eqv:Across.agrees e E):Inputs.ambient e=Inputs.ambient E.
Proof. rewrite <-(Inputs.applied e),<-(Inputs.applied E);apply ArithmeticFormulaSubstitution.subst_formula_ext,eqv. Qed.

Theorem from_frame G (e E:env) c h j y tape p A k
 (eqv:Across.agrees E(board e))
 (world:derives G(Inputs.ambient E))(canonical:derives G(CutBranches.setup E))
 (measured:derives G(CutBranches.setup e))(donor_room:le G(e 11)(e 0))
 (src:derives G(row e c j))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (seed:derives G(CutState.stored e A p k))(paid:le G(CutCredit.cut k(e 11)h)(e 8))
 (link:derives G(frame E tape j y A))(output_fit:le G y(e 0))(tape_fit:le G tape(e 0)):
 derives G(MeasuredRow.pack(e 5)(e 6)(e 3)(e 4)y(CutCredit.cut k(e 11)h)).
Proof.
 rewrite (models_ext _ _ eqv) in world;rewrite (setup_ext _ _ eqv) in canonical.
 pose(v:=CutRequests.fields c j h y tape p A k).
 pose(s:=CutCredit.cut k(e 11)h).
 pose(geo:=and_left _ _ _ world).
 pose(fees:=and_left _ _ _(and_right _ _ _ world)).
 pose(same:=ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _ geo))).
 pose(floor:=and_left _ _ _ fees). pose(top:=and_left _ _ _(and_right _ _ _ fees)).
 pose(to_receiver:=fun x (b:le G x(e 5))=>right_equality _ _ _ _ same b).
 assert(wq:le G(e 1)(e 0)).
 { apply to_receiver. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
   eapply transitive;[exact floor|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|exact top]. }
 assert(live:derives G(CutRequests.match_frame Planning.request true e tape j y A)).
 { rewrite Planning.frame. unfold CutRequests.match_frame in *.
   rewrite (RoundLogic.call_ext _ _ _ _ eqv) in link;exact link. }
 pose(state:=CutRequests.assembled G Planning.request true e c j h y tape p A k s live src depth seed(reflexive _ _)paid).
 pose(sfit:=to_receiver _ (transitive _ _ _ _ paid(CutBranches.cap_width _ _ measured))).
 pose(hfit:=transitive _ _ _ _ (CutAppPorts.height G true e v)sfit).
 pose(kfit:=transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G k(Mul(CutState.rate e)h))sfit).
 pose(ctx:=and_left _ _ _(and_right _ _ _ seed)).
 assert(fit:CutRequests.fit G e v).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;unfold v,CutRequests.fields;cbn[nth].
   all:first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 src)wq)|
      exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 src)wq)|exact hfit|exact kfit|
      exact output_fit|exact tape_fit|exact(to_receiver _ (Workspace.field _ _ _ _ _ 0 ctx))|
      exact(to_receiver _ (Workspace.field _ _ _ _ _ 1 ctx))]. }
 pose(answer:=Walk.run G true e v s world canonical donor_room measured fit state).
 eapply(CutState.take _ _ _ _ _ answer);intros J f q height move written lim.
 rewrite MeasuredRow.ren;exact(MeasuredRow.put _ _ _ _ _ _ _ q height
   (and_left _ _ _(and_right _ _ _ written))(and_right _ _ _(and_right _ _ _ written))lim).
Qed.
Print Assumptions from_frame.
