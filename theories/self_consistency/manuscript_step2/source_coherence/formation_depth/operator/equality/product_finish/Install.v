(** Write a product equality after transporting the right family to the
    changed declaration. The context certificate is extracted from the
    actual original domain equality. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCongruence Require Board Bank.
From ManuscriptChangedBinders Require Typed Funding.
From ManuscriptChangedDomain Require Guards Finish.
From ManuscriptEqualityFamily Require Seed.
From ManuscriptFormationGraph Require CutState.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Classifier.
From SourceInduction Require PacketSchedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation mid := Funding.middle.
Local Abbreviation base := Funding.source.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).

Lemma context G W R e v p h z out (world:Board.world G e z out)(raw0:derives G(raw W R))
 (edge:derives G(row W R Tree[p;Typed.edge v]))(grow:le G W(e 7))
 (paid:le G p h)(clock:le G h(e 8)):derives G(CutState.answer e(cj(v 0)(v 1))h).
Proof.
 pose(root:=ArithmeticTypedSourceContextOrigin.present G W R p ArithmeticTypedSourceContextOrigin.equal_case
  (v 0)(v 1)(pair_term(v 4)(pair_term(v 5)(U(v 10))))raw0 edge).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ root);intros J f y m lim tree.
 rewrite CutState.answer_ren;pose(B:=Board.move _ _ _ _ _ _ m world).
 pose proof(m _ raw0)as old;rewrite model_rename in old.
 exact(Seed.literal J _ _ _ _ _ _ old(Board.tables B)(m _ grow)tree(transitive _ _ _ _ lim(m _ paid))(m _ clock)).
Qed.

Definition old_family (v:env):=Typed.inner v false(v 6)(U(v 11)).
Definition old_right (v:env):=Typed.inner v false(v 7)(U(v 11)).
Definition new_family (v:env):=Typed.inner v true(v 7)(U(v 11)).

Theorem write G W R z S out e v p q h c
 (world:Board.world G e(mid z)out)(old:derives G(raw W R))(src:derives G(raw(base z)S))
 (grow:le G W z)(clock:le G c z)(paid:le G(Succ h)c)(pfit:le G p h)(qfit:le G q h)
 (guards:Guards.source G(base z)S v)(small:Workspace.small G v(base z))
 (edge:derives G(row W R Tree[p;Typed.edge v]))
 (dom:derives G(Joint.sides z p(v 0)(v 1)(v 4)(v 5)(U(v 10))))
 (fam:derives G(Side.saved z(old_family v)q))(transport:derives G(Side.saved(mid z)(new_family v)h)):
 derives G(PacketSchedule.packet Classifier.joint out c(Finish.judgment true v)).
Proof.
 pose(zm:=ArithmeticTermTowerBounds.increasing (512+2442+2442) G z).
 pose(ze:=transitive _ _ _ _ zm(Board.loc world)).
 pose(ce:=transitive _ _ _ _ clock(transitive _ _ _ _ zm(Board.clock world))).
 pose(he:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ paid)ce).
 pose(hQ:=transitive _ _ _ _ he(Seed.budget _ _ (Board.tables world))).
 pose(C:=transitive _ _ _ _ (Funding.field_room G z)(Board.loc world)).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(base z))
  (transitive _ _ _ _ (Funding.field_room G z)(snd(fst(Board.input _ _ _ _ world))))).
 pose(dst:=Board.raw _ _ _ _ world).
 pose(rows:=Typed.guards_copy _ _ _ _ _ _ src dst inc guards).
 pose(gd:=Guards.build G(e 5)(e 6)(base z)v dst rows small
  (transitive _ _ _ _ (Funding.field_room G z)(snd(fst(Board.input _ _ _ _ world))))).
 pose(load:=fun j k (b:le G k h)(s:derives G(Side.saved z j k))=>
  Bank.bring G e(mid z)j k h(Board.tables world)(Board.input _ _ _ _ world)b hQ
   (Side.grow _ _ _ _ _ _ zm(reflexive _ _)s)).
 eapply(Finish.product world small C gd ce paid).
 - exact(context _ _ _ _ _ _ _ _ _ world old edge(transitive _ _ _ _ grow ze)pfit he).
 - exact(load _ _ pfit(and_left _ _ _ dom)).
 - exact(load _ _ pfit(and_right _ _ _ dom)).
 - exact(load _ _ qfit fam).
 - exact(Bank.bring G e(mid z)_ h h(Board.tables world)(Board.input _ _ _ _ world)(reflexive _ _)hQ transport).
Qed.
Print Assumptions write.
