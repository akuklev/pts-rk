From Stdlib Require Import List.
From ManuscriptProductFinish Require Install.
From ManuscriptChangedBinders Require Typed Change Funding.
From ManuscriptMeasuredCongruence Require Board.
From ManuscriptChangedDomain Require Finish Guards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptMeasuredRules Require Classifier.
From SourceInduction Require PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation base := Funding.source.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation U := (unary TSort).
Lemma goal_ren v f:rn f(Finish.judgment true v)=Finish.judgment true(act f v).
Proof. cbn [Finish.judgment];rewrite ArithmeticTypedSourceApplicationRules.ej_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Theorem write G W R z S out v p q h c
 (old:derives G(raw W R))(src:derives G(raw(base z)S))
 (grow:le G W z)(clock:le G c z)(paid:le G(Succ h)c)(pfit:le G p h)(qfit:le G q h)
 (room:le G(it 8140 z)out)(guards:Guards.source G(base z)S v)(small:Workspace.small G v(base z))
 (edge:derives G(fact R(Succ W)Tree[p;Typed.edge v]))
 (dom:derives G(Joint.sides z p(v 0)(v 1)(v 4)(v 5)(U(v 10))))
 (fam:derives G(Side.saved z(Install.old_family v)q))
 (changed:derives G(Change.result z v h(v 7)(U(v 11)))):
 derives G(PacketSchedule.packet Classifier.joint out c(Finish.judgment true v)).
Proof.
 eapply(Board.allocate _ _ _ _ (Funding.final _ _ _ room));intros J f m e world.
 rewrite PacketSchedule.packet_ren,goal_ren.
 pose proof(m _ old)as raw0;rewrite model_rename in raw0.
 pose proof(m _ src)as raw1;rewrite model_rename,Funding.source_ren in raw1.
 pose(gd:=Typed.guards_move _ _ _ _ _ _ m guards);rewrite Funding.source_ren in gd.
 assert(sm:Workspace.small J(act f v)(base(rn f z))).
 { intros i;rewrite <-Funding.source_ren;exact(m _ (small i)). }
 pose proof(m _ edge)as tr;rewrite fact_rename in tr;cbn [map]in tr.
 unfold Typed.edge in tr;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof(m _ (and_left _ _ _ dom))as dl.
 change(derives J(rename_formula f(Side.saved z(Typed.declaration v false)p)))in dl.
 rewrite Side.moved,Change.decl_ren in dl.
 pose proof(m _ (and_right _ _ _ dom))as dr.
 change(derives J(rename_formula f(Side.saved z(Typed.declaration v true)p)))in dr;rewrite Side.moved,Change.decl_ren in dr.
 pose proof(m _ fam)as ff;unfold Install.old_family in ff;rewrite Side.moved,Change.inner_ren,ArithmeticArgumentPruning.unary_rename in ff.
 pose proof(m _ changed)as cf;rewrite Change.moved,ArithmeticArgumentPruning.unary_rename in cf.
 exact(Install.write J _ _ _ _ _ e(act f v)_ _ _ _ world raw0 raw1(m _ grow)(m _ clock)(m _ paid)
  (m _ pfit)(m _ qfit)gd sm tr(and_intro _ _ _ dl dr)ff cf).
Qed.
Print Assumptions write.
