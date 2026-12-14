(** Build the measured classifier conversion from the actual original
    Children row of lambda equality. The other premise is present in
    the source list and need not be elaborated for this edge. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationEdge Require Import ProductEdge Site.
From ManuscriptFormationEdge Require Build Packet Grade.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptFormationHeight Require Depth Original.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition height cs:=Succ(Succ(Succ cs)).
Definition raw_space W:=Build.room(Workspace.price W).
Definition depth_space W:=Workspace.price(raw_space W).
Definition output Q S V H z cs:=Packet.pack Q S V H(z 0)(z 1)(pi(z 5)(z 6))(pi(z 4)(z 6))(height cs).
Lemma output_ren Q S V H z cs f:rename_formula f(output Q S V H z cs)=
 output(rn f Q)(rn f S)(rn f V)(rn f H)(act f z)(rn f cs).
Proof. unfold output;rewrite Packet.pack_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma raw_ren W f:rn f(raw_space W)=raw_space(rn f W).
Proof. unfold raw_space,Build.room,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma depth_ren W f:rn f(depth_space W)=depth_space(rn f W).
Proof. unfold depth_space,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,raw_ren;reflexivity. Qed.
Local Ltac raw_model m h dst:=pose proof(m _ h)as dst;rewrite model_rename in dst.
Local Ltac tree_models m raw M D old dst dim:=raw_model m raw old;raw_model m M dst;pose proof(m _ D)as dim;rewrite Depth.model_ren in dim.
Local Ltac charges m rw dw r vfee:=pose proof(m _ rw)as r;cbn[rename_formula]in r;rewrite raw_ren in r;
 pose proof(m _ dw)as vfee;cbn[rename_formula]in vfee;rewrite depth_ren in vfee.
Local Ltac lit_tree m h name:=
 pose proof(m _ h)as name;unfold ask in name;rewrite fact_rename in name;cbn[map fst snd]in name;
 rewrite ?ArithmeticTypedSourceApplicationRules.ej_rename,?ArithmeticTypedSourceTreeViews.tj_rename,
 ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in name.
Theorem from_rows G W R Q S V H z cs p q (raw:derives G(model W R(Succ W)))
 (M:derives G(model Q S(Succ Q)))(D:derives G(Depth.model V H))
 (rw:derives G(Le(raw_space W)Q))(dw:derives G(Le(depth_space W)V))
 (gd:facts G W R(inputs z))(pp:derives G(fact R(Succ W)Tree[p;nth 0(goals13 z)Zero]))
 (qq:derives G(fact R(Succ W)Tree[q;nth 2(goals13 z)Zero]))
 (pf:derives G(Le p cs))(qf:derives G(Le q cs))(cf:derives G(Le cs W)):
 derives G(output Q S V H z cs).
Proof.
 pose(low:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 G (Workspace.price W)) rw).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W) low).
 pose(ng:=Site.copied _ _ _ _ _ _ inc raw M gd).
 destruct ng as [d [cx [a [b [fam [na [nb rest]]]]]]].
 pose(x:=fst(snd(snd(snd(snd(snd gd)))))).
 pose(y:=fst(snd(snd(snd(snd(snd(snd gd))))))).
 eapply(Grade.select _ Q S W (z 9)(z 10)(z 11)(z 12) _ M low na nb
   (Workspace.field _ _ _ _ _ 0 x)(Workspace.field _ _ _ _ _ 0 y)
   (Workspace.field _ _ _ _ _ 1 x)(Workspace.field _ _ _ _ _ 1 y)).
 intros J f m v move mc vc natg maxg;rewrite output_ren.
 tree_models move raw M D old dst dim. charges move rw dw r vfee.
 pose(z':=act f z). pose(u:=fields z' m v(rn f p)(rn f q)(rn f cs)).
 pose(local:=Site.moved_inputs _ _ _ _ _ _ move gd).
 cbn[goals13 nth]in pp,qq;lit_tree move pp P;lit_tree move qq F.
 assert(children:facts J(rn f W)(rn f R)(proofs u))by exact(P,(F,tt)).
 pose(small:=Site.small _ _ _ z' m v _ _ _ local children (move _ cf) mc vc).
 assert(res:derives J(Le(Workspace.price(rn f W))(rn f V))).
 { eapply transitive;[|exact vfee];apply(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia)). }
 pose(pd:=Original.from_tree _ _ _ _ _ _ _ old dim res P).
 pose(qd:=Original.from_tree _ _ _ _ _ _ _ old dim res F).
 pose(edge:=Build.measured J _ _ _ _ _ u _ _ dst dim small r vfee
   (Site.copied _ _ _ _ _ _ (move _ inc) old dst local) (natg,(maxg,tt))
   (Site.copied _ _ _ _ _ _ (move _ inc) old dst children) pd qd (move _ pf)(move _ qf)).
 eapply(Packet.emit _ _ _ _ _ _ _ _ _ _ m(ProductEdge.proof u));[|exact edge].
 eapply transitive;[exact mc|];eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 512 _ _)|exact r].
Qed.
Theorem from_children G W R Q S V H z cs (raw:derives G(model W R(Succ W)))
 (M:derives G(model Q S(Succ Q)))(D:derives G(Depth.model V H))
 (rw:derives G(Le(raw_space W)Q))(dw:derives G(Le(depth_space W)V))
 (gd:facts G W R(inputs z))(ls:derives G(fact R(Succ W)Children[cs;codes(goals13 z)])):
 derives G(output Q S V H z cs).
Proof.
 pose(cf:=Workspace.field _ _ _ _ _ 0 ls).
 eapply(TagInductionChildren.open_list 3 G W R cs (goals13 z) _ eq_refl raw ls).
 intros J f move ps len same rows;rewrite output_ren.
 tree_models move raw M D old dst dim. charges move rw dw r vfee.
 pose proof(rows 0 ltac:(lia))as P;pose proof(rows 2 ltac:(lia))as F.
 cbn[goals13 nth]in P,F;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in P.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in F.
 eapply(from_rows _ _ _ _ _ _ _ (act f z) _ _ _ old dst dim r vfee (Site.moved_inputs _ _ _ _ _ _ move gd) P F);
 [eapply right_equality;[exact same|apply RuleStorage.component]|
  eapply right_equality;[exact same|apply RuleStorage.component]|exact(move _ cf)].
Qed.
Print Assumptions from_children.
