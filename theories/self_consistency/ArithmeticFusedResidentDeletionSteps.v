(** Remove the binder in each original readback clause. At weak expansion
    compute the substitution on the intermediate term once, keeping the
    weak script and using the induction hypothesis on the read tail. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
 ArithmeticBinaryConstructors ArithmeticFusedResidentScriptBounds ArithmeticFusedResidentDeletionInduction ArithmeticFusedResidentDeletionTables
 ArithmeticFusedResidentDeletionNodes ArithmeticFusedResidentLoweredLeaves ArithmeticFactTransport ArithmeticPairDeductions ArithmeticInductionSyntax
 ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses.
Module ArithmeticFusedResidentDeletionSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op. Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read.
Local Abbreviation receipt:=ArithmeticFusedResidentScriptBounds.receipt. Local Abbreviation room:=ArithmeticFusedResidentScriptBounds.room.
Local Abbreviation sub W R k t x:=(fact R(Succ W)Substitute[k;unary TSort(nc 0);t;x]).
Local Abbreviation weak P n t w a:=(ArithmeticNormalizedFacts.fact(normal_table P)(Succ(normal_bound P))WeakTarget[n;t;w;a]).
Local Abbreviation input:=ArithmeticFusedResidentDeletionInduction.input. Local Abbreviation prop0:=ArithmeticFusedResidentDeletionInduction.property.
Local Abbreviation ih P M W R d:=(ArithmeticInductionSyntax.before(prop0 P M W R)d).
Local Abbreviation tables:=ArithmeticFusedResidentDeletionTables.tables.
Local Abbreviation mode:=ArithmeticReadbackNodeCases.normal. Local Abbreviation branch:=ArithmeticRelativeHornCases.branch.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma canonical G b P W R d n t H k x y c a v
 (et:derives G(Eq a t))(ed:derives G(Eq c d))(ev:derives G(Eq v H))(orig:derives G(input b P W R d n t H k x y)):
 derives G(input b P W R c n a v k x y).
Proof.
 pose(tt0:=symmetry _ _ _ et). pose(dd:=symmetry _ _ _ ed). pose(vv:=symmetry _ _ _ ev).
 pose(rd:=and_left _ _ _ orig). pose(rest:=and_right _ _ _ orig). pose(subs:=and_right _ _ _ rest).
 apply and_intro;[|apply and_intro;[exact(and_left _ _ _ rest)|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ subs)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ subs)];eqs.
Qed.
Lemma change_price G b M n x d y c (ed:derives G(Eq c d))(r:derives G(receipt b M n x c y)):derives G(receipt b M n x d y).
Proof. eapply(ArithmeticFusedResidentScriptBounds.use _ _ _ _ _ _ _ _ r);intros J g e m smaller obs;rewrite ArithmeticFusedResidentScriptBounds.receipt_ren.
 exact(ArithmeticFusedResidentScriptBounds.give _ _ _ _ _ _ _ e(right_equality _ _ _ _ (m _ ed)smaller)obs). Qed.

Lemma expansion G P M W R N n k t w a c v x y (tab:tables G P M W R N)
 (before:derives G(ih P M W R(binary CConversion w c)))(fit:derives G(Le k n))
 (edge:derives G(weak P(Succ n)t w a))(tail:derives G(read true P(Succ n)a c v))
 (sx:derives G(sub W R k t x))(sy:derives G(sub W R k v y))
 (cap:derives G(room true M n x(binary CConversion w c)y)):derives G(receipt true M n x(binary CConversion w c)y).
Proof.
 eapply(ArithmeticFusedResidentDeletionTables.compute tab true n k a c v _ fit tail);intros J g z m sz.
 pose(nexttab:=ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ m tab).
 pose proof(m _ before)as prev;rewrite ArithmeticFusedResidentDeletionNodes.ih_ren,binary_rename in prev.
 pose proof(m _ tail)as rt;rewrite ArithmeticFusedResidentScriptBounds.read_ren in rt.
 pose proof(m _ cap)as paid;rewrite ArithmeticFusedResidentScriptBounds.room_ren,binary_rename in paid.
 pose proof(m _ sy)as last;rewrite fact_rename in last.
 pose(recur:=ArithmeticFusedResidentDeletionInduction.prior J true _ _ _ _ (rn g c)(rn g n)(rn g a)(rn g v)(rn g k)z(rn g y)_
 prev(second_bound J CConversion (rn g w)(rn g c))(and_intro _ _ _ rt(and_intro _ _ _ (m _ fit)(and_intro _ _ _ sz last)))).
 rewrite ArithmeticFusedResidentScriptBounds.receipt_ren,binary_rename.
 eapply(ArithmeticFusedResidentScriptBounds.expand _ _ _ _ _ z _ _ (ArithmeticFusedResidentDeletionTables.target nexttab));[|exact recur|exact paid].
 eapply(ArithmeticFusedResidentDeletionTables.weak_at nexttab);[exact(m _ fit)|lift m edge ArithmeticNormalizedFacts.fact_rename|lift m sx fact_rename|exact sz].
Qed.

Section Cases.
Context {G P M W R N} (tab:tables G P M W R N) (n t d H k x y:term) (before:derives G(ih P M W R d)).
Local Abbreviation args0:=[Succ n;t;d;H].
Definition case_for cl b:=branch cl G(normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P))(query(op b)args0)(receipt b M n x d y).
Local Ltac start cl b args ar orig:=
 unfold case_for,branch,ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedResidentScriptBounds.receipt_ren;
 match goal with |-derives (?F::?C) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_block ar G(normal_bound P)F);
 pose(tb:=ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ m tab);
 let get i:=constr:(ArithmeticRelativeHornArguments.argument (F::C) cl (syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P))(slot(op b))args args0 i eq_refl(here C F))in
 let h:=get constr:(0)in pose proof h as E0;
 let h:=get constr:(1)in pose proof h as E1;
 let h:=get constr:(2)in pose proof h as E2;
 let h:=get constr:(3)in pose proof h as E3;
 cbn[nth]in E0,E1,E2,E3;
 pose proof(m _ orig)as inp;rewrite ArithmeticFusedResidentDeletionInduction.input_ren in inp;
 pose(raw:=canonical _ b _ _ _ _ _ _ _ _ _ _ _ _ _ E1 E2 E3 inp);
 pose(obs:=and_left _ _ _ raw);pose(parts:=and_right _ _ _ raw);pose(fit:=and_left _ _ _ parts);
 pose(subs:=and_right _ _ _ parts);pose(sx:=and_left _ _ _ subs);pose(sy:=and_right _ _ _ subs);
 pose(pay:=ArithmeticFusedResidentDeletionTables.allowed tb b _ _ _ _ _ _ _ obs sx sy);
 pose proof(m _ before)as hist;rewrite ArithmeticFusedResidentDeletionNodes.ih_ren in hist;
 pose(prev:=ArithmeticPrefixRules.restrict _ _ _ _ hist(right_equality _ _ _ _ E2(reflexive _ _)));
 eapply(change_price _ b _ _ _ _ _ _ E2)
 end.

Lemma leaf (b:bool) (orig:derives G(input false P W R d n t H k x y)):
 case_for (if b then read_variable else read_sort) false.
Proof.
 destruct b;[start read_variable false [Var 0;unary TVar(Var 1);atom TVar;unary TVar(Var 1)] 2 orig
 |start read_sort false [Var 0;unary TSort(Var 1);atom TSort;unary TSort(Var 1)] 2 orig].
 all:first[eapply(ArithmeticFusedResidentLoweredLeaves.at_leaf _ _ _ _ true)|eapply(ArithmeticFusedResidentLoweredLeaves.at_leaf _ _ _ _ false)];
 [exact(ArithmeticFusedResidentDeletionTables.target tb)|exact(ArithmeticFusedResidentDeletionTables.original tb)|exact sx|exact sy|
 exact(ArithmeticFusedResidentDeletionTables.target_scope tb false _ _ _ _ _ _ fit obs sx)|exact pay].
Qed.
Local Ltac child_fact cl b j wd args:=
 match goal with |-derives ?J _=>exact(ArithmeticRelativeHornArguments.recursive_premise J cl(syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P))(query(op b)args0)j(slot wd)args ltac:(cbn;lia)eq_refl(here _ _))end.
Local Ltac at_depth raw:=eapply ArithmeticFactTransport.transport;[|raw];eqs.
Lemma atomic (orig:derives G(input true P W R d n t H k x y)):case_for read_atomic true.
Proof.
 start read_atomic true [Var 0;Var 1;unary CVar(Var 2);Var 3] 4 orig.
 eapply ArithmeticFusedResidentScriptBounds.promoted;[exact(ArithmeticFusedResidentDeletionTables.target tb)| |exact pay].
 eapply(ArithmeticFusedResidentDeletionInduction.prior _ false _ _ _ _ _ _ _ _ _ _ _ _ prev);[apply ArithmeticPairDeductions.right_bound|].
 apply and_intro;[|exact parts].
 eapply ArithmeticFactTransport.transport;[|child_fact read_atomic true 0 ReadA [Var 0;Var 1;Var 2;Var 3]];eqs.
Qed.
Lemma node q (orig:derives G(input(mode q)P W R d n t H k x y)):case_for(ArithmeticReadbackNodeCases.clause q)(mode q).
Proof.
 destruct q;[start read_product false (ArithmeticReadbackNodeCases.arguments PiNode) 7 orig
 |start read_lambda true (ArithmeticReadbackNodeCases.arguments LamNode) 7 orig
 |start read_application false (ArithmeticReadbackNodeCases.arguments AppNode) 7 orig].
 all:let build q0:=match goal with |-derives (?F::?C) _=>
 let J:=constr:(F::C)in let matrix:=constr:(here C F)in
 pose(left0:=ArithmeticReadbackNodeCases.first_premise J q0(syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P))(query(op(mode q0))args0)matrix);
 pose(right0:=ArithmeticReadbackNodeCases.second_premise J q0(syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P))(query(op(mode q0))args0)matrix);
 pose(dep:=next_equal J q0 _ _ E0);
 eapply(ArithmeticFusedResidentDeletionNodes.at_node J q0 _ _ _ _ _ _ (Var 1)(Var 2)(Var 5)(Var 6)(Var 3)(Var 4));
 [exact(ArithmeticFusedResidentDeletionTables.original tb)|exact(ArithmeticFusedResidentDeletionTables.target tb)|exact prev|exact fit|eapply ArithmeticFactTransport.transport;[|exact left0];eqs|eapply ArithmeticFactTransport.transport;[|exact right0];eqs|exact sx|exact sy|exact pay] end
 in first[build PiNode|build LamNode|build AppNode].
Qed.
Lemma expanded (orig:derives G(input true P W R d n t H k x y)):case_for read_expand true.
Proof.
 start read_expand true [Var 0;Var 1;binary CConversion(Var 2)(Var 3);Var 4] 6 orig.
 eapply(expansion _ _ _ _ _ _ _ _ _ _ (Var 5) _ _ _ _ tb prev fit);[| |exact sx|exact sy|exact pay].
 - eapply ArithmeticFactTransport.transport;[|child_fact read_expand true 0 WeakTarget [Var 0;Var 1;Var 2;Var 5]];eqs.
 - eapply ArithmeticFactTransport.transport;[|child_fact read_expand true 1 ReadN [Var 0;Var 5;Var 3;Var 4]];eqs.
Qed.
Lemma step b (orig:derives G(input b P W R d n t H k x y)):derives G(receipt b M n x d y).
Proof.
 destruct b;eapply ArithmeticNormalizedFacts.cases;[|exact(normal_model _ _ (ArithmeticFusedResidentDeletionTables.source tab))|exact(and_left _ _ _ orig)| |exact(normal_model _ _ (ArithmeticFusedResidentDeletionTables.source tab))|exact(and_left _ _ _ orig)].
 - split;[exact(atomic orig)|split;[exact(node LamNode orig)|split;[exact(expanded orig)|exact tt]]].
 - split;[exact(leaf false orig)|split;[exact(leaf true orig)|split;[exact(node PiNode orig)|split;[exact(node AppNode orig)|exact tt]]]].
Qed.
End Cases.
Theorem all G P M W R N (tab:tables G P M W R N):derives G(All(prop0 P M W R)).
Proof.
 apply ArithmeticFusedResidentDeletionInduction.induction;intros J g e m hist.
 pose(tb:=ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ m tab).
 apply and_intro;apply ArithmeticFusedResidentDeletionInduction.introduce;intros K f n t H k x y more orig.
 all:
 eapply(step (ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ more tb));[lift more hist ArithmeticFusedResidentDeletionNodes.ih_ren|exact orig].
Qed.
End ArithmeticFusedResidentDeletionSteps.
Print Assumptions ArithmeticFusedResidentDeletionSteps.all.
