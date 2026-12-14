(** The closed filler is unchanged across both annotated binders. Invert
    the actual substitutions on both endpoints of a binary read and use
    the strict physical child scripts in the same bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedResidentDeletionInduction
 ArithmeticFusedResidentScriptBounds ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticOperationLeaves
 ArithmeticBinaryConstructors ArithmeticReadbackNodeCases ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticCallCongruence ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticNormalizedProgram.
Module ArithmeticFusedResidentDeletionNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation filler:=(unary TSort(nc 0)).
Local Abbreviation sub W R k a x:=(fact R(Succ W)Substitute[k;filler;a;x]). Local Abbreviation mod W R:=(model W R(Succ W)).
Local Abbreviation next:=ArithmeticBinaryConstructors.next. Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation ct:=ArithmeticReadbackNodeCases.certificate_tag. Local Abbreviation mode:=ArithmeticReadbackNodeCases.normal.
Local Abbreviation leftmode:=ArithmeticReadbackNodeCases.first_normal.
Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read. Local Abbreviation receipt:=ArithmeticFusedResidentScriptBounds.receipt.
Local Abbreviation room:=ArithmeticFusedResidentScriptBounds.room. Local Abbreviation prop0:=ArithmeticFusedResidentDeletionInduction.property.
Local Abbreviation ih P M W R e:=(ArithmeticInductionSyntax.before(prop0 P M W R)e).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma binder_value G q W R u (mr:derives G(mod W R))(l:derives G(ArithmeticSubstitutionBinaryConstructors.link q R(Succ W)filler u)):derives G(Eq u filler).
Proof. destruct q;first[exact(ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ mr l)|exact(symmetry _ _ _ l)]. Qed.

Lemma split_node G q W R k a b x Z (mr:derives G(mod W R))(original:derives G(sub W R k(binary(tag q)a b)x))
 (go:forall J g l r,mv G J g->derives J(Eq(rn g x)(binary(tag q)l r))->derives J(sub(rn g W)(rn g R)(rn g k)(rn g a)l)->
 derives J(sub(rn g W)(rn g R)(next q(rn g k))(rn g b)r)->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view G q W R k filler a b x mr original)];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W F);pose(p:=here C F)end.
 pose(arg:=binder_value _ q _ _ (Var 0)ltac:(lift m mr model_rename)(and_left _ _ _ (and_right _ _ _ p))).
 eapply(go _ (fun i=>3+i)(Var 2)(Var 1)m);[exact(and_left _ _ _ p)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ p)))|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p)))];eqs.
Qed.

Lemma lower_bound G q n k (fit:derives G(Le k n)):derives G(Le(next q k)(next q n)).
Proof. destruct q;first[exact fit|apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;exact fit]. Qed.
Lemma child_depth q n:next q(Succ n)=Succ(next q n).
Proof. destruct q;reflexivity. Qed.

Lemma child G q P M W R n k a b x y c d u v l r s t (mm:derives G(conditions M))
 (prior:derives G(ih P M W R(binary(ct q)c d)))(fit:derives G(Le k n))
 (left:derives G(read(leftmode q)P(Succ n)a c x))(right:derives G(read true P(next q(Succ n))b d y))
 (sa:derives G(sub W R k a l))(sb:derives G(sub W R(next q k)b r))(sx:derives G(sub W R k x s))(sy:derives G(sub W R(next q k)y t))
 (eq1:derives G(Eq u(binary(tag q)l r)))(eq2:derives G(Eq v(binary(tag q)s t)))(cap:derives G(room(mode q)M n u(binary(ct q)c d)v)):
 derives G(receipt(mode q)M n u(binary(ct q)c d)v).
Proof.
 pose(first:=ArithmeticFusedResidentDeletionInduction.prior G(leftmode q)P M W R c n a x k l s(binary(ct q)c d) prior
 (ArithmeticBinaryConstructors.first_bound _ (ct q)c d)(and_intro _ _ _ left(and_intro _ _ _ fit(and_intro _ _ _ sa sx)))).
 rewrite child_depth in right.
 pose(second:=ArithmeticFusedResidentDeletionInduction.prior G true P M W R d(next q n)b y(next q k)r t(binary(ct q)c d) prior
 (ArithmeticBinaryConstructors.second_bound _ (ct q)c d)(and_intro _ _ _ right(and_intro _ _ _ (lower_bound _ q _ _ fit)(and_intro _ _ _ sb sy)))).
 assert(paid:derives G(room(mode q)M n(binary(tag q)l r)(binary(ct q)c d)(binary(tag q)s t))).
 {unfold room;eapply left_equality;[|exact cap];apply ArithmeticFactTransport.call_equal;eqs. }
 pose(result:=ArithmeticFusedResidentScriptBounds.node G q M n l r s t c d mm first second paid).
 eapply(ArithmeticFusedResidentScriptBounds.use G(mode q)M n(binary(tag q)l r)(binary(ct q)c d)(binary(tag q)s t)_ result).
 intros J g e m bound rd;rewrite ArithmeticFusedResidentScriptBounds.receipt_ren.
 pose(rev1:=m _ (symmetry _ _ _ eq1)). pose(rev2:=m _ (symmetry _ _ _ eq2)).
 eapply(ArithmeticFusedResidentScriptBounds.give _ _ _ _ _ _ _ e bound);eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.
Lemma ih_ren P M W R d f:rename_formula f(ih P M W R d)=ih(rename_parameters f P)(rename_parameters f M)(rn f W)(rn f R)(rn f d).
Proof. rewrite ArithmeticInductionSyntax.before_rename,ArithmeticFusedResidentDeletionInduction.prop_ren;reflexivity. Qed.

Theorem at_node G q P M W R n k a b x y c d u v (mr:derives G(mod W R))(mm:derives G(conditions M))
 (before:derives G(ih P M W R(binary(ct q)c d)))(fit:derives G(Le k n))
 (left:derives G(read(leftmode q)P(Succ n)a c x))(right:derives G(read true P(next q(Succ n))b d y))
 (su:derives G(sub W R k(binary(tag q)a b)u))(sv:derives G(sub W R k(binary(tag q)x y)v))
 (cap:derives G(room(mode q)M n u(binary(ct q)c d)v)):derives G(receipt(mode q)M n u(binary(ct q)c d)v).
Proof.
 eapply(split_node G q W R k a b u _ mr su);intros J g l r m eq1 sa sb.
 pose proof(m _ sv)as last;rewrite fact_rename in last;cbn[map]in last;rewrite ArithmeticBinaryConstructors.binary_rename in last.
 pose proof(m _ before)as first;rewrite ih_ren,ArithmeticBinaryConstructors.binary_rename in first.
 pose proof(m _ right)as right1;rewrite ArithmeticFusedResidentScriptBounds.read_ren,ArithmeticBinaryConstructors.next_rename in right1.
 pose proof(m _ cap)as pay;rewrite ArithmeticFusedResidentScriptBounds.room_ren,ArithmeticBinaryConstructors.binary_rename in pay.
 pose proof(m _ left)as left1;rewrite ArithmeticFusedResidentScriptBounds.read_ren in left1.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 rewrite ArithmeticFusedResidentScriptBounds.receipt_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply(split_node J q(rn g W)(rn g R)(rn g k)(rn g x)(rn g y)(rn g v)_ ltac:(lift m mr model_rename)last);intros K f s t more eq2 sx sy.
 rewrite ArithmeticFusedResidentScriptBounds.receipt_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ eq1)as ee;cbn[rename_formula]in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 pose proof(more _ first)as hh;rewrite ih_ren,ArithmeticBinaryConstructors.binary_rename in hh.
 pose proof(more _ sb)as b0;rewrite fact_rename in b0;cbn[map]in b0;rewrite ArithmeticBinaryConstructors.next_rename in b0.
 pose proof(more _ right1)as rg;rewrite ArithmeticFusedResidentScriptBounds.read_ren,ArithmeticBinaryConstructors.next_rename in rg.
 pose proof(more _ pay)as z;rewrite ArithmeticFusedResidentScriptBounds.room_ren,ArithmeticBinaryConstructors.binary_rename in z.
 eapply child;[lift more cfg conditions_rename|exact hh|exact(more _ (m _ fit))|lift more left1 ArithmeticFusedResidentScriptBounds.read_ren|exact rg|lift more sa fact_rename|exact b0|exact sx|exact sy|exact ee|exact eq2|exact z].
Qed.
End ArithmeticFusedResidentDeletionNodes.
Print Assumptions ArithmeticFusedResidentDeletionNodes.at_node.
