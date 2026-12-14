(** The variable, sort, product and lambda cases of the joint proper
    typing and sort query. Every recursive call uses a strict subterm
    of the original operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandLambda ArithmeticFusedOperandProduct ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedLambdaOperandTyping ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceModelWitnesses ArithmeticPrefixRules ArithmeticBinderSkeletonCertified ArithmeticBinderSkeletonGrammar ArithmeticTypingLeafValues ArithmeticSortedHeadExclusion
 ArithmeticGuardedPlateauDescent ArithmeticTypedHeadCases ArithmeticSubstitutionVariableCases ArithmeticFusedComponentApplicationClock.
Module ArithmeticFusedOperandBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation leaf_tag:=ArithmeticBinderSkeletonGrammar.leaf_tag.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition classifier G K M n k D u X z d A g gv:=
 ((derives G(row K n k u X z d A)*derives G(sorted M n D A g gv))+
 (derives G(Eq X(srt g))*derives G(Eq X A)))%type.
Definition move_classifier G K M n k D u X z d A g gv J f(m:mv G J f)(cls:classifier G K M n k D u X z d A g gv):
 classifier J(rename_parameters f K)(rename_parameters f M)(rn f n)(rn f k)(rn f D)(rn f u)(rn f X)(rn f z)(rn f d)(rn f A)(rn f g)(rn f gv).
Proof. destruct cls as [[rd formed]|[sort0 e]].
 - left;split;[lift m rd ArithmeticCapturedBinderRows.row_ren|lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename].
 - right;split;[pose proof(m _ sort0)as q;cbn[rename_formula]in q;rewrite ArithmeticArgumentPruning.unary_rename in q;exact q|exact(m _ e)].
Defined.
Definition link G K M n k D u X z d A g gv (cls:classifier G K M n k D u X z d A g gv):ArithmeticFusedOperandProduct.link G K n k u X z d A.
Proof. destruct cls as [[rd _]|[_ e]];[left;exact rd|right;exact e]. Defined.

Lemma change G Q N j n C t T a A (same:derives G(Eq t a))(type0:derives G(Eq T A))(old:derives G(obs Q N j n C t T)):
 derives G(obs Q N j n C a A).
Proof.
 apply and_intro;[apply and_intro|].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ old))];eqs.
 - eapply ArithmeticGuardedPlateauDescent.recurred;[|exact(and_right _ _ _ old)];apply ArithmeticFactTransport.call_equal;eqs.
Qed.
Lemma change_row G K n k u t a x h y (same:derives G(Eq t a))(r:derives G(row K n k u t x h y)):derives G(row K n k u a x h y).
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ r)];eqs|exact(and_right _ _ _ r)]. Qed.
Lemma change_prior G Q K N F v r t a (same:derives G(Eq t a))(ih:derives G(prior Q K N F v r t)):derives G(prior Q K N F v r a).
Proof. eapply ArithmeticPrefixRules.restrict;[exact ih|exact(left_equality _ _ _ _ same(reflexive G t))]. Qed.

Lemma sorted_leaf G Q K N F T R budget v r j n k C D u flag a X x h y A c
 (res:sup G Q K N F T R budget v r)(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C(unary(leaf_tag flag)a)X))(op:derives G(row K n k u(unary(leaf_tag flag)a)x h y))
 (source:derives G(Eq X(srt c)))(target:derives G(Eq(srt c)A)):derives G(ty(dst F T R)n D y A).
Proof.
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)). pose(bd:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed).
 pose(tree:=ArithmeticBinderSkeletonCertified.leaf G(normal_bound Q)flag a(transitive _ _ _ _ bd
  (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TApp(normal_bound Q)(normal_bound Q))))).
 pose(out:=ArithmeticFusedLambdaOperandTyping.classify G Q K N F T R budget v r j n k C D u(unary(leaf_tag flag)a)c x h y res fit
  (change _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)source old)op(and_left _ _ _ geo)(and_left _ _ _ (and_right _ _ _ geo))
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ geo)))(inr tree)).
 eapply ArithmeticFactTransport.transport;[|exact out];eqs.
Qed.

Definition leaf G Q K N F T R budget v r j n k C D u flag a X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C(unary(leaf_tag flag)a)X))(op:derives G(row K n k u(unary(leaf_tag flag)a)x h y))
 (cls:classifier G K(dst F T R)n k D u X z d A g gv):derives G(ty(dst F T R)n D y A).
Proof.
 destruct flag.
 - destruct cls as [[rd _]|[orig eq0]].
   + exact(ArithmeticFusedOperandScene.variable G Q K N F T R budget v r n k C D u a X x h y z d A res geo(and_left _ _ _ (and_left _ _ _ old))op rd).
   + exact(sorted_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true a X x h y A g res geo fit old op orig(transitivity _ _ _ _ (symmetry _ _ _ orig)eq0)).
 - pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)). pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
   pose(source:=symmetry _ _ _ (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)typed)).
   eapply(sorted_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false a X x h y A(nc 0)res geo fit old op source).
   exact(ArithmeticFusedOperandProduct.at_sort _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.compact res)(link _ _ _ _ _ _ _ _ _ _ _ _ _ cls)source).
Qed.

Definition lambda G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r(lam U t)))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C(lam U t)X))(op:derives G(row K n k u(lam U t)x h y))(cls:classifier G K(dst F T R)n k D u X z d A g gv):
 derives G(ty(dst F T R)n D y A).
Proof.
 destruct cls as [[rd formed]|[ex _]].
 - exact(ArithmeticFusedOperandLambda.application_operand G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv res(inl ih)geo fit old op rd formed).
 - apply false_elim;eapply(ArithmeticSortedHeadExclusion.lambda G Q(Succ n)C U t g(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs.
Qed.

Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.

Definition application_cases:=forall G Q K N F T R budget v r p n k C D u f a X x h y z d A g gv U V ca av cb bv s hs b fr ar,
 sup G Q K N F T R budget v r->derives G(prior Q K N F v r(app f a))->derives G(scene Q F v r n k C D u)->
 derives G(Le(Succ p)(low Q))->derives G(mix Q N p(Succ n)C f a X U V ca av cb bv s hs b)->
 derives G(Eq x(app fr ar))->derives G(raw K k u f fr)->derives G(raw K k u a ar)->derives G(read K n x h y)->
 classifier G K(dst F T R)n k D u X z d A g gv->derives G(ty(dst F T R)n D y A).

Lemma physical G Q K N F T R budget v r p n k C D u f a X x h y z d A g gv U V ca av cb bv s hs b
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r(app f a)))(geo:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le(Succ p)(low Q)))(parts:derives G(mix Q N p(Succ n)C f a X U V ca av cb bv s hs b))
 (op:derives G(row K n k u(app f a)x h y))(cls:classifier G K(dst F T R)n k D u X z d A g gv)(use:application_cases):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(ArithmeticFusedComponentApplicationClock.raw_children G K n k u f a x h y _ (ArithmeticFusedPathDeclarationProductRanks.compact res)(and_left _ _ _ op)(and_right _ _ _ op)).
 intros J e fr ar m same sf sa rd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in smaller.
 exact(use J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 (rn e p)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(rn e a)(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
 (rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e s)(rn e hs)(rn e b)fr ar
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)smaller ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)
 ltac:(lift m parts ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)same sf sa rd(move_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)).
Qed.

Lemma application G Q K N F T R budget v r j n k C D u f a X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r(app f a)))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C(app f a)X))(op:derives G(row K n k u(app f a)x h y))(cls:classifier G K(dst F T R)n k D u X z d A g gv)(use:application_cases):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(ArithmeticFusedComponentApplicationClock.at_occurrence G Q N j(Succ n)C(app f a)X f a _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))
 (ArithmeticFusedPathDeclarationProductRanks.normal res)fit old(eq_reflexivity G _)).
 intros J e p U V ca av cb bv s hs b m stamp parts;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in smaller.
 pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in rd.
 exact(physical J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 p(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(rn e a)(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
 U V ca av cb bv s hs b(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)smaller ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)
 (left_equality _ _ _ _ stamp(m _ fit))parts rd(move_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)use).
Qed.

Theorem dispatch G Q K N F T R budget v r j n k C D u t X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r t))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C t X))(op:derives G(row K n k u t x h y))(cls:classifier G K(dst F T R)n k D u X z d A g gv)(use:application_cases):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)C t X _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))(and_left _ _ _ (and_left _ _ _ old))).
 - intros J e flag a m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   exact(leaf J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
   (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)flag a(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)
   (change _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o)(change_row _ _ _ _ _ _ _ _ _ _ shape rd)(move_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)).
 - intros J e kind a b m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res).
   pose proof(m _ geo)as place;rewrite ArithmeticFusedOperandScene.scene_ren in place.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren in smaller.
   pose(orig:=change _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o).
   pose(whole:=change_row _ _ _ _ _ _ _ _ _ _ shape rd).
   pose(prev:=change_prior _ _ _ _ _ _ _ _ _ shape smaller).
   pose(cc:=move_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls).
   destruct kind.
   + eapply(ArithmeticFusedOperandProduct.product J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A));[exact res1|exact prev|exact place|exact(m _ fit)|exact orig|exact whole|exact(link _ _ _ _ _ _ _ _ _ _ _ _ _ cc)].
   + eapply(lambda J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv));[exact res1|exact prev|exact place|exact(m _ fit)|exact orig|exact whole|exact cc].
   + eapply(application J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv));[exact res1|exact prev|exact place|exact(m _ fit)|exact orig|exact whole|exact cc|exact use].
Qed.

Definition under_resources G H Q K N F T R budget v r(res:sup G Q K N F T R budget v r):sup(H::G)Q K N F T R budget v r.
Proof. destruct res;constructor;apply under;assumption. Defined.

Theorem all_rows G Q K N F T R budget v r(res:sup G Q K N F T R budget v r)(use:application_cases):
 derives G(All(ArithmeticFusedOperandQuery.property Q K N F v r)).
Proof.
 apply ArithmeticFusedOperandQuery.induction;intros J e a s m ih req.
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res).
 eapply or_elim;[exact req| |].
 - match goal with |-derives (?H::?B) _=>pose(st:=here B H);pose(rs:=under_resources _ H _ _ _ _ _ _ _ _ _ res1);pose(prev:=under B H _ ih)end.
   pose(place:=and_left _ _ _ st). pose(lim:=and_left _ _ _ (and_right _ _ _ st)).
   pose(rest:=and_right _ _ _ (and_right _ _ _ st)). pose(old:=and_left _ _ _ rest). pose(subj:=and_left _ _ _ (and_right _ _ _ rest)).
   pose(cf:=and_right _ _ _ (and_right _ _ _ rest)).
   eapply(dispatch _(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)a(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14));[exact rs|exact prev|exact place|exact lim|exact old|exact subj|left;split;[exact(and_left _ _ _ cf)|exact(and_right _ _ _ cf)]|exact use].
 - match goal with |-derives (?H::?B) _=>pose(st:=here B H);pose(rs:=under_resources _ H _ _ _ _ _ _ _ _ _ res1);pose(prev:=under B H _ ih)end.
   pose(place:=and_left _ _ _ st). pose(lim:=and_left _ _ _ (and_right _ _ _ st)).
   pose(rest:=and_right _ _ _ (and_right _ _ _ st)). pose(old:=and_left _ _ _ rest). pose(subj:=and_left _ _ _ (and_right _ _ _ rest)).
   eapply(dispatch _(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)a(srt(s 13))(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14)).
   + exact rs.
   + exact prev.
   + exact place.
   + exact lim.
   + exact old.
   + exact subj.
   + right;split;[apply eq_reflexivity|apply symmetry;exact(and_right _ _ _ (and_right _ _ _ rest))].
   + exact use.
Qed.
End ArithmeticFusedOperandBranches.
Print Assumptions ArithmeticFusedOperandBranches.dispatch.
Print Assumptions ArithmeticFusedOperandBranches.all_rows.
