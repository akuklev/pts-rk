(** The lambda step of the bounded dependent operand query. Inverting
    its already formed destination classifier supplies both formation
    grades and the proper type of the body query's classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticGuardedPlateauSource ArithmeticCallBounds ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedLambdaOperandTyping ArithmeticFusedOperandClock
 ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticCapturedLambdaTyping
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedPathDeclarationSortRanks ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOperandLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation pair:=ArithmeticCapturedPairedBinders.pair.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior.
Local Abbreviation state:=ArithmeticFusedOperandQuery.state. Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Definition body_kind G Q K N F v r U t:=(derives G(prior Q K N F v r(lam U t))+{a:term & derives G(Eq t(var a))})%type.
Lemma body_kind_up G Q K N F v r U t J f(m:mv G J f)(way:body_kind G Q K N F v r U t):
 body_kind J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f U)(rn f t).
Proof. destruct way as [ih|[a ea]].
 - left;pose proof(m _ ih)as p;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in p;exact p.
 - right;exists(rn f a);pose proof(m _ ea)as p;cbn[rename_formula]in p;rewrite ArithmeticArgumentPruning.unary_rename in p;exact p.
Defined.

Definition body_at G Q K N F v r j U t:=(body_kind G Q K N F v r U t+derives G(ArithmeticFusedOperandStamp.row Q K N F v r j))%type.
Lemma body_at_up G Q K N F v r j U t J f(m:mv G J f)(way:body_at G Q K N F v r j U t):
 body_at J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f j)(rn f U)(rn f t).
Proof. destruct way as [old|row0];[left;exact(body_kind_up _ _ _ _ _ _ _ _ _ _ _ m old)|right;lift m row0 ArithmeticFusedOperandStamp.row_ren]. Defined.

Lemma body_query G Q K N F T R budget v r U t j n k C D u B x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(way:body_at G Q K N F v r j U t)
 (sample:derives G(state Q K N F v r t(slots j n k C D u B x h y z d A g gv))):derives G(ty(dst F T R)n D y A).
Proof.
 pose(S:=slots j n k C D u B x h y z d A g gv).
 destruct way as [[ih|[a e]]|stamp].
 - exact(ArithmeticFusedOperandQuery.lower G Q K N F T R budget v r(lam U t)t S res ih(ArithmeticBinaryConstructors.second_bound G TLam U t)sample).
 - pose(geo:=and_left _ _ _ sample). pose(data0:=and_right _ _ _ (and_right _ _ _ sample)).
   pose(old:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ data0))). pose(rd:=and_left _ _ _ (and_right _ _ _ data0)).
   assert(lit:derives G(ty Q(Succ n)C(var a)B))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
   assert(read0:derives G(row K n k u(var a)x h y))by(apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rd)];eqs|exact(and_right _ _ _ rd)]).
   exact(ArithmeticFusedOperandScene.variable G Q K N F T R budget v r n k C D u a B x h y z d A res geo lit read0(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data0)))).
 - exact(ArithmeticFusedOperandStamp.proper G Q K N F T R budget v r j t S res stamp(eq_reflexivity G j)sample).
Qed.

Lemma at_components G Q K N F T R budget v r j n k C D u U t B x h y z d A l q c count a av b bv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(way:body_at G Q K N F v r j U t)
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(dom:derives G(ty Q(Succ n)C U(srt c)))
 (actual:derives G(obs Q N j(Succ(Succ n))(xt C U)t B))(paired:derives G(pair K n k u U t B x h y z d A l q))
 (yy:derives G(Le y(ceil v)))(aa:derives G(Le A(ceil v)))
 (components:derives G(comp M n D(l 5)(q 6)count a av b bv)):derives G(ty M n D y A).
Proof.
 pose(left:=and_left _ _ _ paired). pose(right:=and_left _ _ _ (and_right _ _ _ paired)). pose(same:=and_right _ _ _ (and_right _ _ _ paired)).
 pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
 pose(origin:=and_left _ _ _ (and_left _ _ _ actual)). pose(up0:=transitive _ _ _ _ qb(increasing 1150 G v)).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 origin)up0).
 pose(child:=ArithmeticFusedOperandScene.extend G Q K N F T R budget v r n k C D u U(l 5)(l 1)(l 3)(l 0)(srt c)a av
 res place cc dom ltac:(field left)ltac:(field left)ltac:(field components)ltac:(apply and_intro;field components)).
 assert(original:derives G(row K(Succ n)(Succ k)(l 0)B(q 2)(q 4)(q 6))).
 {pose(eq0:=symmetry _ _ _ (and_left _ _ _ same)).
  assert(rr0:derives G(row K(Succ n)(Succ k)(q 0)B(q 2)(q 4)(q 6)))by field right.
  apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rr0)];eqs|exact(and_right _ _ _ rr0)]. }
 pose(S0:=slots j(Succ n)(Succ k)(xt C U)(xt D(l 5))(l 0)B(l 2)(l 4)(l 6)(q 2)(q 4)(q 6)b bv).
 assert(st:derives G(state Q K N F v r t S0)).
 {unfold state,S0;cbn[slots nth];apply and_intro;[exact child|apply and_intro;[exact fit|apply and_intro;[exact actual|apply and_intro;[field left|apply and_intro;[exact original|apply and_intro;field components]]]]]. }
 pose(body:=body_query G Q K N F T R budget v r U t j(Succ n)(Succ k)(xt C U)(xt D(l 5))(l 0)B(l 2)(l 4)(l 6)(q 2)(q 4)(q 6)b bv res way st).
 pose(ea:=and_left _ _ _ (and_right _ _ _ left)).
 assert(ep:derives G(Eq A(pi(l 5)(q 6))))by(eapply transitivity;[exact(and_left _ _ _ (and_right _ _ _ right))|
 apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;field same|apply eq_reflexivity]]).
 pose(D0:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ place)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 dom)up0)).
 pose(n0:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 dom)qb)).
 pose(cap:=iterate 1200 v). assert(pay:derives G(Le(iterate 256 cap)(iterate 3413 v)))by(unfold cap;rewrite <-iterate_add;apply height_monotone;lia).
 pose(hi:=height_monotone 1150 1200 ltac:(lia)G v).
 pose(done:=ArithmeticCapturedLambdaTyping.term G M cap n D(l 5)(l 6)(q 6)count a av b bv mm
 (transitive _ _ _ _ pay(and_left _ _ _ room))(transitive _ _ _ _ pay(and_right _ _ _ room))(transitive _ _ _ _ n0(increasing 1200 G v))D0
 (left_equality _ _ _ _ ea(transitive _ _ _ _ yy hi))(left_equality _ _ _ _ ep(transitive _ _ _ _ aa hi))components body).
 pose(e1:=symmetry _ _ _ ea). pose(e2:=symmetry _ _ _ ep). eapply ArithmeticFactTransport.transport;[|exact done];eqs.
Qed.

Lemma at_pair G Q K N F T R budget v r j n k C D u U t B x h y z d A l q c g gv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(way:body_at G Q K N F v r j U t)
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(dom:derives G(ty Q(Succ n)C U(srt c)))
 (actual:derives G(obs Q N j(Succ(Succ n))(xt C U)t B))(paired:derives G(pair K n k u U t B x h y z d A l q))
 (yy:derives G(Le y(ceil v)))(aa:derives G(Le A(ceil v)))(nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv)):
 derives G(ty M n D y A).
Proof.
 pose(right:=and_left _ _ _ (and_right _ _ _ paired)). pose(same:=and_right _ _ _ (and_right _ _ _ paired)).
 assert(ep:derives G(Eq A(pi(l 5)(q 6))))by(eapply transitivity;[exact(and_left _ _ _ (and_right _ _ _ right))|
 apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;field same|apply eq_reflexivity]]).
 assert(nP:derives G(nf M n(pi(l 5)(q 6))))by(eapply ArithmeticFactTransport.transport;[|exact nfA];eqs).
 assert(tP:derives G(ty M n D(pi(l 5)(q 6))(srt g)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ formed)];eqs).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
 eapply(ArithmeticBetaProductTyping.at_sort G M n D(l 5)(q 6)(srt g)g gv _ mm nP tP(eq_reflexivity _ _)(and_right _ _ _ formed)).
 intros J f a av b bv m prices;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ dom)as source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in source.
 pose proof(m _ actual)as body;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in body.
 eapply(at_components J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f t)(rn f B)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)(rr f l)(rr f q)
 (rn f c)(rn f gv)a av b bv(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(body_at_up _ _ _ _ _ _ _ _ _ _ _ _ m way)
 ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)source body ltac:(lift m paired ArithmeticCapturedPairedBinders.pair_ren)
 ltac:(pose proof(m _ yy)as y0;cbn[rename_formula]in y0;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in y0;exact y0)
 ltac:(pose proof(m _ aa)as a0;cbn[rename_formula]in a0;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in a0;exact a0)prices).
Qed.

Lemma at_sources G Q K N F T R budget v r j n k C D u U t B x h y z d A c g gv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(way:body_at G Q K N F v r j U t)
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(dom:derives G(ty Q(Succ n)C U(srt c)))
 (actual:derives G(obs Q N j(Succ(Succ n))(xt C U)t B))(left:derives G(row K n k u(lam U t)x h y))(right:derives G(row K n k u(pi U B)z d A))
 (formed:derives G(sorted M n D A g gv)):derives G(ty M n D y A).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
 pose(yy:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ left))(and_right _ _ _ sz)).
 pose(aa:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ right))(and_right _ _ _ sz)).
 pose(nfA:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u(pi U B)z d A mk mm sz(ArithmeticFusedPathDeclarationProductRanks.paid res)right).
 eapply(ArithmeticCapturedPairedBinders.project G K n k u(lam U t)(pi U B)U t B x h y z d A _ mk(eq_reflexivity _ _)(eq_reflexivity _ _)left right).
 intros J f l q m paired;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ dom)as source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in source.
 pose proof(m _ actual)as body;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in body.
 eapply(at_pair J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f t)(rn f B)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)l q
 (rn f c)(rn f g)(rn f gv)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(body_at_up _ _ _ _ _ _ _ _ _ _ _ _ m way)
 ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)source body paired
 ltac:(pose proof(m _ yy)as y0;cbn[rename_formula]in y0;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in y0;exact y0)
 ltac:(pose proof(m _ aa)as a0;cbn[rename_formula]in a0;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in a0;exact a0)
 ltac:(lift m nfA ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.

Lemma at_rule G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(way:body_at G Q K N F v r j U t)
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(normal:derives G(nf N(Succ n)(lam U t)))(rule:derives G(ArithmeticGuardedPlateauSource.common Q j(Succ n)C U t X))
 (left:derives G(row K n k u(lam U t)x h y))(right:derives G(row K n k u X z d A))(formed:derives G(sorted M n D A g gv)):derives G(ty M n D y A).
Proof.
 eapply(ArithmeticFusedOperandClock.at_rule G Q N j(Succ n)C U t X _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))
 (ArithmeticFusedPathDeclarationProductRanks.normal res)normal rule).
 intros J f U0 B c eb m same exposed dom _ actual;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose(su:=symmetry _ _ _ same). pose(ann:=ArithmeticBinaryConstructors.binary_equal J GExtend(rn f C)U0(rn f C)(rn f U) (eq_reflexivity _ _)su).
 pose(body:=ArithmeticFusedLambdaOperandTyping.body_cast _ _ _ _ _ _ _ _ _ _ ann(eq_reflexivity _ _)actual).
 assert(source:derives J(ty(rename_parameters f Q)(Succ(rn f n))(rn f C)(rn f U)(srt c)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ dom)];eqs).
 pose proof(m _ left)as subj;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in subj.
 pose proof(m _ right)as cls;rewrite ArithmeticCapturedBinderRows.row_ren in cls.
 assert(cls0:derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(pi(rn f U)B)(rn f z)(rn f d)(rn f A))).
 {pose(e:=transitivity _ _ _ _ exposed(ArithmeticBinaryConstructors.binary_equal J TPi U0 B(rn f U)B su(eq_reflexivity _ _))).
  apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cls)];eqs|exact(and_right _ _ _ cls)]. }
 exact(at_sources J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f t)B(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)c(rn f g)(rn f gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(body_at_up _ _ _ _ _ _ _ _ _ _ _ _ m way)
 ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)source body subj cls0 ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.

Theorem application_operand G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(way:body_kind G Q K N F v r U t)
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C(lam U t)X))
 (left:derives G(row K n k u(lam U t)x h y))(right:derives G(row K n k u X z d A))(formed:derives G(sorted M n D A g gv)):derives G(ty M n D y A).
Proof.
 eapply(at_rule G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv res(inl way)place fit(and_right _ _ _ (and_left _ _ _ old)));[|exact left|exact right|exact formed].
 exact(ArithmeticFusedOperandClock.lambda_rule G Q j(Succ n)C U t X(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))(and_right _ _ _ old)).
Qed.

Theorem earlier G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(prev:derives G(ArithmeticFusedOperandStamp.row Q K N F v r j))
 (place:derives G(scene Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))(old:derives G(obs Q N(Succ j)(Succ n)C(lam U t)X))
 (left:derives G(row K n k u(lam U t)x h y))(right:derives G(row K n k u X z d A))(formed:derives G(sorted M n D A g gv)):derives G(ty M n D y A).
Proof.
 eapply(at_rule G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv res(inr prev)place(ArithmeticCallBounds.forget_successor _ _ _ fit)(and_right _ _ _ (and_left _ _ _ old)));[|exact left|exact right|exact formed].
 exact(ArithmeticGuardedPlateauSource.descend G Q j(Succ n)C U t X fit(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))(and_right _ _ _ old)).
Qed.
End ArithmeticFusedOperandLambda.
Print Assumptions ArithmeticFusedOperandLambda.application_operand.
Print Assumptions ArithmeticFusedOperandLambda.earlier.
