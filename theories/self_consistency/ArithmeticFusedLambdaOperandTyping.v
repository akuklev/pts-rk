(** Type a functional operand whose body is a type. The lambda's own
    source row supplies the body occurrence. It remains in the pool of the
    original application's strict predecessor while its context changes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedLambdaOperandRows ArithmeticFusedOperandClock ArithmeticFusedSortedOperandTyping ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductSite
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationProductChildren ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicReachedSort ArithmeticCapturedPairedBinders
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedCompactVariableOrigin ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticGuardedPlateauDescent ArithmeticCapturedLambdaTyping ArithmeticFusedPathDeclarationSortRanks ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedBinderRows ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSingleModelSelection
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticTypingRowDescent ArithmeticBinderSkeletonCertified
 ArithmeticRankStampNodes ArithmeticFusedZeroHead ArithmeticSourceSubstitutionReadbackPrice ArithmeticCallBounds ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticFusedLambdaOperandTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation rows:=ArithmeticFusedPathDeclarationProductClock.row.
Local Abbreviation read:=ArithmeticCapturedBinderRows.row. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation pair:=ArithmeticCapturedPairedBinders.pair. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma body_cast G Q N j n C C' t T T' (ec:derives G(Eq C C'))(et:derives G(Eq T T'))(old:derives G(obs Q N j n C t T)):derives G(obs Q N j n C' t T').
Proof.
 apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs|exact(and_right _ _ _ (and_left _ _ _ old))]|].
 eapply ArithmeticGuardedPlateauDescent.recurred;[|exact(and_right _ _ _ old)];apply ArithmeticFactTransport.call_equal;eqs.
Qed.

Lemma children G Q N j n C U t B Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(old:derives G(obs Q N j n C(lam U t)(pi U B)))
 (use:forall J f c,mv G J f->derives J(obs(rename_parameters f Q)(rename_parameters f N)(rn f j)(rn f n)(rn f C)(rn f U)(srt c))->
 derives J(obs(rename_parameters f Q)(rename_parameters f N)(rn f j)(Succ(rn f n))(xt(rn f C)(rn f U))(rn f t)(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedOperandClock.children G Q N j n C U t(pi U B)Z mq mn old).
 intros J f A B0 c d m ea e dom cod body;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(eb:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e)). pose(ea0:=symmetry _ _ _ ea).
 pose(kids:=ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.LamNode n U t mn(and_right _ _ _ (and_left _ _ _ old))).
 assert(normal:derives G(nf N n U))by(exact(and_left _ _ _ kids)).
 eapply(use J f c m).
 - eapply ArithmeticFusedPathDeclarationApplicationSource.together;[apply and_intro|lift m normal ArithmeticHereditaryNormalSyntax.normal_rename].
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ dom)];eqs.
   + eapply ArithmeticGuardedPlateauDescent.recurred;[|exact(and_right _ _ _ dom)];apply ArithmeticFactTransport.call_equal;eqs.
 - eapply body_cast;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact ea0]|exact eb|exact body].
Qed.

Definition classify G Q K N F T R budget v r j n k C D u a c x h y (resources:sup G Q K N F T R budget v r)
 (fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C a(srt c)))(rd:derives G(read K n k u a x h y))
 (window:derives G(win(ceil v)C D))(dep:derives G(depth(r 0)k n))(point:derives G(ev Q F r n k C D u))
 (source:(derives G(rows Q K N F v r j)+derives G(pure(normal_bound Q)a))%type):derives G(ty(dst F T R)n D y(srt c)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact point|];intros J f V m site.
 pose(S0:=ArithmeticFusedPathDeclarationProductSite.slots(rn f j)(rn f n)(rn f C)(rn f k)(rn f u)(rn f a)(rn f c)(rn f x)(rn f h)(rn f y)(rn f D)V).
 pose(b:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources).
 assert(st:derives J(ArithmeticFusedPathDeclarationProductSite.state(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)
 (ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f v)(rr f r)S0)).
 {unfold ArithmeticFusedPathDeclarationProductSite.state;cbn[S0 ArithmeticFusedPathDeclarationProductSite.slots nth].
  pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in o.
  apply and_intro;[exact(m _ fit)|apply and_intro;[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ o))|exact(and_right _ _ _ o)]|]].
  apply and_intro;[exact(and_right _ _ _ (and_left _ _ _ o))|apply and_intro;[lift m rd ArithmeticCapturedBinderRows.row_ren|apply and_intro]].
  - pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w;exact w.
  - apply and_intro;[exact(m _ dep)|exact site]. }
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 destruct source as [ih|tree].
 - exact(ArithmeticFusedPathDeclarationProductClock.use _ _ _ _ _ _ _ (rn f j)S0 ltac:(lift m ih ArithmeticFusedPathDeclarationProductClock.row_ren)
  (eq_reflexivity _ _)(ArithmeticFusedPathDeclarationProductRanks.qsize b)(ArithmeticFusedPathDeclarationProductRanks.ksize b)st).
 - exact(ArithmeticFusedSortedOperandTyping.at_tree _ _ _ _ _ _ _ _ _ _ S0 b st ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)).
Qed.

Theorem at_pair G Q K N F T R budget v r j n k C D u V U t e x h y z d A l q c cv g gv
 (M:=dst F T R)(resources:sup G Q K N F T R budget v r)(fit:derives G(Le j(low Q)))
 (window:derives G(win(ceil v)C D))(dep:derives G(depth(r 0)k n))(point:derives G(pt Q F r n k C D u V))
 (dom:derives G(obs Q N j(Succ n)C U(srt c)))(actual:derives G(obs Q N j(Succ(Succ n))(xt C U)t(srt e)))(nc:derives G(num Q c cv))
 (yy:derives G(Le y(ceil v)))(aa:derives G(Le A(ceil v)))(paired:derives G(pair K n k u U t(srt e)x h y z d A l q))(nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))
 (source:(derives G(rows Q K N F v r j)+(derives G(pure(normal_bound Q)U)*derives G(pure(normal_bound Q)t)))%type):
 derives G(ty M n D y A).
Proof.
 pose(left:=and_left _ _ _ paired). pose(right:=and_left _ _ _ (and_right _ _ _ paired)). pose(same:=and_right _ _ _ (and_right _ _ _ paired)).
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready resources). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact resources).
 pose(srcU:=match source with inl ih=>inl ih|inr p=>inr(fst p)end). pose(srcT:=match source with inl ih=>inl ih|inr p=>inr(snd p)end).
 pose(domain:=classify _ _ _ _ _ _ _ _ _ _ j n k C D u U c(l 1)(l 3)(l 5)resources fit dom ltac:(field left)window dep
 (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ _ point)srcU).
 pose(upper:=ArithmeticFusedPathDeclarationProductRanks.qsize resources). pose(size:=ArithmeticFusedPathDeclarationProductRanks.ksize resources).
 pose(ct:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ (and_left _ _ _ actual))).
 pose(bc:=transitive _ _ _ _ ct(transitive _ _ _ _ (and_right _ _ _ upper)(increasing 1150 G v))).
 pose(next:=ArithmeticFusedPathDeclarationProductWindow.extend G Q K F T R budget v r n k C D u U V(l 1)(l 3)(l 5)(l 0)c cv rd(ArithmeticFusedPathDeclarationProductRanks.paid resources)
  (ArithmeticFusedPathDeclarationProductRanks.incl resources)mk size(ArithmeticFusedPathDeclarationProductRanks.credit resources)dep window bc point ltac:(field left)ltac:(field left)domain nc).
 pose(body:=classify _ _ _ _ _ _ _ _ _ _ j(Succ n)(Succ k)(xt C U)(xt D(l 5))(l 0)t e(l 2)(l 4)(l 6)resources fit actual ltac:(field left)(and_left _ _ _ next)
 (ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ dep(eq_reflexivity _ _)(eq_reflexivity _ _))(and_right _ _ _ next)srcT).
 pose(z0:=ArithmeticFusedSymbolicReachedSort.fixed G K(Succ n)(Succ k)(q 0)(srt e)(q 2)(q 4)(q 6)e mk ltac:(field right)(eq_reflexivity _ _)).
 assert(shape:derives G(Eq A(pi(l 5)(srt e)))).
 {eapply transitivity;[exact(and_left _ _ _ (and_right _ _ _ right))|apply ArithmeticBinaryConstructors.binary_equal;apply symmetry;[field same|exact z0]]. }
 pose(cap:=iterate 1200 v). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid resources).
 pose(C0:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ (and_left _ _ _ dom))).
 pose(maxD:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ window(transitive _ _ _ _ C0(transitive _ _ _ _ (and_right _ _ _ upper)(increasing 1150 G v)))).
 assert(small:derives G(Le(ceil v)cap))by(apply height_monotone;lia).
 pose(eqy:=and_left _ _ _ (and_right _ _ _ left)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ (and_left _ _ _ dom)))(and_right _ _ _ upper))).
 assert(pay:derives G(Le(iterate 256 cap)(iterate 3413 v)))by(unfold cap;rewrite <-iterate_add;apply height_monotone;lia).
 exact(ArithmeticCapturedLambdaTyping.reenter G M cap n D y A(l 5)(l 6)(srt e)g gv mm
  (transitive _ _ _ _ pay(and_left _ _ _ room))(transitive _ _ _ _ pay(and_right _ _ _ room))
  (transitive _ _ _ _ nn(increasing 1200 G v))maxD(transitive _ _ _ _ yy small)(transitive _ _ _ _ aa small)
  eqy shape nfA(and_left _ _ _ formed)(and_right _ _ _ formed)body).
Qed.
Definition input G Q K N F v r j U t:=(derives G(rows Q K N F v r j)+(derives G(pure(normal_bound Q)U)*derives G(pure(normal_bound Q)t)))%type.
Definition move_input G Q K N F v r j U t J f (m:mv G J f)(h:input G Q K N F v r j U t):
 input J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(ArithmeticTypingOffsetParameters.rename_parameters f F)
 (rn f v)(rr f r)(rn f j)(rn f U)(rn f t).
Proof. destruct h as [ih|[a b]];[left;lift m ih ArithmeticFusedPathDeclarationProductClock.row_ren|right;split;[lift m a ArithmeticBinderSkeletonCertified.pure_rename|lift m b ArithmeticBinderSkeletonCertified.pure_rename]]. Defined.

Lemma at_sources G Q K N F T R budget v r j n k C D u V U t e x h y z d A c cv g gv (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(fit:derives G(Le j(low Q)))(window:derives G(win(ceil v)C D))
 (dep:derives G(depth(r 0)k n))(point:derives G(pt Q F r n k C D u V))
 (dom:derives G(obs Q N j(Succ n)C U(srt c)))(actual:derives G(obs Q N j(Succ(Succ n))(xt C U)t(srt e)))(nc:derives G(num Q c cv))
 (subject:derives G(read K n k u(lam U t)x h y))(classifier:derives G(read K n k u(pi U(srt e))z d A))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))(source:input G Q K N F v r j U t):
 derives G(ty M n D y A).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact resources). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize resources).
 pose(yy:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ subject))(and_right _ _ _ sz)).
 pose(aa:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ classifier))(and_right _ _ _ sz)).
 eapply(ArithmeticCapturedPairedBinders.project G K n k u(lam U t)(pi U(srt e))U t(srt e)x h y z d A _ mk(eq_reflexivity _ _)(eq_reflexivity _ _)subject classifier).
 intros J f l q m paired;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename. rewrite ArithmeticArgumentPruning.unary_rename in paired.
 pose proof(m _ dom)as dd;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in dd.
 pose proof(m _ actual)as bb;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in bb.
 pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w.
 eapply(at_pair J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f R)
  (rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f V)(rn f U)(rn f t)(rn f e)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)l q(rn f c)(rn f cv)(rn f g)(rn f gv)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)(m _ fit)w(m _ dep)ltac:(lift m point ArithmeticFusedSymbolicOffsetEvidence.point_ren)
  dd bb ltac:(unfold num in *;lift m nc fact_rename));[| |exact paired|lift m nfA ArithmeticHereditaryNormalSyntax.normal_rename|lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename|exact(move_input _ _ _ _ _ _ _ _ _ _ _ _ m source)].
 - pose proof(m _ yy)as small;cbn[rename_formula]in small;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in small;exact small.
 - pose proof(m _ aa)as small;cbn[rename_formula]in small;rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in small;exact small.
Qed.

Theorem at_rows G Q K N F T R budget v r j n k C D u V U t e x h y z d A g gv (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(fit:derives G(Le j(low Q)))(window:derives G(win(ceil v)C D))
 (dep:derives G(depth(r 0)k n))(point:derives G(pt Q F r n k C D u V))
 (old:derives G(obs Q N j(Succ n)C(lam U t)(pi U(srt e))))
 (subject:derives G(read K n k u(lam U t)x h y))(classifier:derives G(read K n k u(pi U(srt e))z d A))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))(source:input G Q K N F v r j U t):
 derives G(ty M n D y A).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready resources)).
 eapply(children G Q N j(Succ n)C U t(srt e)_ mq(ArithmeticFusedPathDeclarationProductRanks.normal resources)old).
 intros J f c m dom actual;rewrite ArithmeticArgumentPruning.unary_rename in actual. pose(P:=rename_parameters f Q).
 pose proof(m _ (and_left _ _ _ (and_left _ _ _ old)))as orig;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in orig.
 eapply(ArithmeticFusedLambdaOperandRows.domain_number J P(Succ(rn f n))(rn f C)(rn f U)(rn f t)(pi(rn f U)(srt(rn f e)))c _
  ltac:(lift m mq conditions_rename)orig(and_left _ _ _ (and_left _ _ _ dom))).
 intros H l cv more number;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose(fg:=fun i=>l(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ dom)as dd;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in dd.
 pose proof(more _ actual)as bb;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in bb.
 pose proof(both _ subject)as left;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in left.
 pose proof(both _ classifier)as right;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in right.
 pose proof(both _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w.
 rewrite !ArithmeticSingleModelSelection.model_comp in dd,bb;cbn[rename_term]in dd,bb;repeat rewrite rename_term_comp in dd;repeat rewrite rename_term_comp in bb.
 unfold P in number;rewrite ArithmeticSingleModelSelection.model_comp in number.
 eapply(at_sources H(rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)(ArithmeticTypingOffsetParameters.rename_parameters fg F)(rn fg T)(rn fg R)
 (rn fg budget)(rn fg v)(rr fg r)(rn fg j)(rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg u)(rn fg V)(rn fg U)(rn fg t)(rn fg e)(rn fg x)(rn fg h)(rn fg y)(rn fg z)(rn fg d)(rn fg A)(rn l c)cv(rn fg g)(rn fg gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both resources)(both _ fit)w(both _ dep)ltac:(lift both point ArithmeticFusedSymbolicOffsetEvidence.point_ren)dd bb number left right
 ltac:(lift both nfA ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift both formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)(move_input _ _ _ _ _ _ _ _ _ _ _ _ both source)).
Qed.

End ArithmeticFusedLambdaOperandTyping.
Print Assumptions ArithmeticFusedLambdaOperandTyping.at_pair.
Print Assumptions ArithmeticFusedLambdaOperandTyping.at_rows.
