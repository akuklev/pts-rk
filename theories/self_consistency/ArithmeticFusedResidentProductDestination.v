(** Reassemble both component typings at the original source destination,
    including the variable selecting a reducing lambda operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticFusedResidentProductBody ArithmeticFusedResidentOperandReads ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceProductTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedCalleeProductRead ArithmeticFusedCalleeReadNormal ArithmeticCallBounds ArithmeticPairDeductions ArithmeticMaximumFunctionality
 ArithmeticBetaProductTyping ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalizedFacts
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedResidentSortReturn ArithmeticNeutralClassifierReadback ArithmeticTreeDeductions ArithmeticTypedSortRule
 ArithmeticTypingContext ArithmeticFusedOperandBranches ArithmeticRankedLookupInterfaces ArithmeticFusedResidentBoundVariable ArithmeticSourceModelWitnesses ArithmeticFusedResidentProductExposure ArithmeticFusedResidentProductLeaves ArithmeticFusedResidentSelectedCodomain ArithmeticFusedResidentDestinationRoom ArithmeticProjectedBinderWeakening ArithmeticTypedSourceTransfer ArithmeticProductEndpointTyping.
Module ArithmeticFusedResidentProductDestination.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation reads:=ArithmeticFusedResidentOperandReads.readings.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac size1 m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.


Local Abbreviation leaf:=ArithmeticFusedResidentProductLeaves.leaf. Local Abbreviation family:=ArithmeticFusedResidentProductLeaves.family.
Local Abbreviation ready K M v:=(ArithmeticProjectedBinderWeakening.available K M(syntax_bound K)(iterate 3590 v)).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Lemma move_reads G J M v n D ar ann (m:forall A,derives G A->derives J A)(arg:reads G M v n D ar ann):reads J M v n D ar ann.
Proof. intros K g c d y more;exact(arg K g c d y(fun A h=>more A(m A h))). Qed.
Lemma space_ren K M v f:rename_formula f(ready K M v)=ready(rename_parameters f K)(rename_parameters f M)(rn f v).
Proof. rewrite ArithmeticProjectedBinderWeakening.available_ren,iterate_rename;reflexivity. Qed.
Lemma selected G variable K M v n D ar ann U V c ci x h y p name code a ai b bi
 (mk:derives G(conditions K))(paid:derives G(fund v K))(room:derives G(ready K M v))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(ar_bound:derives G(Le ar(iterate 2352 v)))
 (valid:derives G(wf K n D))(arg:reads G K v n D ar ann)(number:derives G(num K c ci))(small:derives G(Le ci v))(cc:derives G(Le c v))
 (sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))(obs:derives G(fields K false n Zero ar U V x h y p))
 (sl:derives G(Eq U(leaf variable name)))(sr:derives G(Eq V(var code)))(parts:derives G(comp K(Succ n)(xt D ann)U V ci a ai b bi))
 (select0:derives G(num K code(Succ Zero))):derives G(ty M n D y(srt c)).
Proof.
 pose(res:=and_right _ _ _ obs). pose(endpoint:=and_left _ _ _ res).
 pose(children:=ArithmeticFusedCalleeProductRead.children _ _ _ _ _ endpoint yb).
 pose(left:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ res)))).
 pose(right:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ res)))).
 pose(times:=ArithmeticCapturedBinderRows.scripts G false h(p 3)(p 4)(and_left _ _ _ (and_right _ _ _ res))).
 pose(max0:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ ai)bi ci(original_model _ _ mk)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))).
 pose(asc:=ArithmeticFusedResidentProductBody.grade G K v a ai mk paid(and_left _ _ _ parts)
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ max0))small)).
 pose(bsc:=ArithmeticFusedResidentProductBody.grade G K v b bi mk paid(and_left _ _ _ (and_right _ _ _ parts))
 (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ max0))small)).
 pose(dom:=ArithmeticFusedResidentProductLeaves.domain G variable K v n D ann ar U(p 1)(p 3)(p 5)name a mk paid nn dd valid arg asc ltac:(field parts)left sl
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ times))sb)(and_left _ _ _ children)).
 pose(cod:=ArithmeticFusedResidentSelectedCodomain.selected G K M(iterate 3590 v)v n D ann ar U V(p 5)a ai b bi code(p 0)(p 2)(p 4)(p 6)
 mk paid room nn dd(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G _ _))bsc)ar_bound
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_right _ _ _ times))sb)(and_right _ _ _ children)
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ res)))dom(and_left _ _ _ parts)(and_left _ _ _ (and_right _ _ _ parts))ltac:(field parts)sr select0 right arg).
 pose(larger:=ArithmeticFusedResidentDestinationRoom.inclusion _ _ _ v room).
 pose(mm:=and_left _ _ _ (and_right _ _ _ room)).
 assert(cash:derives G(fund v M)).
 { apply and_intro;[eapply transitive;[exact(and_left _ _ _ paid)|field larger]|eapply transitive;[exact(and_right _ _ _ paid)|field larger]]. }
 pose(pay:=ArithmeticFusedResidentProductBody.fee G M v 1200 cash ltac:(lia)).
 assert(parent:derives G(typed M n D(p 5)(srt a))).
 {apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.Typing _ larger(and_left _ _ _ dom))|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.Normal _ larger(and_right _ _ _ dom))]. }
 pose(answer:=ArithmeticProductEndpointTyping.product G M(iterate 1200 v)n D(p 5)(p 6)a ai b bi c ci mm(and_left _ _ _ pay)(and_right _ _ _ pay)nn dd
 (transitive _ _ _ _ (left_equality _ _ _ _ endpoint yb)(height_monotone 652 1200 ltac:(lia)G v))(transitive _ _ _ _ cc(increasing 1200 G v))parent cod
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ larger(and_left _ _ _ parts))(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ larger(and_left _ _ _ (and_right _ _ _ parts)))
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ larger number)(ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum _ larger(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(back:=symmetry _ _ _ endpoint);eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ answer)];eqs.
Qed.

Lemma components G variable codvar K M v n D ar ann U V c ci x h y p name code a ai b bi
 (mk:derives G(conditions K))(paid:derives G(fund v K))(room:derives G(ready K M v))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(ar_bound:derives G(Le ar(iterate 2352 v)))
 (valid:derives G(wf K n D))(arg:reads G K v n D ar ann)(number:derives G(num K c ci))(small:derives G(Le ci v))(cc:derives G(Le c v))
 (sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))(obs:derives G(fields K false n Zero ar U V x h y p))
 (sl:derives G(Eq U(leaf variable name)))(sr:derives G(Eq V(leaf codvar code)))(parts:derives G(comp K(Succ n)(xt D ann)U V ci a ai b bi)):
 derives G(ty M n D y(srt c)).
Proof.
 pose(larger:=ArithmeticFusedResidentDestinationRoom.inclusion _ _ _ v room).
 assert(other:forall J (m:forall F,derives G F->derives J F),ArithmeticFusedResidentProductLeaves.admissible J K codvar code->derives J(ty M n D y(srt c))).
 { intros J m ok;apply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.Typing _ (m _ larger)).
   exact(ArithmeticFusedResidentProductLeaves.components J variable codvar K v n D ar ann U V c ci x h y p name code
    (m _ mk)(m _ paid)(m _ nn)(m _ dd)(m _ valid)(move_reads _ _ _ _ _ _ _ _ m arg)(m _ number)(m _ small)(m _ cc)(m _ sb)(m _ yb)(m _ obs)(m _ sl)(m _ sr)a ai b bi(m _ parts)ok). }
 destruct codvar;[|exact(other G(fun A h=>h)tt)].
 eapply or_elim;[exact(classical G(num K code(Succ Zero)))| |exact(other _ (fun A h=>under _ _ _ h)(here _ _))].
 exact(selected _ variable K M v n D ar ann U V c ci x h y p name code a ai b bi
 (under _ _ _ mk)(under _ _ _ paid)(under _ _ _ room)(under _ _ _ nn)(under _ _ _ dd)(under _ _ _ ar_bound)(under _ _ _ valid)
 (move_reads _ _ _ _ _ _ _ _ (fun A h=>under _ _ _ h)arg)(under _ _ _ number)(under _ _ _ small)(under _ _ _ cc)(under _ _ _ sb)(under _ _ _ yb)
 (under _ _ _ obs)(under _ _ _ sl)(under _ _ _ sr)(under _ _ _ parts)(here _ _)).
Qed.
Theorem at_family G variable codvar K M v n D ar ann t B ca av cb bv c x h y name code
 (mk:derives G(conditions K))(paid:derives G(fund v K))(space:derives G(ready K M v))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(ar_bound:derives G(Le ar(iterate 2352 v)))
 (arg:reads G K v n D ar ann)(cc:derives G(Le c v))(sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))
 (op:derives G(row K n Zero ar t x h y))(shape:derives G(Eq t(family variable codvar name code)))
 (cal:derives G(cert K n D ann t B ca av cb bv))(cls:derives G(receipt K n ar B(srt c))):derives G(ty M n D y(srt c)).
Proof.
 pose(valid:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mk)
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cal))))).
 eapply(ArithmeticFusedResidentProductExposure.fold_family G variable codvar _ K v n D ar ann t B ca av cb bv c x h y name code mk cc op shape cal cls).
 intros J g p U V ci a ai b bi m K1 nr bd rows sl sr parts;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 exact(components J variable codvar K1(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)U V(rn g c)ci(rn g x)(rn g h)(rn g y)p(rn g name)(rn g code)a ai b bi
 ltac:(lift m mk conditions_rename)ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)ltac:(lift m space space_ren)
 ltac:(size1 m nn)ltac:(size1 m dd)ltac:(size1 m ar_bound)ltac:(lift m valid ArithmeticNormalizedFacts.fact_rename)
 (ArithmeticFusedResidentOperandReads.later _ _ _ _ _ _ _ _ _ m arg)nr bd(m _ cc)ltac:(size1 m sb)ltac:(size1 m yb)rows sl sr parts).
Qed.
End ArithmeticFusedResidentProductDestination.
Print Assumptions ArithmeticFusedResidentProductDestination.at_family.
