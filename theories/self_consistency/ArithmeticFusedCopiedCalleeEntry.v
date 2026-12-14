(** At a physical beta return both witnesses of each read fit the
    resident bound, independently of the size of the observing tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceBinderOffsets ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets ArithmeticProjectedRawInput
 ArithmeticCapturedInnerReadCases ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticFusedRetainedCalleeInputs ArithmeticFusedPaidReadReturn
 ArithmeticFusedCalleeReceipt ArithmeticFusedCallerDigitRead ArithmeticFusedMarkedOperandHistory ArithmeticFusedPaidCopyBounds ArithmeticFusedPhysicalDigitScope
 ArithmeticFusedPathDeclarationSquare ArithmeticFusedCopiedClassifierSquare ArithmeticFusedCopiedClassifierRead ArithmeticFusedCodomainHistory ArithmeticFusedResidentDirectBeta ArithmeticFusedRetainedPaidReturn ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCalleeReadNormal ArithmeticGuardedSubstitutionSweep ArithmeticNeutralClassifierReadback ArithmeticParallelPassObservation
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedLambdaBody ArithmeticFusedZeroHead ArithmeticFusedCompactVariableOrigin ArithmeticNeutralLiteralEndpoint
 ArithmeticHereditaryNormalSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticParallelPassBounds ArithmeticClauseAssignments.
Module ArithmeticFusedCopiedCalleeEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation pair:=ArithmeticNeutralClassifierReadback.pair.
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Ltac fee m h:=let d:=fresh in pose proof(m _ h)as d;cbn[rename_formula]in d;rewrite iterate_rename in d;exact d.
Local Opaque iterate.

Theorem subject G P M p v n fn ar h F w last len L i y
 (mp:derives G(conditions P))(mm:derives G(conditions M))(paid:derives G(fund v M))(fp:derives G(fr p))
 (arg:derives G(pos p n ar last len L i y))(cap:derives G(Le(p 0)(iterate 650 v)))(edge:derives G(beta P n fn ar h F w))
 (sa:sc G n ar)(sb:sc G(Succ n)(w 3))(nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le(w 3)(iterate 652 v)))
 (hh:derives G(Le h(iterate 2352 v)))(ff:derives G(Le F(iterate 652 v))):derives G(priced M(iterate 2352 v)n y(w 3)F).
Proof.
 pose(yy:=and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap arg)).
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mm fp sa arg nn yy(and_left _ _ _ paid)).
 assert(limit:derives G(Le(w 1)(iterate 2352 v)))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects,successor_right;field edge|exact hh]).
 eapply(ArithmeticFusedCallerDigitRead.across G P(syntax_bound P)(syntax_table P)p n(w 3)ar last len L i y(w 4)(w 1)F _
 mp fp sa sb(original_model _ _ mp)ltac:(field edge)ltac:(field edge)arg).
 intros J f Q t d m mq cheap got;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose(E:=iterate 652(rn f v)). pose(W:=iterate 2352(rn f v)).
 assert(rfit:derives J(Le(iterate 153 E)W))by(unfold E,W;rewrite <-iterate_add;apply height_monotone;lia).
 assert(dfit:derives J(Le(iterate 164 W)(iterate 3413(rn f v))))by(unfold W;rewrite <-iterate_add;apply height_monotone;lia).
 pose proof(m _ paid)as rs;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in rs.
 pose(dd:=transitive _ _ _ _ cheap ltac:(fee m limit)).
 pose(cost:=ArithmeticFusedPaidReadReturn.at_script J Q(rename_parameters f M)E W(rn f n)(rn f y)(rn f(w 3))(rn f F)t d mq
 ltac:(lift m mm conditions_rename)(upsc _ _ _ _ _ m sy)(upsc _ _ _ _ _ m sb)ltac:(fee m nn)ltac:(fee m yy)ltac:(fee m bb)rfit
 (transitive J (rn f F) _ _ ltac:(fee m ff)(height_monotone 652 2352 ltac:(lia)J(rn f v)))dd
 (transitive _ _ _ _ dfit(and_left _ _ _ rs))(transitive _ _ _ _ dfit(and_right _ _ _ rs))got).
 exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ t d(transitive _ _ _ _ (and_left _ _ _ cost)rfit)dd(and_right _ _ _ cost)).
Qed.

Lemma pack G M v s t x h y j (bounds:derives G(ArithmeticFusedRetainedCalleeInputs.fees(iterate 3671 v)x h y j))
 (r:derives G(ArithmeticCapturedLowerEntry.row M s t x h y j)):derives G(rows M v s t).
Proof.
 unfold rows,ArithmeticCapturedLowerEntry.bounded_rows;eapply(ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>nth i[j;y;h;x]Zero)).
 - intros [|[|[|[|i]]]] idx;try lia;cbn[nth];field bounds.
 - rewrite ArithmeticCapturedLowerEntry.row_sub,ArithmeticLocalAssignments.assign_up.
   change(map_parameters(subst_term ?f)?M)with(subst_parameters f M);rewrite parameters_assign.
   unfold ArithmeticCapturedLowerEntry.row,act;change(rn(fun i=>4+i)?t)with(up 4 t);repeat rewrite ArithmeticLocalAssignments.assign_up;exact r.
Qed.

Definition declared M n D arg A C F z ca av cb bv t:=ArithmeticFusedRetainedCalleeInputs.declarations M(slots n D arg A C F z ca av cb bv)t.
Lemma declarations G M n D arg A C F z ca av cb bv t ann (mm:derives G(conditions M))(ch:derives G(kids M n D(lam ann t)arg A C z ca cb))
 (left:derives G(num M ca av))(right:derives G(num M cb bv)):derives G(declared M n D arg A C F z ca av cb bv t).
Proof.
 pose(fn:=and_left _ _ _ ch). pose(ne:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.LamNode n ann t mm(and_right _ _ _ fn)).
 pose(old:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D ann t A C(normal_model _ _ mm)(and_left _ _ _ ne)(and_left _ _ _ fn)).
 unfold declared,ArithmeticFusedRetainedCalleeInputs.declarations,ArithmeticSourceBinderOffsets.input.
 repeat first[exact left|exact right|solve[field ch]|exact(and_right _ _ _ ne)|exact(and_right _ _ _ old)|apply and_intro].
Qed.
Theorem paired_at d1 d2 (bd1:d1<=3671)(bd2:d2<=3671) G M v (s:nat->term)t
 (decl:derives G(ArithmeticFusedRetainedCalleeInputs.declarations M s t))
 (formed:derives G(ArithmeticFusedCompactVariableOrigin.typed M(s 0)(s 1)(s 6)(srt(s 9))))(normal:derives G(nf M(s 0)(s 5)))
 (body:derives G(priced M(iterate d1 v)(s 0)(s 2)t(s 5)))(cod:derives G(priced M(iterate d2 v)(s 0)(s 2)(s 4)(s 6))):
 derives G(rows M v s t).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ body);intros J f x h m bx bh first.
 pose proof(m _ cod)as second;rewrite ArithmeticFusedCalleeReceipt.priced_ren in second.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ second);intros K g y j more by0 bj last.
 pose(fg:=fun i=>g(f i)). pose(both:=join _ _ _ _ _ m more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticCapturedLowerEntry.bounded_ren.
 pose proof(both _ decl)as parts;rewrite ArithmeticFusedRetainedCalleeInputs.declarations_ren in parts.
 pose proof(both _ formed)as cls;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in cls.
 pose proof(both _ normal)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0.
 pose proof(more _ first)as lhs;rewrite ArithmeticNeutralClassifierReadback.pair_ren in lhs.
 cbn[rename_parameters map_parameters syntax_bound syntax_table normal_bound normal_table]in lhs,last;repeat rewrite rename_term_comp in lhs;repeat rewrite rename_term_comp in last.
 eapply(pack K(rename_parameters fg M)(rn fg v)(act fg s)(rn fg t)(rn g x)(rn g h)y j).
 - unfold ArithmeticFusedRetainedCalleeInputs.fees;repeat apply and_intro.
   + pose proof(more _ bx)as b;cbn[rename_formula]in b;rewrite rename_term_comp,iterate_rename in b;eapply transitive;[exact b|apply height_monotone;lia].
   + pose proof(more _ bh)as b;cbn[rename_formula]in b;rewrite rename_term_comp,iterate_rename in b;eapply transitive;[exact b|apply height_monotone;lia].
   + rewrite rename_term_comp,iterate_rename in by0;eapply transitive;[exact by0|apply height_monotone;lia].
   + rewrite rename_term_comp,iterate_rename in bj;eapply transitive;[exact bj|apply height_monotone;lia].
 - unfold ArithmeticCapturedLowerEntry.row,ArithmeticFusedRetainedCalleeInputs.declarations,ArithmeticSourceBinderOffsets.input in *;
   pose(arg:=and_left _ _ _ parts);repeat first[exact lhs|exact last|exact cls|exact nf0|solve[field arg]|solve[field parts]|apply and_intro].
Qed.
Theorem paired G M v (s:nat->term)t
 (decl:derives G(ArithmeticFusedRetainedCalleeInputs.declarations M s t))
 (formed:derives G(ArithmeticFusedCompactVariableOrigin.typed M(s 0)(s 1)(s 6)(srt(s 9))))(normal:derives G(nf M(s 0)(s 5)))
 (body:derives G(priced M(iterate 2352 v)(s 0)(s 2)t(s 5)))(cod:derives G(priced M(iterate 2202 v)(s 0)(s 2)(s 4)(s 6))):
 derives G(rows M v s t).
Proof. exact(paired_at 2352 2202 ltac:(lia) ltac:(lia) G M v s t decl formed normal body cod). Qed.
Theorem at_firing G Q P E M W R n k u a B s ar br ur total h T rawT d z v p last len L i y q stop steps H j C fn script F w D A ca av cb bv
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(me:derives G(conditions E))(mm:derives G(conditions M))(paid:derives G(fund v M))
 (data:derives G(ArithmeticFusedPathDeclarationSquare.diagram W R n k u a B s ar br ur total))(source:derives G(read Q(Succ n)s h T))
 (copy:derives G(fact(syntax_table P)(Succ(syntax_bound P))Substitute[k;u;T;rawT]))(target:derives G(read P n rawT d z))
 (room:derives G(ArithmeticFusedCopiedClassifierRead.bounds v n rawT d z h))(fp:derives G(fr p))(fq:derives G(fr q))
 (arg:derives G(pos p n ar last len L i y))(cod:derives G(pos q(Succ n)br stop steps H j C))(edge:derives G(beta E n fn ar script F w))
 (left:derives G(Le(p 0)(iterate 650 v)))(right:derives G(Le(q 0)(iterate 650 v)))(nn:derives G(Le(Succ n)(iterate 652 v)))
 (small:derives G(Le fn(iterate 652 v)))(hh:derives G(Le script(iterate 2352 v)))(ff:derives G(Le F(iterate 652 v)))
 (children:derives G(kids M n D(lam(w 2)(w 3))y A C z ca cb))(na:derives G(num M ca av))(nb:derives G(num M cb bv)):
 derives G(rows M v(slots n D y A C F z ca av cb bv)(w 3)).
Proof.
 pose(ss:=slots n D y A C F z ca av cb bv).
 pose(cls:=ArithmeticFusedCodomainHistory.two_digits G Q P M W R n k u a B s ar br ur total h T rawT d z v p last len L i y q stop steps H j C
 mq mp mm paid data source copy target room fp fq left right arg cod nn).
 pose(nd:=transitive _ _ _ _ (successor_right G n _ (reflexive _ _))nn).
 assert(shape:derives G(Eq fn(lam(w 2)(w 3))))by field edge.
 pose(budget:=left_equality _ _ _ _ shape small).
 pose(bb:=transitive G (w 3) _ _ (successor_right _ _ _ (reflexive _ _))(transitive _ _ _ _ (ArithmeticBinaryConstructors.second_bound G TLam(w 2)(w 3))budget)).
 pose(nf0:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n(w 2)(w 3)mm(and_right _ _ _ (and_left _ _ _ children))).
 pose(scope:=ArithmeticFusedRetainedPaidReturn.scope G M v(Succ n)(w 3)mm(and_left _ _ _ paid)nn bb nf0).
 assert(body:derives G(priced M(iterate 2352 v)n y(w 3)F)).
 {eapply(ArithmeticFusedCopiedClassifierSquare.scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ data);intros J f m sa unused.
  rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
  eapply(subject J(rename_parameters f E)(rename_parameters f M)(ren f p)(rn f v)(rn f n)(rn f fn)(rn f ar)(rn f script)(rn f F)(ren f w)(rn f last)(rn f len)(rn f L)(rn f i)(rn f y)).
  all:first[lift m me conditions_rename|lift m mm conditions_rename|lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
   lift m fp ArithmeticParallelPassObservation.frame_rename|lift m arg ArithmeticFusedMarkedOperandHistory.position_ren|fee m left|
   lift m edge ArithmeticFusedResidentDirectBeta.beta_ren|exact sa|exact(upsc _ _ _ _ _ m scope)|fee m nd|fee m bb|fee m hh|fee m ff]. }
 pose(E0:=iterate 652 v). assert(fit:derives G(Le(iterate 128 E0)(iterate 3413 v)))by(unfold E0;rewrite <-iterate_add;apply height_monotone;lia).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G E M E0 n(w 4)(w 1)F me mm(transitive _ _ _ _ fit(and_left _ _ _ paid))(transitive _ _ _ _ fit(and_right _ _ _ paid))nd ff ltac:(field edge)).
 eapply(paired G M v ss(w 3));[exact(declarations G M n D y A C F z ca av cb bv(w 3)(w 2)mm children na nb)|field children|exact norm|exact body|exact cls].
Qed.
End ArithmeticFusedCopiedCalleeEntry.
Print Assumptions ArithmeticFusedCopiedCalleeEntry.subject.
Print Assumptions ArithmeticFusedCopiedCalleeEntry.paired.
Print Assumptions ArithmeticFusedCopiedCalleeEntry.at_firing.
