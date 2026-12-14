(** A sort-valued application at a retained binder. The original typed
    application names the sort of its result. The physical callee and
    operand histories supply the lower-rank comparison at that sort. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticRankedLookupInterfaces ArithmeticFusedRetainedCalleeFormation ArithmeticFusedRetainedPaidReturn
 ArithmeticFusedPaidSortReturn ArithmeticFusedSortGradeInduction ArithmeticFusedPathDeclarationHead ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedMarkedOperandHistory ArithmeticFusedPaidFiringRead ArithmeticProjectedRawInput
 ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticNeutralTraceReadback
 ArithmeticNeutralClassifierReadback ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticFusedSelectedProductFrame
 ArithmeticSelectedStampWitness ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticTypedSourceTransfer.
Module ArithmeticFusedRetainedSortDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ret:=ArithmeticFusedRetainedPaidReturn.returned. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation signed:=ArithmeticFusedSelectedProductFrame.functional. Local Opaque iterate.

Lemma ret_ren M n D y A t B F Z a i b j f:rename_formula f(ret M n D y A t B F Z a i b j)=
 ret(rename_parameters f M)(rn f n)(rn f D)(rn f y)(rn f A)(rn f t)(rn f B)(rn f F)(rn f Z)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold ret,ArithmeticFusedRetainedPaidReturn.returned,ArithmeticFusedRetainedCalleeFormation.certified;cbn[rename_formula];
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,
 !ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.

Theorem at_sort G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 body_pass arg_pass x last len H index y F word steps whole original script c old fresh W R (M:=dst P T S)(n:=s 0)
 (base:basis G Q P T S budget v r p q root s D C)(pt:derives G(point Q P r n(s 2)(s 1)D(s 3)V0))
 (before:derives G(Eq(r 3)(pi U V)))(grades:derives G(ranks Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam A t)))(visible:derives G(Eq V0(pi A B)))
 (fb:derives G(fr body_pass))(fa:derives G(fr arg_pass))
 (body_budget:derives G(fee body_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (sx:sc G n x)(ny:derives G(nf M n y))(nfF:derives G(nf M n F))
 (run:derives G(next body_pass n t x word steps F))(loc:derives G(pos arg_pass n x last len H index y))
 (head:derives G(read Q(Succ n)original script(srt c)))(edge:adv G n B x old fresh)
 (mr:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[s 2;s 3;original;old])):
 derives G(ret M n D y A t B F(srt c)ca i cb j).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready base). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(bd:=ArithmeticFusedPathDeclarationHead.small base). pose(room:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(bounds:=ArithmeticFusedRetainedCalleeFormation.input_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt before grades fn visible).
 pose(k:=and_left _ _ _ bounds). pose(nn:=and_left _ _ _ (and_right _ _ _ bounds)). pose(uu:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bounds))).
 pose(top:=increasing 652 G v).
 pose(so:=ArithmeticFusedRetainedPaidReturn.scope G M v n(s 3)mm(and_left _ _ _ room)(transitive _ _ _ _ nn top)(transitive _ _ _ _ uu top)
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(space:=height_monotone 1264 3413 ltac:(lia)G v).
 pose(nz:=ArithmeticFusedPaidSortReturn.normal_sort G Q M v n original script c mq mm(and_left _ _ _ bd)(and_right _ _ _ bd)
   (transitive _ _ _ _ space(and_left _ _ _ room))(transitive _ _ _ _ space(and_right _ _ _ room))nn head).
 eapply(ArithmeticFusedPaidSortReturn.trace G Q v n(s 2)(s 3)original script c old W R _ mq(and_left _ _ _ bd)(and_right _ _ _ bd)k so nn uu head mr sub0).
 intros J f I tab pass m mt a b fp pay walk;rewrite ret_ren,ArithmeticArgumentPruning.unary_rename.
 pose(basis1:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base).
 eapply(ArithmeticFusedRetainedPaidReturn.at_product J (rename_parameters f Q)(ArithmeticTypingOffsetParameters.rename_parameters f P)(rn f T)(rn f S)
   (rn f budget)(rn f v)(rr f r)(rr f p)(rr f q)(rr f root)(rr f s)(rn f D)(rn f C)(rn f V0)(rn f U)(rn f V)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f A)
   (rn f t)(rn f B)(rr f body_pass)(rr f arg_pass)pass(rn f x)(rn f last)(rn f len)(rn f H)(rn f index)(rn f y)(rn f F)(srt(rn f c))(rn f word)(rn f steps)
   (rn f whole)(rn f original)(rn f script)(srt(rn f c))(rn f old)(rn f fresh)(srt(rn f c))I tab Zero(srt(rn f c))basis1).
 - lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren.
 - pose proof(m _ before)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - lift m grades ArithmeticRankedLookupInterfaces.grades_ren.
 - pose proof(m _ fn)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof(m _ visible)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - lift m fb ArithmeticParallelPassObservation.frame_rename.
 - lift m fa ArithmeticParallelPassObservation.frame_rename.
 - exact fp.
 - lift m body_budget ArithmeticFusedPaidFiringRead.fields_ren.
 - pose proof(m _ arg_size)as sz;cbn[rename_formula]in sz;rewrite iterate_rename in sz;exact sz.
 - exact pay.
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx).
 - lift m ny ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift m nfF ArithmeticHereditaryNormalSyntax.normal_rename.
 - pose proof(m _ nz)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename in z;exact z.
 - lift m run ArithmeticTypedSourceParallelContractum.next_rename.
 - lift m loc ArithmeticFusedMarkedOperandHistory.position_ren.
 - pose proof(m _ head)as h;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - exact(ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m edge).
 - exact mt.
 - exact a.
 - exact b.
 - exact walk.
Qed.

Theorem marked G X table m E u V0 name k U body V ca i cb j g al bl height M n D y A t B F c cv d dv
 (mark:derives G(signed X table m E u V0 name k U body V ca i cb j g al bl height))(ih:derives G(prior M k))
 (mm:derives G(conditions M))(returned:derives G(ret M n D y A t B F(srt c)ca i cb j))
 (operand:derives G(typed M n D y A))(observed:derives G(sorted M n D F d dv))(number:derives G(ArithmeticTypedSourcePackets.nat_value M c cv)):
 derives G(And(Eq c d)(Eq cv dv)).
Proof.
 assert(drop:derives G(Le(Succ i)k))by(exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _
   (and_right _ _ _ (and_right _ _ _ mark))))))).
 pose(s:=fun l=>nth l[n;D;y;A;t;B;F;srt c;ca;cb;j;d;dv]Zero).
 assert(data0:derives G(ArithmeticFusedSortGradeInduction.sample M i s))by
   (apply and_intro;[field returned|apply and_intro;[exact operand|apply and_intro;[exact observed|exact(and_right _ _ _ returned)]]]).
 pose(e:=ArithmeticFusedSortGradeInduction.lower G M k i s ih drop data0).
 pose(code:=ArithmeticTreeDeductions.unary_injective G TSort c d e).
 apply and_intro;[exact code|]. eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ mm)|exact number|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ observed)];split;[apply symmetry;exact code|split;[apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticFusedRetainedSortDescent.
Print Assumptions ArithmeticFusedRetainedSortDescent.at_sort.
Print Assumptions ArithmeticFusedRetainedSortDescent.marked.
