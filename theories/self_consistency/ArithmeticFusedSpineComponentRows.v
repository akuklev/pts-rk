(** Invert the product formation and the actual binder read at one signed
    application. Both sort observations retain their predecessor occurrence
    in the original checker. The lifted codomain uses its own shifted operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticNormalizedApplicationOrigin
 ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationApplicationSource ArithmeticCapturedBinderRows ArithmeticCapturedBinderRead
 ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn ArithmeticFusedZeroHead ArithmeticOriginalApplicationOccurrences
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades
 ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypingRowDescent
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSingleModelSelection ArithmeticDomainSyntax ArithmeticNaturalFunctionality ArithmeticTreeDeductions.
Module ArithmeticFusedSpineComponentRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation src:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition component Q M j n C D k u t x h F a i c l:=
 And(obs Q M j(Succ n)C t(srt a))(And(row Q n k u t x h F)(And(sorted Q n D F c l)(num Q a i))).
Lemma component_ren Q M j n C D k u t x h F a i c l f:rename_formula f(component Q M j n C D k u t x h F a i c l)=
 component(rename_parameters f Q)(rename_parameters f M)(rn f j)(rn f n)(rn f C)(rn f D)(rn f k)(rn f u)(rn f t)(rn f x)(rn f h)(rn f F)(rn f a)(rn f i)(rn f c)(rn f l).
Proof. unfold component,num;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename,
 ArithmeticCapturedBinderRows.row_ren,ArithmeticWorkerBodyLabelledLambda.sorted_rename,fact_rename;reflexivity. Qed.

Lemma name_endpoint G Q n k u t x h F F' (r:derives G(row Q n k u t x h F))(e:derives G(Eq F F')):derives G(row Q n k u t x h F').
Proof. apply and_intro;[exact(and_left _ _ _ r)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ r)];eqs]. Qed.

Definition projected G Q M j n D A y U V L H a i b l ca p cb q Z:=
 forall J f raised ar br dh dk,mv G J f->
 derives J(fact(syntax_table(rename_parameters f Q))(Succ(syntax_bound(rename_parameters f Q)))Shift[Zero;rn f y;raised])->
 derives J(component(rename_parameters f Q)(rename_parameters f M)(rn f j)(rn f n)(xt(rn f D)(rn f A))(rn f D)Zero(rn f y)(rn f U)ar dh(rn f L)(rn f a)(rn f i)(rn f ca)(rn f p))->
 derives J(component(rename_parameters f Q)(rename_parameters f M)(rn f j)(Succ(rn f n))(xt(xt(rn f D)(rn f A))(rn f U))(xt(rn f D)(rn f L))(Succ Zero)raised(rn f V)br dk(rn f H)(rn f b)(rn f l)(rn f cb)(rn f q))->
 derives J(rename_formula f Z).

Lemma project G Q M j n D A y U V L H t x h a i b l ca p cb q Z
 (mq:derives G(conditions Q))(e:derives G(Eq t(pi U V)))(whole:derives G(row Q n Zero y t x h(pi L H)))
 (left:derives G(obs Q M j(Succ n)(xt D A)U(srt a)))(right:derives G(obs Q M j(Succ(Succ n))(xt(xt D A)U)V(srt b)))
 (ai:derives G(num Q a i))(bl:derives G(num Q b l))(seen:derives G(grades Q n D L H ca p cb q))
 (use:projected G Q M j n D A y U V L H a i b l ca p cb q Z):derives G Z.
Proof.
 eapply(ArithmeticCapturedBinderRows.project G Q false n Zero y t U V x h(pi L H)Z mq e whole).
 intros J f raised ar br dh dk L' H' m _ ep _ sh first second.
 rewrite ArithmeticBinaryConstructors.binary_rename in ep.
 pose(el:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ep)).
 pose(er:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ep)).
 pose proof(m _ left)as lo;pose proof(m _ right)as ro;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lo,ro.
 unfold num in ai,bl.
 pose proof(m _ seen)as target;rewrite ArithmeticRankedLookupInterfaces.grades_ren in target.
 eapply(use J f raised ar br dh dk m sh);apply and_intro;[exact lo| |exact ro|];apply and_intro.
 - exact(name_endpoint _ _ _ _ _ _ _ _ _ _ first el).
 - apply and_intro;[exact(and_left _ _ _ target)|lift m ai fact_rename].
 - exact(name_endpoint _ _ _ _ _ _ _ _ _ _ second er).
 - apply and_intro;[exact(and_right _ _ _ target)|lift m bl fact_rename].
Qed.

Theorem at_call G X M n D f y L H o U V ca p cb q Z (Q:=src X)(j:=normal_bound Q)
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M Q))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))(after:derives G(grades Q n D L H ca p cb q))
 (use:forall J g a i b l raised ar br dh dk,mv G J g->
 derives J(fact(syntax_table(rename_parameters g Q))(Succ(syntax_bound(rename_parameters g Q)))Maximum[Succ i;l;rn g(o 5)])->
 derives J(fact(syntax_table(rename_parameters g Q))(Succ(syntax_bound(rename_parameters g Q)))Shift[Zero;rn g y;raised])->
 derives J(component(rename_parameters g Q)(rename_parameters g M)(rn g j)(rn g n)(xt(rn g D)(rn g(o 0)))(rn g D)Zero(rn g y)(rn g U)ar dh(rn g L)a i(rn g ca)(rn g p))->
 derives J(component(rename_parameters g Q)(rename_parameters g M)(rn g j)(Succ(rn g n))(xt(xt(rn g D)(rn g(o 0)))(rn g U))(xt(rn g D)(rn g L))(Succ Zero)raised(rn g V)br dk(rn g H)b l(rn g cb)(rn g q))->
 derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(mq:=and_left _ _ _ mx). pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 assert(fn:derives G(ty Q n D f(pi(o 0)(o 1))))by field parts.
 pose(normal:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D f(pi(o 0)(o 1))mq mm(and_left _ _ _ space)(and_right _ _ _ space)fn).
 pose(body:=and_right _ _ _ (ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm normal)).
 assert(t0:derives G(ty Q(Succ n)(xt D(o 0))(o 1)(srt(o 4))))by field parts.
 assert(old:derives G(occ Q(Succ j)(Succ n)(xt D(o 0))(o 1)(srt(o 4))))by(apply and_intro;[exact t0|apply ArithmeticTypingRowDescent.from_typing;assumption]).
 eapply(ArithmeticFusedPathDeclarationProductSource.descend G Q M j(Succ n)(xt D(o 0))(o 1)(srt(o 4))U V Z mq(reflexive _ _)mm body old shape).
 intros J g a i b l c v m kids. pose(P:=rename_parameters g Q). pose(N:=rename_parameters g M).
 pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in kids.
 pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof(m _ parts)as inputs;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in inputs.
 assert(rc:derives J(row P(rn g n)Zero(rn g y)(rn g(o 1))(rn g(o 6))(rn g(o 7))(pi(rn g L)(rn g H))))by(apply and_intro;field inputs).
 pose(code:=ArithmeticTreeDeductions.unary_injective _ _ _ _ (and_left _ _ _ kids)).
 assert(inputnum:derives J(num P(rn g(o 4))(rn g(o 5))))by field inputs.
 assert(oldnum:derives J(num P c(rn g(o 5))))by(eapply ArithmeticFactTransport.transport;[|exact inputnum];eqs).
 pose(grade:=ArithmeticNaturalFunctionality.natural_unique J (syntax_bound P)(syntax_table P)c v(rn g(o 5))(original_model _ _ cfg)ltac:(field kids)oldnum).
 assert(mx0:derives J(fact(syntax_table P)(Succ(syntax_bound P))Maximum[Succ i;l;v]))by field kids.
 assert(cost:derives J(fact(syntax_table P)(Succ(syntax_bound P))Maximum[Succ i;l;rn g(o 5)]))by
   (eapply ArithmeticFactTransport.transport;[|exact mx0];eqs).
 eapply(project J P N(rn g j)(rn g n)(rn g D)(rn g(o 0))(rn g y)(rn g U)(rn g V)(rn g L)(rn g H)(rn g(o 1))(rn g(o 6))(rn g(o 7))
   a i b l(rn g ca)(rn g p)(rn g cb)(rn g q)_ cfg e rc).
 - apply ArithmeticFusedPathDeclarationApplicationSource.together;field kids.
 - apply ArithmeticFusedPathDeclarationApplicationSource.together;field kids.
 - field kids.
 - field kids.
 - lift m after ArithmeticRankedLookupInterfaces.grades_ren.
 - intros K h raised ar br dh dk more shift left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold P,N in shift,left,right;rewrite !ArithmeticSingleModelSelection.model_comp in left,right.
   repeat rewrite rename_term_comp in left. repeat rewrite rename_term_comp in right.
   rewrite ArithmeticSingleModelSelection.model_comp,rename_term_comp in shift.
   pose proof(more _ cost)as z;rewrite fact_rename in z;change (derives K(fact(syntax_table(rename_parameters h P))(Succ(syntax_bound(rename_parameters h P)))Maximum[Succ(rn h i);rn h l;rn h(rn g(o 5))])) in z.
   unfold P in z;rewrite ArithmeticSingleModelSelection.model_comp,rename_term_comp in z.
   exact(use K (fun t=>h(g t))(rn h a)(rn h i)(rn h b)(rn h l)raised ar br dh dk(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)z shift left right).
Qed.
End ArithmeticFusedSpineComponentRows.
Print Assumptions ArithmeticFusedSpineComponentRows.at_call.
