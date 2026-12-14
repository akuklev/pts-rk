(** When the returned product is the image of a weakening, its two
    formation judgments survive a call even with a higher-grade lambda.
    The original read identifies the preimage in the caller context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSpineProductFormation ArithmeticFusedSpineMarkedFormation ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSelectedResultIndependent ArithmeticFusedZeroHead ArithmeticRankedLookupInterfaces ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedPathDeclarationSquareRows ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticNormalizedApplicationOrigin ArithmeticTypedSourceTransfer ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticSourceModelWitnesses ArithmeticParallelPassBounds ArithmeticDomainSyntax.
Module ArithmeticFusedSpineWeakeningFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation formed:=ArithmeticFusedSpineMarkedFormation.formed.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h)in field z].
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Definition image M t:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (syntax_bound M)
 (fact(up 1(syntax_table M))(Succ(up 1(syntax_bound M)))Shift[Zero;Var 0;up 1 t]).
Lemma image_ren M t f:rename_formula f(image M t)=image(rename_parameters f M)(rn f t).
Proof. unfold image;rewrite ArithmeticBoundedClauseSyntax.block_rename,fact_rename;cbn[map rename_term];
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.

Lemma prices G X M n D f a L H o U V base c i d j ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(room:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (shift:derives G(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;base;pi U V]))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V c i d j))(after:derives G(grades(obs X)n D L H ca x cb y)):
 derives G(And(Eq x i)(Eq y j)).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 assert(fn:derives G(ty Q n D f(pi(o 0)(o 1))))by field parts.
 pose(norm:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D f(pi(o 0)(o 1))mq mm
   (and_left _ _ _ room)(and_right _ _ _ room)fn).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm norm).
 assert(np:derives G(nf M(Succ n)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs).
 assert(raw:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;a;o 1;o 6]))by field parts.
 eapply(ArithmeticFusedSelectedResultIndependent.compare G Q M M n D(o 0)(o 2)(o 3)L H U V ca x cb y c i d j
   base(o 6)(o 7)a(srt(o 4))mq mm(ArithmeticTypedSourceTransfer.joint _ _ mm)).
 - apply and_intro;field parts.
 - exact(and_left _ _ _ kids).
 - exact np.
 - exact after.
 - exact before.
 - field parts.
 - eapply ArithmeticFactTransport.transport;[|exact raw];eqs.
 - field parts.
 - exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact shift].
Qed.

Theorem from_shift G X M n D f a L H o U V base ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(room:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (shift:derives G(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;base;pi U V]))
 (after:derives G(grades(obs X)n D L H ca x cb y)):derives G(formed M n D o U V ca x cb y).
Proof.
 eapply(ArithmeticFusedSpineProductFormation.certify_by G X M n D f a L H o U V ca x cb y mx mm room source shape after).
 intros J g c i d j m old _.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as eq0;cbn[rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose proof(m _ shift)as op;rewrite fact_rename in op;cbn[map rename_term] in op;rewrite ArithmeticBinaryConstructors.binary_rename in op.
 exact(prices J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)(act g o)(rn g U)(rn g V)
   (rn g base)c i d j(rn g ca)(rn g x)(rn g cb)(rn g y)
   ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift m mm conditions_rename)
   ltac:(lift m room ArithmeticFusedSpineProductFormation.covers_ren)src eq0 op old ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
Theorem when_image G X M n D f a L H o U V ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(room:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))(after:derives G(grades(obs X)n D L H ca x cb y)):
 derives G(Imp(image M(pi U V))(formed M n D o U V ca x cb y)).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?P::?K) _=>pose(g:=fun i=>1+i);pose(J:=P::K);pose(m:=fun Z(h:derives G Z)=>ArithmeticSourceModelWitnesses.under_block 1 (image M(pi U V)::G) (syntax_bound M) P Z (under G (image M(pi U V)) Z h))end.
 rewrite ArithmeticFusedSpineMarkedFormation.formed_ren.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as eq0;cbn[rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 eapply(from_shift J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)(act g o)(rn g U)(rn g V)
   (Var 0)(rn g ca)(rn g x)(rn g cb)(rn g y));[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|
   lift m room ArithmeticFusedSpineProductFormation.covers_ren|exact src|exact eq0| |lift m after ArithmeticRankedLookupInterfaces.grades_ren].
 unfold up;rewrite <-ArithmeticBinaryConstructors.binary_rename;apply here.
Qed.
End ArithmeticFusedSpineWeakeningFormation.
Print Assumptions ArithmeticFusedSpineWeakeningFormation.from_shift.
Print Assumptions ArithmeticFusedSpineWeakeningFormation.when_image.
