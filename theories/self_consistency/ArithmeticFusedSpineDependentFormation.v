(** Match both formation grades across an original dependent application,
    including a lambda argument and an arbitrarily masked codomain grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticFactTransport ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces ArithmeticFusedSpineProductFormation ArithmeticFusedSpineCodomainGrade ArithmeticFusedSpineLowerDomain
 ArithmeticFusedCodomainProbeLift ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSortGradeInduction ArithmeticFusedRetainedSelectedDomain ArithmeticFusedRetainedPaidReturn
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedZeroHead ArithmeticCapturedBinderRows ArithmeticBinaryConstructors ArithmeticRankStampNodes ArithmeticSourceModelWitnesses
 ArithmeticParallelPassBounds ArithmeticMaximumFunctionality ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedSpineDependentFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation one:=(Succ Zero).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Opaque iterate.
Local Ltac relabel m source shape before after:=
 let src:=fresh "src" in pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src;
 let eq0:=fresh "eq0" in pose proof(m _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0;
 let old:=fresh "old" in pose proof(m _ before)as old;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in old;
 let out:=fresh "out" in pose proof(m _ after)as out;rewrite ArithmeticRankedLookupInterfaces.grades_ren in out.
Lemma named G Q n k y U x h z L (r:derives G(row Q n k y U x h z))(e:derives G(Eq L z)):derives G(row Q n k y U x h L).
Proof. apply and_intro;[exact(and_left _ _ _ r)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ r)]];
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact e]. Qed.

Lemma at_lift_using G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(o 3))rank))
 (sh:derives G(raw(obs X)Shift[Zero;y;raised]))(left:derives G(row(obs X)n Zero y U x dh L))(right:derives G(row(obs X)(Succ n)one raised V r dr H)):
 derives G(Eq a b).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M v sq paid)).
 pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 assert(arg0:derives G(ty Q n D y(o 0)))by field parts.
 pose(bound:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D y(o 0)i arg0)(and_right _ _ _ sq)).
 pose(ny:=and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f y mq(and_left _ _ _ (and_left _ _ _ source)))).
 pose(nf0:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl ny).
 pose(sc:=ArithmeticFusedRetainedPaidReturn.scope G M v n y mm(and_left _ _ _ paid)(transitive _ _ _ _ (bound 0)(increasing 652 G v))
 (transitive _ _ _ _ (bound 2)(increasing 652 G v))nf0).
 pose(cap:=transitive _ _ _ _ (height_monotone 384 3413 ltac:(lia)G v)(and_left _ _ _ paid)).
 pose(link:=ArithmeticFusedCodomainProbeLift.prepare G M v n y raised mm cap(bound 0)(bound 2)sc(ArithmeticTypedSourceTransfer.numeric G Q M Shift _ incl sh)).
 eapply ex_elim;[exact link|].
 match goal with |-derives (?P::?K) _=>pose(g:=S);pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(pair:=and_right _ _ _ (here K P))end.
 relabel m source shape before after.
 eapply(ArithmeticFusedSpineCodomainGrade.at_rows_using _ (ren g X)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)
   (act g o)(rn g U)(rn g V)(rn g ua)(rn g ui)(rn g c)(rn g a)(rn g la)(rn g li)(rn g d)(rn g b)(rn g rank)
   (rn g raised)(rn g x)(rn g r)(rn g dh)(rn g dr)(Var 0)).
 all:try first[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
 lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|assumption|lift m max0 fact_rename|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)].
 apply and_intro;[lift m sh fact_rename|apply and_intro;[lift m left ArithmeticCapturedBinderRows.row_ren|apply and_intro;[lift m right ArithmeticCapturedBinderRows.row_ren|exact pair]]].
Qed.
Lemma at_lift G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(o 3))rank))
 (sh:derives G(raw(obs X)Shift[Zero;y;raised]))(left:derives G(row(obs X)n Zero y U x dh L))(right:derives G(row(obs X)(Succ n)one raised V r dr H)):
 derives G(Eq a b).
Proof. eapply(at_lift_using G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Theorem price_using G X M v n D f y L H o U V ua ui c a la li d b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(o 3))rank)):
 derives G(And(Eq li ui)(Eq b a)).
Proof.
 pose(Q:=obs X). pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 pose(max1:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mm)max0).
 pose(head:=ArithmeticFusedSpineLowerDomain.price_using G X M v n D f y L H o U V ua ui la li rank mx mm sq paid source shape
 (and_left _ _ _ before)(and_left _ _ _ after)(ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ max1))ih lower).
 apply and_intro;[apply symmetry;exact(and_right _ _ _ head)|apply symmetry].
 eapply(ArithmeticCapturedBinderRows.project G Q false n Zero y(o 1)U V(o 6)(o 7)(pi L H)_ (and_left _ _ _ mx)shape);[apply and_intro;field parts|].
 intros J g raised x r dh dr P T m ex ef eh sh left right;rewrite ArithmeticBinaryConstructors.binary_rename in ef.
 pose(dl:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ef). pose(dt:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ef).
 relabel m source shape before after.
 eapply(at_lift_using J (ren g X)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)(act g o)
 (rn g U)(rn g V)(rn g ua)(rn g ui)(rn g c)(rn g a)(rn g la)(rn g li)(rn g d)(rn g b)(rn g rank)raised x r dh dr).
 all:first[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
 lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|assumption|lift m max0 fact_rename|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)|
 exact(named _ _ _ _ _ _ _ _ _ _ left dl)|exact(named _ _ _ _ _ _ _ _ _ _ right dt)].
Qed.
Theorem price G X M v n D f y L H o U V ua ui c a la li d b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(o 3))rank)):
 derives G(And(Eq li ui)(Eq b a)).
Proof. eapply(price_using G X M v n D f y L H o U V ua ui c a la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Theorem both_using G X M v n D f y L H o U V la li d b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades(obs X)n D L H la li d b))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(o 3))rank)):
 derives G(grades M(Succ n)(xt D(o 0))U V la li d b).
Proof.
 pose(space:=ArithmeticFusedRetainedSelectedDomain.covers G (obs X) M v sq paid).
 eapply(ArithmeticFusedSpineProductFormation.certify_by G X M n D f y L H o U V la li d b mx mm space source shape after).
 intros J g ca i cb j m before cost.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply(price_using J (ren g X)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)(act g o)(rn g U)(rn g V)
 ca i cb j(rn g la)(rn g li)(rn g d)(rn g b)(rn g rank)).
 all:first[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
 lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|assumption|lift m after ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)].
Qed.
Theorem both G X M v n D f y L H o U V la li d b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades(obs X)n D L H la li d b))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(o 3))rank)):
 derives G(grades M(Succ n)(xt D(o 0))U V la li d b).
Proof. eapply(both_using G X M v n D f y L H o U V la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedSpineDependentFormation.
Print Assumptions ArithmeticFusedSpineDependentFormation.both.
