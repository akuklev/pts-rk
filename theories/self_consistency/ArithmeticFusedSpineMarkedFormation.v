(** Invert the actual marked argument at any application on the original
    spine. Once its source codomain is exposed as a product, the caller's
    two literal sort codes type that product in the designated checker.
    The outstanding branch keeps the lambda's own signed body and its
    strictly smaller domain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticFusedZeroHead
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticFusedMarkedCallerReturn ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedProductFrame ArithmeticFusedSpineProductFormation
 ArithmeticParallelPassBounds ArithmeticFactTransport.
Module ArithmeticFusedSpineMarkedFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation one:=(Succ Zero).
Local Abbreviation allowed:=ArithmeticFusedSpineProductFormation.allowed. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation functional:=ArithmeticFusedSelectedProductFrame.functional. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.

Definition formed M n D (o:nat->term) U V ca x cb y:=grades M (Succ n)(xt D(o 0))U V ca x cb y.
Lemma formed_ren M n D o U V ca x cb y f:rename_formula f(formed M n D o U V ca x cb y)=
 formed (rename_parameters f M)(rn f n)(rn f D)(act f o)(rn f U)(rn f V)(rn f ca)(rn f x)(rn f cb)(rn f y).
Proof. unfold formed;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Definition available G X M table n D a (o:nat->term) U V ca x cb y result :=
 (forall J g,mv G J g->derives J(rename_formula g(formed M n D o U V ca x cb y))->derives J(rename_formula g result))->
 (forall J g A t B da i db j k al bl height,mv G J g->
   derives J(functional (ren g X)(rn g table)(rn g n)(rn g D)(rn g a)(rn g(o 0))(rn g(o 12))(rn g(o 3))
      A t B da i db j k al bl height)->derives J(Le(Succ one)(rn g(o 3)))->derives J(rename_formula g result))->derives G result.

Theorem resolve G X M table n D f a L H o U V ca x cb y result
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (ct:derives G(chart X table))(arg:derives G(signed X table n D a (o 0)(o 12)))
 (source:derives G(orig X n D f a (pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades (obs X)n D L H ca x cb y)):available G X M table n D a o U V ca x cb y result.
Proof.
 intros priced high.
 assert (fund:forall J g,mv G J g->derives J(allowed (rn g a)(rn g(o 3)))->derives J(rename_formula g(formed M n D o U V ca x cb y))).
 { intros J g m ok. rewrite formed_ren.
   pose proof (m _ source) as s;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in s.
   pose proof (m _ shape) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
   exact (ArithmeticFusedSpineProductFormation.certify J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)
     (rn g L)(rn g H)(act g o)(rn g U)(rn g V)(rn g ca)(rn g x)(rn g cb)(rn g y)
     ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) ltac:(lift m mm conditions_rename)
     ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren) s lit ok
     ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)). }
 pose (mq:=and_left _ _ _ mx).
 pose (normal:=and_right _ _ _ (ArithmeticFusedZeroHead.children G (obs X) ArithmeticBinaryConstructors.AppNode n f a mq
   (and_left _ _ _ (and_left _ _ _ source)))).
 assert (parts:derives G(grades (obs X)n D (o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field (and_left _ _ _ source).
 eapply (ArithmeticFusedSelectedProductFrame.operand G X table n D a (o 0)(o 12)(o 2)(o 3)result mq ct arg normal (and_left _ _ _ parts)).
 - intros J g m rigid;eapply (priced J g m), (fund J g m);apply imp_intro,false_elim;eapply imp_elim;[apply under;exact rigid|apply here].
 - intros J g A t B da i db j k al bl height m mark0.
   eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rn g(o 3))one)| |].
   + match goal with |-derives (?H0::?K) _=>pose (m0:=fun Z (v:derives G Z)=>under J H0 _ (m _ v)) end.
     eapply (priced _ g m0),(fund _ g m0);apply imp_intro,under,here.
   + match goal with |-derives (?H0::?K) _=>pose (m0:=fun Z (v:derives G Z)=>under J H0 _ (m _ v)) end.
     exact (high _ g A t B da i db j k al bl height m0 (under _ _ _ mark0) (here _ _)).
Qed.
Definition service G X M table n D a (o:nat->term) ca x cb y :=
 forall J g U V result,mv G J g->derives J(Eq(rn g(o 1))(pi U V))->
 available J (ren g X)(rename_parameters g M)(rn g table)(rn g n)(rn g D)(rn g a)(act g o)U V
   (rn g ca)(rn g x)(rn g cb)(rn g y)result.

Theorem supply G X M table n D f a L H o ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (ct:derives G(chart X table))(arg:derives G(signed X table n D a (o 0)(o 12)))
 (source:derives G(orig X n D f a (pi L H)o))(after:derives G(grades (obs X)n D L H ca x cb y)):
 service G X M table n D a o ca x cb y.
Proof.
 intros J g U V result m lit.
 pose proof(m _ source) as s;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in s.
 exact (resolve J (ren g X)(rename_parameters g M)(rn g table)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)
   (act g o) U V (rn g ca)(rn g x)(rn g cb)(rn g y) result ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
   ltac:(lift m mm conditions_rename) ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)
   ltac:(lift m ct ArithmeticFusedSelectedTypedMarkTable.model_ren) ltac:(lift m arg ArithmeticFusedSelectedTypedMark.row_ren)
   s lit ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
End ArithmeticFusedSpineMarkedFormation.
Print Assumptions ArithmeticFusedSpineMarkedFormation.resolve.
Print Assumptions ArithmeticFusedSpineMarkedFormation.supply.
