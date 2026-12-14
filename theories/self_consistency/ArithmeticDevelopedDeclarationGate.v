(** Register the weakening certificate with the original price and depth facts. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDevelopedSourceChecks ArithmeticFusedPathDeclarationVariableLaw ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedPathStart ArithmeticFiniteSets ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandStart ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampWitness ArithmeticSelectedDeclarations ArithmeticRankStampWitness
 ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize ArithmeticUniformSweepSite.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedSourcePolicy ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedDeclarationLink ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedDeclarationGate.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation path X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer.
Local Abbreviation cond:=ArithmeticFusedSelectedQueryPolicy.gate. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation depth:=ArithmeticDevelopedSourcePolicy.depth.
Local Abbreviation template:=ArithmeticDevelopedSourcePolicy.template. Local Abbreviation law:=ArithmeticDevelopedDeclarationPolicy.law.
Local Abbreviation declared:=ArithmeticDevelopedDeclarationLink.declared. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation eta:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation st:=subst_term.
Definition permit X Z P w base Q U D V T oh th:=let old:=And(depth w)(facts X Z P w Q U D V T oh th) in
 cond(And old(law X w V))(template base Q U(cap X w))(bounded_and _ _ (bounded_and _ _ (bounded_eq _ _)(ArithmeticDevelopedSourcePolicy.bound X Z P w Q U D V T oh th))(ArithmeticDevelopedDeclarationPolicy.law_bounded X w V)).
Theorem install G X Z P w base Q U D V T y m d oh th g h q(o:=observer base Q U(cap X w))
 (Y:derives G(path X w))(F:derives G(ArithmeticFusedSelectedPathStart.funded X P w))(B:derives G(book X Z P w Q))(A:derives G(aux X Z w U))
 (I:derives G(origin X Z w o D V T y m d oh th g h))(prices:derives G(ArithmeticFusedPathDeclarationVariableLaw.law X w))
 (level:derives G(depth w))(link:derives G(declared(obs X)(w 3)(w 4)(w 1)V)):derives G(allowed(permit X Z P w base Q U D V T oh th)o q).
Proof.
 apply ArithmeticFusedSelectedQueryPolicy.install,and_intro;[apply and_intro;[exact level|exact(ArithmeticDevelopedSourcePolicy.collect G X Z P w base Q U D V T y m d oh th g h Y F B A I prices)]|].
 exact(ArithmeticDevelopedDeclarationPolicy.purchase G X w V(and_left _ _ _ I)level link).
Qed.
Theorem at_site G X Z P w base Q U D V T oh th p q
 (purchased:derives G(allowed(permit X Z P w base Q U D V T oh th)p q)):
 derives G(And(allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q)
 (law(sx(eta p)X)(ss(eta p)w)(st(eta p)V))).
Proof.
 pose(cert:=ArithmeticFusedSelectedQueryPolicy.recover G _ _ _ p q purchased).
 pose(rest:=and_right _ _ _ cert);pose(next:=and_right _ _ _ rest);pose(data:=and_right _ _ _ next).
 apply and_intro;[apply and_intro;[exact(and_left _ _ _ cert)|apply and_intro;[exact(and_left _ _ _ rest)|apply and_intro;[exact(and_left _ _ _ next)|exact(and_left _ _ _ data)]]]|].
 rewrite <-ArithmeticDevelopedDeclarationPolicy.law_sub;exact(and_right _ _ _ data).
Qed.
End ArithmeticDevelopedDeclarationGate.
Print Assumptions ArithmeticDevelopedDeclarationGate.install.
Print Assumptions ArithmeticDevelopedDeclarationGate.at_site.
