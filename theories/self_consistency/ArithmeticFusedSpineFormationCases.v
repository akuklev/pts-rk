(** Eliminate rigid formation cases inside a signed higher-grade application.
    The residual lambda branch retains the specific mark and both grade
    inequalities. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRankedLookupInterfaces ArithmeticFactTransport
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSpineProductFormation ArithmeticFusedSpineRigidFormation ArithmeticFusedSpineMarkedFormation
 ArithmeticFusedSelectedProductFrame ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticClauseFormula ArithmeticParallelPassBounds ArithmeticFusedSpineWeakeningFormation.
Module ArithmeticFusedSpineFormationCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation formed:=ArithmeticFusedSpineMarkedFormation.formed. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation signed:=ArithmeticFusedSelectedProductFrame.functional.

Definition is_sort t:=ArithmeticBoundedQuantifierBlocks.exists_block 1 t (Eq (ArithmeticClauseFormula.up 1 t)(srt(Var 0))).
Definition rigid U V k:=Or(is_sort V)(And(is_sort U)(Le two k)).
Lemma sort_ren t f:rename_formula f(is_sort t)=is_sort(rn f t).
Proof. unfold is_sort;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];
 rewrite ArithmeticBoundedClauseSyntax.up_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma rigid_ren U V k f:rename_formula f(rigid U V k)=rigid(rn f U)(rn f V)(rn f k).
Proof. unfold rigid;cbn [rename_formula];rewrite !sort_ren;reflexivity. Qed.
Lemma at_sort G t Z (shape:derives G(is_sort t))
 (use:forall J f level,mv G J f->derives J(Eq(rn f t)(srt level))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 t);[|exact shape].
 eapply(use _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.

Lemma change_terms G M n D U V U0 V0 ca i cb j (u:derives G(Eq U U0))(v:derives G(Eq V V0))
 (old:derives G(grades M n D U V ca i cb j)):derives G(grades M n D U0 V0 ca i cb j).
Proof.
 pose(ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D U D U0 (eq_reflexivity _ _)u).
 apply and_intro;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];repeat first[split|apply eq_reflexivity|exact u|exact tt].
 - exact(and_right _ _ _ (and_left _ _ _ old)).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ old))];repeat first[split|apply eq_reflexivity|exact v|exact ctx|exact tt].
 - exact(and_right _ _ _ (and_right _ _ _ old)).
Qed.

Theorem when_rigid G X M n D f a L H o U V ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades(obs X)n D L H ca x cb y)):
 derives G(Imp(rigid U V(o 5))(formed M n D o U V ca x cb y)).
Proof.
 apply imp_intro. eapply or_elim;[apply here| |].
 - eapply at_sort;[apply here|]. intros J g level later tail0.
   pose(m:=fun Z (p:derives G Z)=>later _ (under _ _ _ (under _ _ _ p))).
   pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
   pose proof(m _ shape)as sh;cbn [rename_formula] in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   pose(lit:=transitivity _ _ _ _ sh (ArithmeticBinaryConstructors.binary_equal _ TPi _ _ _ _ (eq_reflexivity _ _)tail0)).
   rewrite ArithmeticFusedSpineMarkedFormation.formed_ren. eapply change_terms;[apply eq_reflexivity|apply symmetry;exact tail0|].
   exact(ArithmeticFusedSpineRigidFormation.tail J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)
    (act g o)(rn g U)level (rn g ca)(rn g x)(rn g cb)(rn g y) ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
    ltac:(lift m mm conditions_rename)ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)src lit
    ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
 - match goal with |-derives (?P::?K) _=>pose(entry:=here K P)end.
   eapply at_sort;[exact(and_left _ _ _ entry)|]. intros J g level later dom0.
   pose(m:=fun Z (p:derives G Z)=>later _ (under _ _ _ (under _ _ _ p))).
   pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
   pose proof(m _ shape)as sh;cbn [rename_formula] in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   pose(lit:=transitivity _ _ _ _ sh (ArithmeticBinaryConstructors.binary_equal _ TPi _ _ _ _ dom0 (eq_reflexivity _ _))).
   rewrite ArithmeticFusedSpineMarkedFormation.formed_ren. eapply change_terms;[apply symmetry;exact dom0|apply eq_reflexivity|].
   exact(ArithmeticFusedSpineRigidFormation.domain J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)
    (act g o)level (rn g V)(rn g ca)(rn g x)(rn g cb)(rn g y) ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
    ltac:(lift m mm conditions_rename)ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)src lit
    (later _ (and_right _ _ _ entry))ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.

Local Abbreviation image:=ArithmeticFusedSpineWeakeningFormation.image.
Definition remaining G X M table n D a (o:nat->term) U V ca x cb y result :=
 (forall J g,mv G J g->derives J(rename_formula g(formed M n D o U V ca x cb y))->derives J(rename_formula g result))->
 (forall J g A t B da i db j k al bl h,mv G J g->
   derives J(signed (ren g X)(rn g table)(rn g n)(rn g D)(rn g a)(rn g(o 0))(rn g(o 12))(rn g(o 3))
     A t B da i db j k al bl h)->derives J(Le two(rn g(o 3)))->
   derives J(Not(rigid(rn g U)(rn g V)(rn g(o 5))))->
   derives J(Not(image(rename_parameters g M)(pi(rn g U)(rn g V))))->derives J(rename_formula g result))->derives G result.

Lemma reduce G X M table n D a o U V ca x cb y result
 (cost:derives G(Imp(rigid U V(o 5))(formed M n D o U V ca x cb y)))
 (independent:derives G(Imp(image M(pi U V))(formed M n D o U V ca x cb y)))
 (prior:ArithmeticFusedSpineMarkedFormation.available G X M table n D a o U V ca x cb y result):
 remaining G X M table n D a o U V ca x cb y result.
Proof.
 intros priced high;eapply prior;[exact priced|].
 intros J g A t B da i db j k al bl h m mark price.
 eapply or_elim;[exact(classical J(rigid(rn g U)(rn g V)(rn g(o 5))))| |].
 - eapply(priced _ g (fun Z p=>under _ _ _ (m Z p)));eapply imp_elim;[|apply here].
   pose proof(m _ cost)as c;cbn [rename_formula] in c;rewrite rigid_ren in c;apply under;exact c.
 - eapply or_elim;[apply(classical _ (image(rename_parameters g M)(pi(rn g U)(rn g V))))| |].
   + eapply(priced _ g (fun Z p=>under _ _ _ (under _ _ _ (m Z p))));eapply imp_elim;[|apply here].
     pose proof(m _ independent)as known;cbn[rename_formula] in known.
     rewrite ArithmeticFusedSpineWeakeningFormation.image_ren,ArithmeticBinaryConstructors.binary_rename in known;apply under,under;exact known.
   + eapply(high _ g A t B da i db j k al bl h (fun Z p=>under _ _ _ (under _ _ _ (m Z p))));
     [apply under,under;exact mark|apply under,under;exact price|apply under,here|apply here].
Qed.

Definition service G X M table n D a (o:nat->term) ca x cb y:=
 forall J g U V result,mv G J g->derives J(Eq(rn g(o 1))(pi U V))->
 remaining J (ren g X)(rename_parameters g M)(rn g table)(rn g n)(rn g D)(rn g a)(act g o)U V
   (rn g ca)(rn g x)(rn g cb)(rn g y)result.

Theorem supply G X M table n D f a L H o ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(after:derives G(grades(obs X)n D L H ca x cb y))
 (prior:ArithmeticFusedSpineMarkedFormation.service G X M table n D a o ca x cb y):
 service G X M table n D a o ca x cb y.
Proof.
 intros J g U V result m shape.
 eapply reduce;[| |exact(prior J g U V result m shape)].
 all: pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 - exact(when_rigid J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)(act g o)U V
   (rn g ca)(rn g x)(rn g cb)(rn g y)ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
   ltac:(lift m mm conditions_rename)ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)src shape
   ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
 - exact(ArithmeticFusedSpineWeakeningFormation.when_image J (ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)(act g o)U V
   (rn g ca)(rn g x)(rn g cb)(rn g y)ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
   ltac:(lift m mm conditions_rename)ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)src shape
   ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
End ArithmeticFusedSpineFormationCases.
Print Assumptions ArithmeticFusedSpineFormationCases.when_rigid.
Print Assumptions ArithmeticFusedSpineFormationCases.reduce.
Print Assumptions ArithmeticFusedSpineFormationCases.supply.
