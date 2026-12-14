(** Use the original selected declaration at the actual binder depth.
    The first application inherits its two component grades. Every outer
    original application is bounded by the same lambda annotation grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedProductGrades ArithmeticSelectedProductRoot ArithmeticLambdaCallOrigin
 ArithmeticMaximumFunctionality ArithmeticTypedSourceTransfer ArithmeticFusedPrefixFormationVariable ArithmeticFusedFutureEntry ArithmeticFusedPathDeclarationRootProduct
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFreshProductGrades ArithmeticRankedLookupInterfaces
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedSelectedTypedMarkTable ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses
 ArithmeticFusedCopiedSpineGrade ArithmeticFusedCopiedSpineGradeFlow ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedCopiedSpinePrefixGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation prefixes:=ArithmeticSelectedStampWitness.prefixes. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation dst:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation bd:=ArithmeticTypedProductGrades.bounds. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation machine:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation look Q D k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[D;k;U]).

Lemma at_lookup G X n D U V c rank ca i cb j d E m f A B a v b w
 (mx:derives G(ready X))(decl:derives G(root(prefixes X)n D U V c rank ca i cb j))(cost:derives G(bd i j rank))
 (pref:derives G(pre(prefixes X)n D d E))(age:derives G(Eq(Add n d)m))
 (fn:derives G(ty(obs X)m E f(pi A B)))(lk:derives G(look(obs X)E d(pi A B)))
 (caller:derives G(grades(obs X)m E A B a v b w)):derives G(bd v w rank).
Proof.
 pose(formed:=ArithmeticFusedPrefixFormationVariable.observed_lookup G X n D U V c rank ca i cb j d E m f A B mx decl pref age fn lk).
 pose(family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx))). pose(mf:=and_left _ _ _ family).
 pose(check:=and_intro _ _ _ (ArithmeticTypingOffsetModels.target_original _ _ mf)(ArithmeticTypingOffsetSetup.target_auxiliary _ _ mf)).
 pose(eq0:=ArithmeticFusedPathDeclarationRootProduct.compare G (dst(prefixes X))(obs X)m E A B ca i cb j a v b w check
    (ArithmeticTypedSourceTransfer.joint _ _ (and_left _ _ _ mx))formed caller).
 apply and_intro;[eapply left_equality;[apply successor;exact(and_left _ _ _ eq0)|exact(and_left _ _ _ cost)]|
   eapply left_equality;[exact(and_right _ _ _ eq0)|exact(and_right _ _ _ cost)]].
Qed.

Lemma seed G X e n D U V c ca i cb j (mx:derives G(ready X))
 (decl:derives G(root(prefixes X)n D U V c(e 20)ca i cb j))(cost:derives G(bd i j(e 20)))
 (pref:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1))):ArithmeticFusedCopiedSpineGradeFlow.head_cost G X e.
Proof.
 intros J g z Y m ez ey f x T o uf ux bl br fr _ active. subst Y.
 destruct fr as [orig left right sub1 sub2 signed copied]. pose(src:=and_left _ _ _ (and_right _ _ _ orig)).
 rewrite(ez 20).
 eapply(at_lookup J (ren g X)(rn g n)(rn g D)(rn g U)(rn g V)(rn g c)(rn g(e 20))(rn g ca)(rn g i)(rn g cb)(rn g j)
  (z 3)(z 2)(z 1)f(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)).
 - lift m mx ArithmeticSelectedStampLeaves.ready_ren.
 - lift m decl ArithmeticSelectedProductRoot.root_ren.
 - exact(m _ cost).
 - rewrite(ez 3),(ez 2);lift m pref ArithmeticTypedOffsetPrefix.state_rename.
 - rewrite(ez 3),(ez 1);exact(m _ age).
 - field src.
 - field active.
 - field(and_left _ _ _ orig).
Qed.

Definition parameters (e:nat->term) rank reserve k:=match k with 20=>rank|21=>reserve|_=>e k end.
Lemma operator_at_prefix G X e n D U V c rank ca i cb j reserve f x T o uf ux bl br (mx:derives G(ready X))
 (decl:derives G(root(prefixes X)n D U V c rank ca i cb j))(cost:derives G(bd i j rank))
 (pref:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1)))
 (ct:derives G(chart X(e 0)))(cm:derives G(machine(box e)))(fr:node G X e f x T o uf ux bl br):
 derives G(Or(inert(Add(e 6)reserve)uf)(bd(o 3)(o 5)rank)).
Proof.
 pose(z:=parameters e rank reserve).
 assert(fr1:node G X z f x T o uf ux bl br)by(destruct fr;constructor;assumption).
 exact(ArithmeticFusedCopiedSpineGradeFlow.function_with G X z f x T o uf ux bl br mx ct cm(seed G X z n D U V c ca i cb j mx decl cost pref age)fr1).
Qed.
Theorem at_prefix G X e n D U V c rank ca i cb j reserve f x T o uf ux bl br (mx:derives G(ready X))
 (decl:derives G(root(prefixes X)n D U V c rank ca i cb j))(cost:derives G(bd i j rank))
 (pref:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1)))
 (ct:derives G(chart X(e 0)))(cm:derives G(machine(box e)))(fr:node G X e f x T o uf ux bl br):
 derives G(Or(inert(Add(e 6)reserve)(app uf ux))(bd(o 3)(o 5)rank)).
Proof.
 pose(z:=parameters e rank reserve).
 assert(fr1:node G X z f x T o uf ux bl br)by(destruct fr;constructor;assumption).
 exact(ArithmeticFusedCopiedSpineGradeFlow.frame_with G X z f x T o uf ux bl br mx ct cm(seed G X z n D U V c ca i cb j mx decl cost pref age)fr1).
Qed.
Lemma lambda_cost G X p body (mx:derives G(ready X))(input:derives G(ArithmeticLambdaCallOrigin.input X p body)):derives G(bd(p 7)(p 9)(p 5)).
Proof.
 pose(cc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ input)))).
 pose(proof0:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ(p 7))(p 9)(p 5)(original_model _ _ (and_left _ _ _ mx))ltac:(field cc)).
 apply and_intro;field proof0.
Qed.
End ArithmeticFusedCopiedSpinePrefixGrades.
Print Assumptions ArithmeticFusedCopiedSpinePrefixGrades.operator_at_prefix.
Print Assumptions ArithmeticFusedCopiedSpinePrefixGrades.at_prefix.
Print Assumptions ArithmeticFusedCopiedSpinePrefixGrades.lambda_cost.
