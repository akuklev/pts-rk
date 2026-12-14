(** A diagonal read purchased in a smaller checker has small actual
    fields. Carry them into the fixed destination checker for use at the
    next enclosing application or binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedModelSyntax
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticCapturedBinderRows ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedCompactPackage.
Module ArithmeticDevelopedReadTreeFixed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation it:=iterate. Local Opaque iterate.
Theorem transfer G P K v n k u t y d (include0:derives G(inc P K))(bound:derives G(Le(normal_bound P)(it 794 v)))
 (data:derives G(row P n k u t y d y)):derives G(result true K v n k u t).
Proof.
 pose(raw:=and_left _ _ _ data);pose(read:=and_right _ _ _ data).
 eapply ArithmeticDevelopedReadTreeWitness.pack with(x:=y)(d:=d)(y:=y);apply and_intro.
 - exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ include0 raw).
 - apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ include0 read)|].
   pose(s:=fun j=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G P n y d y j read)bound).
   apply and_intro;[apply ArithmeticDevelopedReadTreeBudget.leaf;exact(s 1)|apply and_intro;apply ArithmeticDevelopedReadTreeBudget.leaf;[exact(s 2)|exact(s 3)]].
Qed.
Theorem allocate G K v X (mk:derives G(conditions K))(cash:derives G(paid v K))
 (go:forall J f P,mv G J f->derives J(conditions P)->derives J(inc P(rm f K))->derives J(Le(normal_bound P)(it 794(rn f v)))->
  derives J(Le(it 306(it 21(rn f v)))(syntax_bound P))->derives J(Le(it 306(it 21(rn f v)))(normal_bound P))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(it 327 v));intros J f R A T H m _ _ _ _ model0;rewrite iterate_rename in model0.
 pose(P:=ArithmeticTypedModelSyntax.instance(it 327(rn f v))R A T H).
 pose(upper:=ArithmeticSourceModelWitnesses.carriers J(it 327(rn f v))(it 327(rn f v))(reflexive _ _));rewrite <-iterate_add in upper.
 pose proof(m _ cash)as money;rewrite ArithmeticDevelopedCompactPackage.funded_ren in money.
 pose proof(m _ mk)as mk0;rewrite conditions_rename in mk0.
 eapply(go J f P m model0).
 - apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact model0|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk0|apply and_intro]].
   + eapply transitive;[exact(and_left _ _ _ upper)|];eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ money)].
   + eapply transitive;[exact(and_right _ _ _ upper)|];eapply transitive;[apply(height_monotone _ 850);lia|exact(and_right _ _ _ money)].
 - eapply transitive;[exact(and_right _ _ _ upper)|apply height_monotone;lia].
 - rewrite <-iterate_add;apply ArithmeticTypedModelSyntax.syntax_cover.
 - rewrite <-iterate_add;apply ArithmeticTypedModelSyntax.normal_cover.
Qed.
End ArithmeticDevelopedReadTreeFixed.
Print Assumptions ArithmeticDevelopedReadTreeFixed.allocate.
Print Assumptions ArithmeticDevelopedReadTreeFixed.transfer.
