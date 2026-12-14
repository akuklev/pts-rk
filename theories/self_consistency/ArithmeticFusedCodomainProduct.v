(** Rebuild the test product from its two independently read components.
    Once the codomain grade bounds the successor domain grade, the product
    has the same literal sort code as the codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram
 ArithmeticFusedZeroSelection ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets ArithmeticProductEndpointTyping ArithmeticTypedSourceProductGrade
 ArithmeticCapturedBinderRows ArithmeticSubstitutionConstructors ArithmeticReadbackConstructors ArithmeticBinaryConstructors ArithmeticNeutralClassifierReadback.
Module ArithmeticFusedCodomainProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation q:=ArithmeticNormalizedProgram.query.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation recpt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Opaque iterate.
Definition form_cost U V i j:=sum[pi U V;invoke Maximum[Succ i;j;j]].
Lemma form_sub U V i j f:subst_term f(form_cost U V i j)=form_cost(subst_term f U)(subst_term f V)(subst_term f i)(subst_term f j).
Proof. unfold form_cost,sum;cbn[fold_right subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Theorem formation G M w n C U V a i b j
 (mm:derives G(conditions M))(bs:derives G(Le(iterate 384 w)(syntax_bound M)))(bn:derives G(Le(iterate 384 w)(normal_bound M)))
 (nn:derives G(Le n w))(cc:derives G(Le C w))(bb:derives G(Le b w))(small:forall z,derives G(Le(nth z[U;V;i;j]Zero)w))
 (left:derives G(typed M n C U(srt a)))(right:derives G(typed M(Succ n)(xt C U)V(srt b)))
 (na:derives G(num M a i))(nb:derives G(num M b j))(dom:derives G(Le(Succ i)j)):derives G(typed M n C(pi U V)(srt b)).
Proof.
 pose proof(expression_bound(form_cost(Var 0)(Var 1)(Var 2)(Var 3))G _ w small)as e;rewrite form_sub in e.
 assert(cap:derives G(Le(form_cost U V i j)(iterate 128 w)))by(eapply transitive;[exact e|apply height_monotone;vm_compute;lia]).
 pose(base:=increasing 128 G w).
 eapply(ArithmeticProductEndpointTyping.product G M(iterate 128 w)n C U V a i b j b j mm);
 [rewrite <-iterate_add;exact bs|rewrite <-iterate_add;exact bn|exact(transitive _ _ _ _ nn base)|exact(transitive _ _ _ _ cc base)|
 eapply transitive;[|exact cap];unfold form_cost;ArithmeticFusedZeroSelection.pick|exact(transitive _ _ _ _ bb base)|exact left|exact right|exact na|exact nb|exact nb|].
 eapply(ArithmeticTypedSourceProductGrade.maximum _ true);[exact(original_model _ _ mm)|exact dom|].
 eapply transitive;[|exact bs];eapply transitive;[|apply(height_monotone 128 384);lia];eapply transitive;[|exact cap];unfold form_cost;ArithmeticFusedZeroSelection.pick.
Qed.

Definition cost n y U V x B da db L H:=sum[invoke Substitute[Zero;y;pi U V;pi x B];
 q ArithmeticNormalizedProgram.ReadA[n;pi x B;pi da db;pi L H];q ArithmeticNormalizedProgram.ReadN[n;pi x B;unary CVar(pi da db);pi L H]].
Lemma cost_sub n y U V x B da db L H f:subst_term f(cost n y U V x B da db L H)=cost(subst_term f n)(subst_term f y)(subst_term f U)(subst_term f V)
 (subst_term f x)(subst_term f B)(subst_term f da)(subst_term f db)(subst_term f L)(subst_term f H).
Proof. unfold cost,sum,q;cbn[fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Theorem receipt G M w n y raised U V x B da db L H (mm:derives G(conditions M))
 (bs:derives G(Le(iterate 192 w)(syntax_bound M)))(bn:derives G(Le(iterate 192 w)(normal_bound M)))
 (small:forall j,derives G(Le(nth j[n;y;U;V;x;B;da;db;L;H]Zero)w))(sh:derives G(raw M Shift[Zero;y;raised]))
 (left:derives G(row M n Zero y U x da L))(right:derives G(row M(Succ n)(Succ Zero)raised V B db H)):
 derives G(recpt M n y(pi U V)(pi L H)).
Proof.
 pose proof(expression_bound(cost(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9))G _ w small)as e;rewrite cost_sub in e.
 assert(cap:derives G(Le(cost n y U V x B da db L H)(iterate 192 w)))by(eapply transitive;[exact e|apply height_monotone;vm_compute;lia]).
 pose(s:=transitive _ _ _ _ cap bs). pose(b:=transitive _ _ _ _ cap bn). pose(nm:=normal_model _ _ mm).
 eapply(ArithmeticNeutralClassifierReadback.close _ _ _ _ _ n y(pi U V)(pi L H)(pi x B)(unary CVar(pi da db))).
 - eapply(ArithmeticSubstitutionConstructors.node _ ArithmeticBinaryConstructors.PiNode _ _ Zero y raised);
   [exact(original_model _ _ mm)|exact sh|exact(and_left _ _ _ left)|exact(and_left _ _ _ right)|eapply transitive;[|exact s];unfold cost;ArithmeticFusedZeroSelection.pick].
 - eapply ArithmeticReadbackConstructors.atomic;[exact nm| |eapply transitive;[|exact b];unfold cost;ArithmeticFusedZeroSelection.pick].
   eapply(ArithmeticReadbackConstructors.node _ ArithmeticBinaryConstructors.PiNode);
   [exact nm|exact(and_right _ _ _ left)|exact(and_right _ _ _ right)|eapply transitive;[|exact b];unfold cost;ArithmeticFusedZeroSelection.pick].
Qed.
End ArithmeticFusedCodomainProduct.
Print Assumptions ArithmeticFusedCodomainProduct.formation.
Print Assumptions ArithmeticFusedCodomainProduct.receipt.
