(** Charge each input of the literal trace-readback budget at its own
    height. A physical digit can occupy 652 rows while the pass fields
    occupy 650. The complete compact observer uses 1,135 rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTermTowerBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticParallelPassBudget ArithmeticFusedZeroBinderPrice ArithmeticNeutralTraceReadback
 ArithmeticGreedyReadbackPrice ArithmeticGreedyResidualReadback ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticTypedModelSyntax
 ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice ArithmeticFusedPathDeclarationSquarePrice ArithmeticSourceModelWitnesses ArithmeticNeutralSquareHeights.
Module ArithmeticFusedOperandDigitBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term. Local Abbreviation slots:=ArithmeticGreedyReadbackPrice.slots.
Local Abbreviation charge:=ArithmeticNeutralTraceReadback.budget. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance. Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Opaque iterate.

Definition bound a b c n y len v:=charge(slots a b c)n y len v.
Definition ceiling v:=bound(iterate 650 v)(iterate 650 v)(iterate 650 v)v(iterate 652 v)(iterate 650 v)v.
Lemma bound_sub a b c n y len v f:st f(bound a b c n y len v)=bound(st f a)(st f b)(st f c)(st f n)(st f y)(st f len)(st f v).
Proof.
 unfold bound,charge;rewrite ArithmeticNeutralTraceReadback.budget_sub,iterate_subst.
 cbn[inst syntax_bound normal_bound];rewrite ArithmeticTypedModelSyntax.syntax_limit_subst,ArithmeticTypedModelSyntax.normal_limit_subst,ArithmeticGreedyLocalPrice.seed_sub;reflexivity.
Qed.
Lemma ceiling_sub v f:st f(ceiling v)=ceiling(st f v).
Proof. unfold ceiling;rewrite bound_sub,!iterate_subst;reflexivity. Qed.
Lemma exact_height:height(ceiling(Var 0))=945.
Proof. vm_compute;reflexivity. Qed.

Lemma scalar G p n y len v (nn:derives G(Le n v))(yy:derives G(Le y(iterate 652 v)))(parts:derives G(fee p len v)):
 derives G(Le(charge p n y len v)(iterate 945 v)).
Proof.
 pose(t:=bound(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)).
 pose(a:=fun i=>nth i[p 0;p 2;p 4;n;y;len;v]Zero).
 pose(b:=fun i=>nth i[iterate 650 v;iterate 650 v;iterate 650 v;v;iterate 652 v;iterate 650 v;v]Zero).
 assert(inputs:forall i,derives G(Le(a i)(b i))).
 { intros [|[|[|[|[|[|[|i]]]]]]];cbn[a b nth];first[field parts|exact nn|exact yy|apply reflexive|destruct i;apply reflexive]. }
 pose(e:=ArithmeticParallelPassBudget.expression_monotone t G a b inputs).
 unfold t in e;rewrite !bound_sub in e.
 exact(transitive _ _ _ _ e(ArithmeticFusedZeroBinderPrice.one ceiling _ ceiling_sub exact_height G v v(reflexive _ _))).
Qed.

Theorem package G p n y len v (nn:derives G(Le n v))(yy:derives G(Le y(iterate 652 v)))(parts:derives G(fee p len v)):
 derives G(paid(charge p n y len v)(iterate 1077 v)).
Proof.
 pose(h:=scalar _ _ _ _ _ _ nn yy parts);apply and_intro.
 - eapply transitive with(t:=iterate(58+945)v);[rewrite iterate_add;exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst
    ArithmeticGreedyLocalPrice.syntax_height _ _ _ h)|apply height_monotone;lia].
 - change 1077 with (132+945);rewrite iterate_add;exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst
    ArithmeticGreedyLocalPrice.normal_height _ _ _ h).
Qed.

Lemma syntax_height:height(ArithmeticTypedModelSyntax.syntax_limit(Var 0))=58.
Proof. vm_compute;reflexivity. Qed.
Theorem choose G v Z (use:forall J f K,mv G J f->derives J(conditions K)->derives J(upper K(iterate 1135(rn f v)))->
 derives J(Le(iterate 1077(rn f v))(syntax_bound K))->derives J(Le(iterate 1077(rn f v))(normal_bound K))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(iterate 1077 v));intros J f R N T A m _ _ _ _ mm;rewrite iterate_rename in mm.
 pose(w:=iterate 1077(rn f v));pose(K:=inst w R N T A).
 eapply(use J f K m mm);[|apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover].
 change 1135 with (58+1077);rewrite iterate_add;apply and_intro.
 - exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.syntax_limit_subst syntax_height J w w(reflexive _ _)).
 - exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal J w w(reflexive _ _)).
Qed.
End ArithmeticFusedOperandDigitBudget.
Print Assumptions ArithmeticFusedOperandDigitBudget.package.
Print Assumptions ArithmeticFusedOperandDigitBudget.choose.
