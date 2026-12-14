(** Cardinal addition as an actual H formula, and its lower cone when the
    upper endpoint is also a natural ordinal. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics
 HSetoidCardinalOperations HFullNatCardinalComparison.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardCore RelativeCardZero RelativeCardCompose RelativeCardTables
 RelativeCardOrdinals RelativeCardOrdinalWitness RelativeCardOrdinalTests RelativeCardTerms
 RelativeSumCone.
Unset Implicit Arguments.

Section Ordinals.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation tm := (hs_term_denote M).

Lemma read v a b c l r
 (ca:core(tm v a))(cb:core(tm v b))(cc:core(tm v c))
 (cl:core(tm v l))(cr:core(tm v r)):
 reads v (hcf_add_formula a b c l r) <->
 RelativeSumCone.represented B M (tm v l)(tm v r)(tm v a)(tm v b)(tm v c).
Proof.
 unfold hcf_add_formula,h_instance. rewrite RelativeHLogic.substitution.
 unfold hcs_addition_template. rewrite RelativeHLogic.existential.
 split;intros row deny;apply row.
 - intros[p h]. rewrite RelativeHLogic.conjunction,RelativeCardTables.coproduct_read,
     RelativeCardZero.equiv_read in h. destruct h as[parts same].
   apply(RelativeCardTables.coproduct B M hm _ _ _ _ cl cr ca cb);intros[q [cq actual]].
   assert(sub:RelativeCardSets.included B M p q).
   { intros z zp. apply actual,parts,zp. }
   pose proof(RelativeCardCore.subset_core B M hm p q sub cq)as cp.
   apply deny;exists p;split;[exact cp|split;[exact parts|]].
   exact(RelativeCardCompose.inverse B M hm p (tm v c) cp cc same).
 - intros[p [cp [parts same]]];apply deny;exists p.
   rewrite RelativeHLogic.conjunction,RelativeCardTables.coproduct_read,RelativeCardZero.equiv_read.
   split;[exact parts|exact(RelativeCardCompose.inverse B M hm _ _ cc cp same)].
Qed.

Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation repr := (RelativeSumCone.represented B M l r).
Theorem coverage a b c w (na:N a)(nb:N b)(nc:N c)(sum:repr a b c)(wc:ord w c):
 J(exists u v,N u /\ N v /\ ord u a /\ ord v b /\ repr u v w).
Proof.
 pose proof(RelativeCardOrdinalWitness.segment_natural B M hm w c nc wc)as nw.
 exact(RelativeSumCone.coverage B M hm l r cl cr apart a b c w na nb (full c nc)(full w nw) sum
     (proj2(RelativeCardOrdinalTests.order B M hm w c nw nc)wc)).
Qed.

Theorem subpair a b c u v (na:N a)(nb:N b)(nc:N c)(sum:repr a b c)(ua:ord u a)(vb:ord v b):
 J(exists w,N w /\ ord w c /\ repr u v w).
Proof.
 intro deny. apply(RelativeSumCone.subpair B M hm l r cl cr a b c u v na nb (full c nc)sum ua vb).
 intros[x [cx [xc parts]]]. apply(RelativeCardOrdinalWitness.downward B M hm x c cx nc xc).
 intros[w [nw [wc xw]]]. apply parts;intros[p [cp [row xp]]].
 apply deny;exists w;split;[exact nw|split;[exact wc|]].
 apply RelativeR.unit;exists p;split;[exact cp|split;[exact row|]].
 exact(RelativeCardCompose.compose B M hm w x p (full w nw) cp
    (RelativeCardCompose.inverse B M hm x w cx (full w nw)xw) xp).
Qed.
End Ordinals.
Print Assumptions read.
Print Assumptions coverage.
Print Assumptions subpair.
