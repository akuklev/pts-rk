(** Use a comparison of the two literal H addition formulas on natural
    ordinal endpoints. The comparison is needed only for these triples. *)
From Hw Require Import Theories Syntax HSetoidSemantics HFullNatGraphs HFullNatCardinalComparison.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardOrdinals RelativeCardOrdinalWitness RelativeCardOrdinalTests
 RelativeSumCone RelativeSumOrdinals RelativeSumMargin RelativeSumRules.
Unset Implicit Arguments.

Section Graph.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation leO := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation ext := (hs_extend M).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:RelativeHLogic.eqv B M l r->B).
Definition slots a b c := ext a(ext b(ext c(ext l(fun _=>r)))).
Definition alignment := forall a b c,N a -> N b -> N c ->
 let v:=slots a b c in
 (reads v (h_full_nat_add_formula(Var 0)(Var 1)(Var 2)) <->
  reads v (hcf_add_formula(Var 0)(Var 1)(Var 2)(Var 3)(Var 4))).
Variable compare:alignment.
Lemma at_naturals a b c (na:N a)(nb:N b)(nc:N c):
 graph a b c <-> RelativeSumCone.represented B M l r a b c.
Proof.
 pose proof(compare a b c na nb nc)as law;cbv zeta in law.
 rewrite (RelativeSumRules.add_read B M (slots a b c)(Var 0)(Var 1)(Var 2))in law.
 exact(iff_trans law (RelativeSumOrdinals.read B M hm (slots a b c)
  (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(full a na)(full b nb)(full c nc)cl cr)).
Qed.
Theorem subpair a b c u v (na:N a)(nb:N b)(nc:N c)(sum:graph a b c)(ua:leO u a)(vb:leO v b):
 J(exists w,N w /\ leO w c /\ graph u v w).
Proof.
 intro deny;apply(RelativeSumOrdinals.subpair B M hm l r cl cr a b c u v na nb nc
   (proj1(at_naturals a b c na nb nc)sum)ua vb).
 intros[w [nw [wc row]]]. apply deny;exists w;split;[exact nw|split;[exact wc|]].
 apply(proj2(at_naturals u v w (RelativeCardOrdinalWitness.segment_natural B M hm u a na ua)
    (RelativeCardOrdinalWitness.segment_natural B M hm v b nb vb)nw)),row.
Qed.
Theorem coverage a b c w (na:N a)(nb:N b)(nc:N c)(sum:graph a b c)(wc:leO w c):
 J(exists u v,N u /\ N v /\ leO u a /\ leO v b /\ graph u v w).
Proof.
 intro deny;apply(RelativeSumOrdinals.coverage B M hm l r cl cr apart a b c w na nb nc
   (proj1(at_naturals a b c na nb nc)sum)wc).
 intros[u [v [nu [nv [ua [vb row]]]]]].
 apply deny;exists u,v;split;[exact nu|split;[exact nv|split;[exact ua|split;[exact vb|]]]].
 apply(proj2(at_naturals u v w nu nv (RelativeCardOrdinalWitness.segment_natural B M hm w c nc wc))),row.
Qed.
End Graph.
Print Assumptions subpair.
Print Assumptions coverage.
