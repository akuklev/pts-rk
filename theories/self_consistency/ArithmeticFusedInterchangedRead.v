(** Recover a read of the doubly substituted original result from the
    physical read at the substitution of its normalized factors. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticFusedReadPrefix ArithmeticConstructedStandardReadbackSyntax ArithmeticSeededGreedyReadback
 ArithmeticSourceSubstitutionPrefixModels ArithmeticReadbackCommonChain ArithmeticFusedSymbolicReadSubstitution ArithmeticFusedPathDeclarationSquare
 ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticFusedCalleeReceipt
 ArithmeticDevelopedClassifierPrefix ArithmeticDomainSyntax ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticTypedSourceTransfer
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedReadbackAgreement ArithmeticNormalizedProgram ArithmeticDevelopedStandardForward ArithmeticNeutralClassifierReadback.
Module ArithmeticFusedInterchangedRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation cm:=ArithmeticStandardChainSyntax.common.
Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start. Local Abbreviation price:=ArithmeticFusedReadPrefix.price.
Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation site:=ArithmeticSourceSubstitutionPrefixModels.site.
Local Abbreviation cost:=ArithmeticSourceSubstitutionPrefixModels.limit. Local Abbreviation data:=ArithmeticSourceSubstitutionPrefixModels.data.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation done_read:=ArithmeticDevelopedClassifierPrefix.finish.
Local Abbreviation sub M a t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;a;t;x]).
Local Abbreviation raw W R a t x:=(fact R(Succ W)Substitute[Zero;a;t;x]).

Definition witnesses W R N H S0 i:=nth i[W;W;W;W;R;N;H;S0]Zero.

Section PrefixEvidence.
Variable deliver:term->term->term->term->term->term->term->formula.
Variable with_read:forall G P p n s j y h z X,derives G(conditions P)->derives G(read P n y h z)->
 derives G(prefix p n s j y)->ArithmeticFusedReadPrefix.evidence_for deliver G p n s j y h z X->derives G X.
Definition evidence_for G P a h z X:=forall J f j i,mv G J f->derives J(Le j(rn f(cost P a)))->derives J(Le i(rn f h))->
 derives J(deliver (rn f(a 4))(rn f(a 10))i(rn f z)(rn f(site P a))(rn f(a 9))j)->derives J(rename_formula f X).
Lemma build_models G P M a W R N H S0 h z X
 (m:derives G(cm W R N H S0))(path:derives G(ArithmeticSourceSubstitutionPrefixModels.path W R S0(a 4)(a 9)(a 10)(cost P a)))
 (mm:derives G(conditions M))(rd:derives G(read M(a 4)(a 10)h z))
 (use:forall J f j i,mv G J f->derives J(Le j(rn f(cost P a)))->derives J(Le i(rn f h))->
 derives J(deliver (rn f(a 4))(rn f(a 10))i(rn f z)(rn f W)(rn f(a 9))j)->derives J(rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact(and_right _ _ _ path)|].
 match goal with |-derives (?A::?C) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G A);pose(w:=here C A);pose(ctx:=A::C)end.
 pose(p:=witnesses(shift_term W)(shift_term R)(shift_term N)(shift_term H)(shift_term S0)).
 assert(start:derives ctx (prefix p(shift_term(a 4))(shift_term(a 9))(Var 0)(shift_term(a 10)))).
 {apply and_intro;[lift move m ArithmeticStandardChainSyntax.common_rename|apply and_intro;[lift move (and_left _ _ _ path) fact_rename|exact(and_right _ _ _ w)]]. }
 eapply(with_read _ (rename_parameters S M)p _ _ (Var 0) _ _ _ _ ltac:(lift move mm conditions_rename) ltac:(lift move rd ArithmeticTypedSourcePackets.read_rename)start).
 intros J g i more small pkg;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ move more).
 pose proof(more _ (and_left _ _ _ w))as pre;cbn[rename_formula]in pre;unfold shift_term in pre;rewrite rename_term_comp in pre.
 change(derives J(Le i(rn g(rn S h))))in small;rewrite rename_term_comp in small.
 change(derives J(deliver (rn g(rn S(a 4)))(rn g(rn S(a 10)))i(rn g(rn S z))(rn g(rn S W))(rn g(rn S(a 9)))(rn g(Var 0))))in pkg.
 repeat rewrite rename_term_comp in pkg;exact(use J _ (rn g(Var 0))i both pre small pkg).
Qed.

Theorem build_factors G P M a h z X (d:derives G(data P a))(mm:derives G(conditions M))(rd:derives G(read M(a 4)(a 10)h z))
 (go:evidence_for G P a h z X):derives G X.
Proof.
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G(site P a)X);intros J f R N H S0 move tables.
 pose(v:=ren f a). pose(P1:=rename_parameters f P). pose(M1:=rename_parameters f M).
 rewrite ArithmeticSourceSubstitutionPrefixModels.site_ren in tables.
 pose(path:=ArithmeticSourceSubstitutionPrefixModels.with_common J P1 v R N H S0 ltac:(lift move d ArithmeticSourceSubstitutionPrefixModels.data_ren)tables).
 eapply(build_models J P1 M1 v _ R N H S0(rn f h)(rn f z)_ tables path ltac:(lift move mm conditions_rename) ltac:(lift move rd ArithmeticTypedSourcePackets.read_rename)).
 intros K g j i more pre suf pkg;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change(derives K(Le j(rn g(cost(rename_parameters f P)(ren f a)))))in pre.
 rewrite <-(ArithmeticSourceSubstitutionPrefixModels.limit_ren P a f),rename_term_comp in pre;rewrite rename_term_comp in suf.
 unfold P1,v in pkg;rewrite <-(ArithmeticSourceSubstitutionPrefixModels.site_ren P a f)in pkg;unfold ren in pkg;repeat rewrite rename_term_comp in pkg.
 exact(go K _ j i(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)pre suf pkg).
Qed.

End PrefixEvidence.
Definition result:=evidence_for ArithmeticFusedReadPrefix.ordinary.
Definition in_models:=build_models ArithmeticFusedReadPrefix.ordinary ArithmeticFusedReadPrefix.from_read.
Definition factors:=build_factors ArithmeticFusedReadPrefix.ordinary ArithmeticFusedReadPrefix.from_read.
Definition counted_factors:=build_factors ArithmeticFusedReadPrefix.counted ArithmeticFusedReadPrefix.from_read_counted.

Definition slots W R M n ar na br nb total after hb ha i:=nth i[W;R;syntax_bound M;syntax_table M;n;ar;na;br;nb;total;after;hb;ha]Zero.

Theorem prepare G P M W R n k u a B x ar br ur total na nb ha hb after X
 (mp:derives G(conditions P))(mm:derives G(conditions M))(square:derives G(diagram W R n k u a B x ar br ur total))
 (left:derives G(read P n ar ha na))(right:derives G(read P(Succ n)br hb nb))
 (physical:derives G(sub M na nb after))(next:forall J f W1 R1,mv G J f->
 derives J(data(rename_parameters f P)(slots W1 R1(rename_parameters f M)(rn f n)(rn f ar)(rn f na)(rn f br)(rn f nb)(rn f total)(rn f after)(rn f hb)(rn f ha)))->
 derives J(rename_formula f X)):derives G X.
Proof.
 pose(i:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B x total br ar
 ltac:(field square)(zero G k)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)ltac:(field square)).
 eapply ex_elim;[exact i|].
 match goal with |-derives (?A::?C) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G A);pose(info:=and_right _ _ _ (here C A));pose(ctx:=A::C)end.
 pose(sq:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)info).
 pose(P1:=rename_parameters S P). pose(M1:=rename_parameters S M).
 pose(s:=slots(ArithmeticSubstitutionInterchangeModelBounds.output(rn S W))(Var 0)M1(rn S n)(rn S ar)(rn S na)(rn S br)(rn S nb)(rn S total)(rn S after)(rn S hb)(rn S ha)).
 pose(pm:=ltac:(lift move mp conditions_rename):derives ctx (conditions P1)).
 pose(km:=ltac:(lift move mm conditions_rename):derives ctx (conditions M1)).
 assert(src:derives ctx (data P1 s)).
 {apply and_intro;[exact pm|apply and_intro;[exact(and_left _ _ _ sq)|apply and_intro;[exact(and_right _ _ _ sq)|apply and_intro;[exact(original_model _ _ km)|apply and_intro;[lift move physical fact_rename|apply and_intro;[lift move right ArithmeticTypedSourcePackets.read_rename|lift move left ArithmeticTypedSourcePackets.read_rename]]]]]]. }
 exact(next ctx S _ _ move src).
Qed.

Theorem at_square G P M W R n k u a B x ar br ur total na nb ha hb after d z X
 (mp:derives G(conditions P))(mm:derives G(conditions M))(square:derives G(diagram W R n k u a B x ar br ur total))
 (left:derives G(read P n ar ha na))(right:derives G(read P(Succ n)br hb nb))
 (physical:derives G(sub M na nb after))(paid:derives G(read M n after d z))(use:done_read G n total z X):derives G X.
Proof.
 eapply(prepare G P M W R n k u a B x ar br ur total na nb ha hb after X mp mm square left right physical).
 intros C f W1 R1 move src.
 pose(P1:=rename_parameters f P). pose(M1:=rename_parameters f M).
 pose(s:=slots W1 R1 M1(rn f n)(rn f ar)(rn f na)(rn f br)(rn f nb)(rn f total)(rn f after)(rn f hb)(rn f ha)).
 eapply(factors C P1 M1 s(rn f d)(rn f z)_ src ltac:(lift move mm conditions_rename)ltac:(lift move paid ArithmeticTypedSourcePackets.read_rename)).
 intros J g ct count more _ _ pkg.
 eapply(ArithmeticDevelopedClassifierPrefix.unpack J _ _ _ _ _ pkg).
 intros K l Q script last mq row0;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 change(derives K(read Q(rn l(rn g(rn f n)))(rn l(rn g(rn f total)))script(rn l(rn g(rn f z)))))in row0.
 repeat rewrite rename_term_comp in row0.
 exact(use K _ Q script(ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)last)mq row0).
Qed.
End ArithmeticFusedInterchangedRead.
Print Assumptions ArithmeticFusedInterchangedRead.factors.
Print Assumptions ArithmeticFusedInterchangedRead.at_square.
Print Assumptions ArithmeticFusedInterchangedRead.counted_factors.
