(** Pull a paid read back through a counted Standard prefix. The suffix is
    constructed from the read itself, including its normal endpoint and its
    actual contextual contractions. Its step count fits the paid script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticFusedSymbolicReadSubstitution
 ArithmeticFusedReadSuffix ArithmeticFusedCompressedRead ArithmeticSeededGreedyReadback ArithmeticFusedZeroSelection ArithmeticConstructedStandardReadbackSyntax ArithmeticDevelopedClassifierPrefix
 ArithmeticModelCarrier ArithmeticStandardBounds ArithmeticStandardIdentity ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticElementaryForwardSyntax ArithmeticForwardState ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticFusedReadPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren f p:=(fun i=>rn f(p i)).
Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation std:=ArithmeticStandardProgram.fact. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start. Local Abbreviation bill:=ArithmeticFusedReadSuffix.bill. Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation export0:=ArithmeticReadbackCommonChain.result. Local Abbreviation base:=ArithmeticReadbackCommonChain.limit.
Local Abbreviation idbound:=ArithmeticStandardBounds.limit.
Definition slots W R N H S n y i z l:=nth l[W;R;N;H;S;n;y;i;z;Zero;y]Zero.
Definition price n y i z I s j:=bill(slots Zero Zero Zero Zero Zero n y i z) I s j.
Lemma scalar W R N H S n y i z I s j:bill(slots W R N H S n y i z)I s j=price n y i z I s j.
Proof. reflexivity. Qed.
Lemma price_ren n y i z I s j f:rn f(price n y i z I s j)=price(rn f n)(rn f y)(rn f i)(rn f z)(rn f I)(rn f s)(rn f j).
Proof. unfold price;rewrite ArithmeticFusedReadSuffix.bill_ren;reflexivity. Qed.

Lemma after_count G p W R N H S n s y j z i
 (m:derives G(cm W R N H S))(start:derives G(prefix p n s j y))(sy:derives G(fact R(Succ W)Scope[n;y]))
 (id0:derives G(std W S n y Zero y))(to_z:derives G(std W S n y i z))
 (norm:derives G(ArithmeticNormalizedFacts.fact N(Succ W)ArithmeticNormalizedProgram.Normal[n;z])):
 derives G(package(price n y i z(p 0)s j)n s z).
Proof.
 pose(f:=slots W R N H S n y i z).
 eapply(ArithmeticFusedReadSuffix.append G f p s j);[|exact start].
 unfold ArithmeticElementaryForwardSyntax.inputs,ArithmeticForwardState.state;repeat first[exact m|exact sy|exact id0|exact to_z|exact norm|apply and_intro].
Qed.

Definition ordinary n y i z I s j:=package(price n y i z I s j)n s z.
Definition counted n y i z I s j:=ArithmeticFusedCompressedRead.result(slots Zero Zero Zero Zero Zero n y i z)I s j.

Section ReadEvidence.
Variable deliver:term->term->term->term->term->term->term->formula.
Variable finish:forall G (p:nat->term) W R N H S n s y j z i,
 derives G(cm W R N H S)->derives G(prefix p n s j y)->derives G(fact R(Succ W)Scope[n;y])->
 derives G(std W S n y Zero y)->derives G(std W S n y i z)->
 derives G(ArithmeticNormalizedFacts.fact N(Succ W)ArithmeticNormalizedProgram.Normal[n;z])->
 derives G(deliver n y i z(p 0)s j).

Definition evidence_for G p n s j y h z X:=forall J f i,mv G J f->derives J(Le i(rn f h))->
 derives J(deliver (rn f n)(rn f y)i(rn f z)(rn f(p 0))(rn f s)(rn f j))->derives J(rename_formula f X).

Lemma run_common G p W R N H S0 n s j y h z X
 (m:derives G(cm W R N H S0))(start:derives G(prefix p n s j y))(id0:derives G(std W S0 n y Zero y))
 (rd:derives G(export0 W R N S0 n y h z))(go:evidence_for G p n s j y h z X):derives G X.
Proof.
 eapply ex_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))|].
 match goal with |-derives (?A::?C) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G A);pose(st:=here C A)end.
 pose proof(move _ rd)as obs;rewrite ArithmeticReadbackCommonChain.result_rename in obs.
 apply(go _ S (Var 0)move(and_left _ _ _ st)).
 eapply(finish _ (ren S p)(shift_term W)(shift_term R)(shift_term N)(shift_term H)(shift_term S0));[lift move m ArithmeticStandardChainSyntax.common_rename|
 lift move start ArithmeticSeededGreedyReadback.start_ren|field obs|lift move id0 ArithmeticStandardProgram.fact_rename|exact(and_right _ _ _ st)|field obs].
Qed.

Lemma move_use G p n s j y h z X J f (move:mv G J f)(go:evidence_for G p n s j y h z X):
 evidence_for J(ren f p)(rn f n)(rn f s)(rn f j)(rn f y)(rn f h)(rn f z)(rename_formula f X).
Proof.
 intros K g i more short done;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite rename_term_comp in short;repeat rewrite rename_term_comp in done.
 exact(go K _ i(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)short done).
Qed.

Lemma run_scoped G P p n s j y h z I T X (mp:derives G(conditions P))(rd:derives G(read P n y h z))
 (start:derives G(prefix p n s j y))(mt:derives G(model I T(Succ I)))(scope:derives G(fact T(Succ I)Scope[n;y]))
 (go:evidence_for G p n s j y h z X):derives G X.
Proof.
 pose(W:=Add(base(syntax_bound P)(normal_bound P))(idbound I)).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G W X);intros J f R N H S0 move cm0.
 pose(P1:=rename_parameters f P). pose(w:=rn f W).
 pose(m1:=ltac:(lift move mp conditions_rename):derives J(conditions P1)).
 assert(space:derives J(Le(base(syntax_bound P1)(normal_bound P1))w)).
 {change(derives J(Le(base(rn f(syntax_bound P))(rn f(normal_bound P)))w));rewrite <-ArithmeticUniformSubstitutionReadback.readback_limit_rename.
  apply(move(Le _ W));apply ArithmeticAdditionCancellation.extend_right. }
 assert(idroom:derives J(Le(idbound(rn f I))w)).
 {rewrite <-ArithmeticStandardBounds.limit_rename;apply(move(Le _ W));apply ArithmeticDigitBounds.extend_left. }
 pose(read0:=ArithmeticReadbackCommonChain.export J(syntax_bound P1)(normal_bound P1)(syntax_table P1)(normal_table P1)w R N H S0(rn f n)(rn f y)(rn f h)(rn f z)
 ltac:(apply and_intro;[exact(original_model _ _ m1)|apply and_intro;[exact(normal_model _ _ m1)|lift move rd ArithmeticTypedSourcePackets.read_rename]]) cm0
 (ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ space)).
 pose(id0:=ArithmeticStandardIdentity.identity J(rn f I)(rn f T)w N(Succ w)H w S0(rn f n)(rn f y)
 ltac:(lift move mt model_rename)(ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ cm0)(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ cm0)
 idroom idroom ltac:(lift move scope fact_rename)).
 exact(run_common J(ren f p)w R N H S0(rn f n)(rn f s)(rn f j)(rn f y)(rn f h)(rn f z)_ cm0
 ltac:(lift move start ArithmeticSeededGreedyReadback.start_ren)id0 read0(move_use _ _ _ _ _ _ _ _ _ _ _ move go)).
Qed.

Theorem with_read G P p n s j y h z X (mp:derives G(conditions P))(rd:derives G(read P n y h z))
 (start:derives G(prefix p n s j y))(go:evidence_for G p n s j y h z X):derives G X.
Proof.
 pose(B:=base(syntax_bound P)(normal_bound P)).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G B X);intros J f R N H S0 move cm0.
 pose(P1:=rename_parameters f P). pose(m1:=ltac:(lift move mp conditions_rename):derives J(conditions P1)).
 pose(r1:=ltac:(lift move rd ArithmeticTypedSourcePackets.read_rename):derives J(read P1(rn f n)(rn f y)(rn f h)(rn f z))).
 unfold B in cm0;rewrite ArithmeticUniformSubstitutionReadback.readback_limit_rename in cm0.
 pose(read0:=ArithmeticReadbackCommonChain.export J(syntax_bound P1)(normal_bound P1)(syntax_table P1)(normal_table P1)_ R N H S0(rn f n)(rn f y)(rn f h)(rn f z)
 (and_intro _ _ _ (original_model _ _ m1)(and_intro _ _ _ (normal_model _ _ m1)r1))cm0(ArithmeticReadbackCommonChain.capacity _ _ _)).
 eapply(run_scoped J P1(ren f p)(rn f n)(rn f s)(rn f j)(rn f y)(rn f h)(rn f z)_ R _ m1 r1 ltac:(lift move start ArithmeticSeededGreedyReadback.start_ren)
 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ cm0)(and_left _ _ _ read0)).
 exact(move_use _ _ _ _ _ _ _ _ _ _ _ move go).
Qed.
End ReadEvidence.
Definition result:=evidence_for ordinary.
Definition at_common:=run_common ordinary after_count.
Definition later:=move_use ordinary.
Definition with_scope:=run_scoped ordinary after_count.
Definition from_read:=with_read ordinary after_count.

Lemma counted_after G p W R N H S n s y j z i
 (m:derives G(cm W R N H S))(start:derives G(prefix p n s j y))(sy:derives G(fact R(Succ W)Scope[n;y]))
 (id0:derives G(std W S n y Zero y))(to_z:derives G(std W S n y i z))
 (norm:derives G(ArithmeticNormalizedFacts.fact N(Succ W)ArithmeticNormalizedProgram.Normal[n;z])):
 derives G(counted n y i z(p 0)s j).
Proof.
 pose(f:=slots W R N H S n y i z).
 eapply(ArithmeticFusedCompressedRead.append G f p s j);[|exact start].
 unfold ArithmeticElementaryForwardSyntax.inputs,ArithmeticForwardState.state;repeat first[exact m|exact sy|exact id0|exact to_z|exact norm|apply and_intro].
Qed.
Definition from_read_counted:=with_read counted counted_after.
End ArithmeticFusedReadPrefix.
Print Assumptions ArithmeticFusedReadPrefix.from_read.
Print Assumptions ArithmeticFusedReadPrefix.from_read_counted.
