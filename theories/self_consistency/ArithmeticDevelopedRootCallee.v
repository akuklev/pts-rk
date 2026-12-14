(** When the registered firing is at the captured lambda's own depth,
    the actual beta body has its signed dependent typing in the original
    context. The same physical fields carry both original formation grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticMaximumFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticFusedSelectedTypedMark ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticRankedLookupInterfaces ArithmeticNormalizedProgram ArithmeticRankStampRequest ArithmeticFusedPathDeclarationNestedLambda
 ArithmeticOffsetShiftZero ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedQuerySource
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks
 ArithmeticDevelopedTerminalGrades ArithmeticDevelopedSelectedBody ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedUnchangedDepth
 ArithmeticRankStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases ArithmeticDevelopedSignedNormal ArithmeticFusedRetainedCalleeFormation
 ArithmeticDevelopedOffsetInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation lam:=(binary TLam). Local Abbreviation ctx:=(binary GExtend). Local Abbreviation pi:=(binary TPi).
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Definition returned G X P w N E k c n uf l p m F L (machine:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (at_src:derives G(pos X P w N E k c n uf))(at_root:derives G(Eq m(w 3)))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L))):
 derives G(And(Eq k Zero)(Eq F(w 5))).
Proof.
 pose(state:=and_right _ _ _ at_src). pose(en:=and_left _ _ _ (and_right _ _ _ state)).
 pose(pr:=ArithmeticDevelopedUnchangedDepth.along G p n uf l m F L src dst route).
 assert(low:derives G(Le(w 3)n))by(eapply right_equality;[apply symmetry;exact en|apply ArithmeticAdditionCancellation.extend_right]).
 assert(same:derives G(Eq m n))by(apply ArithmeticMaximumFunctionality.antisymmetric;[eapply left_equality;[apply symmetry;exact at_root|exact low]|exact(and_left _ _ _ pr)]).
 assert(zero:derives G(Eq k Zero)).
 { eapply(ArithmeticAdditionCancellation.cancel_left G k Zero(w 3));eapply transitivity;[apply symmetry;exact en|].
   eapply transitivity;[apply symmetry;exact same|eapply transitivity;[exact at_root|apply symmetry,arithmetic,addition_zero]]. }
 pose(Q:=ArithmeticOffsetSubstitutionSetup.coherence P).
 assert(shift:derives G(ArithmeticOffsetShiftCoherenceSetup.renamed Q Zero Zero(w 5)uf)).
 { unfold ArithmeticOffsetShiftCoherenceSetup.renamed; eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))];eqs. }
 pose(identity:=ArithmeticOffsetShiftZero.zero_identity G Q Zero(w 5)uf(ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ machine)shift).
 apply and_intro;[exact zero|eapply transitivity;[exact(and_left _ _ _ (imp_elim _ _ _ (and_right _ _ _ pr)same))|exact identity]].
Qed.
Definition formed M n D A t B ca i cb j:=And(grade M n D A B ca i cb j)(ty M(Succ n)(ctx D A)t B).
Lemma identify G X Z M n D u V l i j row m F A t
 (includes:derives G(inc(obs X)M))(source:derives G(ArithmeticDevelopedSelectedBody.data X Z n D u V l i j row))
 (same:derives G(Eq m n))(term0:derives G(Eq F u))(fired:derives G(Eq F(lam A t))):
 derives G(And(Eq V(pi A(row 4)))(formed M m D A t(row 4)(row 3)i(row 9)j)).
Proof.
 pose(eq0:=transitivity _ _ _ _ (symmetry _ _ _ fired)(transitivity _ _ _ _ term0(and_left _ _ _ source))).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq0);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0).
 pose(reann:=symmetry _ _ _ ann);pose(rebody:=symmetry _ _ _ body).
 pose(xt:=ArithmeticBinaryConstructors.binary_equal G GExtend D(row 0)D A(eq_reflexivity _ _)reann).
 pose(sn:=successor _ _ _ (symmetry _ _ _ same)).
 pose(old:=ArithmeticRankedLookupInterfaces.copy G(obs X)M n D(row 0)(row 4)(row 3)i(row 9)j includes ltac:(field source)).
 pose(newdom:=ArithmeticRankStampRequest.transport G M n D D(row 0)A(row 3)i(eq_reflexivity _ _)reann(and_left _ _ _ old)).
 pose(newcod:=ArithmeticRankStampRequest.transport G M(Succ n)(ctx D(row 0))(ctx D A)(row 4)(row 4)(row 9)j xt(eq_reflexivity _ _)(and_right _ _ _ old)).
 apply and_intro;[eapply transitivity;[field source|apply ArithmeticBinaryConstructors.binary_equal;[exact reann|apply eq_reflexivity]]|apply and_intro].
 - apply and_intro;[eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[apply symmetry;exact same|apply eq_reflexivity|exact newdom]|
   eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[exact sn|apply eq_reflexivity|exact newcod]].
 - pose(moved:=ArithmeticTypedSourceTransfer.auxiliary G(obs X)M ArithmeticNormalizedProgram.Typing[Succ n;ctx D(row 0);row 1;row 4]includes ltac:(field source)).
   eapply ArithmeticFactTransport.transport;[|exact moved];eqs.
Qed.
Definition declaration M n D A t B ca i cb j:=
 And(formed M n D A t B ca i cb j)
 (Imp(ArithmeticDevelopedSignedNormal.price M(Succ n)t)
     (ArithmeticFusedRetainedCalleeFormation.body_fields M n D A t B ca i cb j)).
Lemma checked_body G X Z M n D u V l i j row m F A t
 (includes:derives G(inc(obs X)M))(ranked:derives G(ArithmeticRankStampWitness.graph(obs X)(ArithmeticSelectedStampWitness.ranks X)))
 (source:derives G(ArithmeticDevelopedSelectedBody.data X Z n D u V l i j row))
 (same:derives G(Eq m n))(term0:derives G(Eq F u))(fired:derives G(Eq F(lam A t))):
 derives G(And(Eq V(pi A(row 4)))(declaration M m D A t(row 4)(row 3)i(row 9)j)).
Proof.
 pose(out:=identify G X Z M n D u V l i j row m F A t includes source same term0 fired).
 pose(typed:=and_right _ _ _ out).
 pose(eq0:=transitivity _ _ _ _ (symmetry _ _ _ fired)(transitivity _ _ _ _ term0(and_left _ _ _ source))).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0).
 pose(bt:=symmetry _ _ _ body);pose(bn:=successor _ _ _ (symmetry _ _ _ same)).
 assert(entry:derives G(ArithmeticRankedRedexCases.entry(ArithmeticSelectedLambdaComparison.source X)Zero(Succ m)t(row 8)j(row 11))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ source))))))];eqs. }
 apply and_intro;[exact(and_left _ _ _ out)|apply and_intro;[exact typed|apply imp_intro]].
 apply and_intro;[apply under;exact(and_left _ _ _ typed)|apply and_intro;[apply under;exact(and_right _ _ _ typed)|]].
 eapply(ArithmeticDevelopedSignedNormal.from_stamp _ M(syntax_bound(obs X))(syntax_table(obs X))(ArithmeticRankStampWitness.carrier(obs X))(ArithmeticSelectedStampWitness.ranks X)(Succ m)t(row 8)j(row 11));
 [apply under;exact(and_left _ _ _ (and_right _ _ _ includes))|apply under;exact(and_left _ _ _ (and_left _ _ _ includes))|apply under;exact ranked|apply under;exact entry|apply here].
Qed.
(** The prefix preserves the outer stamp. Its body stamp therefore
    identifies the signed child consumed by the actual beta. *)
Lemma signed_child G X Z n D u V l i j v m F L A t k al bl
 (src:derives G(ArithmeticDevelopedSelectedBody.data X Z n D u V l i j v))
 (at0:derives G(Eq m n))(same:derives G(Eq F u))(shape0:derives G(Eq F(lam A t)))
 (mark:derives G(Eq L l))(head:derives G(Eq L(ArithmeticRankedRedexProgram.binder_stamp k i al bl))):
 derives G(ArithmeticFusedSelectedTypedMark.row X Z(Succ m)(ctx D A)t(v 4)bl).
Proof.
 pose(term0:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ src))(transitivity _ _ _ _ (symmetry _ _ _ same)shape0)).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ term0).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ term0).
 pose(stamp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ src))).
 pose(labels:=transitivity _ _ _ _ (symmetry _ _ _ stamp)(transitivity _ _ _ _ (symmetry _ _ _ mark)head)).
 pose(child:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 pose(depth:=successor _ _ _ (symmetry _ _ _ at0)).
 pose(env:=ArithmeticBinaryConstructors.binary_equal G GExtend D(v 0)D A(eq_reflexivity _ _)ann).
 assert(typed:derives G(ArithmeticFusedSelectedTypedMark.row X Z(Succ n)(ctx D(v 0))(v 1)(v 4)(v 8)))by(field src).
 eapply ArithmeticFactTransport.transport;[|exact typed];eqs.
Qed.

Theorem at_beta_entry G X Z P w Q U D V T oh th p q N E k c n uf l m F L fn x C o arg b y a s M target
 (ready:derives G(grant X Z P w Q U D V T oh th))(at_src:derives G(pos X P w N E k c n uf))
 (original:derives G(orig X N E fn x C o))(selected:derives G(pick(box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (firing:derives G(run(fields q arg b(o 3))F L m y a s))(place:derives G(Eq m(w 3)))(includes:derives G(inc(obs X)M))
 (go:forall J f B ca cb,mv G J f->derives J(Eq(rn f V)(pi(rn f(s 2))B))->
 derives J(declaration(rename_parameters f M)(rn f m)(rn f D)(rn f(s 2))(rn f(s 3))B ca(rn f(o 3))cb(rn f(o 5)))->
 derives J(Imp(Eq(rn f l)(rn f(w 6)))(ArithmeticFusedSelectedTypedMark.row(rx f X)(rn f Z)(Succ(rn f m))(ctx(rn f D)(rn f(s 2)))(rn f(s 3))B(rn f(s 6))))->derives J(rename_formula f target)):derives G target.
Proof.
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by(field ready).
 pose(id0:=returned G X P w N E k c n uf l p m F L(and_left _ _ _ fund)at_src place src dst route).
 pose(fired:=and_left _ _ _ firing);pose(eq0:=and_right _ _ _ id0).
 pose(literal:=ArithmeticFusedOccurrenceCopyHead.shape_at G true(w 5)(s 2)(s 3)(transitivity _ _ _ _ (symmetry _ _ _ eq0)fired)).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field ready).
 pose(read0:=ArithmeticDevelopedTerminalGrades.terminal G X P w N E k c n uf fn x C o ltac:(field ready)(and_right _ _ _ (and_right _ _ _ models))ltac:(field ready)at_src original selected literal).
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field ready).
 eapply(ArithmeticDevelopedSelectedBody.from_read G X Z(w 3)D(w 5)V(w 6)(o 3)(o 5)target ltac:(field ready)(and_left _ _ _ models)(and_right _ _ _ signed)literal read0).
 intros J f row more fit data;pose proof(more _ includes)as dest;rewrite ArithmeticTypedSourceTransfer.includes_rename in dest.
 pose proof(more _ fired)as fire;cbn[rename_formula]in fire;rewrite ArithmeticBinaryConstructors.binary_rename in fire.
 pose proof(more _ (and_left _ _ _ models))as rank0;rewrite ArithmeticRankStampWitness.graph_ren in rank0.
 pose(out:=checked_body J(rx f X)(rn f Z)(rename_parameters f M)(rn f(w 3))(rn f D)(rn f(w 5))(rn f V)(rn f(w 6))(rn f(o 3))(rn f(o 5))row
 (rn f m)(rn f F)(rn f(s 2))(rn f(s 3))dest rank0 data(more _ place)(more _ eq0)fire).
 eapply(go J f(row 4)(row 3)(row 9)more(and_left _ _ _ out)(and_right _ _ _ out)).
 pose(label0:=ArithmeticDevelopedOffsetInduction.same_label G p n uf l m F L src dst route).
 pose proof(more _ (and_left _ _ _ (and_right _ _ _ firing)))as header.
 cbn[rename_formula]in header;unfold ArithmeticRankedRedexProgram.binder_stamp in header;rewrite !ArithmeticCallSyntax.pair_rename in header.
 apply imp_intro;eapply(signed_child _ (rx f X)(rn f Z)(rn f(w 3))(rn f D)(rn f(w 5))(rn f V)(rn f(w 6))(rn f(o 3))(rn f(o 5))row
  (rn f m)(rn f F)(rn f L)(rn f(s 2))(rn f(s 3))(rn f(s 4))(rn f(s 5))(rn f(s 6)));
 [apply under;exact data|apply under;exact(more _ place)|apply under;exact(more _ eq0)|apply under;exact fire|
 eapply transitivity;[apply under;exact(more _ label0)|apply here]|apply under;exact header].
Qed.

Theorem at_beta_normal G X Z P w Q U D V T oh th p q N E k c n uf l m F L fn x C o arg b y a s M target
 (ready:derives G(grant X Z P w Q U D V T oh th))(at_src:derives G(pos X P w N E k c n uf))
 (original:derives G(orig X N E fn x C o))(selected:derives G(pick(box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (firing:derives G(run(fields q arg b(o 3))F L m y a s))(place:derives G(Eq m(w 3)))(includes:derives G(inc(obs X)M))
 (go:forall J f B ca cb,mv G J f->derives J(Eq(rn f V)(pi(rn f(s 2))B))->
 derives J(declaration(rename_parameters f M)(rn f m)(rn f D)(rn f(s 2))(rn f(s 3))B ca(rn f(o 3))cb(rn f(o 5)))->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(at_beta_entry G X Z P w Q U D V T oh th p q N E k c n uf l m F L fn x C o arg b y a s M target ready at_src original selected src dst route firing place includes).
 intros J f B ca cb more product formed0 stamped;exact(go J f B ca cb more product formed0).
Qed.
Theorem at_beta G X Z P w Q U D V T oh th p q N E k c n uf l m F L fn x C o arg b y a s M target
 (ready:derives G(grant X Z P w Q U D V T oh th))(at_src:derives G(pos X P w N E k c n uf))
 (original:derives G(orig X N E fn x C o))(selected:derives G(pick(box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (firing:derives G(run(fields q arg b(o 3))F L m y a s))(place:derives G(Eq m(w 3)))(includes:derives G(inc(obs X)M))
 (go:forall J f B ca cb,mv G J f->derives J(Eq(rn f V)(pi(rn f(s 2))B))->
 derives J(formed(rename_parameters f M)(rn f m)(rn f D)(rn f(s 2))(rn f(s 3))B ca(rn f(o 3))cb(rn f(o 5)))->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(at_beta_normal G X Z P w Q U D V T oh th p q N E k c n uf l m F L fn x C o arg b y a s M target ready at_src original selected src dst route firing place includes).
 intros J f B ca cb more classifier data;exact(go J f B ca cb more classifier(and_left _ _ _ data)).
Qed.
End ArithmeticDevelopedRootCallee.
Print Assumptions ArithmeticDevelopedRootCallee.at_beta.
Print Assumptions ArithmeticDevelopedRootCallee.at_beta_normal.
Print Assumptions ArithmeticDevelopedRootCallee.at_beta_entry.
