(** Pay for the enclosing binder at its own registered domain grade. The
    sibling is the argument of the outer source rule, and the binder is
    recovered from the settled return of its operator. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedCalleeReceipt ArithmeticNeutralClassifierReadback ArithmeticCapturedBinderRows
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedCalleeFormation ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicLambdaReturn
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedReturnGradeInduction ArithmeticDevelopedPhysicalOperandReturn ArithmeticDevelopedPhysicalOperandWorker
 ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedZeroHead ArithmeticFactTransport ArithmeticCapturedLowerEntry ArithmeticCapturedBetaEndpoint ArithmeticFusedZeroSelection
 ArithmeticProjectedNormalInputs ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticDevelopedGapPrice ArithmeticRankedSubstitutionVariable ArithmeticOperationLeaves
 ArithmeticNormalConstructors ArithmeticTypedModelSyntax ArithmeticModelCarrier ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticAuxiliaryScope
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDigitBounds ArithmeticAdditionCancellation.
Module ArithmeticDevelopedEnclosingSibling.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation capped:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation receipt Q:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation purchase:=ArithmeticDevelopedPhysicalOperandReturn.purchase. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation neutral:=ArithmeticDevelopedPhysicalOperandReturn.neutral_seed.
Local Abbreviation low:=ArithmeticDevelopedPhysicalOperandReturn.reader_seed.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma counted G Q n z b y (got:derives G(receipt Q n z b y)):derives G(paid Q(normal_bound Q)n z b y).
Proof.
 eapply(ArithmeticNeutralClassifierReadback.open_receipt G _ _ _ _ n z b y _ got).
 intros J f raw h more sub rd;rewrite ArithmeticFusedCalleeReceipt.priced_ren.
 pose(Q1:=rename_parameters f Q).
 eapply(ArithmeticFusedCalleeReceipt.pack J Q1(normal_bound Q1)(rn f n)(rn f z)(rn f b)(rn f y)raw h).
 - exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)raw h(rn f y)1 rd).
 - exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)raw h(rn f y)2 rd).
 - apply and_intro;assumption.
Qed.

Local Lemma formed_ren O n D A b C ca i cb j f:rename_formula f(formed O n D A b C ca i cb j)=
 formed(rename_parameters f O)(rn f n)(rn f D)(rn f A)(rn f b)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j).
Proof. unfold formed;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren;reflexivity. Qed.
Definition offer G n z b bound Z:=forall J f Q y raw h,mv G J f->derives J(conditions Q)->
 derives J(capped Q(it 256(rn f bound)))->derives J(Le y(normal_bound Q))->
 derives J(row Q(rn f n)Zero(rn f z)(rn f b)raw h y)->derives J(rename_formula f Z).

Local Lemma deliver G O Q n D A b C z ca i cb j bound Z
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(size:derives G(capped Q(it 256 bound)))
 (form:derives G(formed O n D A b C ca i cb j))(arg:derives G(typed O n D z A))
 (choice:purchase G O Q n z b C i)(go:offer G n z b bound Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandReturn.provide G O Q n D A b C z ca i cb j Z mo mq form arg choice).
 intros J f y V more body _.
 pose(Q1:=rename_parameters f Q).
 eapply(ArithmeticNeutralClassifierReadback.open_receipt J _ _ _ _ (rn f n)(rn f z)(rn f b)y _ body).
 intros L g raw h later sub rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 pose(QL:=rename_parameters g Q1).
 eapply(go L fg QL(rn g y)raw h both).
 - change(derives L(conditions(rename_parameters g(rename_parameters f Q))));rewrite ArithmeticCapturedBetaEndpoint.model_comp;lift both mq conditions_rename.
 - unfold QL,Q1;rewrite ArithmeticCapturedBetaEndpoint.model_comp.
   pose proof(both _ size)as lim;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in lim;exact lim.
 - exact(ArithmeticSourceSubstitutionReadbackPrice.read_field L QL(rn g(rn f n))raw h(rn g y)3 rd).
 - repeat rewrite rename_term_comp in sub;repeat rewrite rename_term_comp in rd. apply and_intro;[exact sub|exact rd].
Qed.

Definition seed O n z b C:=Add(neutral n z b C)(low O n z b C).
Local Lemma carry G n z b bound Z J f(m:mv G J f)(go:offer G n z b bound Z):
 offer J(rn f n)(rn f z)(rn f b)(rn f bound)(rename_formula f Z).
Proof.
 intros L g Q y raw h last mq size by0 p;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in size;repeat rewrite rename_term_comp in p.
 exact(go L _ Q y raw h(ArithmeticSourceStageSelection.compose _ _ _ _ _ m last)mq size by0 p).
Qed.
Local Lemma widen G Q u v (small:derives G(capped Q(it 256 u)))(le:derives G(Le u v)):derives G(capped Q(it 256 v)).
Proof. apply and_intro;eapply transitive;[exact(and_left _ _ _ small)|apply ArithmeticTermTowerBounds.monotone;exact le|
 exact(and_right _ _ _ small)|apply ArithmeticTermTowerBounds.monotone;exact le]. Qed.

(** A single explicit cap covers both purchases. No second read is demanded
    from the enclosing caller. *)
Theorem buy G O n D A b C z ca i cb j Z (mo:derives G(conditions O))
 (form:derives G(formed O n D A b C ca i cb j))(arg:derives G(typed O n D z A))
 (safe:derives G(Imp(lambda z)(Le i(Succ Zero))))(go:offer G n z b(seed O n z b C)Z):derives G Z.
Proof.
 eapply or_elim;[exact(classical G(lambda z))| |].
 - pose(L:=lambda z::G);pose(grade:=imp_elim L _ _ (under _ _ _ safe)(here G(lambda z))).
   eapply(ArithmeticDevelopedPhysicalOperandReturn.buy_low L O n z b C i Z grade).
   intros J f Q ext mq size route;pose(m:=fun X(h:derives G X)=>ext X(under _ _ _ h)).
   eapply(deliver J(rename_parameters f O)Q(rn f n)(rn f D)(rn f A)(rn f b)(rn f C)(rn f z)(rn f ca)(rn f i)(rn f cb)(rn f j)
     (rn f(seed O n z b C))(rename_formula f Z)ltac:(lift m mo conditions_rename)mq).
   + eapply widen;[exact size|exact(m _ (ArithmeticDigitBounds.extend_left G (neutral n z b C)(low O n z b C)))].
   + lift m form formed_ren.
   + lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren.
   + exact route.
   + exact(carry _ _ _ _ _ _ _ _ m go).
 - pose(L:=Not(lambda z)::G).
   eapply(ArithmeticDevelopedPhysicalOperandReturn.buy_neutral L O n z b C i Z(here G(Not(lambda z)))).
   intros J f Q ext mq size route;pose(m:=fun X(h:derives G X)=>ext X(under _ _ _ h)).
   eapply(deliver J(rename_parameters f O)Q(rn f n)(rn f D)(rn f A)(rn f b)(rn f C)(rn f z)(rn f ca)(rn f i)(rn f cb)(rn f j)
     (rn f(seed O n z b C))(rename_formula f Z)ltac:(lift m mo conditions_rename)mq).
   + eapply widen;[exact size|exact(m _ (ArithmeticAdditionCancellation.extend_right G (neutral n z b C)(low O n z b C)))].
   + lift m form formed_ren.
   + lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren.
   + exact route.
   + exact(carry _ _ _ _ _ _ _ _ m go).
Qed.

Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Abbreviation scope:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation leaf v c:=(unary(ArithmeticNormalConstructors.leaf_tag v)c).
Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Lemma leaf_ren v c f:rn f(leaf v c)=leaf v(rn f c).
Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.

(** Raw variable and sort leaves are normal as soon as their actual scope is
    available. The scope witness can come from a different original table. *)
Local Lemma scoped_leaf G n y bit c Z (sc:scope G n y)(eq:derives G(Eq y(leaf bit c)))
 (go:forall J f P,mv G J f->derives J(conditions P)->derives J(nf P(rn f n)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct sc as [W [R [mr given]]].
 pose(u:=leaf bit c);pose(B:=sum[W;nq ArithmeticNormalizedProgram.AtomicNormal[n;u];nq ArithmeticNormalizedProgram.Normal[n;u]]).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f S0 T H A more _ _ _ _ mp.
 pose(P:=ArithmeticTypedModelSyntax.instance(rn f B)S0 T H A).
 assert(bs:derives J(Le(rn f B)(syntax_bound P)))by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(bn:derives J(Le(rn f B)(normal_bound P)))by apply ArithmeticTypedModelSyntax.normal_cover.
 pose(wide:=transitive J _ _ _ (more _ (ltac:(unfold B;ArithmeticFusedZeroSelection.pick):derives G(Le W B)))bs).
 pose(sc1:=ArithmeticModelCarrier.original_fact J(rn f W)(syntax_bound P)(rn f R)(syntax_table P)Scope[rn f n;rn f y]wide
  ltac:(lift more mr model_rename)(original_model _ _ mp)ltac:(lift more given fact_rename)).
 pose proof(more _ eq)as same;cbn[rename_formula]in same;rewrite leaf_ren in same.
 assert(su:derives J(fact(syntax_table P)(Succ(syntax_bound P))Scope[rn f n;leaf bit(rn f c)]))by(eapply ArithmeticFactTransport.transport;[|exact sc1];eqs).
 assert(limit:forall op,derives G(Le(nq op[n;u])B)->derives J(Le(nq op[rn f n;leaf bit(rn f c)])(normal_bound P))).
 { intros op size;eapply transitive;[|exact bn].
   pose proof(more _ size)as moved;cbn[rename_formula]in moved;unfold u,nq,ArithmeticNormalizedProgram.query in moved;rewrite ArithmeticCallSyntax.invoke_rename in moved;cbn[map]in moved;rewrite leaf_ren in moved;exact moved. }
 pose(atomic:=ArithmeticNormalConstructors.leaf J bit(normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(rn f n)(rn f c)
  (normal_model _ _ mp)su(limit ArithmeticNormalizedProgram.AtomicNormal ltac:(unfold B;ArithmeticFusedZeroSelection.pick))).
 pose(normal:=ArithmeticNormalConstructors.atomic J(normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(rn f n)(leaf bit(rn f c))
  (normal_model _ _ mp)atomic(limit ArithmeticNormalizedProgram.Normal ltac:(unfold B;ArithmeticFusedZeroSelection.pick))).
 apply(go J f P more mp). pose(back:=symmetry _ _ _ same).
 eapply ArithmeticFactTransport.transport;[|exact normal];eqs.
Qed.

Definition fixed_result G K n z b Z:=forall J f y h,mv G J f->
 derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f b)y h y)->derives J(rename_formula f Z).
Local Lemma fixed_up G K n z b Z J f(m:mv G J f)(go:fixed_result G K n z b Z):
 fixed_result J(rename_parameters f K)(rn f n)(rn f z)(rn f b)(rename_formula f Z).
Proof.
 intros L g y h last r;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in r;repeat rewrite rename_term_comp in r.
 exact(go L _ y h(ArithmeticSourceStageSelection.compose _ _ _ _ _ m last)r).
Qed.
Local Lemma at_normal G K O n z b y v Z (mk:derives G(conditions K))(mo:derives G(conditions O))
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(au:derives G(Le(it 306 v)(normal_bound K)))(nb:derives G(Le n v))
 (r:value G v n Zero z b y)(ny:derives G(nf O n y))(go:fixed_result G K n z b Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedGapPrice.fixed G K O v n Zero z b y Z mk mo ny sy au nb r).
 intros J f h more row0;exact(go J f(rn f y)h more row0).
Qed.
Local Ltac price_up more h:=let v:=fresh in pose proof(more _ h)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.

Local Lemma at_raw G K O n z b y bit c v Z (mk:derives G(conditions K))(mo:derives G(conditions O))
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(au:derives G(Le(it 306 v)(normal_bound K)))(nb:derives G(Le n v))
 (r:value G v n Zero z b y)(nz:derives G(nf O n z))(eq:derives G(Eq b(leaf bit c)))(go:fixed_result G K n z b Z):derives G Z.
Proof.
 pose(W:=it 153 v);pose(R:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ r).
 pose(mr:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ r).
 pose(sub:=ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ r).
 assert(literal:derives G(fact R(Succ W)Substitute[Zero;z;leaf bit c;y]))by(eapply ArithmeticFactTransport.transport;[|exact sub];eqs).
 assert(done0:forall J f H (m:mv G J f),derives J(conditions H)->derives J(nf H(rn f n)(rn f y))->derives J(rename_formula f Z)).
 { intros J f H more mh normal.
   exact(at_normal J(rename_parameters f K)H(rn f n)(rn f z)(rn f b)(rn f y)(rn f v)(rename_formula f Z)
    ltac:(lift more mk conditions_rename)mh ltac:(price_up more sy)ltac:(price_up more au)(more _ nb)
    (ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ _ _ more r)normal(fixed_up _ _ _ _ _ _ _ _ more go)). }
 pose(sc:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ r).
 destruct bit.
 - eapply(ArithmeticRankedSubstitutionVariable.view G W R Zero z c y Z mr literal).
   + intros J f name more shape.
     eapply(scoped_leaf J(rn f n)(rn f y)true name(rename_formula f Z)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sc)shape).
     intros L g H last mh normal;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in normal.
     exact(done0 L _ H(ArithmeticSourceStageSelection.compose _ _ _ _ _ more last)mh normal).
   + intros J f more number match0;eapply(done0 J f(rename_parameters f O)more ltac:(lift more mo conditions_rename)).
     eapply ArithmeticFactTransport.transport;[|exact(ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf(rename_parameters f O)(rn f n)(rn f z)))];eqs.
 - exact(scoped_leaf G n y false c Z sc(ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mr literal)done0).
Qed.

(** Compute the raw substitution of any sibling into a literal sort or
    variable. The selected variable can return a lambda of arbitrary grade. *)
Theorem at_literal G K O n z b bit c v Z (mk:derives G(conditions K))(mo:derives G(conditions O))
 (nz:derives G(nf O n z))(nb:derives G(nf O(Succ n)b))(eq:derives G(Eq b(leaf bit c)))
 (dn:derives G(Le n v))(dz:derives G(Le z v))(db:derives G(Le b v))
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(au:derives G(Le(it 306 v)(normal_bound K)))(go:fixed_result G K n z b Z):derives G Z.
Proof.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G O O n z b Z(ArithmeticTypedSourceTransfer.joint _ _ mo)(ArithmeticTypedSourceTransfer.joint _ _ mo)nb nz).
 intros J f more az ab.
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)Zero(rn f z)(rn f b)(rename_formula f Z)az ab(zero _ _)(more _ dn)(more _ dz)(more _ db)).
 intros L g y last raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(both:=ArithmeticSourceStageSelection.compose G J L f g more last);pose(fg:=fun k=>g(f k)).
 pose proof(both _ eq)as sh;cbn[rename_formula]in sh;rewrite leaf_ren in sh.
 exact(at_raw L(rename_parameters fg K)(rename_parameters fg O)(rn fg n)(rn fg z)(rn fg b)y bit(rn fg c)(rn fg v)(rename_formula fg Z)
  ltac:(lift both mk conditions_rename)ltac:(lift both mo conditions_rename)ltac:(price_up both sy)ltac:(price_up both au)(both _ dn)
  raw ltac:(lift both nz ArithmeticHereditaryNormalSyntax.normal_rename)sh(fixed_up _ _ _ _ _ _ _ _ both go)).
Qed.

Inductive method G z b i:Type:=
 | Graded:derives G(Imp(lambda z)(Le i(Succ Zero)))->method G z b i
 | Literal (bit:bool) name:derives G(Eq b(leaf bit name))->method G z b i.

Local Lemma from_fixed G Q n z b bound Z (mq:derives G(conditions Q))(lim:derives G(capped Q(it 256 bound)))
 (go:offer G n z b bound Z):fixed_result G Q n z b Z.
Proof.
 intros J f y h more pair;pose(Q1:=rename_parameters f Q).
 eapply(go J f Q1 y y h more ltac:(lift more mq conditions_rename)).
 - pose proof(more _ lim)as size;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in size;exact size.
 - exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)y h y 3(and_right _ _ _ pair)).
 - exact pair.
Qed.

Theorem buy_using G O n D A b C z ca i cb j Z (mo:derives G(conditions O))
 (form:derives G(formed O n D A b C ca i cb j))(arg:derives G(typed O n D z A))
 (route:method G z b i)(go:offer G n z b(seed O n z b C)Z):derives G Z.
Proof.
 destruct route as [safe|bit name shape];[exact(buy G O n D A b C z ca i cb j Z mo form arg safe go)|].
 pose(v:=sum[n;z;b;C]);pose(qcap:=it 306 v).
 eapply(ArithmeticSourceModelWitnesses.with_model G qcap);intros J f R N T U more _ _ _ _ mq.
 pose(Q:=ArithmeticTypedModelSyntax.instance(rn f qcap)R N T U).
 pose proof(more _ shape)as sh;cbn[rename_formula]in sh;rewrite leaf_ren in sh.
 assert(low0:derives G(Le qcap(seed O n z b C)))by(apply ArithmeticAdditionCancellation.extend_right).
 assert(lim:derives J(capped Q(it 256(rn f(seed O n z b C))))).
 { eapply widen;[exact(ArithmeticSourceModelWitnesses.carriers J(rn f qcap)(rn f qcap)(reflexive _ _))|exact(more _ low0)]. }
 assert(nt:derives G(nf O(Succ n)b))by exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 assert(nz:derives G(nf O n z))by exact(and_right _ _ _ arg).
 eapply(at_literal J Q(rename_parameters f O)(rn f n)(rn f z)(rn f b)bit(rn f name)(rn f v)(rename_formula f Z)mq
  ltac:(lift more mo conditions_rename)ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more nt ArithmeticHereditaryNormalSyntax.normal_rename)sh).
 - apply(more(Le n v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(more(Le z v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(more(Le b v));unfold v;ArithmeticFusedZeroSelection.pick.
 - rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTypedModelSyntax.syntax_cover.
 - rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTypedModelSyntax.normal_cover.
 - exact(from_fixed _ _ _ _ _ _ _ mq lim(carry _ _ _ _ _ _ _ _ more go)).
Qed.

(** The source grant for the enclosing application already types its actual
    sibling. The preceding return determines the annotation of the binder. *)
Theorem at_source G X A R O n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z
 (M:=obs X)(mm:derives G(conditions M))(mo:derives G(conditions O))
 (ao:derives G(inc A O))(ro:derives G(inc R O))(so:derives G(inc M O))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A R n D x C r a0 b0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (route:method G z body(o 3))(go:offer G n z body(seed O n z body(o 1))Z):derives G Z.
Proof.
 pose(result:=ArithmeticDevelopedEnclosingOperator.at_binder G X A R O n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body
  mm mo ao ro so inner outer prev head).
 pose(form:=and_right _ _ _ (and_right _ _ _ result)).
 pose(dom:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ result))).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ outer).
 pose(nx:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode n(app fn x)z mm(and_left _ _ _ (and_left _ _ _ outer))).
 assert(arg0:derives G(ty M n D z(o 0)))by(field rule).
 assert(arg:derives G(typed O n D z ann)).
 { apply and_intro;[|exact(ArithmeticTypedSourceTransfer.auxiliary G M O ArithmeticNormalizedProgram.Normal [n;z]so nx)].
   eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary G M O ArithmeticNormalizedProgram.Typing[n;D;z;o 0]so arg0)];eqs. }
 exact(buy_using G O n D ann body(o 1)z(o 2)(o 3)(o 4)(o 5)Z mo form arg route go).
Qed.

Local Lemma include_next G A O P (ao:derives G(inc A O))(op:derives G(inc O P)):derives G(inc A P).
Proof. apply and_intro;[field ao|apply and_intro;[field op|apply and_intro]];
 eapply transitive;[field ao|field op|field ao|field op]. Qed.
Definition room P bound:=And(Le(it 640 bound)(syntax_bound P))(Le(it 640 bound)(normal_bound P)).
Local Lemma room_ren P bound f:rename_formula f(room P bound)=room(rename_parameters f P)(rn f bound).
Proof. unfold room;cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Lemma provision G Q P bound (mq:derives G(conditions Q))(mp:derives G(conditions P))
 (small:derives G(capped Q(it 256 bound)))(fund:derives G(room P bound)):
 derives G(And(inc Q P)(ArithmeticFusedSymbolicLambdaReturn.price Q P)).
Proof.
 assert(lim:derives G(Le(it 256 bound)(it 640 bound)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 apply and_intro.
 - apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro]];
   eapply transitive;[field small|eapply transitive;[exact lim|field fund]|field small|eapply transitive;[exact lim|field fund]].
 - assert(p:derives G(Le(it 256(it 128(normal_bound Q)))(it 640 bound))).
   { change 640 with (256+(128+256));rewrite !ArithmeticTermTowerBounds.iterate_add.
     do 2 apply ArithmeticTermTowerBounds.monotone;field small. }
   apply and_intro;eapply transitive;[exact p|field fund|exact p|field fund].
Qed.
Local Lemma ret_ren A R n D x C r a b i j g raw h y f:rename_formula f(ret A R n D x C r a b i j g raw h y)=
 ret(rename_parameters f A)(rename_parameters f R)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)
 (rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f raw)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** Return both the concrete subject substitution and the next settled
    endpoint at the registered classifier T. *)
Theorem at_parent G X A R O P N n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z
 (M:=obs X)(bill:=seed O n z body(o 1))(mm:derives G(conditions M))(mo:derives G(conditions O))(mp:derives G(conditions P))
 (ao:derives G(inc A O))(ro:derives G(inc R O))(so:derives G(inc M O))(op:derives G(inc O P))(cash:derives G(room P bill))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A R n D x C r a0 b0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (route:method G z body(o 3))(ih:derives G(prior P N(o 9)))
 (go:forall J f Q y raw h,mv G J f->derives J(conditions Q)->derives J(capped Q(it 256(rn f bill)))->
 derives J(Le y(normal_bound Q))->derives J(paid Q(normal_bound Q)(rn f n)(rn f z)(rn f body)y)->
 derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
 (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))raw h y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_source G X A R O n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z mm mo ao ro so inner outer prev head route).
 intros J f Q y raw h more mq lim by0 pair.
 pose(goods:=provision J Q(rename_parameters f P)(rn f bill)mq ltac:(lift more mp conditions_rename)lim ltac:(lift more cash room_ren)).
 pose(ap:=include_next _ _ _ _ ao op);pose(rp:=include_next _ _ _ _ ro op);pose(sp:=include_next _ _ _ _ so op).
 pose proof(more _ outer)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 eapply(go J f Q y raw h more mq lim by0).
 - pose(rd:=and_right _ _ _ pair).
   eapply(ArithmeticFusedCalleeReceipt.pack J Q(normal_bound Q)(rn f n)(rn f z)(rn f body)y raw h);
   [exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q(rn f n)raw h y 1 rd)|
    exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q(rn f n)raw h y 2 rd)|exact pair].
 - exact(ArithmeticDevelopedEnclosingOperator.at_application J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f A)(rename_parameters f R)
  (rename_parameters f P)Q(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(rr f r)(rr f o)
  (rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f raw0)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)raw h y
  ltac:(lift more mm conditions_rename)ltac:(lift more mp conditions_rename)mq ltac:(lift more ap ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift more rp ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more sp ArithmeticTypedSourceTransfer.includes_rename)
  (and_left _ _ _ goods)(and_right _ _ _ goods)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)src
  ltac:(lift more prev ret_ren)sh pair ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingSibling.
Print Assumptions ArithmeticDevelopedEnclosingSibling.counted.
Print Assumptions ArithmeticDevelopedEnclosingSibling.buy.
Print Assumptions ArithmeticDevelopedEnclosingSibling.at_source.
Print Assumptions ArithmeticDevelopedEnclosingSibling.at_parent.
Print Assumptions ArithmeticDevelopedEnclosingSibling.at_literal.
Print Assumptions ArithmeticDevelopedEnclosingSibling.buy_using.
