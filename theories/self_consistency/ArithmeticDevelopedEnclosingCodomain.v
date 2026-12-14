(** Pay for a physical codomain substitution with the source application's
    own codomain row. When that application is the operator of the next
    registered application, type functionality identifies the required product. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin
 ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticTypingFunctionality ArithmeticDevelopedReadbackAgreement
 ArithmeticDevelopedPhysicalOperandTransport ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedEnclosingPayment
 ArithmeticFusedFixedStandardRead ArithmeticSourceModelWitnesses ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds
 ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedHigherCalleeHistory
 ArithmeticTypedSourceTransfer ArithmeticSubstitutionCrossModel ArithmeticNormalizedProgram ArithmeticLiftedPassAgreementEffects
 ArithmeticLiftedPassConstructors ArithmeticWorkerBodyParallelProgram ArithmeticNormalizedFacts ArithmeticDevelopedSweptClassifier
 ArithmeticFusedHigherCalleeRead ArithmeticHeadPathProgram ArithmeticFusedSymbolicResidualProduct ArithmeticCapturedBinderRead
 ArithmeticFusedCompactVariableOrigin ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticCapturedLiteralEntry ArithmeticSourceStageSelection
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fixed:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation paid:=ArithmeticDevelopedPhysicalOperandTransport.receipt. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation raw W R a C v:=(fact R(Succ W)Substitute[Zero;a;C;v]).
Local Abbreviation parts:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation comparison:=ArithmeticDevelopedEnclosingPayment.comparison.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma charged_agreement G P Q n phys u v left right (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (old:derives G(fixed P left n phys u))(new:derives G(fixed Q right n phys v)):derives G(Eq u v).
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G P left n phys u _ old).
 intros J f h more _ rd.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge J(rename_parameters f Q)(rn f right)(rn f n)(rn f phys)(rn f v)_
 ltac:(lift more new ArithmeticFusedFixedStandardRead.receipt_ren)).
 intros K g k next _ rd2.
 eapply(ArithmeticDevelopedReadbackAgreement.agree K(rename_parameters g(rename_parameters f P))(rename_parameters g(rename_parameters f Q))
   true(rn g(rn f n))(rn g(rn f phys))(rn g h)k(rn g(rn f u))(rn g(rn f v))).
 - pose proof(more _ mp)as a;rewrite conditions_rename in a;lift next a conditions_rename.
 - pose proof(more _ mq)as a;rewrite conditions_rename in a;lift next a conditions_rename.
 - lift next rd ArithmeticTypedSourcePackets.read_rename.
 - exact rd2.
Qed.

(** The two source judgments meet on the same original application. *)
Theorem nested_row G X n D fn arg sibling C T r o (M:=obs X)(mm:derives G(conditions M))
 (inner:derives G(orig X n D fn arg C r))(outer:derives G(orig X n D(app fn arg)sibling T o)):
 derives G(And(Eq C(pi(o 0)(o 1)))(row M n Zero arg(r 1)(r 6)(r 7)(pi(o 0)(o 1)))).
Proof.
 pose(inner_rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 pose(outer_rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ outer).
 assert(ty0:derives G(ty M n D(app fn arg)C))by(field(and_left _ _ _ inner)).
 pose(eq:=ArithmeticTypingFunctionality.type_unique G _ _ _ _ n D(app fn arg)C(pi(o 0)(o 1))(original_model _ _ mm)
    (normal_model _ _ mm)ty0(and_left _ _ _ outer_rule)).
 apply and_intro;[exact eq|apply and_intro;[field inner_rule|]].
 assert(rd:derives G(read M n(r 6)(r 7)C))by(field inner_rule).
 eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.

(** The proof buys an independent read of the same physical value using the
    registered codomain row. Both the operand and codomain may still reduce.
    For comparison alone a sufficiently large destination checker exists in EA. *)
Theorem at_rows G P M Q n a z h C B d phys x k T V cost
 (mp:derives G(conditions P))(mm:derives G(conditions M))(mq:derives G(conditions Q))
 (arg:derives G(read P n a h z))(cod:derives G(read P(Succ n)C d B))
 (parent:derives G(row M n Zero z B x k T))(charge:derives G(paid Q cost n a C phys V)):derives G(Eq V T).
Proof.
 pose(v:=ArithmeticFusedZeroSelection.sum[syntax_bound P;normal_bound P;normal_bound M]).
 assert(small:derives G(bounds P(it 1150 v))).
 { apply and_intro;eapply transitive;[|apply ArithmeticTermTowerBounds.increasing| |apply ArithmeticTermTowerBounds.increasing];
   unfold v;ArithmeticFusedZeroSelection.pick. }
 assert(suffix:derives G(Le(normal_bound M)(it 1451 v))).
 { eapply transitive;[|apply ArithmeticTermTowerBounds.increasing];unfold v;ArithmeticFusedZeroSelection.pick. }
 eapply(ArithmeticSourceModelWitnesses.with_model G(it 3413 v) _);intros J f R N A D more _ _ _ _ cfg.
 pose(S:=ArithmeticTypedModelSyntax.instance(rn f(it 3413 v))R N A D).
 assert(room:derives J(radius(rn f v)S)).
 { unfold radius,S;rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply and_intro;
   [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose proof(more _ charge)as bill;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren in bill.
 assert(sz:derives J(bounds(rename_parameters f P)(it 1150(rn f v)))).
 { pose proof(more _ small)as sr;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in sr;exact sr. }
 assert(lim:derives J(Le(normal_bound(rename_parameters f M))(it 1451(rn f v)))).
 { pose proof(more _ suffix)as sr;cbn[rename_formula]in sr;rewrite ArithmeticTermTowerBounds.iterate_rename in sr;exact sr. }
 pose(mq1:=ltac:(lift more mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(actual:=ArithmeticDevelopedPhysicalOperandTransport.component J(rename_parameters f P)(rename_parameters f M)S
   (syntax_bound(rename_parameters f Q))(syntax_table(rename_parameters f Q))(rn f v)(rn f n)(rn f a)(rn f z)(rn f h)(rn f C)(rn f B)(rn f d)
   (rn f phys)(rn f x)(rn f k)(rn f T)ltac:(lift more mp conditions_rename)ltac:(lift more mm conditions_rename)cfg sz lim room
   ltac:(lift more arg ArithmeticTypedSourcePackets.read_rename)ltac:(lift more cod ArithmeticTypedSourcePackets.read_rename)
   (original_model _ _ mq1)(and_left _ _ _ bill)ltac:(lift more parent ArithmeticCapturedBinderRows.row_ren)).
 exact(charged_agreement J(rename_parameters f Q)S(rn f n)(rn f phys)(rn f V)(rn f T)_ _ mq1 cfg
 (and_right _ _ _ bill)(and_right _ _ _ actual)).
Qed.

Theorem at_nested G X P Q n D fn z sibling C T r o a rawC phys V h d cost
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (arg:derives G(read P n a h z))(cod:derives G(read P(Succ n)rawC d(r 1)))
 (charge:derives G(paid Q cost n a rawC phys V)):derives G(Eq V(pi(o 0)(o 1))).
Proof.
 exact(at_rows G P M Q n a z h rawC(r 1)d phys(r 6)(r 7)(pi(o 0)(o 1))V cost mp mm mq arg cod
   (and_right _ _ _ (nested_row G X n D fn z sibling C T r o mm inner outer))charge).
Qed.

(** In the exact source substitution case only syntax and read functionality
    are needed. The two result codes may still have different names. *)
Theorem at_source G X Q n D fn z sibling C T r o phys V cost (M:=obs X)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (charge:derives G(paid Q cost n z(r 1)phys V)):derives G(Eq V(pi(o 0)(o 1))).
Proof.
 pose(bank:=and_right _ _ _ (nested_row G X n D fn z sibling C T r o mm inner outer)).
 pose(same:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound M)(syntax_table M)(syntax_bound Q)(syntax_table Q)
   Zero z(r 1)(r 6)phys(original_model _ _ mm)(original_model _ _ mq)(and_left _ _ _ bank)(and_left _ _ _ charge)).
 assert(rd:derives G(read M n phys(r 7)(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ bank)];eqs).
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q(it 2202 cost)n phys V _ (and_right _ _ _ charge)).
 intros J f h more _ got.
 pose proof(more _ rd)as rr;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 exact(ArithmeticDevelopedReadbackAgreement.agree J(rename_parameters f Q)(rename_parameters f M)true(rn f n)(rn f phys)h(rn f(r 7))(rn f V)
   (pi(rn f(o 0))(rn f(o 1)))ltac:(lift more mq conditions_rename)ltac:(lift more mm conditions_rename)got rr).
Qed.

(** One right-component read suffices for the positive codomain booking.
    An incoming whole classifier comparison supplies that read when the
    incoming signed observer and receiving parent use separate checkers. *)
Lemma right_component G Y M n D V g L H U B da db ca i cb j A0 B0
 (my:derives G(conditions Y))(mm:derives G(conditions M))(ym:derives G(inc Y M))
 (shape:derives G(Eq V(pi U B)))(signed:derives G(parts Y n D g L H U B da db ca i cb j))
 (incoming:comparison G M n V L H A0 B0):derives G(read M(Succ n)H db B0).
Proof.
 pose(equal:=ArithmeticDevelopedEnclosingPayment.align G Y M n D V g L H U B da db ca i cb j A0 B0 my mm shape signed incoming).
 pose(old:=and_left _ _ _ (and_right _ _ _ signed)).
 assert(raised:derives G(read M(Succ n)H db B))by(eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ym|exact old]).
 pose(cod:=and_right _ _ _ equal).
 eapply ArithmeticFactTransport.transport;[|exact raised];eqs.
Qed.

Theorem at_advance G X Z q v n D child mark z phys mark1 whole mark2 fn T r H db cap total value
 (M:=obs X)(mm:derives G(conditions M))(mz:derives G(conditions Z))(size:derives G(bounds M(it 1150 cap)))
 (room:derives G(radius cap Z))
 (parent:derives G(orig X n D fn z T r))(valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (cod:derives G(read M(Succ n)H db(r 1)))(advanced:adv G n H(v 8)total value):
 derives G(paid Z cap n(v 8)H value T).
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z T r(v 8)(v 10)mm parent valid
 (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ parent).
 assert(lower:derives G(row M n Zero z(r 1)(r 6)(r 7)T))by(apply and_intro;field rule).
 exact(ArithmeticDevelopedPhysicalOperandTransport.component G M M Z
 (ArithmeticFusedSymbolicClassifierAdvance.syntax _ _ _ _ _ _ advanced)(ArithmeticFusedSymbolicClassifierAdvance.table _ _ _ _ _ _ advanced)
 cap n(v 8)z(r 8)H(r 1)db value(r 6)(r 7)T mm mm mz size
 (transitive _ _ _ _ (and_right _ _ _ size)(ArithmeticTermTowerBounds.height_monotone 1150 1451 ltac:(lia) G cap)) room arg cod
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ advanced)(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ advanced)lower).
Qed.

(** Reuse the two reads that are already in the next signed observation.
    The comparison can be passed directly to the next EnclosingPayment. *)
Definition next_comparison G Y M n D V g L H U B da db ca i cb j A0 B0
 (ym:derives G(inc Y M))(shape:derives G(Eq V(pi U B)))(signed:derives G(parts Y n D g L H U B da db ca i cb j))
 (target:derives G(Eq V(pi A0 B0))):comparison G M n V L H A0 B0.
Proof.
 pose(eq:=transitivity _ _ _ _ (symmetry _ _ _ shape)target).
 pose(left:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq);pose(right:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq).
 assert(ra:derives G(read M n L da U))by(eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ym|exact(and_left _ _ _ signed)]).
 assert(rb:derives G(read M(Succ n)H db B))by(eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ym|exact(and_left _ _ _ (and_right _ _ _ signed))]).
 apply(ArithmeticDevelopedEnclosingPayment.Fields G M n V L H A0 B0 da db);
 [eapply ArithmeticFactTransport.transport;[|exact ra]|eapply ArithmeticFactTransport.transport;[|exact rb]];eqs.
Defined.

Theorem at_terminal G X Q Y q v n D child mark z phys mark1 whole mark2 fn outerArg C T r o
 H db value V cost grade L2 H2 U2 B2 sa sb ca i cb j
 (M:=obs X)(mm:derives G(conditions M))(mq:derives G(conditions Q))(ym:derives G(inc Y M))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)outerArg T o))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (cod:derives G(read M(Succ n)H db(r 1)))(spent:derives G(paid Q cost n(v 8)H value V))
 (shape:derives G(Eq V(pi U2 B2)))(signed:derives G(parts Y n D grade L2 H2 U2 B2 sa sb ca i cb j)):
 comparison G M n V L2 H2(o 0)(o 1).
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z C r(v 8)(v 10)mm inner valid
 (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 pose(tied:=at_nested G X M Q n D fn z outerArg C T r o(v 8)H value V(r 8)db cost mm mm mq inner outer arg cod spent).
 exact(next_comparison G Y M n D V grade L2 H2 U2 B2 sa sb ca i cb j(o 0)(o 1)ym shape signed tied).
Qed.

Theorem after_comparison G X Q Y0 Y1 q v n D child mark z phys mark1 whole mark2 fn outerArg C T r o
 current grade0 L H U B da db ac ai bc bi value V cost grade L2 H2 U2 B2 sa sb ca i cb j
 (M:=obs X)(mm:derives G(conditions M))(mq:derives G(conditions Q))(my:derives G(conditions Y0))
 (y0m:derives G(inc Y0 M))(y1m:derives G(inc Y1 M))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)outerArg T o))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (head0:derives G(Eq current(pi U B)))(before:derives G(parts Y0 n D grade0 L H U B da db ac ai bc bi))
 (previous:comparison G M n current L H(r 0)(r 1))
 (spent:derives G(paid Q cost n(v 8)H value V))
 (shape:derives G(Eq V(pi U2 B2)))(signed:derives G(parts Y1 n D grade L2 H2 U2 B2 sa sb ca i cb j)):
 comparison G M n V L2 H2(o 0)(o 1).
Proof.
 pose(cod:=right_component G Y0 M n D current grade0 L H U B da db ac ai bc bi(r 0)(r 1)my mm y0m head0 before previous).
 exact(at_terminal G X Q Y1 q v n D child mark z phys mark1 whole mark2 fn outerArg C T r o H db value V cost grade L2 H2 U2 B2 sa sb ca i cb j
 mm mq y1m inner outer valid actual cod spent shape signed).
Qed.

Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation headpath:=ArithmeticHeadPathProgram.fact.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation count0:=ArithmeticFusedSymbolicResidualProduct.actual_count.
Local Abbreviation left0:=ArithmeticFusedSymbolicResidualProduct.left_after.
Local Abbreviation right0:=ArithmeticFusedSymbolicResidualProduct.right_after.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation book:=ArithmeticDevelopedSweptClassifier.booked.
Local Abbreviation classified:=ArithmeticDevelopedSweptClassifier.classified.

(** Only the classifier's sorting judgment, its normality, and its numeral
    are used on this path. They are all fields of the parent rule. *)
Lemma at_path G M Q (s:nat->term) W R N T A S phys cnt L H script Z
 (mm:derives G(conditions M))(mq:derives G(conditions Q))
 (decl:derives G(typed M(s 0)(s 1)(s 6)(srt(s 9))))(numeric:derives G(fact(syntax_table M)(Succ(syntax_bound M))Natural[s 9;s 10]))
 (mr:derives G(model W R(Succ W)))(nm:derives G(ArithmeticNormalizedFacts.model N R(Succ W)T(Succ N)))
 (heads:derives G(ArithmeticHeadPathProgram.model A T(Succ N)S))(path:derives G(headpath A S(s 0)phys cnt(pi L H)))
 (read0:derives G(read Q(s 0)phys script(s 6)))(go:classified G s cnt L H script Z):derives G Z.
Proof.
 eapply(ArithmeticFusedHigherCalleeRead.components G Q W R N T A S(s 0)phys cnt L H script(s 6)Z mq mr nm heads path read0).
 intros J f Y k da db a b more my _ fee split0 shape left right.
 pose proof(more _ decl)as typed0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in typed0.
 eapply(ArithmeticDevelopedSweptClassifier.form J(rename_parameters f M)Y(rn f(s 0))(rn f(s 1))(rn f(s 6))(rn f(s 9))(rn f(s 10))_ _ da db a b(rename_formula f Z)
 (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mm conditions_rename))my typed0 ltac:(lift more numeric fact_rename)shape left right).
 intros K g Y1 ca i cb j ext mw obs1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(ext _ fee)as pay0;cbn[rename_formula rename_term]in pay0;rewrite !rename_term_comp in pay0.
 pose proof(ext _ split0)as scr;cbn[rename_formula]in scr;unfold ArithmeticCapturedBinderRead.script,ArithmeticCapturedBinderRead.inner in scr;
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in scr.
 pose proof(ext _ shape)as sh;cbn[rename_formula]in sh;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in sh.
 repeat rewrite rename_term_comp in obs1.
 exact(go K _ Y1(rn g k)(rn g da)(rn g db)(rn g a)(rn g b)ca i cb j
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext)mw pay0 scr sh obs1).
Qed.

Lemma at_exposed G X Q n D fn z C r phys total L H fee bound Z
 (M:=obs X)(s:=slots n D z(r 0)(r 1)(app fn z)C(r 2)(r 3)(r 4)(r 5))
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(parent:derives G(orig X n D fn z C r))
 (source:derives G(fixed Q bound n phys C))(site:exposed G n total phys L H fee)
 (go:book G s(count0 _ _ _ _ _ _ _ site)(left0 _ _ _ _ _ _ _ site)(right0 _ _ _ _ _ _ _ site)bound Z):derives G Z.
Proof.
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ parent).
 assert(decl:derives G(typed M n D C(srt(r 4))))by(apply and_intro;field rule).
 assert(num:derives G(fact(syntax_table M)(Succ(syntax_bound M))Natural[r 4;r 5]))by(field rule).
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q bound n phys C Z source).
 intros J f d more charge rd.
 destruct site as [W N C0 A R T S Std ch first second c0 c1 c2 price0 head0 dpath bpath l b cnt next tally ed eb].
 destruct next as [W1 R1 V1 S1 N1 T1 A1 H1 mr mdev nm heads cost pass path].
 pose proof(more _ path)as p;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in p.
 eapply(at_path J(rename_parameters f M)(rename_parameters f Q)(rr f s)(rn f W1)(rn f R1)(rn f N1)(rn f T1)(rn f A1)(rn f H1)
   (rn f phys)(rn f cnt)(rn f l)(rn f b)d(rename_formula f Z)ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)).
 - pose proof(more _ decl)as dd;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in dd;exact dd.
 - lift more num fact_rename.
 - lift more mr model_rename.
 - lift more nm ArithmeticNormalizedFacts.model_rename.
 - lift more heads ArithmeticHeadPathProgram.model_rename.
 - exact p.
 - exact rd.
 - exact(go J f d more charge).
Qed.

Definition ready G s cnt L H bound U B Z:=forall J f script,mv G J f->derives J(Le script(rn f bound))->
 forall K g Y k da db a b ca i cb j,mv J K g->derives K(conditions Y)->
 derives K(Le(Add(rn g(rn f cnt))k)(rn g script))->derives K(Eq k(ArithmeticCapturedBinderRead.script false da db))->
 derives K(Eq(rn g(rn f(s 6)))(pi a b))->
 derives K(parts Y(rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(s 10)))(rn g(rn f L))(rn g(rn f H))a b da db ca i cb j)->
 comparison K Y(rn g(rn f(s 0)))(rn g(rn f(s 6)))(rn g(rn f L))(rn g(rn f H))(rn g(rn f U))(rn g(rn f B))->
 derives K(rename_formula g(rename_formula f Z)).

(** Produce the next signed observation and comparison from the actual
    physical classifier advance and the sorting fields of the parent rule. *)
Theorem at_charged G X Z q v n D child mark z phys mark1 whole mark2 fn sibling C T r o
 H db cap total value L1 H1 fee goal
 (M:=obs X)(s:=slots n D z(r 0)(r 1)(app fn z)C(r 2)(r 3)(r 4)(r 5))
 (mm:derives G(conditions M))(mz:derives G(conditions Z))(size:derives G(bounds M(it 1150 cap)))(room:derives G(radius cap Z))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (cod:derives G(read M(Succ n)H db(r 1)))(advanced:adv G n H(v 8)total value)(site:exposed G n total value L1 H1 fee)
 (go:ready G s(count0 _ _ _ _ _ _ _ site)(left0 _ _ _ _ _ _ _ site)(right0 _ _ _ _ _ _ _ site)(it 2202 cap)(o 0)(o 1)goal):derives G goal.
Proof.
 pose(receipt:=at_advance G X Z q v n D child mark z phys mark1 whole mark2 fn C r H db cap total value mm mz size room inner valid actual cod advanced).
 pose(etype:=and_left _ _ _ (nested_row G X n D fn z sibling C T r o mm inner outer)).
 eapply(at_exposed G X Z n D fn z C r value total L1 H1 fee(it 2202 cap)goal mm mz inner(and_right _ _ _ receipt)site).
 intros J f script more bill K g Y k da dh a b ca i cb j ext my charge layout shape signed.
 pose proof(more _ etype)as ty0;cbn[rename_formula]in ty0;rewrite ArithmeticBinaryConstructors.binary_rename in ty0.
 pose proof(ext _ ty0)as ty1;cbn[rename_formula]in ty1;rewrite ArithmeticBinaryConstructors.binary_rename in ty1.
 assert(yy:derives K(inc Y Y))by(apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact my|apply and_intro;
   [apply ArithmeticTypedSourceTransfer.joint;exact my|apply and_intro;apply reflexive]]).
 eapply(go J f script more bill K g Y k da dh a b ca i cb j ext my charge layout shape signed).
 eapply next_comparison;[exact yy|exact shape|exact signed|exact ty1].
Qed.
(** Pass an aligned signed terminal to the next enclosing application.
    The parent supplies the successor-depth read, the physical booking,
    the next signed grades and their comparison in the observing checker. *)
Theorem at_signed G X Y Z q v n D child mark z phys mark1 whole mark2 fn sibling C T r o
 V grade L H U B da db ca i cb j cap total value L1 H1 fee goal
 (M:=obs X)(s:=slots n D z(r 0)(r 1)(app fn z)C(r 2)(r 3)(r 4)(r 5))
 (mm:derives G(conditions M))(my:derives G(conditions Y))(ym:derives G(inc Y M))(mz:derives G(conditions Z))
 (size:derives G(bounds M(it 1150 cap)))(room:derives G(radius cap Z))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (shape:derives G(Eq V(pi U B)))(signed:derives G(parts Y n D grade L H U B da db ca i cb j))
 (incoming:comparison G M n V L H(r 0)(r 1))(advanced:adv G n H(v 8)total value)(site:exposed G n total value L1 H1 fee)
 (go:ready G s(count0 _ _ _ _ _ _ _ site)(left0 _ _ _ _ _ _ _ site)(right0 _ _ _ _ _ _ _ site)(it 2202 cap)(o 0)(o 1)goal):derives G goal.
Proof.
 pose(cod:=right_component G Y M n D V grade L H U B da db ca i cb j(r 0)(r 1)my mm ym shape signed incoming).
 exact(at_charged G X Z q v n D child mark z phys mark1 whole mark2 fn sibling C T r o H db cap total value L1 H1 fee goal
 mm mz size room inner outer valid actual cod advanced site go).
Qed.
End ArithmeticDevelopedEnclosingCodomain.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.nested_row.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_rows.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_nested.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_source.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.right_component.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_advance.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_terminal.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.after_comparison.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_exposed.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_charged.
Print Assumptions ArithmeticDevelopedEnclosingCodomain.at_signed.
