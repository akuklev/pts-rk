(** Payment at the lambda reached by the first enclosing application's read.
    The endpoint and its classifier come from the preceding lower row. The
    normalized parent application supplies its own operand typing and the
    actual substitution and read for its codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticFusedCompactVariableOrigin ArithmeticSourceBinderOffsets
 ArithmeticFusedHigherCalleeHistory ArithmeticFusedFixedStandardRead ArithmeticTypedSourceProductTyping ArithmeticMaximumFunctionality
 ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedEnclosingSuffix ArithmeticDevelopedReadbackAgreement
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticCapturedBinderRows
 ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticFusedZeroHead ArithmeticFusedSymbolicProductReturn
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticCapturedBinderRead ArithmeticSourceModelWitnesses
 ArithmeticDevelopedNormalArgument ArithmeticDevelopedRootProductSquare ArithmeticLiftedPassAgreementEffects
 ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassAgreementNodes
 ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticRankedRedexProgram
 ArithmeticFusedOccurrenceCopyHead ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedSymbolicLambdaReturn ArithmeticNormalCarrier ArithmeticTermTowerBounds ArithmeticReadbackNormalTransport
 ArithmeticFusedZeroBinderPrice ArithmeticNormalizedApplicationOrigin ArithmeticHeadPathProgram ArithmeticLiftedPassFunctionality
 ArithmeticPrefixRules ArithmeticAdditionOrder ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticDevelopedEnclosingPayment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation packet:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation parts:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation walk:=ArithmeticDevelopedEnclosingSuffix.walk.
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

(** Invert the typed endpoint with the grades of the two components which
    were actually read. The maximum in that observation pays the strict
    domain predecessor directly. *)
Theorem at_observation G P Y M n D y V c g L H U B da db ca i cb j A t
 (mm:derives G(conditions M))(my:derives G(conditions Y))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))
 (endpoint:derives G(packet P n D y V c g))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(head:derives G(Eq y(lam A t))):
 derives G(And(Eq A U)(And(Le(Succ i)g)(And(Le j g)(formed M n D A t B ca i cb j)))).
Proof.
 pose(pk:=ArithmeticDevelopedSignedEnclosingReturn.input_up _ _ _ _ _ _ _ _ _ pm endpoint).
 pose(cc:=and_right _ _ _ (and_right _ _ _ signed)).
 assert(values:derives G(grades Y n D U B ca i cb j))by(do 2 (apply and_intro);field cc).
 assert(fn:derives G(typed M n D(lam A t)(pi U B))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ pk))]|
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ pk))]];eqs. }
 pose(inv:=ArithmeticFusedRetainedCalleeFormation.invert G M n D A t U B ca i cb j mm fn
   (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ ym values)).
 pose(dom:=and_left _ _ _ inv).
 pose(mx:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ i)j g(original_model _ _ my)
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cc)))).
 assert(eq:derives G(Eq V(pi A B)))by(eapply transitivity;[exact product|apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact dom|apply eq_reflexivity]]).
 apply and_intro;[exact dom|apply and_intro;[field mx|apply and_intro;[field mx|apply and_intro;[|exact(and_right _ _ _ inv)]]]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ pk)))];eqs.
Qed.

(** Two reads from the physical product fields identify the components at
    the parent. Their certificate codes and checkers may differ. *)
Lemma match_components G Y M n D g L H U B da db ca i cb j U0 B0 ha hb
 (my:derives G(conditions Y))(mm:derives G(conditions M))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))
 (dom:derives G(read M n L ha U0))(cod:derives G(read M(Succ n)H hb B0)):
 derives G(And(Eq U U0)(Eq B B0)).
Proof.
 apply and_intro;[exact(ArithmeticDevelopedReadbackAgreement.agree G Y M true n L da ha U U0 my mm(and_left _ _ _ signed)dom)|
 exact(ArithmeticDevelopedReadbackAgreement.agree G Y M true(Succ n)H db hb B B0 my mm(and_left _ _ _ (and_right _ _ _ signed))cod)].
Qed.

(** The classifier charge already includes a read of its physical value.
    A single parent read of that value suffices in place of two independent
    bookings for the product fields. *)
Lemma match_classifier G Q M n phys V U B U0 B0 limit d
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(shape:derives G(Eq V(pi U B)))
 (charge:derives G(ArithmeticFusedFixedStandardRead.receipt Q limit n phys V))
 (at_parent:derives G(read M n phys d(pi U0 B0))):derives G(And(Eq U U0)(Eq B B0)).
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q limit n phys V _ charge).
 intros J f script more fee observed.
 pose proof(more _ at_parent)as p;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in p.
 pose(eq:=ArithmeticDevelopedReadbackAgreement.agree J(rename_parameters f Q)(rename_parameters f M)true(rn f n)(rn f phys)
    script(rn f d)(rn f V)(pi(rn f U0)(rn f B0))ltac:(lift more mq conditions_rename)ltac:(lift more mm conditions_rename)observed p).
 pose proof(more _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose(both:=transitivity _ _ _ _ (symmetry _ _ _ sh)eq).
 apply and_intro;[exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ both)|
   exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ both)].
Qed.

Inductive comparison G M n V L H U0 B0:Type:=
 | Fields ha hb : derives G(read M n L ha U0)->derives G(read M(Succ n)H hb B0)->comparison G M n V L H U0 B0
 | Classifier Q phys limit d : derives G(conditions Q)->
   derives G(ArithmeticFusedFixedStandardRead.receipt Q limit n phys V)->
   derives G(read M n phys d(pi U0 B0))->comparison G M n V L H U0 B0.
Lemma align G Y M n D V g L H U B da db ca i cb j U0 B0
 (my:derives G(conditions Y))(mm:derives G(conditions M))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(paid:comparison G M n V L H U0 B0):
 derives G(And(Eq U U0)(Eq B B0)).
Proof.
 destruct paid as [ha hb dom cod|Q phys limit d mq charge parent].
 - exact(match_components G Y M n D g L H U B da db ca i cb j U0 B0 ha hb my mm signed dom cod).
 - exact(match_classifier G Q M n phys V U B U0 B0 limit d mq mm product charge parent).
Qed.

Local Abbreviation rule M n D f z T o:=(ArithmeticNormalizedApplicationOrigin.parts M n D f z T
 (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)(o 8)).
Lemma registered_rule G X n D fn z T o (source:derives G(orig X n D fn z T o)):
 derives G(rule(obs X)n D fn z T o).
Proof. exact(and_left _ _ _ (and_right _ _ _ source)). Qed.
Lemma stored_argument G M n D fn z T o (parent:derives G(rule M n D fn z T o)):
 derives G(read M n z(o 8)z).
Proof. field parent. Qed.

(** The registered parent already carries the maximum of its own two
    component grades. Its return induction pays at the observed grade. *)
Theorem at_registered G X Y N n D fn z T o V g L H U B da db ca i cb j
 (M:=obs X)(mm:derives G(conditions M))(my:derives G(conditions Y))(ym:derives G(inc Y M))
 (source:derives G(orig X n D fn z T o))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(against:comparison G M n V L H(o 0)(o 1))
 (old:derives G(prior M N(o 9))):derives G(And(Eq g(o 9))(prior M N g)).
Proof.
 pose(matched:=align G Y M n D V g L H U B da db ca i cb j(o 0)(o 1)my mm product signed against).
 pose(cc:=and_right _ _ _ (and_right _ _ _ signed)).
 assert(values:derives G(grades Y n D U B ca i cb j))by(do 2 (apply and_intro);field cc).
 pose(parent:=and_left _ _ _ source).
 assert(mark:derives G(grades M n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(field parent).
 pose(ranks:=ArithmeticRankedLookupInterfaces.compare G M n D U B(o 0)(o 1)ca i cb j(o 2)(o 3)(o 4)(o 5)mm
 (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ ym values)mark
 (ArithmeticBinaryConstructors.binary_equal G TPi _ _ _ _ (and_left _ _ _ matched)(and_right _ _ _ matched))).
 pose(di:=successor _ _ _ (and_left _ _ _ ranks));pose(dj:=and_right _ _ _ ranks).
 pose(actual:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ i)j g(original_model _ _ my)
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cc)))).
 pose(stamp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 assert(lo:derives G(Le g(o 9))).
 { eapply ArithmeticMaximumFunctionality.least;[exact actual|eapply left_equality;[apply symmetry;exact di|field stamp]|
    eapply left_equality;[apply symmetry;exact dj|field stamp]]. }
 apply and_intro;[apply ArithmeticMaximumFunctionality.antisymmetric;[exact lo|]|exact(ArithmeticPrefixRules.restrict _ _ _ _ old lo)].
 eapply ArithmeticMaximumFunctionality.least;[exact stamp|eapply left_equality;[exact di|field actual]|
    eapply left_equality;[exact dj|field actual]].
Qed.

Lemma normal_endpoint G K M n t h z (mk:derives G(conditions K))(mm:derives G(conditions M))
 (km:derives G(inc K M))(room:derives G(ArithmeticFusedSymbolicLambdaReturn.price K M))
 (rd:derives G(read K n t h z)):derives G(nf M n z).
Proof.
 eapply(ArithmeticReadbackNormalTransport.readback_normal G true);[field km| |exact(original_model _ _ mk)|
 exact(original_model _ _ mm)|exact(normal_model _ _ mk)|exact(normal_model _ _ mm)|exact rd].
 pose(B:=normal_bound K);pose(k:=ArithmeticTermTowerBounds.height(ArithmeticNormalCarrier.limit(Var 0))).
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ k ArithmeticNormalCarrier.limit_subst eq_refl G B B(reflexive _ _))|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone k 128);unfold k;vm_compute;repeat constructor|].
 eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(and_right _ _ _ room)].
Qed.

(** Work at the operand endpoint z of the parent row. Only the substitution
    of z into the normalized lambda body needs a new booking. The codomain
    substitution, the output sort and both numeral values belong to parent. *)
Theorem at_application G M P Y K N n D fn z T o y V c g A t
 L H U B da db ca i cb j x h result
 (mm:derives G(conditions M))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))
 (room:derives G(ArithmeticFusedSymbolicLambdaReturn.price K M))
 (endpoint:derives G(packet P n D y V c g))(shape:derives G(Eq y(lam A t)))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))
 (parent:derives G(rule M n D fn z T o))
 (matched:derives G(And(Eq U(o 0))(Eq B(o 1))))
 (argument:derives G(nf M n z))(body:derives G(row K n Zero z t x h result))(ih:derives G(prior M N g)):
 derives G(And(Eq A(o 0))(And(And(Eq i(o 3))(Eq j(o 5)))
 (And(Le(Succ(o 3))g)(And(lower M(slots n D z(o 0)(o 1)result T(o 2)(o 3)(o 4)(o 5))t x h(o 6)(o 7))
 (ty N n D result T))))).
Proof.
 pose(eu:=and_left _ _ _ matched);pose(eb:=and_right _ _ _ matched).
 pose(signed0:=at_observation G P Y M n D y V c g L H U B da db ca i cb j A t mm my pm ym endpoint product signed shape).
 pose(ann:=transitivity _ _ _ _ (and_left _ _ _ signed0)eu).
 pose(view:=and_right _ _ _ signed0);pose(formation:=and_right _ _ _ (and_right _ _ _ view)).
 pose(decl:=and_right _ _ _ formation).
 assert(exact_grades:derives G(grades M n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(do 2 (apply and_intro);field parent).
 pose(prices:=ArithmeticRankedLookupInterfaces.compare G M n D A B(o 0)(o 1)ca i cb j(o 2)(o 3)(o 4)(o 5)mm
   (and_left _ _ _ decl)exact_grades(ArithmeticBinaryConstructors.binary_equal G TPi _ _ _ _ ann eb)).
 assert(strict:derives G(Le(Succ(o 3))g))by(eapply left_equality;[apply successor;exact(and_left _ _ _ prices)|field view]).
 pose(ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D A D(o 0)(eq_reflexivity _ _)ann).
 pose(normal:=and_left _ _ _ formation).
 assert(prod_norm:derives G(nf M n(pi(o 0)(o 1)))).
 { eapply ArithmeticFactTransport.transport;[|exact normal];split;[apply eq_reflexivity|split;[apply ArithmeticBinaryConstructors.binary_equal;assumption|exact tt]]. }
 pose(children:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm prod_norm).
 pose(br:=ArithmeticDevelopedPhysicalOperandPredecessor.copy _ _ _ _ _ _ _ _ _ km body).
 pose(normal_result:=ArithmeticFusedSymbolicProductReturn.normal G K M n Zero z t x h result mk mm km room body).
 pose(s:=slots n D z(o 0)(o 1)result T(o 2)(o 3)(o 4)(o 5)).
 assert(entry:derives G(lower M s t x h(o 6)(o 7))).
 { unfold lower;do 9 (apply and_intro;[shelve|]);shelve. Unshelve.
   - apply and_intro;[field parent|exact argument].
   - apply and_intro;[field parent|exact(and_left _ _ _ children)].
   - apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ decl))].
     eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ decl))];eqs.
   - apply and_intro;[field parent|exact(and_right _ _ _ children)].
   - apply and_intro;field parent.
   - exact normal_result.
   - field parent.
   - field parent.
   - exact br.
   - apply and_intro;field parent. }
 apply and_intro;[exact ann|apply and_intro;[exact prices|apply and_intro;[exact strict|apply and_intro;[exact entry|]]]].
 exact(ArithmeticFusedReturnGradeInduction.lower G M N g s t x h(o 6)(o 7)ih strict entry).
Qed.

Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation path_head:=ArithmeticHeadPathProgram.fact.
Local Abbreviation carrier:=ArithmeticDevelopedEnclosingSuffix.carrier.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.

Lemma parts_ren Y n D g L H U B da db ca i cb j f:
 rename_formula f(parts Y n D g L H U B da db ca i cb j)=
 parts(rename_parameters f Y)(rn f n)(rn f D)(rn f g)(rn f L)(rn f H)(rn f U)(rn f B)
 (rn f da)(rn f db)(rn f ca)(rn f i)(rn f cb)(rn f j).
Proof. unfold parts;cbn[rename_formula];rewrite !ArithmeticTypedSourcePackets.read_rename,
 ArithmeticTypedSourceProductTyping.components_rename;reflexivity. Qed.

Definition returned M N n D z T o ann body i j g raw h result:=
 And(Eq ann(o 0))(And(And(Eq i(o 3))(Eq j(o 5)))(And(Le(Succ(o 3))g)
 (And(lower M(slots n D z(o 0)(o 1)result T(o 2)(o 3)(o 4)(o 5))body raw h(o 6)(o 7))
 (ty N n D result T)))).

(** The new body booking may use its own checker and its own read of the
    actual swept sibling. Its replacement is identified by read functionality. *)
Definition payment G K M N n D sibling z T o ann body i j g:=forall z0 d raw h result,
 derives G(read K n sibling d z0)->derives G(row K n Zero z0 body raw h result)->
 derives G(returned M N n D z T o ann body i j g raw h result).

Lemma at_sibling G M P Y K N n D fn sibling z T o y V c g A t L H U B da db ca i cb j fee
 (mm:derives G(conditions M))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room:derives G(price K M))
 (endpoint:derives G(packet P n D y V c g))(shape:derives G(Eq y(lam A t)))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(parent:derives G(rule M n D fn z T o))
 (matched:derives G(And(Eq U(o 0))(Eq B(o 1))))
 (arg:derives G(read M n sibling fee z))(ih:derives G(prior M N g)):
 payment G K M N n D sibling z T o A t i j g.
Proof.
 intros z0 d raw h result sr booked.
 pose(eq:=ArithmeticDevelopedReadbackAgreement.agree G K M true n sibling d fee z0 z mk mm sr arg).
 assert(br:derives G(row K n Zero z t raw h result)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ booked)];eqs|exact(and_right _ _ _ booked)]. }
 pose(n0:=normal_endpoint G K M n sibling d z0 mk mm km room sr).
 assert(nz:derives G(nf M n z))by(eapply ArithmeticFactTransport.transport;[|exact n0];eqs).
 exact(at_application G M P Y K N n D fn z T o y V c g A t L H U B da db ca i cb j raw h result
 mm my mk pm ym km room endpoint shape product signed parent matched nz br ih).
Qed.

(** At a terminal of the counted conversion, use the enclosing stored
    constructor's function and sibling. The continuation receives both
    child scripts at their strict costs and a payment for the actual body. *)
Definition consume G M Q K N q v n D sibling siblingMark z T o y steps d H rawA rawB k i j g Z:=
 forall J f da db A t,mv G J f->
 derives J(path_head(carrier(rename_parameters f Q))(rn f H)(rn f n)
 (app(rn f(v 7))(rn f(v 11)))(Succ(rn f steps))(lam(rn f rawA)(rn f rawB)))->
 derives J(seen(rr f q)(rn f n)(rn f sibling)(rn f siblingMark)(rn f(v 8))(rn f(v 10)))->
 derives J(Eq(rn f y)(lam A t))->derives J(Eq(rn f k)(ArithmeticCapturedBinderRead.script true da db))->
 derives J(read(rename_parameters f Q)(rn f n)(rn f rawA)da A)->
 derives J(read(rename_parameters f Q)(Succ(rn f n))(rn f rawB)db t)->
 derives J(And(Le(Add(Succ(rn f steps))(Succ da))(rn f d))(Le(Add(Succ(rn f steps))(Succ db))(rn f d)))->
 payment J(rename_parameters f K)(rename_parameters f M)(rename_parameters f N)(rn f n)(rn f D)(rn f(v 8))
 (rn f z)(rn f T)(rr f o)A t(rn f i)(rn f j)(rn f g)->derives J(rename_formula f Z).

Theorem at_parent G M P Y Q K N q v n D child mark sibling siblingMark phys physMark whole wholeMark
 fn z T o y V c g L H U B da db ca i cb j fee H0 d s h steps rawA rawB k a Z
 (actual:place G q kept v n child mark sibling siblingMark phys physMark whole wholeMark)
 (path:walk G Q H0 n phys d s h y steps(lam rawA rawB)k a)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room:derives G(price K M))
 (endpoint:derives G(packet P n D y V c g))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(parent:derives G(rule M n D fn z T o))
 (against:comparison G M n V L H(o 0)(o 1))
 (arg:derives G(read M n(v 8)fee z))(ih:derives G(prior M N g))
 (go:consume G M Q K N q v n D sibling siblingMark z T o y steps d H0 rawA rawB k i j g Z):derives G Z.
Proof.
 pose(matched:=align G Y M n D V g L H U B da db ca i cb j(o 0)(o 1)my mm product signed against).
 destruct path as [all0 cost tail].
 pose(ef:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
 assert(head:derives G(path_head(carrier Q)H0 n(app(v 7)(v 11))(Succ steps)(lam rawA rawB))).
 { eapply ArithmeticFactTransport.transport;[|exact all0];eqs. }
 pose(sr:=ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
 pose(terminal:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tail))).
 eapply(ArithmeticCapturedBinderRead.observe G Q true n rawA rawB k y Z mq terminal).
 intros J f left right A t more shape layout ra rb.
 pose(both:=ArithmeticCapturedBinderRows.scripts J true(rn f k)left right layout).
 eapply(go J f left right A t more);[| |exact shape|exact layout|exact ra|exact rb| |].
 - pose proof(more _ head)as cc;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticDevelopedEnclosingSuffix.carrier_ren,
    !ArithmeticBinaryConstructors.binary_rename in cc;exact cc.
 - lift more sr ArithmeticLiftedPassFunctionality.seen_ren.
 - apply and_intro;eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact(and_left _ _ _ both)|exact(more _ cost)|
    apply ArithmeticAdditionOrder.right_monotone;exact(and_right _ _ _ both)|exact(more _ cost)].
 - eapply(at_sibling J(rename_parameters f M)(rename_parameters f P)(rename_parameters f Y)(rename_parameters f K)
   (rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f(v 8))(rn f z)(rn f T)(rr f o)(rn f y)(rn f V)(rn f c)(rn f g)A t
   (rn f L)(rn f H)(rn f U)(rn f B)(rn f da)(rn f db)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f fee)).
   + lift more mm conditions_rename.
   + lift more my conditions_rename.
   + lift more mk conditions_rename.
   + lift more pm ArithmeticTypedSourceTransfer.includes_rename.
   + lift more ym ArithmeticTypedSourceTransfer.includes_rename.
   + lift more km ArithmeticTypedSourceTransfer.includes_rename.
   + lift more room ArithmeticFusedSymbolicLambdaReturn.price_ren.
   + lift more endpoint ArithmeticSourceBinderOffsets.input_ren.
   + exact shape.
   + pose proof(more _ product)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
   + lift more signed parts_ren.
   + lift more parent ArithmeticNormalizedApplicationOrigin.parts_ren.
   + exact(more _ matched).
   + lift more arg ArithmeticTypedSourcePackets.read_rename.
   + lift more ih ArithmeticFusedReturnGradeInduction.prior_ren.
Qed.
(** If the receiving parent row is already registered on the swept sibling,
    use that row's self-read and its own signed operator grade. *)
Theorem at_registered_parent G X P Y Q K N q v n D child mark sibling siblingMark phys physMark whole wholeMark
 fn T o y V c g L H U B da db ca i cb j H0 d s h steps rawA rawB k a Z
 (M:=obs X)(actual:place G q kept v n child mark sibling siblingMark phys physMark whole wholeMark)
 (path:walk G Q H0 n phys d s h y steps(lam rawA rawB)k a)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room:derives G(price K M))
 (endpoint:derives G(packet P n D y V c g))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(parent:derives G(orig X n D fn(v 8)T o))
 (against:comparison G M n V L H(o 0)(o 1))(old:derives G(prior M N(o 9)))
 (go:consume G M Q K N q v n D sibling siblingMark(v 8)T o y steps d H0 rawA rawB k i j g Z):derives G Z.
Proof.
 pose(rule0:=registered_rule _ _ _ _ _ _ _ _ parent).
 pose(aligned:=at_registered G X Y N n D fn(v 8)T o V g L H U B da db ca i cb j mm my ym parent product signed against old).
 exact(at_parent G M P Y Q K N q v n D child mark sibling siblingMark phys physMark whole wholeMark
 fn(v 8)T o y V c g L H U B da db ca i cb j(o 8)H0 d s h steps rawA rawB k a Z actual path
 mm mq my mk pm ym km room endpoint product signed rule0 against(stored_argument _ _ _ _ _ _ _ _ rule0)
 (and_right _ _ _ aligned)go).
Qed.
(** When the stored right child is the original registered sibling, normality
    and scope come from the application typing itself. Its real sweep fixes
    the operand, so the receiving read is the parent's own certificate. *)
Lemma original_argument G X q n D fn z T o out label
 (ok:derives G(conditions(obs X)))(parent:derives G(orig X n D fn z T o))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(right:derives G(seen q n z(o 12)out label)):
 derives G(read(obs X)n out(o 8)z).
Proof.
 pose(r:=registered_rule G X n D fn z T o parent).
 pose(nz:=ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode n fn z ok(and_left _ _ _ (and_left _ _ _ parent))).
 assert(eq:derives G(Eq z out)).
 { eapply(ArithmeticDevelopedRootProductSquare.with_scopes G(obs X)_ ok);intros J f more scopes.
   pose proof(more _ valid)as table;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in table.
   eapply(ArithmeticDevelopedNormalArgument.swept J(rename_parameters f(obs X))(rr f q)(rn f n)(rn f z)(rn f(o 12))(rn f out)(rn f label)).
   - lift more ok conditions_rename.
   - exact(and_left _ _ _ table).
   - exact(and_left _ _ _ (and_right _ _ _ table)).
   - lift more right ArithmeticLiftedPassFunctionality.seen_ren.
   - apply(scopes n D z(o 0));field r.
   - lift more nz ArithmeticHereditaryNormalSyntax.normal_rename. }
 eapply ArithmeticFactTransport.transport;[|exact(stored_argument G(obs X)n D fn z T o r)];eqs.
Qed.

Theorem at_original_parent G X P Y Q K N q v n D child mark sibling phys physMark whole wholeMark
 fn T o y V c g L H U B da db ca i cb j H0 d s h steps rawA rawB k a Z
 (M:=obs X)(valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (actual:place G q kept v n child mark sibling(o 12)phys physMark whole wholeMark)
 (path:walk G Q H0 n phys d s h y steps(lam rawA rawB)k a)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room:derives G(price K M))
 (endpoint:derives G(packet P n D y V c g))(product:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D g L H U B da db ca i cb j))(parent:derives G(orig X n D fn sibling T o))
 (against:comparison G M n V L H(o 0)(o 1))(old:derives G(prior M N(o 9)))
 (go:consume G M Q K N q v n D sibling(o 12)sibling T o y steps d H0 rawA rawB k i j g Z):derives G Z.
Proof.
 pose(same:=original_argument G X q n D fn sibling T o(v 8)(v 10)mm parent valid
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 pose(aligned:=at_registered G X Y N n D fn sibling T o V g L H U B da db ca i cb j mm my ym parent product signed against old).
 exact(at_parent G M P Y Q K N q v n D child mark sibling(o 12)phys physMark whole wholeMark
 fn sibling T o y V c g L H U B da db ca i cb j(o 8)H0 d s h steps rawA rawB k a Z actual path
 mm mq my mk pm ym km room endpoint product signed (registered_rule _ _ _ _ _ _ _ _ parent) against same(and_right _ _ _ aligned)go).
Qed.
End ArithmeticDevelopedEnclosingPayment.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_observation.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_application.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_sibling.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_parent.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_registered.
Print Assumptions ArithmeticDevelopedEnclosingPayment.match_classifier.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_registered_parent.
Print Assumptions ArithmeticDevelopedEnclosingPayment.original_argument.
Print Assumptions ArithmeticDevelopedEnclosingPayment.at_original_parent.
