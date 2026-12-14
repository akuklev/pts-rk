(** A selected domain from a direct firing can be used at every physical
    read of its raw operand. This also retypes variables inside a product
    body, where the read belongs to the component's own script. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCapturedBinderRows ArithmeticFusedResidentProjection
 ArithmeticFusedResidentStamp ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTermTowerBounds ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicDeclarationExtension
 ArithmeticFusedPathDeclarationVariableChild ArithmeticSelectedCodomainLeaves ArithmeticSelectedVariableClassifier ArithmeticNormalizedFacts
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticGuardedReturnOccurrence ArithmeticCapturedBetaEndpoint ArithmeticSourceStageSelection.
Module ArithmeticFusedResidentOperandReads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation get M C i B:=(fact(syntax_table M)(Succ(syntax_bound M))Lookup[C;i;B]).
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation room:=ArithmeticFusedPathDeclarationVariableChild.budget.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac cost m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Definition readings G M v n D ar ann:=forall J g c d y,mv G J g->derives J(Eq(rn g ann)(srt c))->
 derives J(read(rename_parameters g M)(rn g n)(rn g ar)d y)->derives J(Le d(iterate 2352(rn g v)))->derives J(Le y(iterate 652(rn g v)))->
 derives J(ty(rename_parameters g M)(rn g n)(rn g D)y(srt c)).

Lemma later G M v n D ar ann J g (m:mv G J g)(arg:readings G M v n D ar ann):
 readings J(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann).
Proof.
 intros H f c d y more eq0 rd start val.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd|-*.
 rewrite rename_term_comp in eq0,start,val.
 exact(arg H(fun i=>f(g i))c d y(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)eq0 rd start val).
Qed.

Theorem from_source G Q K F T R budget v r j n k C D u a U T0 ar ann body (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(ty Q(Succ n)C U T0))(old:derives G(obs Q M j(Succ n)C a U))(hit:derives G(Eq u(lam ann body)))
 (domain:derives G(raw K k u U ann))(argument:derives G(raw M k u a ar)):readings G M v n D ar ann.
Proof.
 intros J g c d y m eq0 rd sb yb.
 pose(Q1:=rename_parameters g Q). pose(K1:=rename_parameters g K).
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose proof(m _ hit)as head;cbn[rename_formula]in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
 assert(copy:derives J(raw K1(rn g k)(lam(rn g ann)(rn g body))(rn g U)(srt c))).
 {eapply ArithmeticFactTransport.transport;[|lift m domain fact_rename];eqs. }
 pose(orig:=ArithmeticFusedResidentProjection.sort_origin J Q1 K1(Succ(rn g n))(rn g C)(rn g U)(rn g T0)(rn g k)(rn g ann)(rn g body)c
 (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs1))(ArithmeticFusedPathDeclarationProductRanks.compact rs1)ltac:(lift m source ArithmeticTypedEnvironmentSyntax.typing_rename)copy).
 pose(label:=ArithmeticFusedResidentProjection.reclassify J Q1(rename_parameters g M)(rn g j)(Succ(rn g n))(rn g C)(rn g a)(rn g U)(srt c)
 ltac:(lift m old ArithmeticFusedPathDeclarationApplicationSource.observed_ren)orig).
 eapply(ArithmeticFusedResidentStamp.sorted_at J Q1 K1(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g a)c(rn g ar)d y rs1
 ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)).
 apply and_intro;[lift m loc ArithmeticFusedOperandScene.scene_ren|apply and_intro;[exact(m _ fit)|apply and_intro;[exact label|]]].
 apply and_intro;[apply and_intro;[lift m argument fact_rename|exact rd]|apply and_intro;assumption].
Qed.

Lemma previous G M D ann i c (mm:derives G(conditions M))(lk:derives G(get M(xt D ann)(Succ i)(srt c))):derives G(get M D i(srt c)).
Proof.
 eapply(ArithmeticFusedSymbolicDeclarationExtension.previous G M D ann i(srt c)_ (original_model _ _ mm)lk).
 intros J g B m parent shift;rewrite ArithmeticArgumentPruning.unary_rename in shift.
 pose(eq0:=ArithmeticSelectedCodomainLeaves.sort_input J _ _ _ Zero B(rn g c)(original_model _ _ ltac:(lift m mm conditions_rename))shift).
 rewrite fact_rename;cbn[map];rewrite ArithmeticArgumentPruning.unary_rename;eapply ArithmeticFactTransport.transport;[|exact parent];eqs.
Qed.

Theorem variable G M v n D ar ann t name c x d y
 (mm:derives G(conditions M))(pay:derives G(room M(iterate 1200 v)))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (cc:derives G(Le(srt c)(iterate 1200 v)))(wf0:derives G(wf M n D))(source:derives G(ty M(Succ n)(xt D ann)t(srt c)))
 (op:derives G(row M n Zero ar t x d y))(shape:derives G(Eq t(var name)))(script:derives G(Le d(iterate 2352 v)))(value:derives G(Le y(iterate 652 v)))
 (arg:readings G M v n D ar ann):derives G(ty M n D y(srt c)).
Proof.
 eapply(ArithmeticFusedSymbolicVariableSource.select G M n(xt D ann)Zero ar t name(srt c)x d y _ mm source op shape).
 intros J g mode i b m fields;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose(M1:=rename_parameters g M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(rest:=and_right _ _ _ (and_right _ _ _ fields)). pose(tail:=and_right _ _ _ rest).
 pose proof(and_left _ _ _ rest)as lk;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lk.
 destruct mode.
 - apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact(and_left _ _ _ tail)]].
 - pose(shift:=ArithmeticSelectedVariableClassifier.zero_shift J _ _ (rn g D)(rn g ann)(srt(rn g c))(original_model _ _ cfg)lk).
   exact(arg J g(rn g c)(rn g d)(rn g y)m(ArithmeticSelectedCodomainLeaves.sort_input J _ _ _ Zero(rn g ann)(rn g c)(original_model _ _ cfg)shift)
   (and_right _ _ _ tail)ltac:(cost m script)ltac:(cost m value)).
 - pose(target:=previous J M1(rn g D)(rn g ann)i(rn g c)cfg lk).
   pose proof(m _ cc)as cb;cbn[rename_formula]in cb;rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in cb.
   pose proof(m _ pay)as budget;rewrite ArithmeticFusedPathDeclarationVariableChild.budget_ren,iterate_rename in budget.
   exact(ArithmeticFusedPathDeclarationVariableChild.copy_at J M1 M1(iterate 1200(rn g v))(rn g n)(rn g D)b i(srt(rn g c))(rn g y)cfg
   (ArithmeticGuardedReturnOccurrence.same_model _ _ cfg)budget ltac:(cost m nn)ltac:(cost m dd)cb
   (transitive _ _ _ _ ltac:(cost m value)(height_monotone 652 1200 ltac:(lia)J(rn g v)))ltac:(unfold wf in wf0;lift m wf0 ArithmeticNormalizedFacts.fact_rename)
   (and_left _ _ _ tail)(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ (and_right _ _ _ fields)))target(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))).
Qed.
End ArithmeticFusedResidentOperandReads.
Print Assumptions ArithmeticFusedResidentOperandReads.from_source.
Print Assumptions ArithmeticFusedResidentOperandReads.variable.
