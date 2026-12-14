(** Reconstruct a read of the physical enclosing application from its children
    and a read after substituting the normalized sibling into the binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticBinaryConstructors ArithmeticDomainSyntax
 ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedFixedStandardRead
 ArithmeticFusedCopiedClassifierRead ArithmeticFusedPricedInterchange ArithmeticSourceApplicationPrefix ArithmeticSourceSubstitutionPrefixModels
 ArithmeticCommonStandardChain ArithmeticStandardChainSyntax ArithmeticSeededGreedyReadback ArithmeticDevelopedClassifierPrefix
 ArithmeticTypedSourcePackets ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticFiniteSetActions
 ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticReadbackScopes ArithmeticReadbackScopeBounds ArithmeticReadbackScopeSyntax
 ArithmeticModelCarrier ArithmeticTypedSourceTransfer ArithmeticAuxiliaryScope ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticFusedCalleeReceipt ArithmeticDevelopedSweptClassifier ArithmeticLiftedPassAgreementEffects ArithmeticAdditionOrder ArithmeticStandardBetaBounds ArithmeticScopeViews ArithmeticBetaPrefix ArithmeticWeakReadbackConstructors ArithmeticCapturedBinderRows ArithmeticFactTransport ArithmeticFusedPaidReadReturn
 ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedZeroHead ArithmeticCapturedBetaEndpoint
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticWorkerBodyParallelProgram.
Module ArithmeticDevelopedEnclosingReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation path:=ArithmeticSourceSubstitutionPrefixModels.path. Local Abbreviation site:=ArithmeticSourceApplicationPrefix.site.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation start:=ArithmeticSeededGreedyReadback.start. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation price v K:=(And(Le(it 2202 v)(syntax_bound K))(Le(it 2202 v)(normal_bound K))).
Local Ltac sum_bound:=unfold sum;ArithmeticFusedZeroSelection.pick.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition fits v n t redex total h y:=And(Le n v)(And(Le t v)(And(Le redex v)(And(Le total v)(And(Le h v)(Le y v))))).
Lemma fits_ren v n t r c h y f:rename_formula f(fits v n t r c h y)=fits(rn f v)(rn f n)(rn f t)(rn f r)(rn f c)(rn f h)(rn f y).
Proof. reflexivity. Qed.
Lemma price_ren v K f:rename_formula f(price v K)=price(rn f v)(rename_parameters f K).
Proof. cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Lemma after_path G Q K W R N H S0 v n t redex total h y (mq:derives G(conditions Q))(mk:derives G(conditions K))
 (chain:derives G(common W R N H S0))(prefix:derives G(path W R S0 n t redex total))(last:derives G(read Q n redex h y))
 (bound:derives G(fits v n t redex total h y))(room:derives G(price v K)):derives G(fee K(it 2202 v)n t y).
Proof.
 eapply(ArithmeticSourceApplicationPrefix.bounded G W S0 n t total redex _ (and_right _ _ _ prefix)).
 intros J f j more limit step;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose(p:=ArithmeticDevelopedClassifierPrefix.observers(rn f W)(rn f R)(rn f N)(rn f H)(rn f S0)).
 assert(run:derives J(start p(rn f n)(rn f t)j(rn f redex))).
 { apply and_intro;[exact(ltac:(lift more chain ArithmeticStandardChainSyntax.common_rename):derives J(common(rn f W)(rn f R)(rn f N)(rn f H)(rn f S0)))|].
   apply and_intro;[|exact step].
   pose proof(more _ (and_left _ _ _ prefix))as sc;rewrite fact_rename in sc;exact sc. }
 pose(size:=ltac:(lift more bound fits_ren):derives J(fits(rn f v)(rn f n)(rn f t)(rn f redex)(rn f total)(rn f h)(rn f y))).
 pose(cash:=ltac:(lift more room price_ren):derives J(price(rn f v)(rename_parameters f K))).
 eapply(ArithmeticFusedCopiedClassifierRead.append J(rename_parameters f Q)p(rn f v)(rn f n)(rn f t)j(rn f redex)(rn f h)(rn f y)(rn f total)_
   ltac:(lift more mq conditions_rename)run ltac:(lift more last ArithmeticTypedSourcePackets.read_rename)limit).
 - unfold ArithmeticFusedCopiedClassifierRead.bounds;repeat first[solve[eapply transitive;[field size|apply ArithmeticTermTowerBounds.increasing]]|apply and_intro].
 - apply(ArithmeticFusedPricedInterchange.fixed J(rename_parameters f K)(rn f v)(rn f n)(rn f t)(rn f y)ltac:(lift more mk conditions_rename));
   first[field cash|eapply transitive;[field size|apply ArithmeticTermTowerBounds.increasing]].
Qed.

Theorem from_children G P Q K v n fn d F a e z h y (mp:derives G(conditions P))(mq:derives G(conditions Q))(mk:derives G(conditions K))
 (left:derives G(read P n fn d F))(right:derives G(read P n a e z))(last:derives G(read Q n(app F z)h y))
 (size:derives G(fits v n(app fn a)(app F z)(Add d e)h y))(room:derives G(price v K)):derives G(fee K(it 2202 v)n(app fn a)y).
Proof.
 pose(W:=site P).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 4 _);[|exact(ArithmeticCommonStandardChain.construct G W)].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?V::?C) _=>pose(J:=V::C);pose(f:=fun i=>4+i);
   pose(more:=ArithmeticSourceModelWitnesses.under_block 4 G(ArithmeticFiniteSetActions.capacity(Succ W))V);pose(chart:=here C V)end.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 pose(P1:=rename_parameters f P).
 assert(cm:derives J(common(site P1)(Var 3)(Var 2)(Var 1)(Var 0)))by(unfold P1;rewrite <-ArithmeticSourceApplicationPrefix.site_ren;exact chart).
 pose(pre:=ArithmeticSourceApplicationPrefix.original J P1(rn f n)(rn f fn)(rn f d)(rn f F)(rn f a)(rn f e)(rn f z)
   (Var 3)(Var 2)(Var 1)(Var 0)ltac:(lift more mp conditions_rename)cm ltac:(lift more left ArithmeticTypedSourcePackets.read_rename)
   ltac:(lift more right ArithmeticTypedSourcePackets.read_rename)).
 pose proof(more _ last)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd.
 pose proof(more _ size)as lim;rewrite fits_ren,!ArithmeticBinaryConstructors.binary_rename in lim.
 exact(after_path J(rename_parameters f Q)(rename_parameters f K)(site P1)(Var 3)(Var 2)(Var 1)(Var 0)(rn f v)(rn f n)
  (app(rn f fn)(rn f a))(app(rn f F)(rn f z))(Add(rn f d)(rn f e))(rn f h)(rn f y)
  ltac:(lift more mq conditions_rename)ltac:(lift more mk conditions_rename)cm pre rd lim ltac:(lift more room price_ren)).
Qed.

Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Abbreviation marker:=ArithmeticBetaPrefix.marker.
Local Abbreviation code h:=(binary CConversion marker h).
Local Abbreviation sr:=ArithmeticReadbackScopeBounds.limit.
Definition expansion P Q n A b z raw h y:=sum
 [syntax_bound Q;normal_bound Q;sr(syntax_bound P)(normal_bound P);sr(syntax_bound Q)(normal_bound Q);
 nq ArithmeticNormalizedProgram.AShape[atom TSort];nq ArithmeticNormalizedProgram.NShape[ArithmeticBetaPrefix.filler];
 nq ArithmeticNormalizedProgram.WeakTarget[n;app(lam A b)z;marker;raw];nq ArithmeticNormalizedProgram.ReadN[n;app(lam A b)z;code h;y]].
Lemma expansion_ren P Q n A b z raw h y f:rn f(expansion P Q n A b z raw h y)=
 expansion(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f A)(rn f b)(rn f z)(rn f raw)(rn f h)(rn f y).
Proof. unfold expansion,sum,nq;cbn[fold_right rename_term];rewrite !ArithmeticReadbackScopeBounds.limit_rename,
 !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.

(** The two child reads supply the literal scopes of the annotation, body
    and sibling. Read the beta using its actual raw substitution witness. *)
Theorem at_redex G P Q S0 n fn d A b a e z raw h y
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(ms:derives G(conditions S0))
 (left:derives G(read P n fn d(lam A b)))(right:derives G(read P n a e z))(paid:derives G(row Q n Zero z b raw h y))
 (small:derives G(Le(expansion P Q n A b z raw h y)(syntax_bound S0)))(wide:derives G(Le(expansion P Q n A b z raw h y)(normal_bound S0))):
 derives G(read S0 n(app(lam A b)z)(code h)y).
Proof.
 pose(B:=syntax_bound S0);pose(V:=normal_bound S0).
 assert(incl:derives G(ArithmeticTypedSourceTransfer.includes Q S0)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ ms)|apply and_intro]];
   eapply transitive;[|exact small| |exact wide];unfold expansion;ArithmeticFusedZeroSelection.pick. }
 assert(scoped:forall O depth t k u (out:bool),derives G(conditions O)->derives G(Le(sr(syntax_bound O)(normal_bound O))B)->
    derives G(read O depth t k u)->derives G(fact(syntax_table S0)(Succ B)Scope[depth;if out then u else t])).
 { intros O depth t k u out mo cap rd;
   exact(ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead out (normal_bound O)(syntax_bound O)B(syntax_table O)(normal_table O)(syntax_table S0)
    depth t k u cap(original_model _ _ mo)(original_model _ _ ms)(normal_model _ _ mo)rd). }
 assert(sp:derives G(Le(sr(syntax_bound P)(normal_bound P))B))by(eapply transitive;[|exact small];unfold expansion;ArithmeticFusedZeroSelection.pick).
 assert(sq:derives G(Le(sr(syntax_bound Q)(normal_bound Q))B))by(eapply transitive;[|exact small];unfold expansion;ArithmeticFusedZeroSelection.pick).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode B(syntax_table S0)n A b(original_model _ _ ms)
   (scoped P n fn d(lam A b)true mp sp left)).
 pose(sub:=ArithmeticTypedSourceTransfer.numeric G Q S0 Substitute [Zero;z;b;raw]incl(and_left _ _ _ paid)).
 pose(rd:=and_right _ _ _ paid).
 pose(wk:=ArithmeticBetaPrefix.weak G V(syntax_table S0)(Succ B)(normal_table S0)n A b z raw(normal_model _ _ ms)
   ltac:(eapply transitive;[|exact wide];unfold expansion;ArithmeticFusedZeroSelection.pick)
   ltac:(eapply transitive;[|exact wide];unfold expansion;ArithmeticFusedZeroSelection.pick)
   (and_left _ _ _ kids)(and_right _ _ _ kids)(scoped P n a e z true mp sp right)sub(scoped Q n raw h y false mq sq rd)
   ltac:(eapply transitive;[|exact wide];unfold expansion;ArithmeticFusedZeroSelection.pick)).
 eapply(ArithmeticWeakReadbackConstructors.expand G V(syntax_table S0)(Succ B)(normal_table S0)n(app(lam A b)z)marker h y raw(normal_model _ _ ms)wk
  (ArithmeticTypedSourceTransfer.auxiliary G Q S0 ArithmeticNormalizedProgram.ReadN[n;raw;h;y]incl rd)).
 eapply transitive;[|exact wide];unfold expansion;ArithmeticFusedZeroSelection.pick.
Qed.

(** Allocate the checker for the single beta locally. The named destination
    is priced by terms and scripts in the two source rows. *)
Theorem at_beta G P Q K v n fn d A b a e z raw h y
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mk:derives G(conditions K))
 (left:derives G(read P n fn d(lam A b)))(right:derives G(read P n a e z))(paid:derives G(row Q n Zero z b raw h y))
 (size:derives G(fits v n(app fn a)(app(lam A b)z)(Add d e)(code h)y))(room:derives G(price v K)):
 derives G(fee K(it 2202 v)n(app fn a)y).
Proof.
 pose(E:=expansion P Q n A b z raw h y).
 eapply(ArithmeticSourceModelWitnesses.with_model G E);intros J f R N W T more _ _ _ _ ms.
 pose(S0:=ArithmeticTypedModelSyntax.instance(rn f E)R N W T);pose(P1:=rename_parameters f P);pose(Q1:=rename_parameters f Q).
 pose(mp1:=ltac:(lift more mp conditions_rename):derives J(conditions P1)).
 pose(mq1:=ltac:(lift more mq conditions_rename):derives J(conditions Q1)).
 pose proof(more _ left)as df;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in df.
 pose(dx:=ltac:(lift more right ArithmeticTypedSourcePackets.read_rename):derives J(read P1(rn f n)(rn f a)(rn f e)(rn f z))).
 pose(rx:=at_redex J P1 Q1 S0(rn f n)(rn f fn)(rn f d)(rn f A)(rn f b)(rn f a)(rn f e)(rn f z)(rn f raw)(rn f h)(rn f y)
  mp1 mq1 ms df dx ltac:(lift more paid ArithmeticCapturedBinderRows.row_ren)
  ltac:(unfold P1,Q1;rewrite <-expansion_ren;apply ArithmeticTypedModelSyntax.syntax_cover)
  ltac:(unfold P1,Q1;rewrite <-expansion_ren;apply ArithmeticTypedModelSyntax.normal_cover)).
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ size)as lim;rewrite fits_ren,!ArithmeticBinaryConstructors.binary_rename in lim.
 exact(from_children J P1 S0(rename_parameters f K)(rn f v)(rn f n)(rn f fn)(rn f d)(lam(rn f A)(rn f b))(rn f a)(rn f e)(rn f z)(code(rn f h))(rn f y)
  mp1 ms ltac:(lift more mk conditions_rename)df dx rx lim ltac:(lift more room price_ren)).
Qed.

(** The physical operator and the stored sibling can be read in independent
    observers. Only the two child judgments enter the temporary common one. *)
Theorem at_operands G F M Q K v n fn d A b a e z raw h y
 (mf:derives G(conditions F))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mk:derives G(conditions K))
 (left:derives G(read F n fn d(lam A b)))(right:derives G(read M n a e z))(paid:derives G(row Q n Zero z b raw h y))
 (size:derives G(fits v n(app fn a)(app(lam A b)z)(Add d e)(code h)y))(room:derives G(price v K)):
 derives G(fee K(it 2202 v)n(app fn a)y).
Proof.
 eapply(ArithmeticDevelopedSweptClassifier.together G F M _ (ArithmeticTypedSourceTransfer.joint _ _ mf)mm);intros J f P more mp fp qp.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ left)as l;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in l.
 pose proof(more _ right)as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
 pose proof(more _ size)as lim;rewrite fits_ren,!ArithmeticBinaryConstructors.binary_rename in lim.
 exact(at_beta J P(rename_parameters f Q)(rename_parameters f K)(rn f v)(rn f n)(rn f fn)(rn f d)(rn f A)(rn f b)(rn f a)(rn f e)(rn f z)(rn f raw)(rn f h)(rn f y)
  mp ltac:(lift more mq conditions_rename)ltac:(lift more mk conditions_rename)
  (ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f F)P ArithmeticNormalizedProgram.ReadN _ fp l)
  (ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f M)P ArithmeticNormalizedProgram.ReadN _ qp r)
  ltac:(lift more paid ArithmeticCapturedBinderRows.row_ren)lim ltac:(lift more room price_ren)).
Qed.

Definition budget n whole A b z operator_limit sibling_script body_limit y:=sum
 [n;whole;app(lam A b)z;Add operator_limit sibling_script;code body_limit;y].
Local Lemma budget_ren n w A b z l e s y f:rn f(budget n w A b z l e s y)=budget(rn f n)(rn f w)(rn f A)(rn f b)(rn f z)(rn f l)(rn f e)(rn f s)(rn f y).
Proof. unfold budget,sum;cbn[fold_right rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Lemma estimate G n fn a whole A b z d l e h s y
 (eq:derives G(Eq(app fn a)whole))(op:derives G(Le d l))(body:derives G(Le h s)):
 derives G(fits(budget n whole A b z l e s y)n(app fn a)(app(lam A b)z)(Add d e)(code h)y).
Proof.
 unfold fits;do 5(apply and_intro;[shelve|]);shelve. Unshelve.
 - unfold budget;ArithmeticFusedZeroSelection.pick.
 - eapply left_equality;[apply symmetry;exact eq|unfold budget;ArithmeticFusedZeroSelection.pick].
 - unfold budget;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact op|unfold budget;ArithmeticFusedZeroSelection.pick].
 - eapply transitive;[apply ArithmeticStandardBetaBounds.binary_monotone;[apply reflexive|exact body]|unfold budget;ArithmeticFusedZeroSelection.pick].
 - unfold budget;ArithmeticFusedZeroSelection.pick.
Qed.

Local Lemma close G P limit n t d y (bound:derives G(Le d limit))(rd:derives G(read P n t d y)):derives G(fee P limit n t y).
Proof.
 unfold fee;eapply(ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>d));[intros;exact bound|].
 rewrite ArithmeticTypedSourcePackets.read_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact rd.
Qed.

Theorem at_booked G F M Q K n fn d A b a e z l s y whole (v:=budget n whole A b z l e s y)
 (mf:derives G(conditions F))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mk:derives G(conditions K))
 (left:derives G(read F n fn d(lam A b)))(right:derives G(read M n a e z))(limit:derives G(Le d l))(eq:derives G(Eq(app fn a)whole))
 (paid:derives G(ArithmeticFusedCalleeReceipt.priced Q s n z b y))(room:derives G(price v K)):
 derives G(fee K(it 2202 v)n whole y).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G Q s n z b y _ paid);intros J f raw h more _ bh row0.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(more _ eq)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 pose proof(more _ left)as df;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in df.
 pose(size:=estimate J(rn f n)(rn f fn)(rn f a)(rn f whole)(rn f A)(rn f b)(rn f z)(rn f d)(rn f l)(rn f e)h(rn f s)(rn f y)ew(more _ limit)bh).
 unfold v;rewrite budget_ren.
 pose proof(more _ room)as cash;rewrite price_ren in cash;unfold v in cash;rewrite budget_ren in cash.
 pose(received:=at_operands J(rename_parameters f F)(rename_parameters f M)(rename_parameters f Q)(rename_parameters f K)_
 (rn f n)(rn f fn)(rn f d)(rn f A)(rn f b)(rn f a)(rn f e)(rn f z)raw h(rn f y)
 ltac:(lift more mf conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mk conditions_rename)
 df ltac:(lift more right ArithmeticTypedSourcePackets.read_rename)row0 size cash).
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge J _ _ _ _ _ _ received).
 intros L g k next cap rd;rewrite ArithmeticFusedFixedStandardRead.receipt_ren.
 eapply close;[exact cap|].
 pose proof(next _ ew)as ew1;cbn[rename_formula]in ew1.
 eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.

(** The previous operator charge and a substitution booking pay the first
    stored application of the suffix. The registered outer row supplies its
    actual sibling script. The constructor identifies the stored parent output. *)
Theorem at_stored G X F Q K q v n D fn child mark z phys mark1 whole mark2 T o endpoint A b l s y
 (M:=obs X)(cap:=budget n whole A b z l(o 8)s y)
 (mf:derives G(conditions F))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mk:derives G(conditions K))
 (parent:derives G(orig X n D fn z T o))(valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:place G q kept v n child mark z(o 12)phys mark1 whole mark2)
 (op:derives G(fee F l n phys endpoint))(head:derives G(Eq endpoint(lam A b)))
 (paid:derives G(ArithmeticFusedCalleeReceipt.priced Q s n z b y))(room:derives G(price cap K)):
 derives G(fee K(it 2202 cap)n whole y).
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z T o(v 8)(v 10)mm parent valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(eq:derives G(Eq(app phys(v 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G F l n phys endpoint _ op).
 intros J f d more bound0 rd;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 assert(df:derives J(read(rename_parameters f F)(rn f n)(rn f phys)d(lam(rn f A)(rn f b))))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 pose proof(more _ eq)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 unfold cap;rewrite budget_ren.
 eapply(at_booked J(rename_parameters f F)(rename_parameters f M)(rename_parameters f Q)(rename_parameters f K)
 (rn f n)(rn f phys)d(rn f A)(rn f b)(rn f(v 8))(rn f(o 8))(rn f z)(rn f l)(rn f s)(rn f y)(rn f whole));
 [lift more mf conditions_rename|lift more mm conditions_rename|lift more mq conditions_rename|lift more mk conditions_rename|
 exact df|lift more arg ArithmeticTypedSourcePackets.read_rename|exact bound0|exact ew|lift more paid ArithmeticFusedCalleeReceipt.priced_ren|].
 pose proof(more _ room)as cash;rewrite price_ren in cash;unfold cap in cash;rewrite budget_ren in cash;exact cash.
Qed.
End ArithmeticDevelopedEnclosingReplay.
Print Assumptions ArithmeticDevelopedEnclosingReplay.after_path.
Print Assumptions ArithmeticDevelopedEnclosingReplay.from_children.
Print Assumptions ArithmeticDevelopedEnclosingReplay.at_redex.
Print Assumptions ArithmeticDevelopedEnclosingReplay.at_beta.
Print Assumptions ArithmeticDevelopedEnclosingReplay.at_operands.
Print Assumptions ArithmeticDevelopedEnclosingReplay.at_booked.
Print Assumptions ArithmeticDevelopedEnclosingReplay.at_stored.
