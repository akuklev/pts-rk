(** The variable bound by a returned product retains the read of its own
    declaration. Extract the original lookup's shift and reconstruct the
    literal lookup in the extended target context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets ArithmeticNormalizedFacts
 ArithmeticCapturedBinderRows ArithmeticFusedResidentProductBody ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedTerminalTopVariable
 ArithmeticFusedSpineVariableResult ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection ArithmeticSerializationBounds ArithmeticFusedDataEnvironment
 ArithmeticContextSerialization ArithmeticFusedSymbolicFreshLookup ArithmeticLookupConstructors ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves
 ArithmeticFusedSymbolicReachedSort ArithmeticVariableEndpointTyping ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticFusedCompactVariableOrigin ArithmeticSubstitutionVariableValues ArithmeticRigidReadback ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticPolynomialWorkerScope ArithmeticScopeSerialization
 ArithmeticFusedResidentOperandReads ArithmeticFusedSymbolicDeclarationExtension ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticSortedLookupExtension ArithmeticFusedPathDeclarationVariableChild
 ArithmeticGuardedReturnOccurrence ArithmeticFusedSymbolicVariableSource ArithmeticMaximumFunctionality ArithmeticDiscreteOrder.
Module ArithmeticFusedResidentBoundVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation raw M op args:=(fact(syntax_table M)(Succ(syntax_bound M))op args).
Local Abbreviation small:=ArithmeticFusedDataEnvironment.context_limit.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma context_code G M v n D (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))
 (dd:derives G(Le D(iterate 1200 v)))(valid:derives G(wf M n D)):derives G(raw M Code[D]).
Proof.
 pose(head:=ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticFusedTerminalTopVariable.heads_sub eq_refl
 G n D(iterate 1200 v)nn dd).
 assert(cap:derives G(Le(ArithmeticSerializationBounds.limit(small n D))(syntax_bound M))).
 {eapply transitive;[|eapply transitive;[exact head|rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);pose proof ArithmeticFusedTerminalTopVariable.fits;lia|exact(and_left _ _ _ paid)]]].
  unfold ArithmeticFusedTerminalTopVariable.heads;ArithmeticFusedZeroSelection.pick. }
 eapply(ArithmeticFusedSpineVariableResult.original G(small n D));intros J g m T mt;rewrite fact_rename.
 rewrite ArithmeticFusedDataEnvironment.context_limit_rename in mt.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose proof(m _ cap)as price;cbn[rename_formula]in price;rewrite ArithmeticSerializationBounds.limit_rename,ArithmeticFusedDataEnvironment.context_limit_rename in price.
 exact(ArithmeticContextSerialization.context_code J _ T _ _ (rn g n)(rn g D)mt(original_model _ _ cfg)price
 (ArithmeticFusedSpineVariableResult.compact_context J(rename_parameters g M)(rn g n)(rn g D)T cfg ltac:(unfold wf in valid;lift m valid ArithmeticNormalizedFacts.fact_rename)mt)).
Qed.

Theorem youngest G M v n D ann ar U x d L raised V z h H name b
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (valid:derives G(wf M n D))(extended:derives G(wf M(Succ n)(xt D L)))(sn:derives G(Le(Succ n)(iterate 1456 v)))
 (db:derives G(Le(xt D L)(iterate 1456 v)))(bb:derives G(Le(srt b)(iterate 1456 v)))(yy:derives G(Le H(iterate 1456 v)))
 (old:derives G(ty M(Succ(Succ n))(xt(xt D ann)U)V(srt b)))(shape:derives G(Eq V(var name)))(number:derives G(num M name Zero))
 (dom:derives G(row M n Zero ar U x d L))(cod:derives G(row M(Succ n)(Succ Zero)raised V z h H)):
 derives G(typed M(Succ n)(xt D L)H(srt b)).
Proof.
 pose(mr:=original_model _ _ mm).
 assert(vty:derives G(ty M(Succ(Succ n))(xt(xt D ann)U)(var name)(srt b)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(sh:=ArithmeticSelectedVariableClassifier.variable_shift G M(Succ n)(xt D ann)U name(srt b)mm number vty).
 pose(tag:=ArithmeticSelectedCodomainLeaves.sort_input G _ _ _ Zero U b mr sh).
 pose(fixed:=ArithmeticFusedSymbolicReachedSort.fixed G M n Zero ar U x d L b mm dom tag).
 pose(same:=transitivity _ _ _ _ tag fixed).
 assert(target:derives G(raw M Shift[Zero;L;srt b]))by(eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
 pose(pay:=ArithmeticFusedResidentProductBody.fee G M v 1456 paid ltac:(lia)).
 pose(lk:=ArithmeticLookupConstructors.zero G _ _ D L(srt b)mr(context_code _ _ _ _ _ mm paid nn dd valid)target
 (transitive _ _ _ _ (ArithmeticFusedSymbolicFreshLookup.lookup_price G(xt D L)Zero(srt b)(iterate 1456 v)db(zero _ _)bb)(and_left _ _ _ pay))).
 assert(sub:derives G(raw M Substitute[Succ Zero;raised;var name;z]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cod)];eqs).
 pose(raw0:=ArithmeticSubstitutionVariableValues.below_value G _ _ (Succ Zero)raised name Zero z mr number(reflexive _ _)sub).
 assert(rd:derives G(ArithmeticTypedSourcePackets.read M(Succ n)(var name)h H))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cod)];eqs).
 pose(out:=ArithmeticRigidReadback.leaf G true _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)rd).
 assert(nb:derives G(Le name(iterate 1456 v)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact out|exact yy]]).
 pose(value:=ArithmeticVariableEndpointTyping.at_code G M(Succ n)(xt D L)name Zero(srt b)_ mm extended number lk
 (ArithmeticSuccessorDeductions.successor_monotone G Zero n(zero _ _))(ArithmeticVariableEndpointTyping.room G(Succ n)(xt D L)name(srt b)(iterate 1456 v)sn db nb bb)
 (and_left _ _ _ pay)(and_right _ _ _ pay)).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ value)| |exact(and_right _ _ _ value)];eqs.
Qed.

Local Abbreviation cap:=ArithmeticPolynomialWorkerScope.capacity.
Local Abbreviation ser:=ArithmeticSerializationBounds.limit.
Definition code_cost w:=ser(cap w).
Lemma code_cost_sub w f:subst_term f(code_cost w)=code_cost(subst_term f w).
Proof. unfold code_cost;rewrite ArithmeticSerializationBounds.limit_subst,ArithmeticPolynomialWorkerScope.capacity_subst;reflexivity. Qed.
Lemma term_code G M v n t (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))
 (tt0:derives G(Le t(iterate 1200 v)))(normal:derives G(ArithmeticHereditaryNormalSyntax.normal M n t)):derives G(raw M Code[t]).
Proof.
 pose(L:=iterate 1200 v).
 assert(cost:derives G(Le(code_cost L)(syntax_bound M))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ code_cost_sub eq_refl G L L(reflexive _ _))|].
  unfold L;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);vm_compute;lia|exact(and_left _ _ _ paid)]. }
 eapply(ArithmeticFusedSpineVariableResult.original G(cap L));intros J g m R mr;rewrite fact_rename.
 rewrite ArithmeticPolynomialWorkerScope.capacity_rename in mr.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose proof(m _ cost)as price;unfold code_cost in price;cbn[rename_formula]in price;rewrite ArithmeticSerializationBounds.limit_rename,ArithmeticPolynomialWorkerScope.capacity_rename in price.
 eapply(ArithmeticScopeSerialization.scope_code J(cap(rn g L))R _ _ (rn g n)(rn g t)mr(original_model _ _ cfg)price).
 eapply(ArithmeticPolynomialWorkerScope.from_normal J(rename_parameters g M)(rn g L)_ R _ _ cfg mr(reflexive _ _));[exact(m _ nn)|exact(m _ tt0)|lift m normal ArithmeticHereditaryNormalSyntax.normal_rename].
Qed.

Lemma inherited G M v n D ann U L i b (mm:derives G(conditions M))(paid:derives G(fund v M))
 (nn:derives G(Le n(iterate 1200 v)))(ll:derives G(Le L(iterate 1200 v)))(norm:derives G(ArithmeticHereditaryNormalSyntax.normal M n L))
 (db:derives G(Le(xt D L)(iterate 1456 v)))(idx:derives G(Le(Succ i)(iterate 1456 v)))(bb:derives G(Le(srt b)(iterate 1456 v)))
 (lk:derives G(raw M Lookup[xt(xt D ann)U;Succ(Succ i);srt b])):derives G(raw M Lookup[xt D L;Succ i;srt b]).
Proof.
 pose(code:=term_code _ _ _ _ _ mm paid nn ll norm).
 pose(parent:=ArithmeticFusedResidentOperandReads.previous G M(xt D ann)U(Succ i)b mm lk).
 pose(base:=ArithmeticFusedResidentOperandReads.previous G M D ann i b mm parent).
 pose(pay:=ArithmeticFusedResidentProductBody.fee G M v 1456 paid ltac:(lia)).
 pose(head:=transitive _ _ _ _ (ArithmeticFusedSymbolicFreshLookup.lookup_price G(xt D L)(Succ i)(srt b)(iterate 1456 v)db idx bb)(and_left _ _ _ pay)).
 eapply(ArithmeticFusedSymbolicDeclarationExtension.previous G M(xt D ann)U(Succ i)(srt b)_ (original_model _ _ mm)lk).
 intros J g t m prior sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(tag:=ArithmeticSelectedCodomainLeaves.sort_input J _ _ _ Zero t(rn g b)(original_model _ _ cfg)sh).
 assert(copy:derives J(raw(rename_parameters g M)Shift[Zero;srt(rn g b);srt(rn g b)]))by(eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
 rewrite fact_rename;cbn[map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ base)as lower;rewrite fact_rename in lower;cbn[map]in lower;rewrite ArithmeticArgumentPruning.unary_rename in lower.
 pose proof(m _ head)as h;cbn[rename_formula]in h;rewrite ArithmeticCallSyntax.invoke_rename in h;cbn[map rename_term]in h;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h.
 exact(ArithmeticLookupConstructors.successor J _ _ (rn g D)(rn g L)(rn g i)(srt(rn g b))(srt(rn g b))(original_model _ _ cfg)ltac:(lift m code fact_rename)lower copy h).
Qed.

Local Ltac size1 m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Ltac sortbound m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in z;exact z.
Local Ltac ctxbound m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac child_wf m h:=let z:=fresh in pose proof(m _ h)as z;unfold wf in z;rewrite ArithmeticNormalizedFacts.fact_rename in z;cbn[map rename_term]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.

Lemma older G M v n D ann U L i b name H (mm:derives G(conditions M))(paid:derives G(fund v M))
 (nn:derives G(Le n(iterate 1200 v)))(ll:derives G(Le L(iterate 1200 v)))(norm:derives G(ArithmeticHereditaryNormalSyntax.normal M n L))
 (sn:derives G(Le(Succ n)(iterate 1456 v)))(db:derives G(Le(xt D L)(iterate 1456 v)))(bb:derives G(Le(srt b)(iterate 1456 v)))
 (yy:derives G(Le H(iterate 1456 v)))(ext:derives G(wf M(Succ n)(xt D L)))
 (lk:derives G(raw M Lookup[xt(xt D ann)U;Succ i;srt b]))(pos:derives G(Le(Succ Zero)i))(range:derives G(Le(Succ i)(Succ n)))
 (number:derives G(num M name i))(out:derives G(Eq(var name)H)):derives G(ty M(Succ n)(xt D L)H(srt b)).
Proof.
 eapply(ArithmeticSortedLookupExtension.split_index G i).
 - intros J g m eq0;apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply right_equality;[exact eq0|exact(m _ pos)]].
 - intros J g j m eq0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose(M1:=rename_parameters g M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
   pose(funds:=ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren):derives J(fund(rn g v)M1)).
   pose(next:=successor _ _ _ eq0).
   assert(rg0:derives J(Le(Succ(Succ j))(Succ(rn g n))))by(eapply left_equality;[exact next|exact(m _ range)]).
   assert(old:derives J(raw M1 Lookup[xt(xt(rn g D)(rn g ann))(rn g U);Succ(Succ j);srt(rn g b)])).
   {pose proof(m _ lk)as k;rewrite fact_rename in k;cbn[map rename_term]in k;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in k.
    eapply ArithmeticFactTransport.transport;[|exact k];eqs. }
   pose(fit:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ rg0)ltac:(size1 m sn)).
   pose(look:=inherited J M1(rn g v)(rn g n)(rn g D)(rn g ann)(rn g U)(rn g L)j(rn g b)cfg funds ltac:(size1 m nn)ltac:(size1 m ll)
   ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(ctxbound m db)fit ltac:(sortbound m bb)old).
   pose proof(m _ number)as nr;unfold num in nr;rewrite fact_rename in nr.
   pose proof(m _ out)as last;cbn[rename_formula]in last;rewrite ArithmeticArgumentPruning.unary_rename in last.
   assert(numeric:derives J(num M1(rn g name)(Succ j)))by(eapply ArithmeticFactTransport.transport;[|exact nr];eqs).
   exact(ArithmeticFusedPathDeclarationVariableChild.copy_at J M1 M1(iterate 1456(rn g v))(Succ(rn g n))(xt(rn g D)(rn g L))(rn g name)(Succ j)(srt(rn g b))(rn g H)
   cfg(ArithmeticGuardedReturnOccurrence.same_model _ _ cfg)(ArithmeticFusedResidentProductBody.fee _ _ _ 1456 funds ltac:(lia))
   ltac:(size1 m sn)ltac:(ctxbound m db)ltac:(sortbound m bb)ltac:(size1 m yy)ltac:(child_wf m ext) numeric rg0 look last).
Qed.

Theorem unselected G M v n D ann ar U x d L raised V z h H name b
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (ll:derives G(Le L(iterate 1200 v)))(norm:derives G(ArithmeticHereditaryNormalSyntax.normal M n L))
 (valid:derives G(wf M n D))(extended:derives G(wf M(Succ n)(xt D L)))(sn:derives G(Le(Succ n)(iterate 1456 v)))
 (db:derives G(Le(xt D L)(iterate 1456 v)))(bb:derives G(Le(srt b)(iterate 1456 v)))(yy:derives G(Le H(iterate 1456 v)))
 (old:derives G(ty M(Succ(Succ n))(xt(xt D ann)U)V(srt b)))(shape:derives G(Eq V(var name)))(other:derives G(Not(num M name(Succ Zero))))
 (dom:derives G(row M n Zero ar U x d L))(cod:derives G(row M(Succ n)(Succ Zero)raised V z h H)):
 derives G(ty M(Succ n)(xt D L)H(srt b)).
Proof.
 eapply(ArithmeticFusedSymbolicVariableSource.select G M(Succ n)(xt(xt D ann)U)(Succ Zero)raised V name(srt b)z h H _ mm old cod shape).
 intros J g mode i a m fields;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose(M1:=rename_parameters g M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(funds:=ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren):derives J(fund(rn g v)M1)).
 pose(rest:=and_right _ _ _ (and_right _ _ _ fields)). pose(tail:=and_right _ _ _ rest).
 destruct mode.
 - pose(ix:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ tail))(zero _ _)).
   assert(nr:derives J(num M1(rn g name)Zero))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ fields)];eqs).
   pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
   pose proof(m _ old)as src;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in src.
   exact(and_left _ _ _ (youngest J M1(rn g v)(rn g n)(rn g D)(rn g ann)(rn g ar)(rn g U)(rn g x)(rn g d)(rn g L)(rn g raised)(rn g V)(rn g z)(rn g h)(rn g H)(rn g name)(rn g b)
   cfg funds ltac:(size1 m nn)ltac:(size1 m dd)ltac:(unfold wf in valid;lift m valid ArithmeticNormalizedFacts.fact_rename)ltac:(child_wf m extended)ltac:(size1 m sn)
   ltac:(ctxbound m db)ltac:(sortbound m bb)ltac:(size1 m yy)src sh nr ltac:(lift m dom ArithmeticCapturedBinderRows.row_ren)ltac:(lift m cod ArithmeticCapturedBinderRows.row_ren))).
 - pose proof(m _ other)as neg;change (derives J(Not(rename_formula g(num M name(Succ Zero))))) in neg;unfold num in neg;rewrite fact_rename in neg.
   exact(false_elim _ _ (imp_elim _ _ _ neg(and_left _ _ _ fields))).
 - pose proof(and_left _ _ _ rest)as lk;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lk.
   exact(older J M1(rn g v)(rn g n)(rn g D)(rn g ann)(rn g U)(rn g L)i(rn g b)a(rn g H)cfg funds ltac:(size1 m nn)ltac:(size1 m ll)
   ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(size1 m sn)ltac:(ctxbound m db)ltac:(sortbound m bb)ltac:(size1 m yy)ltac:(child_wf m extended)
   lk(and_left _ _ _ (and_right _ _ _ tail))(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ (and_right _ _ _ fields)))(and_left _ _ _ tail)
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))).
Qed.
End ArithmeticFusedResidentBoundVariable.
Print Assumptions ArithmeticFusedResidentBoundVariable.youngest.
Print Assumptions ArithmeticFusedResidentBoundVariable.inherited.
Print Assumptions ArithmeticFusedResidentBoundVariable.unselected.
