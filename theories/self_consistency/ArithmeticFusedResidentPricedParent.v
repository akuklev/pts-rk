(** Return the physical script price and endpoint price together in the
    named destination. The old normal term is bounded by its actual shift,
    so weakening the observed value costs no extra row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticFusedResidentPhysicalDeletion ArithmeticFusedResidentCodeOrder ArithmeticFusedPaidReadReturn ArithmeticShiftHeadRecovery ArithmeticScopePolynomialRecovery
 ArithmeticFusedZeroBinderPrice ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticFusedCalleeReadNormal.
Module ArithmeticFusedResidentPricedParent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation vf v M:=(And(Le(iterate 3413 v)(syntax_bound M))(Le(iterate 3413 v)(normal_bound M))).
Local Abbreviation sh W R k t x:=(fact R(Succ W)Shift[k;t;x]). Local Abbreviation mod W R:=(model W R(Succ W)).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation srt:=(unary TSort). Local Abbreviation cap:=ArithmeticScopePolynomialRecovery.capacity.
Local Ltac cost m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.
Definition price X:=cap(invoke Shift[X;X;X]).
Lemma price_sub X f:subst_term f(price X)=price(subst_term f X).
Proof. unfold price;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma shift_back G W R M X k t u (mr:derives G(mod W R))(mm:derives G(conditions M))
 (pay:derives G(Le(iterate 164 X)(syntax_bound M)))(kk:derives G(Le k X))(uu:derives G(Le u X))(sh0:derives G(sh W R k t u)):
 derives G(And(Le t u)(sh(syntax_bound M)(syntax_table M)k t u)).
Proof.
 pose(ord0:=ArithmeticFusedResidentCodeOrder.shift _ _ _ _ _ _ mr sh0).
 apply and_intro;[exact ord0|]. eapply(ArithmeticShiftHeadRecovery.recover G W R _ _ (invoke Shift[X;X;X]) _ _ _ mr(original_model _ _ mm));[|exact sh0|].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ price_sub eq_refl G X X(reflexive _ _))|].
   eapply transitive;[|exact pay];apply height_monotone;vm_compute;lia.
 - pose(tt0:=transitive _ _ _ _ ord0 uu). repeat first[apply reflexive|exact kk|exact tt0|exact uu|apply ArithmeticStructuralCallBounds.pair_monotone].
Qed.
Definition result G M n k t d H Z:=forall J g e y,mv G J g->let Q:=rename_parameters g M in
 derives J(Le e(rn g d))->derives J(Le y(rn g H))->derives J(sh(syntax_bound Q)(syntax_table Q)(rn g k)y(rn g H))->
 derives J(read Q(rn g n)(rn g t)e y)->derives J(rename_formula g Z).
Theorem from_read G P M W R X n k t raised d H Z (mp:derives G(conditions P))(mm:derives G(conditions M))(mr:derives G(mod W R))
 (fit:derives G(Le k n))(source:derives G(sh W R k t raised))(phy:derives G(read P(Succ n)raised d H))
 (nn:derives G(Le n X))(tt0:derives G(Le t X))(dd:derives G(Le d X))(hh:derives G(Le H X))
 (bs:derives G(Le(iterate 164 X)(syntax_bound M)))(bn:derives G(Le(iterate 164 X)(normal_bound M)))(go:result G M n k t d H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentPhysicalDeletion.from_read G P W R n k t raised d H Z mp mr fit source phy).
 intros J g K B T e y m cfg obs sh0 bound parent.
 pose(M1:=rename_parameters g M). pose(out:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(pay:=ltac:(cost m bs):derives J(Le(iterate 164(rn g X))(syntax_bound M1))).
 pose(back:=shift_back J B T M1(rn g X)(rn g k)y(rn g H)obs out pay(m _ (transitive _ _ _ _ fit nn))(m _ hh)sh0).
 apply(go J g e y m bound(and_left _ _ _ back)(and_right _ _ _ back)).
 exact(ArithmeticFusedPaidReadReturn.recover J K M1(rn g X)(rn g n)(rn g t)e y cfg out pay ltac:(cost m bn)(m _ nn)(m _ tt0)
 (transitive _ _ _ _ bound(m _ dd))(transitive _ _ _ _ (and_left _ _ _ back)(m _ hh))parent).
Qed.

Theorem typed_parent G P M W R v n D ar raised d H c Z (mp:derives G(conditions P))(mm:derives G(conditions M))(mr:derives G(mod W R))
 (fund:derives G(vf v M))(source:derives G(sh W R Zero ar raised))(phy:derives G(read P(Succ n)raised d H))
 (nn:derives G(Le n(iterate 2352 v)))(tt0:derives G(Le ar(iterate 2352 v)))(dd:derives G(Le d(iterate 2352 v)))(hh:derives G(Le H(iterate 652 v)))
 (operand:forall J g e y,mv G J g->derives J(read(rename_parameters g M)(rn g n)(rn g ar)e y)->
 derives J(Le e(iterate 2352(rn g v)))->derives J(Le y(iterate 652(rn g v)))->derives J(ty(rename_parameters g M)(rn g n)(rn g D)y(srt(rn g c))))
 (go:forall J g y,mv G J g->let Q:=rename_parameters g M in derives J(sh(syntax_bound Q)(syntax_table Q)Zero y(rn g H))->
 derives J(ty Q(rn g n)(rn g D)y(srt(rn g c)))->derives J(nf Q(rn g n)y)->derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(X:=iterate 2352 v). pose(hb:=transitive _ _ _ _ hh(height_monotone 652 2352 ltac:(lia)G v)).
 assert(top:derives G(Le(iterate 164 X)(iterate 3413 v)))by(unfold X;rewrite <-iterate_add;apply height_monotone;lia).
 eapply(from_read G P M W R X n Zero ar raised d H Z mp mm mr(zero _ _)source phy nn tt0 dd hb
 (transitive _ _ _ _ top(and_left _ _ _ fund))(transitive _ _ _ _ top(and_right _ _ _ fund))).
 intros J g e y m Q eb yb shift rd.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions Q)).
 pose(sm:=transitive _ _ _ _ yb ltac:(cost m hh):derives J(Le y(iterate 652(rn g v)))).
 apply(go J g y m shift(operand J g e y m rd(transitive _ _ _ _ eb ltac:(cost m dd))sm)).
 pose proof(m _ fund)as price0;cbn[rename_formula]in price0;rewrite iterate_rename in price0.
 eapply(ArithmeticFusedCalleeReadNormal.from_read J Q Q(iterate 2352(rn g v))(rn g n)(rn g ar)e y cfg cfg);[| |cost m nn|exact(transitive _ _ _ _ yb ltac:(cost m hb))|exact rd].
 all:rewrite <-iterate_add;eapply transitive with(t:=iterate 3413(rn g v));[apply height_monotone;lia|first[exact(and_left _ _ _ price0)|exact(and_right _ _ _ price0)]].
Qed.
End ArithmeticFusedResidentPricedParent.
Print Assumptions ArithmeticFusedResidentPricedParent.from_read.
Print Assumptions ArithmeticFusedResidentPricedParent.typed_parent.
