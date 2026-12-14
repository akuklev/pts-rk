(** The product's codomain selects the surrounding lambda's operand.
    Recover its actual parent read and weaken that typed endpoint through
    the freshly typed product domain in the named destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds ArithmeticProjectedBinderWeakening ArithmeticFusedResidentPricedParent ArithmeticFusedResidentParentWeakening
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves ArithmeticSubstitutionVariableValues ArithmeticFactTransport
 ArithmeticFusedSymbolicDeclarationExtension ArithmeticSourceModelWitnesses ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticFusedResidentSelectedCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation one:=(Succ Zero).
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs). Local Abbreviation num M a b:=(raw M Natural[a;b]).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation ready K M V:=(ArithmeticProjectedBinderWeakening.available K M(syntax_bound K)V).
Local Ltac size1 m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma at_index G K n D ann U V name b raised z d H (cfg:derives G(conditions K))
 (old:derives G(ty K(Succ(Succ n))(xt(xt D ann)U)V(srt b)))(shape:derives G(Eq V(var name)))(number:derives G(num K name one))
 (obs:derives G(row K(Succ n)one raised V z d H)):derives G(And(Eq ann(srt b))(read K(Succ n)raised d H)).
Proof.
 assert(source:derives G(ty K(Succ(Succ n))(xt(xt D ann)U)(var name)(srt b)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(look:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ cfg number source)).
 assert(sub:derives G(raw K Substitute[one;raised;var name;z]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ obs)];eqs).
 pose(changed:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ (original_model _ _ cfg)number sub).
 apply and_intro;[|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ obs)];eqs].
 eapply(ArithmeticFusedSymbolicDeclarationExtension.previous G K(xt D ann)U Zero(srt b)_ (original_model _ _ cfg)look).
 intros J g t m previous shift;rewrite ArithmeticArgumentPruning.unary_rename in shift.
 pose(kr:=original_model _ _ ltac:(lift m cfg conditions_rename):derives J(model(syntax_bound(rename_parameters g K))(syntax_table(rename_parameters g K))(Succ(syntax_bound(rename_parameters g K))))).
 pose(et:=ArithmeticSelectedCodomainLeaves.sort_input _ _ _ _ _ _ _ kr shift).
 rewrite ArithmeticBinaryConstructors.binary_rename in previous.
 assert(lk:derives J(raw(rename_parameters g K)Lookup[xt(rn g D)(rn g ann);Zero;srt(rn g b)]))by(eapply ArithmeticFactTransport.transport;[|exact previous];eqs).
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 exact(ArithmeticSelectedCodomainLeaves.sort_input _ _ _ _ _ _ _ kr(ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ kr lk)).
Qed.

Theorem selected G K M Vmax v n D ann ar U V L a ai b bi name raised z d H
 (mm:derives G(conditions K))(pay:derives G(fund v K))(room:derives G(ready K M Vmax))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(bb:derives G(Le b(iterate 1200 v)))(uu:derives G(Le ar(iterate 2352 v)))
 (ds:derives G(Le d(iterate 2352 v)))(hh:derives G(Le H(iterate 652 v)))(raised0:derives G(raw K Shift[Zero;ar;raised]))
 (decl:derives G(typed K n D L(srt a)))(na:derives G(num K a ai))(nb:derives G(num K b bi))
 (old:derives G(ty K(Succ(Succ n))(xt(xt D ann)U)V(srt b)))(shape:derives G(Eq V(var name)))(number:derives G(num K name one))
 (obs:derives G(row K(Succ n)one raised V z d H))
 (arg:forall J g c e y,mv G J g->derives J(Eq(rn g ann)(srt c))->derives J(read(rename_parameters g K)(rn g n)(rn g ar)e y)->
 derives J(Le e(iterate 2352(rn g v)))->derives J(Le y(iterate 652(rn g v)))->derives J(ty(rename_parameters g K)(rn g n)(rn g D)y(srt c))):
 derives G(typed M(Succ n)(xt D L)H(srt b)).
Proof.
 pose(pair:=at_index _ _ _ _ _ _ _ _ _ _ _ _ _ mm old shape number obs).
 eapply(ArithmeticFusedResidentPricedParent.typed_parent G K K(syntax_bound K)(syntax_table K)v n D ar raised d H b _ mm mm(original_model _ _ mm)pay raised0
 (and_right _ _ _ pair)(transitive _ _ _ _ nn(height_monotone 1200 2352 ltac:(lia)G v))uu ds hh).
 - intros J g e y m rd es ys. pose proof(m _ (and_left _ _ _ pair))as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticArgumentPruning.unary_rename in eq0.
   exact(arg J g(rn g b)e y m eq0 rd es ys).
 - intros J g y m Q shift value normal. rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose proof(m _ decl)as domain;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in domain.
   pose proof(m _ room)as cap;rewrite ArithmeticProjectedBinderWeakening.available_ren in cap.
   pose proof(m _ pay)as money;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in money.
   eapply(ArithmeticFusedResidentParentWeakening.in_context J Q(rename_parameters g M)(rn g Vmax)(iterate 1200(rn g v))(rn g n)(rn g D)y(rn g b)(rn g bi)(rn g L)(rn g a)(rn g ai)(rn g H)cap);
   [|size1 m nn|size1 m dd|size1 m bb|exact(and_intro _ _ _ value normal)|lift m nb fact_rename|exact domain|lift m na fact_rename|exact shift].
   rewrite <-iterate_add;pose(small:=height_monotone (256+1200)3413 ltac:(lia)J(rn g v)).
   apply and_intro;[exact(transitive _ _ _ _ small(and_left _ _ _ money))|exact(transitive _ _ _ _ small(and_right _ _ _ money))].
Qed.
End ArithmeticFusedResidentSelectedCodomain.
Print Assumptions ArithmeticFusedResidentSelectedCodomain.selected.
