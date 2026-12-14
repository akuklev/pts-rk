(** The actual typing context and depth fit the offset interpretation at
    every retained binder, including inside a hidden product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds ArithmeticFusedBinderLexicalScene ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticFixedOriginInterpretation ArithmeticAdditionCancellation ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds.
Module ArithmeticFusedBinderOffsetRoom.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation Oamt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Opaque iterate.
Theorem at_typing G Q K N F T R budget v r n k C D u t A
 (rs:ArithmeticFusedPathDeclarationProductRanks.resources G Q K N F T R budget v r)(place:derives G(ArithmeticFusedBinderLexicalScene.scene Q F v r n k C D u))
 (op:derives G(ty Q(Succ n)C t A)):derives G(And(Le k(Oamt F))(Le D(ArithmeticFixedOriginInterpretation.seed F))).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(size:=ArithmeticFusedPathDeclarationProductRanks.qsize rs).
 pose(alloc:=and_left _ _ _(and_right _ _ _(and_right _ _ _ rd))). pose(mf:=and_left _ _ _ alloc).
 pose(site:=and_left _ _ _ place). pose(age:=and_left _ _ _(and_right _ _ _ site)).
 pose(bound:=fun i=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[Succ n;C;t;A]i op).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _(bound 0)).
 pose(k0:=transitive _ _ _ _(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)nn).
 assert(nv:derives G(Le(normal_bound Q)budget))by field rd.
 assert(ok:derives G(Le k(Oamt F))).
 { eapply transitive;[exact k0|eapply transitive;[exact nv|eapply transitive;[apply(increasing 347)|eapply and_left;do 2 eapply and_right;exact alloc]]]. }
 assert(cb:derives G(Le C(ceil v)))by(eapply transitive;[exact(bound 1)|eapply transitive;[exact(and_right _ _ _ size)|apply increasing]]).
 pose(db:=ArithmeticFusedPathDeclarationProductWindow.tight G v C D(and_left _ _ _ site)cb).
 assert(seed:derives G(Le D(ArithmeticFixedOriginInterpretation.seed F))).
 { eapply transitive;[exact db|eapply transitive;[exact(ArithmeticFusedPathDeclarationProductRanks.credit rs)|]].
   eapply transitive;[apply(increasing 390)|eapply transitive;[exact(and_left _ _ _(and_right _ _ _ alloc))|]].
   eapply transitive;[exact(ArithmeticTypingOffsetModels.source_scope_bound G F mf)|apply ArithmeticAdditionCancellation.extend_right]. }
 exact(and_intro _ _ _ ok seed).
Qed.
End ArithmeticFusedBinderOffsetRoom.
Print Assumptions ArithmeticFusedBinderOffsetRoom.at_typing.
