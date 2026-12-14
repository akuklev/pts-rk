(** The captured declaration records its original lookup, its typing,
    and the raw shift from its replacement classifier to that lookup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampNodes ArithmeticDevelopedCertifiedShift ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedDeclarationLink.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation shift:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation get P C k Y:=(fact(syntax_table P)(Succ(syntax_bound P))Lookup[C;k;Y]).
Local Abbreviation ex:=ArithmeticBoundedQuantifierBlocks.exists_block. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition data P n k C V Y g:=And(get P C k Y)(And(ty P(Succ n)C Y(srt g))(shift k V Y)).
Definition declared P n k C V:=ex 2(Add(syntax_bound P)(normal_bound P))(data(up_parameters 2 P)(up 2 n)(up 2 k)(up 2 C)(up 2 V)(Var 1)(Var 0)).
Lemma data_ren P n k C V Y g f:rename_formula f(data P n k C V Y g)=data(rename_parameters f P)(rn f n)(rn f k)(rn f C)(rn f V)(rn f Y)(rn f g).
Proof. unfold data;cbn[rename_formula];rewrite fact_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticDevelopedCertifiedShift.witness_ren;reflexivity. Qed.
Lemma data_sub P n k C V Y g f:subst_formula f(data P n k C V Y g)=data(subst_parameters f P)(st f n)(st f k)(st f C)(st f V)(st f Y)(st f g).
Proof. unfold data;cbn[subst_formula];rewrite fact_subst,ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticTypedVariable.unary_subst,ArithmeticDevelopedCertifiedShift.witness_sub;reflexivity. Qed.
Lemma declared_ren P n k C V f:rename_formula f(declared P n k C V)=declared(rename_parameters f P)(rn f n)(rn f k)(rn f C)(rn f V).
Proof. unfold declared;rewrite ArithmeticBoundedClauseSyntax.block_rename,data_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma declared_sub P n k C V f:subst_formula f(declared P n k C V)=declared(subst_parameters f P)(st f n)(st f k)(st f C)(st f V).
Proof. unfold declared;rewrite ArithmeticGroundHornSyntax.block_subst,data_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma declared_bounded P n k C V:bounded(declared P n k C V).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold data;repeat first[apply fact_bounded|apply ArithmeticDevelopedCertifiedShift.bounded_witness|apply bounded_and]. Qed.
Definition pack G P n k C V Y g(h:derives G(data P n k C V Y g)):derives G(declared P n k C V).
Proof.
 pose(typed:=and_left _ _ _ (and_right _ _ _ h)).
 pose(bound:=ArithmeticRankStampNodes.visible G P(Succ n)C Y(srt g)3 typed).
 pose(gy:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G (atom TSort) g)).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>if Nat.eqb i 0 then g else Y)).
 - intros [|[|i]] ok;try lia.
   + eapply transitive;[eapply transitive;[exact gy|exact bound]|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[exact(ArithmeticRankStampNodes.visible G P(Succ n)C Y(srt g)2 typed)|apply ArithmeticDigitBounds.extend_left].
 - rewrite data_sub,ArithmeticLocalAssignments.assign_up.
   change (map_parameters (subst_term ?f) ?K) with (subst_parameters f K);rewrite parameters_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Qed.
Definition open_link G P n k C V result(h:derives G(declared P n k C V))
 (go:forall J f Y g,mv G J f->derives J(data(rename_parameters f P)(rn f n)(rn f k)(rn f C)(rn f V)Y g)->derives J(rename_formula f result)):derives G result.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact h];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticDevelopedDeclarationLink.
Print Assumptions ArithmeticDevelopedDeclarationLink.pack.
