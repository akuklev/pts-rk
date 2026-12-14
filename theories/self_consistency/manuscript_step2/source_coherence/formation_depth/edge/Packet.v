(** Bounded output for the source scheduler. The raw tree and height row
    share the same existential proof digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationEdge Require Import ProductEdge.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticBoundedClauseSyntax
 ArithmeticClauseRenaming ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation U:=(unary TSort).
Definition value Q S V H d D x y h m p :=
 And(fact S(Succ Q)Tree[p;ej d D x y(U m)])(Depth.tree V H p h).
Definition pack Q S V H d D x y h:=exists_block 2 Q
 (value(up 2 Q)(up 2 S)(up 2 V)(up 2 H)(up 2 d)(up 2 D)(up 2 x)(up 2 y)(up 2 h)(Var 1)(Var 0)).
Lemma value_sub Q S V H d D x y h m p f:subst_formula f(value Q S V H d D x y h m p)=
 value(st f Q)(st f S)(st f V)(st f H)(st f d)(st f D)(st f x)(st f y)(st f h)(st f m)(st f p).
Proof. unfold value,Depth.tree,Depth.row;cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term].
 unfold ej;rewrite ArithmeticTypedVariable.unary_subst;repeat rewrite ArithmeticCallSyntax.pair_subst;
 rewrite ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma value_ren Q S V H d D x y h m p f:rename_formula f(value Q S V H d D x y h m p)=
 value(rn f Q)(rn f S)(rn f V)(rn f H)(rn f d)(rn f D)(rn f x)(rn f y)(rn f h)(rn f m)(rn f p).
Proof. unfold value,Depth.tree,Depth.row;cbn[rename_formula];rewrite !fact_rename;cbn[map rename_term].
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma pack_ren Q S V H d D x y h f:rename_formula f(pack Q S V H d D x y h)=
 pack(rn f Q)(rn f S)(rn f V)(rn f H)(rn f d)(rn f D)(rn f x)(rn f y)(rn f h).
Proof. unfold pack;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma emit G Q S V H d D x y h m p (credit:derives G(Le m Q))
 (edge:derives G(value Q S V H d D x y h m p)):derives G(pack Q S V H d D x y h).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>p|_=>m end)).
 - intros [|[|i]] bound;[exact(Workspace.field _ _ _ _ _ 0 (and_left _ _ _ edge))|exact credit|lia].
 - rewrite value_sub,!ArithmeticLocalAssignments.assign_up;exact edge.
Qed.
Print Assumptions emit.
