(** A portable bounded witness of a single raw weakening. The size of
    its checker is determined only by the three fields of the shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticShiftCancellation ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecovery ArithmeticFiniteSetActions
 ArithmeticHornModelSubstitution ArithmeticBoundedWorkerModelSyntax ArithmeticOriginalModelExistence ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticBoundedBlockMapping ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedCertifiedShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity. Local Abbreviation sc:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation raw W R k t u:=(fact R(Succ W)Shift[k;t;u]).
Definition size k t u:=sc(invoke Shift[k;t;u]).
Lemma size_ren k t u f:rn f(size k t u)=size(rn f k)(rn f t)(rn f u).
Proof. unfold size;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma size_sub k t u f:st f(size k t u)=size(st f k)(st f t)(st f u).
Proof. unfold size;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition joint W R k t u:=And(model W R(Succ W))(raw W R k t u).
Lemma joint_ren W R k t u f:rename_formula f(joint W R k t u)=joint(rn f W)(rn f R)(rn f k)(rn f t)(rn f u).
Proof. unfold joint;cbn[rename_formula];rewrite model_rename,fact_rename;reflexivity. Qed.
Lemma joint_sub W R k t u f:subst_formula f(joint W R k t u)=joint(st f W)(st f R)(st f k)(st f t)(st f u).
Proof. unfold joint;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst;reflexivity. Qed.
Definition witnessed k t u:=let W:=size k t u in ArithmeticBoundedQuantifierBlocks.exists_block 1(cap(Succ W))
 (joint(up 1 W)(Var 0)(up 1 k)(up 1 t)(up 1 u)).
Lemma bounded_witness k t u:bounded(witnessed k t u).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded]. Qed.
Lemma witness_ren k t u f:rename_formula f(witnessed k t u)=witnessed(rn f k)(rn f t)(rn f u).
Proof. unfold witnessed;rewrite ArithmeticBoundedClauseSyntax.block_rename,joint_ren,!ArithmeticBoundedClauseSyntax.up_rename,ArithmeticBoundedWorkerModelSyntax.capacity_rename;cbn[rename_term];rewrite size_ren;reflexivity. Qed.
Lemma witness_sub k t u f:subst_formula f(witnessed k t u)=witnessed(st f k)(st f t)(st f u).
Proof. unfold witnessed;rewrite ArithmeticGroundHornSyntax.block_subst,joint_sub,!ArithmeticGroundHornSyntax.lifted_up,ArithmeticBoundedWorkerModelSyntax.capacity_subst;cbn[subst_term];rewrite size_sub;reflexivity. Qed.
Theorem record G W R k t u(m:derives G(model W R(Succ W)))(row:derives G(raw W R k t u)):derives G(witnessed k t u).
Proof.
 pose(V:=size k t u);unfold witnessed;fold V.
 eapply(ArithmeticBoundedBlockMapping.map_block 1(cap(Succ V)));[|exact(ArithmeticOriginalModelExistence.exists_model G V(Succ V))].
 apply and_intro;[apply here|].
 match goal with |-derives (?P::?L) _=>pose(a:=ArithmeticSourceModelWitnesses.under_block 1 G(cap(Succ V))P);pose(f:=fun i=>1+i);pose(J:=P::L)end.
 pose proof(a _ m)as m0;rewrite model_rename in m0. pose proof(a _ row)as op;rewrite fact_rename in op.
 eapply(ArithmeticShiftHeadRecovery.recover J(rn f W)(rn f R)(up 1 V)(Var 0)(invoke Shift[up 1 k;up 1 t;up 1 u])(up 1 t)(up 1 k)(up 1 u));
 [exact m0|apply here|unfold V,up;rewrite size_ren;apply reflexive|exact op|apply reflexive].
Qed.
Definition open_witness G k t u A(h:derives G(witnessed k t u))
 (go:forall J f R,mv G J f->derives J(joint(size(rn f k)(rn f t)(rn f u))R(rn f k)(rn f t)(rn f u))->derives J(rename_formula f A)):derives G A.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact h].
 unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|].
 rewrite <-size_ren;apply here.
Qed.
Theorem cancel G k t h W R w u(link:derives G(witnessed k t h))(syntax:derives G(model W R(Succ W)))(row:derives G(fact R(Succ W)Substitute[k;w;h;u])):
 derives G(Eq u t).
Proof.
 eapply(open_witness G k t h _ link);intros J f A more src.
 pose proof(more _ syntax)as dest;rewrite model_rename in dest.
 pose proof(more _ row)as op;rewrite fact_rename in op.
 exact(ArithmeticShiftCancellation.cross_model J _ A(rn f W)(rn f R)(rn f k)(rn f w)(rn f t)(rn f h)(rn f u)(and_left _ _ _ src)dest(and_right _ _ _ src)op).
Qed.
End ArithmeticDevelopedCertifiedShift.
Print Assumptions ArithmeticDevelopedCertifiedShift.record.
