(** A bounded common checker carrying a Standard witness at a separately
    specified count, both endpoint scopes and the normality certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticReadbackCommonChain ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping
 ArithmeticFiniteSetActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCommonStandardChain ArithmeticStandardChainSyntax
 ArithmeticOriginalStepProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedCountedObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation co:=ArithmeticReadbackCommonChain.result.
Local Abbreviation om:=ArithmeticOriginalStepProgram.model. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition packet B n s d z:=ArithmeticBoundedQuantifierBlocks.exists_block 4(cap(Succ B))
 (And(cm(up 4 B)(Var 3)(Var 2)(Var 1)(Var 0))(co(up 4 B)(Var 3)(Var 2)(Var 0)(up 4 n)(up 4 s)(up 4 d)(up 4 z))).
Lemma packet_ren B n s d z f:rename_formula f(packet B n s d z)=packet(rn f B)(rn f n)(rn f s)(rn f d)(rn f z).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite ArithmeticStandardChainSyntax.common_rename,ArithmeticReadbackCommonChain.result_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition use G B n s d z X (p:derives G(packet B n s d z))
 (go:forall J f R N H S,mv G J f->derives J(cm(rn f B)R N H S)->derives J(co(rn f B)R N S(rn f n)(rn f s)(rn f d)(rn f z))->derives J(rename_formula f X)):derives G X.
Proof.
 unfold packet in p;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 4 _);[|exact p].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(cap(Succ B)) A);pose(row:=here K A)end.
 exact(go _ _ (Var 3)(Var 2)(Var 1)(Var 0)m(and_left _ _ _ row)(and_right _ _ _ row)).
Qed.
Theorem build G B n s d z
 (go:forall J f R N H S O,mv G J f->derives J(cm(rn f B)R N H S)->derives J(om(rn f B)R(Succ(rn f B))O)->
 derives J(co(rn f B)R N S(rn f n)(rn f s)(rn f d)(rn f z))):derives G(packet B n s d z).
Proof.
 unfold packet;eapply ArithmeticBoundedBlockMapping.map_block;[|exact(ArithmeticCommonStandardChain.construct G B)].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(cap(Succ B)) A);pose(row:=here K A);pose(J:=A::K)end.
 apply and_intro;[exact row|].
 eapply ex_elim;[exact(ArithmeticOriginalStepProgram.exists_model J(up 4 B)(Var 3)(Succ(up 4 B)))|].
 match goal with |-derives (?A::?K) _=>pose(h:=ArithmeticSourceModelWitnesses.under_binder J A);pose(om0:=and_right _ _ _ (here K A))end.
 pose(f:=fun i=>S(4+i)). pose(mh:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m h).
 unfold shift_formula;rewrite ArithmeticReadbackCommonChain.result_rename.
 pose proof(go _ f(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)mh)as at_chart.
 unfold f in at_chart;rewrite <-(ArithmeticEquality.rename_term_comp B S (fun i=>4+i)),<-(ArithmeticEquality.rename_term_comp n S (fun i=>4+i)),<-(ArithmeticEquality.rename_term_comp s S (fun i=>4+i)),<-(ArithmeticEquality.rename_term_comp d S (fun i=>4+i)),<-(ArithmeticEquality.rename_term_comp z S (fun i=>4+i)) in at_chart.
 apply at_chart;[pose proof(h _ row)as ch;rewrite ArithmeticStandardChainSyntax.common_rename in ch;exact ch|exact om0].
Qed.
End ArithmeticFusedCountedObserver.
Print Assumptions ArithmeticFusedCountedObserver.build.
