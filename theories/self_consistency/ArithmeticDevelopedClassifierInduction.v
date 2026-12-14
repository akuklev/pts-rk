(** Use a bounded property of all six classifier coordinates after the
    actual physical prefix has been found. The local case receives the
    five offset rows together with their shared cutoff and amount. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDevelopedClassifierOffsets ArithmeticFusedPathClosure ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorCode ArithmeticFusedSymbolicPathPrices
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedClassifierInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation val:=(ArithmeticFusedSymbolicVectorClock.value 6). Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6).
Local Abbreviation ceiling:=ArithmeticDevelopedClassifierOffsets.ceiling. Local Abbreviation path:=ArithmeticDevelopedClassifierOffsets.path.
Local Abbreviation offsets:=ArithmeticDevelopedClassifierOffsets.offsets.
Definition next (s:nat->term)(i:nat):=s(6+i).
Definition preserves G W O A env:=forall J f s,mv G J f->(forall i,i<14->derives J(Le(s i)(rn f W)))->
 derives J(offsets(rn f W)(rn f O)s)->derives J(val A(rr f env)s)->derives J(val A(rr f env)(next s)).
Lemma val_comp A env s f g:val A(rr g(rr f env))s=val A(rr(fun i=>g(f i))env)s.
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ext;[intros;apply rename_term_comp|reflexivity]. Qed.
Lemma ceiling_ren W f:rn f(ceiling W)=ceiling(rn f W).
Proof. apply ArithmeticDevelopedClassifierOffsets.vertex_ren. Qed.
Theorem travel G W O (start stop:nat->term) A env (small:bounded A)(route:derives G(path W O(code start)(code stop)))
 (initial:derives G(val A env start))(method:preserves G W O A env):derives G(val A env stop).
Proof.
 eapply(ArithmeticFusedSymbolicVectorCode.unpack G 6(ceiling W)A env stop);rewrite <-ArithmeticFusedSymbolicVectorCode.inst_pred.
 eapply ArithmeticFusedPathClosure.induction;[apply ArithmeticFusedSymbolicVectorCode.bounded_test;exact small|exact route| |].
 - rewrite ArithmeticFusedSymbolicVectorCode.inst_pred;eapply ArithmeticFusedSymbolicVectorCode.pack;[|exact initial].
   exact(ArithmeticFusedSymbolicPathPrices.slot G 6 _ start(and_left _ _ _ route)).
 - intros J f move U realizes;rewrite ArithmeticDevelopedClassifierOffsets.guard_ren,ArithmeticDevelopedClassifierOffsets.guard_inst.
   rewrite ArithmeticFusedSymbolicVectorCode.ren_pred,!ceiling_ren in realizes.
   apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
   set(g:=fun i=>14+i).
   match goal with |-derives (?H::?D::?C) _=>pose(L:=H::D::C);pose(mem:=here(D::C)H);pose(ed:=under _ H D(here C D));
   assert(ext:mv J L g)by(intros Z h;do 2 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact h)end.
   assert(fit:forall i,i<14->derives L(Le(Var i)(rn g(rn f W))))by(intros i lt;do 2 apply under;apply ArithmeticClauseAssignments.variable_bound;exact lt).
   pose proof(ext _ realizes)as table;rewrite ArithmeticFiniteSetActions.realizes_rename,ArithmeticFusedSymbolicVectorCode.ren_pred,!ceiling_ren in table.
   assert(before:derives L(Le(code Var)(ceiling(rn g(rn f W)))))by(apply ArithmeticDevelopedClassifierOffsets.room;apply fit;lia).
   assert(after:derives L(Le(code(next Var))(ceiling(rn g(rn f W)))))by(apply ArithmeticDevelopedClassifierOffsets.room;apply fit;lia).
   pose(cur:=ArithmeticFusedSymbolicVectorCode.get L 6 _ A _ _ _ Var table before mem).
   eapply(ArithmeticFusedSymbolicVectorCode.put L 6 _ A _ _ _ (next Var)table after(ArithmeticFusedSymbolicPathPrices.slot _ 6 _ (next Var)after)).
   rewrite val_comp in cur|-*;eapply(method L(fun i=>g(f i))Var(ArithmeticSourceStageSelection.compose _ _ _ _ _ move ext));[intros i hi;rewrite <-rename_term_comp;exact(fit i hi)| |exact cur].
   clearbody ed;change(derives L(offsets(rn g(rn f W))(rn g(rn f O))Var))in ed;rewrite !rename_term_comp in ed;exact ed.
Qed.
End ArithmeticDevelopedClassifierInduction.
Print Assumptions ArithmeticDevelopedClassifierInduction.travel.
