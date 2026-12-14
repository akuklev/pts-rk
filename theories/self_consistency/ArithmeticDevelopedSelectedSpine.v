(** At a non-neutral copied application, eliminate the entire signed spine
    down to a terminal application of the selected variable. The physical
    substitution cutoff can already be positive at the initial application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticRankedOccurrenceInduction ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedSpineSyntax ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineFoldSyntax
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedCopiedSpineGrade ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation sel:=ArithmeticFusedOccurrenceCopySpineTerminal.selected.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Definition result (A:formula)e u:=Or(inert(cap e)u)(subst_formula(env e)A).
Definition motive A (small:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ _ u _=>result A e u)_ _ _ _).
 - intros;apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticFiniteSetActions.substitution_bounded;exact small].
 - intros e z d n t l u a same;unfold result,cap;rewrite !same;f_equal;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;apply same.
 - intros;unfold result;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticFormulaActions.rename_subst_formula;reflexivity.
 - intros;unfold result;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticSubstitutionComposition.formula_comp;reflexivity.
Defined.
Definition terminal G A X e:=forall J g z Y,ext G J g->(forall i,z i=rn g(e i))->Y=rx g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(sel Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->derives J(rename_formula g A).
Lemma handlers G A HA X e (go:terminal G A X(wire e)):ArithmeticFusedOccurrenceCopySpineFold.methods G(motive A HA)X(wire e).
Proof.
 constructor.
 - intros J g z Y m eq ey f x T o uf ux bl br fr declaration which.
   destruct fr as [actual fn arg left right src joined].
   pose(fr:=ArithmeticFusedOccurrenceCopySpineFrame.Frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual fn arg left right src joined).
   eapply or_elim;[exact which|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)|].
     eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ left)].
   + match goal with |-derives (?H::?K) _=>pose(m1:=fun B(v:derives G B)=>under J H _ (m _ v));pose(fr1:=ArithmeticFusedOccurrenceCopySpineFold.weaken J H Y z f x T o uf ux bl br fr)end.
     assert(env0:forall i,env z i=Var(g i))by(intro i;unfold env;rewrite eq;change(rn g(env(wire e)i)=Var(g i));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity).
     rewrite(ArithmeticFormulaSubstitution.subst_formula_ext A _ _ env0),ArithmeticDomainSyntax.variables_substitution.
     exact(go _ g z Y m1 eq ey _ _ _ _ _ _ _ _ fr1(under _ _ _ declaration)(here _ _)).
 - intros J g z Y m eq ey f x T o uf ux bl br fr app0 prior.
   destruct fr as [actual fn arg left right src joined]. eapply or_elim;[exact prior|apply or_left|apply or_right,here].
   eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)|apply here].
Qed.
Theorem at_copy G A X e t T l u a (HA:bounded A)(check:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(tab:derives G(chart X(e 0)))
 (machine:derives G(cm(box e)))(head:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(signed:derives G(row X(e 0)(e 1)(e 2)t T l))
 (copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))(go:terminal G A X(wire e)):derives G A.
Proof.
 pose(result0:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(motive A HA)X(wire e)t T l u a check tab machine(handlers G A HA X e go)head signed copy).
 eapply or_elim;[exact result0|apply false_elim;eapply imp_elim;[apply under;exact active|apply here]|].
 pose(eq:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var (ArithmeticFusedSelectedQueryPolicy.own_variable e));rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq.
 exact(eq_rect _ (fun B=>derives (subst_formula(env(wire e))A::G)B)(here _ _) _ eq).
Qed.
End ArithmeticDevelopedSelectedSpine.
Print Assumptions ArithmeticDevelopedSelectedSpine.at_copy.
