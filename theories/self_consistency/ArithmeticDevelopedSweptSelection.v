(** A sweep at the copied root determines a concrete sweep at the first
    selected application, through any number of enclosing call frames. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedSelectedSpine ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedSpineSweepChildren
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineFold
 ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedCopiedSpineGrade
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMark ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSweptSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation sel:=ArithmeticFusedOccurrenceCopySpineTerminal.selected.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line.
Local Abbreviation sm:=ArithmeticDevelopedSpineSweepDemand.motive. Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge.
Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation value:=ArithmeticDevelopedSelectedSpine.result.
Definition answer A (small:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ u _ _=>value A e u)_ _ _ _).
 - intros;apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticFiniteSetActions.substitution_bounded;exact small].
 - intros e z d n t l u a eq;unfold value,cap;rewrite !eq;f_equal;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;apply eq.
 - intros;unfold value;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticFormulaActions.rename_subst_formula;reflexivity.
 - intros;unfold value;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticSubstitutionComposition.formula_comp;reflexivity.
Defined.
Lemma value_ren A e u g:rename_formula g(value A e u)=value A(rr g e)(rn g u).
Proof. unfold value;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticFormulaActions.rename_subst_formula;reflexivity. Qed.
Lemma extend G A small e f x T o uf ux bl br (tab:derives G(tables(grid e)))(cover:derives G(Le(app uf ux)(cap e)))
 (prior:derives G(line(answer A small)e f(pi(o 0)(o 1))(o 10)uf bl)):
 derives G(line(answer A small)e(app f x)T(label o)(app uf ux)(tag(o 5)bl br)).
Proof.
 apply ArithmeticDevelopedSpineSweepDemand.introduce;intros J z y b ext step.
 change(derives J(value A(rr z e)(rn z(app uf ux))));rewrite ArithmeticBinaryConstructors.binary_rename.
 unfold edge in step;rewrite ArithmeticBinaryConstructors.binary_rename in step;unfold tag in step;rewrite !ArithmeticCallSyntax.pair_rename in step.
 pose proof(ext _ prior)as ih;rewrite ArithmeticDevelopedSpineSweepDemand.line_ren,ArithmeticBinaryConstructors.binary_rename in ih.
 pose proof(ext _ tab)as ready;unfold tables in ready;rewrite ArithmeticLiftedPassProgram.model_ren in ready.
 eapply(ArithmeticDevelopedSpineSweepChildren.children J(answer A small)(rr z e)(rn z f)(pi(rn z(o 0))(rn z(o 1)))(rn z(o 10))(rn z uf)(rn z ux)(rn z bl)(rn z br)(rn z(o 5))y b _ ready step ih).
 intros K g bit s more bd eu ea facts left right rec;rewrite value_ren,ArithmeticBinaryConstructors.binary_rename.
 change(derives K(value A(rr g(rr z e))(rn g(rn z uf))))in rec.
 pose proof(ext _ cover)as c0;cbn[rename_formula]in c0;rewrite ArithmeticBinaryConstructors.binary_rename in c0.
 pose proof(more _ c0)as c1;cbn[rename_formula]in c1;rewrite ArithmeticBinaryConstructors.binary_rename in c1.
 eapply or_elim;[exact rec|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact c1|apply here]|apply or_right,here].
Qed.
Definition terminal G A X e:=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=rx g X->forall f x T o uf ux bl br,
 node J Y z f x T o uf ux bl br->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(sel Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->
 forall K h y b,mv J K h->derives K(edge(rr h z)(rn h(app uf ux))(rn h(tag(o 5)bl br))y b)->derives K(rename_formula h(rename_formula g A)).
Lemma handlers G A small X e(tab:derives G(tables(grid(wire e))))(go:terminal G A X(wire e)):
 ArithmeticFusedOccurrenceCopySpineFold.methods G(sm(answer A small))X(wire e).
Proof.
 constructor.
 - intros J g z Y m eq ey f x T o uf ux bl br fr dec which.
   destruct fr as [orig fn arg left right src joined].
   pose(fr:=ArithmeticFusedOccurrenceCopySpineFrame.Frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ orig fn arg left right src joined).
   eapply or_elim;[exact which| |].
   + match goal with |-derives ?F _=>assert(st:derives F (inert(cap z)(app uf ux)))end.
     { eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)|].
       eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ left)]. }
     apply ArithmeticDevelopedSpineSweepDemand.introduce;intros K h y b more _;apply or_left.
     pose proof(more _ st)as ok;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in ok;exact ok.
   + match goal with |-derives (?H::?K) _=>pose(m1:=fun B(v:derives G B)=>under J H _ (m _ v));pose(fr1:=ArithmeticFusedOccurrenceCopySpineFold.weaken J H Y z f x T o uf ux bl br fr);pose(sel0:=here K H)end.
     apply ArithmeticDevelopedSpineSweepDemand.introduce;intros K h y b more op;apply or_right.
     pose(paid:=go _ g z Y m1 eq ey _ _ _ _ _ _ _ _ fr1(under _ _ _ dec)sel0 K h y b more op).
     assert(env0:forall i,env(rr h z)i=Var(h(g i)))by(intro i;unfold env,rr;rewrite eq;change(rn h(rn g(env(wire e)i))=Var(h(g i)));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity).
     rewrite(ArithmeticFormulaSubstitution.subst_formula_ext A _ _ env0),ArithmeticDomainSyntax.variables_substitution,<-ArithmeticDomainSyntax.rename_formula_comp;exact paid.
 - intros J g z Y m eq ey f x T o uf ux bl br fr hd ih.
   assert(model:derives J(tables(grid z))).
   { pose proof(m _ tab)as h;unfold tables in h|-*;rewrite ArithmeticLiftedPassProgram.model_ren in h;unfold grid;repeat rewrite eq;exact h. }
   destruct fr as [orig fn arg left right src joined].
   exact(extend J A small z f x T o uf ux bl br model(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)ih).
Qed.
Theorem at_copy G A (small:bounded A) X e t T l u a y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)u a y b))(go:terminal G A X(wire e)):derives G A.
Proof.
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(sm(answer A small))X(wire e)t T l u a check chart machine(handlers G A small X e tab go)hd typed cop).
 pose(out:=ArithmeticDevelopedSpineSweepDemand.use G(answer A small)(wire e)t T l u a y b rows step).
 eapply or_elim;[exact out|apply false_elim;eapply imp_elim;[apply under;exact active|apply here]|].
 pose(eq:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var(ArithmeticFusedSelectedQueryPolicy.own_variable e));rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq.
 exact(eq_rect _ (fun B=>derives (subst_formula(env(wire e))A::G)B)(here _ _) _ eq).
Qed.
End ArithmeticDevelopedSweptSelection.
Print Assumptions ArithmeticDevelopedSweptSelection.at_copy.
