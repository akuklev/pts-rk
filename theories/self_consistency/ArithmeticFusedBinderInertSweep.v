(** Ordinary greedy passes preserve a variable head, including when their
    argument reduces. The finite spine table is shared by all subterms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedOccurrenceInduction ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticParallelPassUniquenessSyntax ArithmeticReadbackParallelLeaves ArithmeticGreedyReturningApplication
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineInduction ArithmeticFusedOccurrenceCopySpineFlow
 ArithmeticFusedOccurrenceCopySpineSweep ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedBinderInertSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation rel:=ArithmeticFusedOccurrenceCopySpineInduction.rel.
Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopySpineInduction.rr. Local Abbreviation smaller:=ArithmeticFusedOccurrenceCopySpineFlow.smaller.
Local Abbreviation env:=ArithmeticFusedOccurrenceCopySpineSweep.env. Local Abbreviation tail:=ArithmeticFusedOccurrenceCopySpineSweep.tail.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Definition action(p:fs)n t (_:term)u (_ _:term):=obs(tail p)n t u.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p n t l u a h=>ArithmeticParallelPassObservation.obs_bounded _ _ _ _)
 (fun p q n t l u a h e=>ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ (fun i=>e(2+i)))
 (fun p n t l u a h f=>ArithmeticParallelPassObservation.obs_rename _ _ _ _ _)
 (fun p n t l u a h f=>ArithmeticParallelPassObservation.obs_subst _ _ _ _ _).
Definition room G P D n t u (size:derives G(Le(radius P)D))(pass:derives G(obs P n t u)):rooms G D n Zero u Zero.
Proof. intros [|[|[|[|j]]]] fit;[apply zero|exact(transitive _ _ _ _(ArithmeticParallelPassViewSyntax.field _ _ _ _ _ 2 pass)size)|apply zero|
 exact(transitive _ _ _ _(ArithmeticParallelPassViewSyntax.field _ _ _ _ _ 0 pass)size)|lia]. Qed.
Definition leaf G p n x l u a (bounds:rooms G(p 0)n l u a)(mt:derives G(model(p 0)(p 1)))(ready:derives G(frame(tail p)))
 (pass:derives G(rel motive p n(var x)l u a)):derives G(row(p 0)(p 1)u).
Proof.
 assert(eq:derives G(Eq u(var x))).
 { eapply or_elim;[exact pass|apply symmetry;eapply and_right;apply here|eapply(ArithmeticReadbackParallelLeaves.fixed_step _ (tail p)n(var x)u true x);
  [apply under;exact ready|apply here|apply eq_reflexivity]]. }
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact eq|eapply ArithmeticFusedOccurrenceCopyVariableSpine.variable_at;
 [exact mt|eapply left_equality;[exact eq|exact(bounds 1 ltac:(lia))]]].
Qed.
Definition node G p n f x l u tag (mt:derives G(model(p 0)(p 1)))(ready:derives G(frame(tail p)))(size:derives G(Le(radius(tail p))(p 0)))
 (ih:smaller G motive p f)(pass:derives G(rel motive p n(app f x)l u tag)):derives G(row(p 0)(p 1)u).
Proof.
 eapply(ArithmeticParallelPassNodeAgreement.open_view G(tail p)ArithmeticBinaryConstructors.AppNode n f x u _ (ArithmeticParallelPassNodeView.node G(tail p)ArithmeticBinaryConstructors.AppNode n f x u ready pass)).
 intros J g m F A data;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren.
 pose(left:=and_left _ _ _ data). pose(effect:=and_right _ _ _(and_right _ _ _ data)).
 pose(table:=ltac:(pose proof(m _ mt)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;exact h):derives J(model(rn g(p 0))(rn g(p 1)))).
 pose(r:=ih J g(rn g n)Zero F Zero m(room _ _ _ _ _ _ (m _ size)left)left).
 pose(b:=m _ (transitive _ _ _ _ (ArithmeticParallelPassViewSyntax.field G(tail p)n(app f x)u 2 pass)size)).
 eapply or_elim;[exact effect| |apply false_elim].
 - match goal with |-derives (?H::?L) _=>pose(eq:=and_right _ _ _(here L H))end;eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact eq|eapply ArithmeticFusedOccurrenceCopyVariableSpine.application_at;
   [apply under;exact table|eapply left_equality;[exact eq|apply under;exact b]|apply under;exact r]].
 - eapply(ArithmeticGreedyReturningApplication.open_beta _ (ren g(tail p))F A(rn g u)Bot(here _ _));intros H h ann body more eq sub.
   pose proof(more _ (under _ _ _ r))as origin;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren in origin.
   eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda_row;[pose proof(more _ (under _ _ _ table))as tab;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in tab;exact tab|
     eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact eq|exact origin]].
Qed.
Theorem at_table G D Z P n t u(mt:derives G(model D Z))(ready:derives G(frame P))(size:derives G(Le(radius P)D))
 (pass:derives G(obs P n t u))(sp:derives G(row D Z t)):derives G(row D Z u).
Proof.
 pose(e:=env D Z P);eapply(ArithmeticFusedOccurrenceCopySpineFlow.through G motive e n t Zero u Zero mt);[|exact(room _ _ _ _ _ _ size pass)|exact sp|exact pass].
 constructor;[intros J g p m ep c a l y tag bounds pr|intros J g p m ep c f x l y tag bounds ih pr].
 all:assert(table:derives J(model(p 0)(p 1)))by(rewrite(ep 0),(ep 1);pose proof(m _ mt)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;exact h).
 all:assert(mf:derives J(frame(tail p)))by(pose proof(m _ ready)as h;rewrite ArithmeticParallelPassObservation.frame_rename in h;unfold frame,tail;repeat rewrite ep;exact h).
 - exact(leaf J p c a l y tag bounds table mf pr).
 - eapply(node J p c f x l y tag table mf);[unfold radius,tail;repeat rewrite ep;exact(m _ size)|exact ih|exact pr].
Qed.
Theorem move G D P n t u(ready:derives G(frame P))(size:derives G(Le(radius P)D))(pass:derives G(obs P n t u))(sp:derives G(inert D t)):derives G(inert D u).
Proof.
 apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros J g Z m cost tab.
 pose proof(m _ sp)as start;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in start.
 eapply(at_table J(rn g D)Z(ren g P)(rn g n)(rn g t)(rn g u)tab);
 [pose proof(m _ ready)as h;rewrite ArithmeticParallelPassObservation.frame_rename in h;exact h|
 exact(m _ size)|pose proof(m _ pass)as h;rewrite ArithmeticParallelPassObservation.obs_rename in h;exact h|
 exact(ArithmeticFusedOccurrenceCopySpineClosed.at_table _ _ _ _ cost tab start)].
Qed.
End ArithmeticFusedBinderInertSweep.
Print Assumptions ArithmeticFusedBinderInertSweep.move.
