(** Fixed donor for the actual generic substitution recursion. Its only
    additional guard is numerical and depends on the original body and raw
    widths. No offset history is required in the provenance slot. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticTermTowerBounds
 ArithmeticNaturalTotality ArithmeticDomainSyntax ArithmeticEquality ArithmeticFormulaActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptObservationCost Require Payment.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require Donor DonorRows Frame RawWrites.
From ManuscriptErasureLifting Require Donor Compact Rebase Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition provenance:=Eq Zero Zero.
Definition bound(e:env):=Add(e 1)(e 3).
Definition extra(e:env):=Le(Rebase.ceiling(bound e))(e 6).
Definition resources(e:env):=And(ManuscriptErasureSubstitute.Frame.frame e)(extra e).
Lemma res_sub e:subst_formula e(resources Var)=resources e.
Proof. unfold resources,extra,Rebase.ceiling,Storage.exponent;cbn[subst_formula];rewrite ManuscriptErasureSubstitute.Frame.frame_sub;cbn[subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma res_ren e f:rename_formula f(resources e)=resources(mapped(rn f)e).
Proof. rewrite <-res_sub,ArithmeticFormulaActions.rename_subst_formula,res_sub;reflexivity. Qed.
Definition raw_up G e (h:derives G(ManuscriptErasureSubstitute.Frame.frame e)):derives G(Le(e 22)(e 20)).
Proof. eapply transitive;[exact(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.seed_answer h)|]. eapply transitive;[exact(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.answer_base h)|].
 eapply transitive;[exact(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.base_scope h)|]. exact(transitive _ _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.scope_shift h)(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.shift_target h)).
Qed.
Lemma finish G e n k u w t a u' X P H (m:derives G(resources e))(raw:derives G(model X P(Succ X)))
 (six:derives G(TypingProgram.model X P(Succ X)H))(room:derives G(Le(ManuscriptErasureLifting.Donor.width(bound e))X))
 (body:derives G(erases(e 1)(e 2)(Succ n)t a))(old:derives G(ManuscriptErasureSubstitute.Donor.live provenance e n k u w))
 (edge:derives G(RawWrites.shifted(e 3)(e 4)u u')):derives G(ManuscriptErasureSubstitute.Donor.next provenance e n k w u').
Proof.
 pose(f:=and_left _ _ _ m);pose(extra0:=and_right _ _ _ m).
 pose(n0:=Payment.within _ _ _ _ _ 0 body).
 pose(before:=ArithmeticAdditionOrder.monotone _ _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ n0)(Payment.within _ _ _ _ _ 1 edge)).
 pose(after:=ArithmeticAdditionOrder.monotone _ _ _ _ _ n0(Payment.within _ _ _ _ _ 2 edge)).
 pose(ore:=and_left _ _ _(and_right _ _ _(and_right _ _ _ old))).
 pose(start:=ManuscriptErasureLifting.Donor.start G(e 12)(e 13)(e 20)(e 21)(bound e)X P H n u w
 (ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_raw f)(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_six f)raw six room before ore).
 pose(step:=ManuscriptErasureLifting.Donor.enter G(bound e)X P H(e 3)(e 4)n Zero u w u' raw six room
 (ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.source_raw f)before after(zero _ _)start edge).
 eapply ex_elim;[exact step|].
 match goal with |-derives (?A::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(h:=and_right _ _ _(here J A))end.
 unfold shift_formula;rewrite ManuscriptErasureSubstitute.Donor.next_ren.
 pose proof(mv _ m)as m1;rewrite res_ren in m1.
 pose(f1:=and_left _ _ _ m1);pose(extra1:=and_right _ _ _ m1).
 pose proof(mv _ old)as o;rewrite ManuscriptErasureSubstitute.Donor.live_ren in o.
 pose proof(mv _ raw)as r;rewrite model_rename in r;pose proof(mv _ six)as s;rewrite model_ren in s.
 pose(g:=mapped(rn S)e).
 pose(z:=and_right _ _ _ h).
 pose(lim:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ (Succ n)u')after).
 pose(yb:=transitive _ _ _ _ (Rebase.paid_bound _ _ _ _ (mv _ lim)(and_right _ _ _ z))extra1).
 pose(seed:=ManuscriptErasureSubstitute.Frame.get _ g ManuscriptErasureSubstitute.Frame.seed_raw f1);pose(paid:=ManuscriptErasureSubstitute.Frame.get _ g ManuscriptErasureSubstitute.Frame.seed_price f1).
 pose(link:=Rebase.shift _ _ _ _ _ _ _ _ _ r seed paid (zero _ _)(and_left _ _ _ o)yb(and_left _ _ _ h)).
 pose(rp:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ extra1)(transitive _ _ _ _ paid(raw_up _ _ f1))).
 pose(tp:=transitive _ _ _ _ rp(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_six_width f1)).
 pose(env0:=fun j=>nth j[rn S X;rn S H;rn S X;rn S P;bound g;g 20;g 21;g 12;g 13]Zero).
 pose(rebuilt:=Compact.same _ env0 (Succ(rn S n))(rn S u')(Var 0)
 (and_intro _ _ _ s(and_intro _ _ _ r(and_intro _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_raw f1)(and_intro _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_six f1)(and_intro _ _ _ rp tp)))))
 (mv _ after)(and_left _ _ _ z)).
 exact(DonorRows.from_seed_shift _ provenance g (rn S n)(rn S k)(rn S u)(rn S w)(rn S u')(Var 0)
 seed(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.base_raw f1)(transitive _ _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.seed_answer f1)(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.answer_base f1))paid
 (transitive _ _ _ _ (mv _ (ArithmeticCallBounds.forget_successor _ _ _ n0))(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.source_fit f1))
 yb o link(and_left _ _ _ rebuilt)(eq_reflexivity _ _)).
Qed.
Theorem concrete:ManuscriptErasureSubstitute.Donor.provider provenance(resources Var).
Proof.
 intros G e n k u w t a t' u' p cut body sub old link.
 rewrite res_sub in p.
 eapply(ManuscriptErasureLifting.Donor.aux G(ManuscriptErasureLifting.Donor.width(bound e)));intros J f mv R H raw six.
 rewrite ManuscriptErasureSubstitute.Donor.next_ren;pose proof(mv _ p)as p1;rewrite res_ren in p1.
 pose proof(mv _ body)as b;rewrite erases_ren in b;pose proof(mv _ old)as o;rewrite ManuscriptErasureSubstitute.Donor.live_ren in o.
 pose proof(mv _ link)as l;unfold RawWrites.shifted,RawWrites.original in l;rewrite fact_rename in l.
 rewrite ManuscriptErasureLifting.Donor.width_ren in raw,six.
 exact(finish _ _ _ _ _ _ _ _ _ _ _ _ p1 raw six(reflexive _ _)b o l).
Qed.
Print Assumptions concrete.
