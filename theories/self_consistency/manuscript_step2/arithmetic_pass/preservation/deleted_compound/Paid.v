(** Use the same weakened proof as the semantic witness and as the selected
    rewrite leaf. Its one-step square bound pays the descent from the parent. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticPairSquaring ArithmeticFormulaActions
 ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticEquality ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptCertificateShells Require Constructors Funding.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env:=RoundLogic.env.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
(** W,V,H,B,c,key,LV,LH,TV,TH,n,D,E,subject,marks,classifier,grade. *)
Definition paired (e:env) q:=CertificateLabels.paired(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)q(e 13)(e 14)(e 15)(e 16).
Definition packet (e:env):=BEx(square(e 4))
 (And(paired(act S e)(Var 0))(Rewrite.row(sh(e 1))(sh(e 2))(sh(e 3))(Var 0)(sh(e 5))(Var 0))).
Lemma packet_ren e f:rename_formula f(packet e)=packet(act f e).
Proof. unfold packet,BEx,paired,Rewrite.row,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed;
 cbn[rename_formula];rewrite !fact_rename;cbn[map rename_term lift_rename];
 unfold RoundLogic.mapped;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G e q (bound:derives G(Le q(square(e 4))))(p:derives G(paired e q))
 (trace:derives G(Rewrite.row(e 1)(e 2)(e 3)q(e 5)q)):derives G(packet e).
Proof. apply(ex_intro _ _ q);unfold inst,paired,Rewrite.row,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed;
 cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term replace_zero];unfold RoundLogic.mapped;
 rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ bound(and_intro _ _ _ p trace)). Qed.
Theorem from_child G e d h left right (side:bool)
 (table:derives G(Rewrite.table(e 1)(e 2)))(room:derives G(Le(it 256(e 0))(e 1)))
 (source:derives G(Le(pair_term left right)(Q h)))(key:derives G(Le(e 5)(if side then left else right)))
 (base:derives G(Le(e 3)(Q d)))(operand:derives G(Le(e 4)(Q d)))
 (space:derives G(Le(Q(Double.score d h))(it 32(e 0))))
 (output:derives G(Result.proof_at(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(e 4)(e 13)(e 14)(e 15)(e 16))):
 derives G(packet e).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ output);intros J f mv q sq row;rewrite packet_ren.
 pose(e':=act f e).
 pose proof(mv _ source)as src;cbn[rename_formula]in src;rewrite ArithmeticCallSyntax.pair_rename in src.
 pose proof(mv _ key)as occ;cbn[rename_formula]in occ.
 assert (occ':derives J(Le(e' 5)(if side then rn f left else rn f right))) by (destruct side;exact occ).
 pose proof(mv _ table)as tab;rewrite Rewrite.table_ren in tab.
 pose proof(mv _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(mv _ space)as cost;cbn[rename_formula]in cost;rewrite ArithmeticTermTowerBounds.iterate_rename in cost.
 eapply(Funding.descend J(e' 0)(e' 3)(e' 4)q(rn f d)(rn f h)(rn f left)(rn f right)side(e' 5)_
  src occ' (mv _ base)(mv _ operand)sq cost).
 intros I g mg h' B0 q0 key0 lim;rewrite packet_ren.
 pose(e'':=act g e').
 pose proof(mg _ tab)as t;rewrite Rewrite.table_ren in t.
 pose proof(mg _ fee)as a;cbn[rename_formula]in a;rewrite ArithmeticTermTowerBounds.iterate_rename in a.
 pose proof(mg _ row)as typing;rewrite Result.pair_ren in typing.
 apply(put I e''(rn g q)(mg _ sq)typing).
 exact(Constructors.selected I(e'' 0)(e'' 1)(e'' 2)(e'' 3)(rn g q)(Succ(rn g(rn f d)))h'(e'' 5)
   t a lim B0 q0 key0).
Qed.
Print Assumptions from_child.
