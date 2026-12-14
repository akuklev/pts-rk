(** Pay the literal deletion-root test from the four shared models and their
    firing evidence. The two outputs of the link are at the shared width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptDeletionWalk Require Import Services.
From ManuscriptCompactHit Require Joint Shared Prepared.
From ManuscriptReachSetup Require Source Endpoint.
From ManuscriptReachRoot Require Layout Test Entry.
From ManuscriptReachOperand Require Concrete.
From ManuscriptReachPrincipal Require PrincipalInput AtLink.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition layout(a:env) hb T:=Layout.data(a 0)(a 1)(a 2)(a 5)(a 11)(a 21)(a 20)hb(a 6)(a 12)
 (a 22)(a 16)(a 17)(a 18)(a 19)T.
Definition physical B R H K PH (a:env) degree:=Joint.evidence B R H K PH a degree
 (a 14)(a 15)(a 16)(a 17)(a 18)(a 19)(AtLink.key a(a 20)(a 21))(a 22).
Definition receive G (p a:env) Z:=forall J f,moves G J f->forall hb T,
 let pp:=act f p in let row:=layout(act f a)hb T in
 Test.checked J pp row -> derives J(Entry.old_operand pp row) ->
 derives J(Layout.operand pp row) -> derives J(Layout.cut pp (row 11)(row 8)T) ->
 derives J(Le T(pp 20)) -> derives J(rename_formula f Z).

Theorem joint G (p:env) next B R H K PH a degree Z
 (tables:Shared.tables G B R H K PH)(bank:Prepared.bank G p next)
 (paid:Endpoint.prices G p B)(window:derives G(Le(p 20)(p 21)))
 (evidence:derives G(physical B R H K PH a degree))(use:receive G p a Z):derives G Z.
Proof.
 pose(env:=Prepared.fixed _ _ _ bank);pose(old:=Prepared.old_six _ _ _ bank).
 pose(bs:=Endpoint.six_width _ _ _ paid);pose(bl:=Endpoint.label_width _ _ _ paid).
 assert(br:derives G(Le B(p 3))).
 { rewrite(Endpoint.raw_width _ _ _ paid),bs;apply (ArithmeticTermTowerBounds.increasing 112). }
 pose(widths:=Prepared.widths _ _ _ bank);pose(mid:=Endpoint.six_fits _ _ _ paid).
 assert(labels:derives G(Le(p 18)(p 16))).
 { rewrite bl,<-bs;eapply transitive;[exact mid|].
   eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 1792)|].
   exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ widths)))). }
 pose(val:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ evidence)))).
 pose(flag:=and_left _ _ _ evidence).
 assert(small:derives G(Le B(p 30)))by(rewrite <-bs;exact mid).
 pose(up:=fun j=>transitive _ _ _ _ small(ArithmeticTermTowerBounds.increasing j G(p 30))).
 assert(out:derives G(Le B(p 20))).
 { eapply right_equality;[apply symmetry;exact(and_left _ _ _(and_right _ _ _ widths))|exact(up 1088)]. }
 destruct tables as [[[raw six] lab] pass].
 pose(src:=model_at(raw_banks _ p env)0 ltac:(cbn;auto)).
 pose(short:=ManuscriptRoundPropagation.Bank.copy_fact G TypingProgram.program B(p 0)R(p 2)(Succ B)(Succ(p 3))H(p 1)
  ArithmeticCheckerProgram.Rule _ ltac:(rewrite bs;apply reflexive)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ br)
  (ArithmeticModelCarrier.original_included _ _ _ _ _ br raw src) six old(and_left _ _ _ val)).
 eapply(AtLink.from_joint G p B R H K PH a degree _ _ _ _ _ _ _ _ _ _
   (raw,six,lab,pass)env(Prepared.ready _ _ _ bank)br ltac:(rewrite bs;apply reflexive)
   ltac:(rewrite bl;apply reflexive)labels evidence).
 intros J f m hb T packet. apply(use J f m hb T).
 - pose(body:=and_left _ _ _(and_left _ _ _ packet)).
   pose(arg:=and_left _ _ _(and_right _ _ _(and_left _ _ _ packet))).
   pose(physical_rows:=and_right _ _ _(and_right _ _ _(and_left _ _ _ packet))).
   apply(Test.from_rows J(act f p)(rn f next)(layout(act f a)hb T)
     (Concrete.move_bank _ _ _ _ _ m bank)body arg).
   + exact(and_intro _ _ _ (and_left _ _ _ physical_rows)
     (and_intro _ _ _ (and_right _ _ _ physical_rows)(and_left _ _ _(and_right _ _ _ packet)))).
   + exact(m _ window).
   + pose proof(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 3(and_left _ _ _ val))(up 108)))as h;
     cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   + exact(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 4(and_left _ _ _ val))(up 2))).
   + exact(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 5 flag)out)).
   + exact(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 6 flag)out)).
   + exact(and_right _ _ _(and_right _ _ _ packet)).
 - pose proof(m _ short)as typed;rewrite fact_rename in typed;exact typed.
 - exact(and_left _ _ _(and_right _ _ _(and_left _ _ _ packet))).
 - exact(and_left _ _ _(and_right _ _ _ packet)).
 - exact(and_right _ _ _(and_right _ _ _ packet)).
Qed.
Print Assumptions joint.
