(** Execute the classifier substitution in the already allocated scratch
    checker. Its actual output address pays the visible payload bound. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptDeletionWalk Require Import Services.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptDeletionConversion Require Bank Case Hidden.
From ManuscriptSignedSubstitution Require Frame Operand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem select G (p:env) n D E A i c b B g q u Z
 (fixed0:derives G(fixed p))(ready:derives G(Bank.ready p))
 (body:derives G(typed(p 0)(p 1)(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)c b B g))
 (arg:derives G(typed(p 0)(p 1)n D E q u A i))
 (use:forall J f,moves G J f->forall T,derives J(Le T(rn f(p 20)))->
  derives J(fact(rn f(p 13))(Succ(rn f(p 12)))Substitute[Zero;rn f u;rn f B;T])->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(e:=Case.machine p);pose(F:=and_left _ _ _ ready).
 pose(old:=model_at(raw_banks _ p fixed0)0 ltac:(cbn;auto)).
 pose(six:=ManuscriptSignedSubstitution.Frame.get _ e Frame.six0 F);pose(raw:=Operand.donor _ e F).
 pose(space:=transitive _ _ _ _(Hidden.syntax_price G(ManuscriptSignedSubstitution.Frame.domain e))(ManuscriptSignedSubstitution.Frame.get _ e Frame.scope_bank F)).
 pose(bound:=fun x (h:derives G(Le x(p 0)))=>Operand.bound_depth G e x(successor_right _ _ _ h)).
 pose(classifier:=ApplicationScope.recover G true _ _ _ _ (p 26)(p 27)(ManuscriptSignedSubstitution.Frame.domain e)
  _ _ _ _ _ _ _ old six body raw space(bound _ (Workspace.field _ _ _ _ _ 0 body))(bound _ (Workspace.field _ _ _ _ _ 5 body))).
 pose(operand:=ApplicationScope.recover G false _ _ _ _ (p 26)(p 27)(ManuscriptSignedSubstitution.Frame.domain e)
  _ _ _ _ _ _ _ old six arg raw space(bound _ (Workspace.field _ _ _ _ _ 0 arg))(bound _ (Workspace.field _ _ _ _ _ 4 arg))).
 pose(choice:=ArithmeticExistingRawSubstitution.construct G(p 26)(p 27)(p 28)(p 29)n Zero u B raw
  (ManuscriptSignedSubstitution.Frame.get _ e Frame.cuts F)(ManuscriptSignedSubstitution.Frame.get _ e Frame.totality F)operand classifier(zero _ _)).
 pose(cost:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 28))(ManuscriptSignedSubstitution.Frame.get _ e Frame.leaf_room F)).
 eapply ex_elim;[exact choice|].
 match goal with |-derives (?M::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G M);pose(h:=here J M)end.
 pose proof(m _ ready)as fresh;rewrite Bank.ready_ren in fresh.
 apply(use _ S m(Var 0));[exact(transitive _ _ _ _(and_left _ _ _ h)(m _ cost))|].
 exact(Operand.into_raw _ (Case.machine(mapped(rn S)p)) Substitute _
  (and_left _ _ _ fresh)(and_right _ _ _ h)).
Qed.
Print Assumptions select.
