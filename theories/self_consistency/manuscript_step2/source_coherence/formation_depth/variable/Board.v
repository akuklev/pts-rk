(** Every step of the search uses the same lookup and offset tables. *)
From ManuscriptVariableFormation Require Origin.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptFundedLookup Require Offsets.
From ManuscriptCutOffset Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetLookupBudget ArithmeticOffsetShiftEnvelopes ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation old p:=(row(p 0)(p 1)). Local Abbreviation P:=State.P. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition ready(p:env):=And(ArithmeticOffsetLookupOperations.ready(P p)(p 0)(p 1)(p 2)(p 3))
 (Le(it 1536(p 0))(p 2)).
Lemma param_ren p f:ArithmeticOffsetSubstitutionSetup.rename_parameters f(P p)=P(act f p).
Proof. apply(Hidden.bank_ren (fun j=>nth j[Zero;p 0;Zero;Zero;Zero;p 2;p 3]Zero)(State.aux p) f). Qed.
Lemma ready_ren p f:rename_formula f(ready p)=ready(act f p).
Proof. unfold ready;cbn [rename_formula];rewrite ArithmeticOffsetLookupOperations.ready_rename,param_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Section One.
Context G p (all:derives G(ready p)).
Let h:=and_left _ _ _ all.
Definition bank:=ArithmeticOffsetLookupOperations.setup _ _ _ _ _ _ h.
Definition src:=ArithmeticOffsetLookupOperations.source_model _ _ _ _ _ _ h.
Definition dst:=ArithmeticOffsetLookupOperations.target_model _ _ _ _ _ _ h.
Definition wide:derives G(Le(p 0)(p 2)):=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1536 G(p 0))(and_right _ _ _ all).
Definition copy_scope n A (sc:derives G(old p Scope[n;A])):=
 ArithmeticScopeCarrier.lift_fact G(p 0)(Bank.source(p 0))(p 1)(State.aux p 0) Scope[n;A](reflexive _ _)src
 (ArithmeticOffsetSubstitutionSetup.source_model _ _ bank)sc.
Definition identity D:=ArithmeticOffsetPrefixLookup.identity G(P p)(p 0)(p 1)(p 2)(p 3)D h wide.
Lemma extend n D E m A k (source:derives G(old p Context[n;D]))(dest:derives G(old p Context[m;E]))
 (sc:derives G(old p Scope[m;A]))(prior:derives G(State.mapping p D E Zero k))(num:derives G(Le(Succ k)(p 0))):
 derives G(State.mapping p D(binary GExtend E A)Zero(Succ k)).
Proof.
 pose(inc:=ArithmeticScopeCarrier.carrier_bound G(p 0)(Bank.source(p 0))(reflexive _ _)).
 pose(image:=ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ bank).
 eapply ArithmeticOffsetPrefixLookup.extension;[exact h| |exact(transitive _ _ _ _ num inc)|exact source|exact prior| |].
 - exact(transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ bank)(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ bank)).
 - eapply ArithmeticScopeSerialization.scope_code;[exact src|exact dst| |exact sc].
   eapply transitive;[|exact(and_right _ _ _ all)];eapply transitive;
   [pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticSerializationBounds.limit(Var 0)) G(fun _=>p 0)(p 0)(fun _=>reflexive _ _)) as fee;
    rewrite ArithmeticSerializationBounds.limit_subst in fee;exact fee|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - pose(l:=ArithmeticOffsetLookupBudget.dominates G(P p)(p 0)(p 0)E A (Workspace.field _ _ _ _ _ 1 dest)(Workspace.field _ _ _ _ _ 1 sc)).
   eapply transitive;[exact l|]. eapply transitive;[apply(ArithmeticOffsetLookupBudget.bound G _ _ _ _ (Bank.images(p 0)));
    first[exact image|exact(transitive _ _ _ _ inc image)|apply reflexive]|].
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone,Price.images|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[|exact(and_right _ _ _ all)].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma next n A k X Y (sc:derives G(old p Scope[n;A]))(num:derives G(Le(Succ k)(p 0)))
 (off:derives G(Origin.offset p k A X))(sh:derives G(old p Shift[Zero;X;Y])):derives G(Origin.offset p(Succ k)A Y).
Proof. exact(Offsets.next G(P p)n A k X Y bank
 (transitive _ _ _ _ num(ArithmeticScopeCarrier.carrier_bound _ _ _ (reflexive G(Bank.source(p 0)))))
 (copy_scope _ _ sc)off(ArithmeticModelCarrier.original_fact _ _ _ _ _ Shift _ wide src dst sh)). Qed.
Definition zero n A (sc:derives G(old p Scope[n;A])):=Offsets.start G(P p)n A bank(copy_scope _ _ sc).
End One.
Print Assumptions extend.
