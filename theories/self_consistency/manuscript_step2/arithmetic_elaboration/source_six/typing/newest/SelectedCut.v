(** Write the selected-variable row on the full tagged operand, in the
    very original checker used by the output six-rule table. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticSubstitutionConstructors ArithmeticNumericConstructors ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation newest:=(unary TVar(nc 0)).
Theorem selected G B O W R n u (old:derives G(model B O(Succ B)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Workspace.price B)W))(scope:derives G(fact O(Succ B)Scope[n;u])):
 derives G(fact R(Succ W)Substitute[Zero;u;newest;u]).
Proof.
 pose(bound:=Payment.within _ _ _ _ _ 1 scope).
 pose(price:=fun t h=>Workspace.pay G t (fun _=>u) B h (fun _=>bound)).
 assert(serial:derives G(Le(ArithmeticSerializationBounds.limit B)W)).
 { eapply transitive;[|exact room].
   pose(P:=Workspace.pay G (ArithmeticSerializationBounds.limit(Var 0))(fun _=>B)B ltac:(vm_compute;lia)(fun _=>reflexive G B)).
   rewrite ArithmeticSerializationBounds.limit_subst in P;exact P. }
 apply ArithmeticSubstitutionConstructors.selected;[exact dst|exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ old dst serial scope)| |].
 - apply ArithmeticNumericConstructors.zero;[exact dst|].
   exact(transitive _ _ _ _(price (invoke Natural[Zero;Zero])ltac:(vm_compute;lia))room).
 - exact(transitive _ _ _ _(price (invoke Substitute[Zero;Var 0;newest;Var 0])ltac:(vm_compute;lia))room).
Qed.
Print Assumptions selected.
