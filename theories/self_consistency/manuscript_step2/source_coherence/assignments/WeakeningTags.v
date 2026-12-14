(** Variable comparison for weakening into an extended original context.
    The two physical typing proofs select their own classifier and full tag.
    Both tags pay for their joint Shift query. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require TaggedLeaves LookupCut.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticCallSyntax ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row Q R op xs := (fact R (Succ Q) op xs).
Local Abbreviation var := (unary TVar).
Local Abbreviation ext := (binary GExtend).

Theorem variable G Q O H W R d d' D A i a b t h p q
 (src:derives G(model Q O(Succ Q))) (dst:derives G(model W R(Succ W)))
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)H))
 (room:derives G(Le(Workspace.price(Storage.ceiling Q))W))
 (left:derives G(row Q O Tree[TaggedLeaves.proof d D a t p;tj d D (var a) t]))
 (right:derives G(row Q O Tree[TaggedLeaves.proof d' (ext D A) b h q;tj d' (ext D A) (var b) h]))
 (lk:derives G(row Q O Lookup[D;i;t])) (rk:derives G(row Q O Lookup[ext D A;Succ i;h]))
 (la:derives G(row W R Natural[a;i])) (rb:derives G(row W R Natural[b;Succ i])) :
 derives G(And(TaggedLeaves.tags Q H d D a t p)(And(TaggedLeaves.tags Q H d' (ext D A) b h q)
   (And(row W R Shift[Zero;var a;var b])(row Q O Shift[Zero;t;h])))).
Proof.
 pose (L:=TaggedLeaves.physical _ _ _ _ _ _ _ _ _ tagger left).
 pose (R':=TaggedLeaves.physical _ _ _ _ _ _ _ _ _ tagger right).
 apply and_intro; [exact L|apply and_intro; [exact R'|apply and_intro]].
 - pose (env:=fun j=>nth j [var a;var b] Zero).
   assert (small:Workspace.small G env (Storage.ceiling Q)).
   { intros [|[|j]]; [exact (Payment.within _ _ _ _ _ 1 L)|exact (Payment.within _ _ _ _ _ 1 R')|
       destruct j; apply zero]. }
   pose proof (Workspace.pay G (invoke Shift [Zero;Var 0;Var 1]) env (Storage.ceiling Q)
     ltac:(vm_compute;lia) small) as paid.
   rewrite ArithmeticCallSyntax.invoke_subst in paid.
   exact (ArithmeticShiftConstructors.above G W R Zero a i b dst la rb (zero _ _) (transitive _ _ _ _ paid room)).
 - exact (LookupCut.weakening _ _ _ _ _ _ _ _ src lk rk).
Qed.
Print Assumptions variable.
