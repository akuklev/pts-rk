(** Rebuild the identical physical raw node in the original checker and
    height graph. The rule may be any original instruction with a Rule
    head. Every supplied proof is paired with its actual judgment. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingRows.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptObservationCost Require CostProgram Payment.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From PTSrk.SelfConsistency Require Import ArithmeticGroundClauseConstruction ArithmeticCheckerRules ArithmeticTreeCodes
 ArithmeticSourceTreeInduction ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticLocalAssignments ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R:= (model W R(Succ W)).
Local Abbreviation row W R q xs:= (fact R(Succ W)q xs).
Local Abbreviation get xs:= (fun i=>nth i xs Zero).
Definition node j r ps:=pair_term j(pair_term r(codes ps)).
Section Original.
Variables (G:list formula)(W R B:term).
Context (M:derives G(raw W R))(room:derives G(Le(Workspace.price B)W)).
Local Ltac pay tmpl vals h :=
 pose proof(Workspace.pay G tmpl vals B ltac:(vm_compute;lia) h)as cost;
 rewrite ArithmeticCallSyntax.invoke_subst in cost;exact(transitive _ _ _ _ cost room).
Lemma pair_bill op x y (sx:derives G(Le x B))(sy:derives G(Le y B)):derives G(Le(invoke op[x;y])W).
Proof.
 pose(a:=get[x;y]);assert(b:Workspace.small G a B)by(intros[|[|i]];first[exact sx|exact sy|destruct i;apply zero]).
 destruct op;match goal with |-derives _(Le(invoke ?q _)_)=>pay (invoke q [Var 0;Var 1]) a b end.
Qed.
Lemma children ps js (equal_length:length ps=length js)
 (pfit:derives G(Le(codes ps)B))(jfit:derives G(Le(codes js)B))
 (rows:forall i p j,nth_error ps i=Some p->nth_error js i=Some j->derives G(row W R Tree[p;j])):
 derives G(row W R Children[codes ps;codes js]).
Proof.
 revert js equal_length pfit jfit rows;induction ps as [|p ps ih];intros [|j js] size pf jf kids;try discriminate.
 - eapply(ArithmeticGroundClauseConstruction.original_instance G children_nil 1 W R (get[]) _);
   [reflexivity|exact M|intros [|i] _;apply zero|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(pair_bill _ _ _ pf jf)].
 - pose(one:=kids 0 p j eq_refl eq_refl).
   pose(more:=ih js ltac:(now inversion size)(Construct.right_bound _ _ _ _ pf)(Construct.right_bound _ _ _ _ jf)
      (fun i p' j'=>kids(S i)p' j')).
   eapply(ArithmeticGroundClauseConstruction.original_instance G children_cons 2 W R (get[p;codes ps;j;codes js]) _).
   + reflexivity.
   + exact M.
   + intros [|[|[|[|i]]]] _;first[exact(Payment.within _ _ _ _ _ 0 one)|exact(Payment.within _ _ _ _ _ 1 one)|
       exact(Payment.within _ _ _ _ _ 0 more)|exact(Payment.within _ _ _ _ _ 1 more)|destruct i;apply zero].
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + exact(CostProgram.values G W R [(Tree,[p;j]);(Children,[codes ps;codes js])](one,(more,tt))).
   + exact(pair_bill _ _ _ pf jf).
Qed.
Theorem original j r ps js (rule:derives G(row W R Rule[r;j;codes js]))
 (equal_length:length ps=length js)(fit:derives G(Le(node j r ps)B))(jsfit:derives G(Le(codes js)B))
 (rows:forall i p u,nth_error ps i=Some p->nth_error js i=Some u->derives G(row W R Tree[p;u])):
 derives G(row W R Tree[node j r ps;j]).
Proof.
 pose(jf:=Construct.left_bound _ _ _ _ fit).
 pose(pf:=Construct.right_bound _ _ _ _(Construct.right_bound _ _ _ _ fit)).
 pose(kids:=children ps js equal_length pf jsfit rows).
 eapply(ArithmeticGroundClauseConstruction.original_instance G tree_node 0 W R (get[j;r;codes ps;codes js]) _).
 - reflexivity.
 - exact M.
 - intros [|[|[|[|i]]]] _;first[exact(Payment.within _ _ _ _ _ 0 rule)|exact(Payment.within _ _ _ _ _ 1 rule)|
       exact(Payment.within _ _ _ _ _ 0 kids)|exact(Payment.within _ _ _ _ _ 1 kids)|destruct i;apply zero].
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - exact(CostProgram.values G W R [(Rule,[r;j;codes js]);(Children,[codes ps;codes js])](rule,(kids,tt))).
 - exact(pair_bill _ _ _ fit jf).
Qed.
End Original.
Theorem measured G W R V H B j r ps js h (M:derives G(raw W R))(D:derives G(Depth.model V H))
 (rw:derives G(Le(Workspace.price B)W))(dw:derives G(Le(Workspace.price B)V))
 (rule:derives G(row W R Rule[r;j;codes js]))(len:length ps=length js)
 (fit:derives G(Le(node j r ps)B))(jf:derives G(Le(codes js)B))(hf:derives G(Le h B))
 (rows:forall i p u,nth_error ps i=Some p->nth_error js i=Some u->derives G(row W R Tree[p;u]))
 (heights:forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p h)):
 derives G(And(row W R Tree[node j r ps;j])(Depth.tree V H(node j r ps)h)).
Proof. apply and_intro;[exact(original _ _ _ _ M rw _ _ _ _ rule len fit jf rows)|
 exact(Construct.node _ _ _ _ _ _ _ _ D dw hf fit heights)]. Qed.
Print Assumptions measured.
