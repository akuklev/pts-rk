(** The four original beta children use the actual grades. Both premises in
    the enlarged telescope share the identical appended digit and lifted donor. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutRequests CutBranches CutPlan CutState CutCollect CutCodomain CutSpine RuleGraph
  CutAppChildren CutAppDescent.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rel:=(CutCodomain.relation CutFrames.opened).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition regs d D n ds A B t u i j I J U r:env:=fun h=>nth h[d;D;n;ds;A;B;t;u;i;j;I;J;U;r]Zero.
Theorem children G mode e v s w tape n m dn dm l A B t u U r A' B' t' u' U' r' i j I J ps
 (a:=regs(w 0)(w 1)n dn A B t u i j I J U r)(a':=regs(w 2)(w 3)m dm A' B' t' u' i j I J U' r')
 (b:=CutAppDescent.below w dn dm l A A')(next:=CutAppDescent.next_tape e w tape dn dm l A A')
 (state:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (geometry:derives G(CutFrames.geometry e))(same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall h,h<13->derives G(Le(w h)(e 0)))(new_room:forall h,h<13->derives G(Le(b h)(e 0)))
 (tape_paid:derives G(Le tape(e 0)))(next_paid:derives G(Le next(e 0)))
 (small:Workspace.small G a'(e 7))(fee:derives G(Le(Workspace.price(e 7))(e 0)))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids RuleGraph.beta a))
 (nrow:derives G(row e Natural[w 0;n]))(mrow:derives G(row e Natural[w 2;m]))
 (sn:derives G(row e Natural[dn;Succ n]))(sm:derives G(row e Natural[dm;Succ m]))
 (raised:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))
 (nb:derives G(Le n(e 7)))(ctxfit:derives G(Le(b 3)(e 7)))(donorfit:derives G(Le l(e 7)))
 (dom:derives G(image mode e w A A'))(family:derives G(image mode e b B B'))
 (body:derives G(image mode e b t t'))(arg:derives G(image mode e w u u'))
 (di:derives G(image mode e w(sort i)(sort i)))(dj:derives G(image mode e b(sort j)(sort j))):
 forall h x,nth_error(RuleGraph.kids RuleGraph.beta a')h=Some x->
 CutBranches.port G rel mode e v(CutPlan.at_slot ps h)(CutPlan.at_slot(RuleGraph.kids RuleGraph.beta a)h)x.
Proof.
 pose(subtree:=fst(rows 1 ltac:(cbn;lia))).
 pose(new_prefix:=CutAppDescent.descend G mode e w tape(v 6)n m dn dm l A A'(CutPlan.at_slot ps 1)B(sort j)
   geometry setup prefix subtree nrow mrow sn sm dom raised nb(small 2)(small 3)ctxfit donorfit).
 intros h x slot;pose(yfit:=CutAppChildren.goal_budget _ _ _ _ small fee h x slot).
 destruct h as [|[|[|[|h]]]];[| | | |destruct h;discriminate].
 all:inversion slot;subst x.
 - exact(CutAppChildren.child _ _ _ _ _ _ w _ _ _ _ _ state setup same less prefix room(fst(rows 0 ltac:(cbn;lia)))yfit tape_paid dom di).
 - exact(CutAppChildren.child _ _ _ _ _ _ b _ _ _ _ _ state setup same less new_prefix new_room subtree yfit next_paid family dj).
 - exact(CutAppChildren.child _ _ _ _ _ _ b _ _ _ _ _ state setup same less new_prefix new_room(fst(rows 2 ltac:(cbn;lia)))yfit next_paid body family).
 - exact(CutAppChildren.child _ _ _ _ _ _ w _ _ _ _ _ state setup same less prefix room(fst(rows 3 ltac:(cbn;lia)))yfit tape_paid arg dom).
Qed.
Print Assumptions children.
