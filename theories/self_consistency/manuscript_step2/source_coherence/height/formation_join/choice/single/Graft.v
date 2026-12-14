(** Attach a context extension to its measured declaration, then attach
    sort formation to that same context witness. Both nodes use the original
    checker. The output code is independent of the decoded sort value. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require SymbolicRules Symbolic.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require CostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticContextConstructors ArithmeticNumericFiniteModel ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ctx:=SymbolicRules.extend.
Local Abbreviation ax:=SymbolicRules.sort.
Local Abbreviation price:=Workspace.price.
Definition args (x:nat->term) value:=SymbolicRules.get
 [x 3;ext(x 1)(x 4);Succ(x 2);Zero;x 9;value;Zero;SymbolicRules.root ctx x;Succ(x 8)].
Definition key x:=SymbolicRules.root ax(args x Zero).
Definition height (x:nat->term):=Succ(Succ(x 8)).
Theorem write G W R V H B x value
 (raw:derives G(model W R(Succ W)))(depth:derives G(Depth.model V H))
 (rw:derives G(Le(price(price B))W))(dw:derives G(Le(price(price(price B)))V))
 (inputs:Workspace.small G x B)(guards:CostProgram.facts G W R(SymbolicRules.guards ctx x))
 (dec:derives G(row W R Natural[x 9;value]))
 (decl:derives G(row W R Tree[x 7;SymbolicRules.premise ctx x]))
 (measured:derives G(Depth.tree V H(x 7)(x 8))):
 derives G(And(row W R Tree[key x;tj(x 3)(ext(x 1)(x 4))(U(x 9))(U(nc 0))])(Depth.tree V H(key x)(height x))).
Proof.
 pose(grow:=fun z=>ArithmeticTermTowerBounds.increasing 256 G z).
 pose(context:=Symbolic.construct G W R V H B ctx x raw depth inputs
 (transitive _ _ _ _ (grow(price B))rw)(transitive _ _ _ _ (grow(price(price B)))dw)guards decl measured).
 assert(extquery:derives G(Le(invoke Context[Succ(x 2);ext(x 1)(x 4)])W)).
 { pose proof(Workspace.pay G(invoke Context[Succ(Var 2);ext(Var 1)(Var 4)]) x B ltac:(vm_compute;lia)inputs)as p.
   rewrite ArithmeticCallSyntax.invoke_subst in p;exact(transitive _ _ _ _ p(transitive _ _ _ _ (grow(price B))rw)). }
 pose(extctx:=ArithmeticContextConstructors.extension G W R(x 2)(x 1)(x 4) raw(fst(snd guards))(fst(snd(snd guards)))extquery).
 pose(z:=args x value).
 assert(small:Workspace.small G z(price B)).
 { intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];unfold z,args,SymbolicRules.get;cbn [nth].
   all:first[apply zero|solve[destruct i;apply zero]|exact(transitive _ _ _ _ (inputs 3)(grow B))|
   exact(transitive _ _ _ _ (inputs 9)(grow B))|
   exact(transitive _ _ _ _(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ raw(and_left _ _ _ dec)(and_right _ _ _ dec))
      (transitive _ _ _ _ (inputs 9)(grow B)))|
   exact(Workspace.pay G(ext(Var 1)(Var 4)) x B ltac:(vm_compute;lia)inputs)|
   exact(Workspace.pay G(Succ(Var 2)) x B ltac:(vm_compute;lia)inputs)|
   exact(Workspace.pay G(SymbolicRules.root ctx Var) x B ltac:(vm_compute;lia)inputs)|
   exact(Workspace.pay G(Succ(Var 8)) x B ltac:(vm_compute;lia)inputs)]. }
 exact(Symbolic.construct G W R V H(price B)ax z raw depth small rw dw
 (fst(snd(snd(snd(snd guards)))),(extctx,(dec,tt)))(and_left _ _ _ context)(and_right _ _ _ context)).
Qed.
Print Assumptions write.
