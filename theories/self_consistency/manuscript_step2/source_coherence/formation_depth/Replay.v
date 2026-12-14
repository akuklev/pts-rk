(** Depth receipts for the actual witnesses returned by weighted thinning,
    cut and changed-binder replay, independently of their rule of use. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptFormationDepth Require Import Transform Cut Change Lookup Quoted Receipt.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation qt:=ExplicitProofChecker.quote_typing.
Definition receipt {n D t T}(p:@E.typ n D t T) limit:Type:=
 ((ExplicitProofChecker.check(qt p)=true)*
 (forall G V H,derives G(Depth.model V H)->derives G(Le(Workspace.price(Receipt.base p))V)->
 derives G(And(Depth.tree V H(literal(qt p))(numeral(ht p)))(Le(numeral(ht p))(numeral limit)))))%type.
Definition certify {n D t T}(p:@E.typ n D t T) limit (bound:ht p<=limit):receipt p limit.
Proof.
 split;[exact(proj2(ExplicitProofChecker.typing_quotation_checked _ _ _ _ p))|].
 intros G V H M room;apply and_intro;[|apply ArithmeticNumeralDeductions.order,bound].
 eapply(fst(snd Quoted.certificate)_ _ _ _ p _ _ _ _ M room);[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition thinning {n m G D t T}(p:@E.typ n G t T)(rho:Fin n->Fin m)
 (thin:Cut.thin G D rho)(dst:E.wf D):
 sigT(fun out:E.typ D(rename rho t)(rename rho T)=>receipt out(hw dst+ht p)).
Proof. destruct(Cut.rename_paid p rho thin dst)as [v cost];exists v;apply certify,cost. Defined.
Definition cut {n G u A t T}(arg:@E.typ n G u A)(body:E.typ(Context.cons G A)t T):
 sigT(fun out:E.typ G(subst t u)(subst T u)=>receipt out(hw(ctx_of arg)+(1+ht arg)*ht body)).
Proof. destruct(Cut.ty arg body)as [v cost];exists v;apply certify,cost. Defined.
Definition binder {n G A R a}(dst:@E.wf(S n)(Context.cons G R))(back:E.equal G R A(𝓤 a))
 {m}(xs:Change.suffix(S n)m){t T}(body:E.typ(Change.extend xs(Context.cons G A))t T):
 sigT(fun out:E.typ(Change.extend xs(Context.cons G R))t T=>receipt out(hw dst+(1+he back)*ht body)).
Proof. destruct(Change.move_t dst back xs body)as [v cost];exists v;apply certify,cost. Defined.
Print Assumptions thinning.
Print Assumptions cut.
Print Assumptions binder.
