(** Recover the paid left declaration from the domain equality of a
    dependent congruence, then weaken a second measured judgment through it. *)
From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationEquality Require Joint.
From ManuscriptEqualityDeclaration Require Declaration.
From ManuscriptFormationOffer Require Measured Publish.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptStandaloneWeak Require Input Site Endpoint.
From ManuscriptWeakHorizon Require Horizon.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax
 ArithmeticHornInstanceSyntax ArithmeticTypedSourceTreeViews ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).

Definition registers (a v:env) t B old h i:=
  nth i [a 0;a 1;a 2;a 3;a 4;v 0;v 4;v 1;v 5;t;B;old;h] Zero.

Lemma extension G W R k a
  (binder:k=RuleGraph.product_eq \/ k=RuleGraph.lambda_eq)
  (guard:derives G(RuleGraph.guard W R k a)):
  (derives G(row W R Natural[a 0;a 2])*derives G(row W R Context[a 2;a 1])*
   derives G(row W R Scope[a 2;a 4])*derives G(row W R Natural[a 3;Succ(a 2)]))%type.
Proof.
  destruct k;try solve[exfalso;destruct binder;discriminate];unfold RuleGraph.guard in guard;
    cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
      ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_lambda_equality
      make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in guard;
    rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard;cbn [map subst_term]in guard.
  all: repeat split;let rec pick r:= first[exact(and_left _ _ _ r)|let h:=constr:(and_right _ _ _ r)in pick h]in pick guard.
Qed.

Theorem from_child G k (a e:env) p q ps index c W R z t B old h Z
  (binder:k=RuleGraph.product_eq \/ k=RuleGraph.lambda_eq)
  (first:nth_error ps 0=Some p)(slot:nth_error ps index=Some q)
  (physical:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)(codes ps)))c))
  (tables:derives G(Publish.models e))(source:derives G(Le W z))
  (raw_room:derives G(Le z(e 0)))(depth_room:derives G(Le z(e 3)))
  (guard:derives G(RuleGraph.guard(e 0)(e 1)k a))
  (row0:derives G(row W R Tree[p;hd Zero(RuleGraph.kids k a)]))
  (prior:derives G(PacketSchedule.packet Joint.joint z p(hd Zero(RuleGraph.kids k a))))
  (old_row:derives G(row(e 0)(e 1)Tree[old;tj(a 0)(a 1)t B]))
  (measure:derives G(Depth.tree(e 3)(e 4)old h))(charge:derives G(Le h q))
  (use:forall J f,mv G J f->forall v,
    let b:=registers(act f a)v(rn f t)(rn f B)(rn f old)(rn f h)in
    derives J(Measured.data(act f(Declaration.receiver e a p))v)->
    derives J(And(Endpoint.result(rn f(e 0))(rn f(e 3))b)(Le(Site.height b)(rn f c)))->
    derives J(rename_formula f Z)):derives G Z.
Proof.
  pose(bounds:=fun (d:term) (proof:derives G(Le d p))=>
    Horizon.parent G _ _ ps 0 index p q (fun i=>if Nat.eqb i 8 then d else h) c
      first slot proof charge physical).
  (* Keep the arithmetic statement over the actual first slot under a move. *)
  pose(bill:=bounds p(reflexive _ _)).
  eapply(Declaration.from_child G k a e p ps c c W R z Z binder first physical(reflexive _ _)
    tables source raw_room depth_room row0 prior).
  intros J f move v selected _. apply(use J f move v selected).
  pose proof(move _ guard)as gd;rewrite Envelope.guard_ren in gd.
  destruct(extension J _ _ k(act f a)binder gd)as [[[num ctx]sc]ds].
  pose proof(move _ old_row)as tr;rewrite fact_rename in tr;cbn[map]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
  pose proof(move _ measure)as dep;unfold Depth.tree in dep;rewrite DepthView.row_ren in dep.
  pose proof(move _ tables)as dst;rewrite Publish.models_ren in dst.
  pose(formed:=and_left _ _ _ selected).
  pose(vrows:=and_right _ _ _ selected).
  apply and_intro.
  - eapply Endpoint.from_typing;[exact(and_left _ _ _ dst)|exact(and_right _ _ _(and_right _ _ _ dst))|].
    constructor.
    + exact(num,(ctx,(sc,(and_left _ _ _(and_right _ _ _ formed),(ds,tt))))).
    + exact(and_left _ _ _ formed).
    + exact(and_left _ _ _ vrows).
    + exact tr.
    + exact dep.
  - change(derives J(Le(Add(Succ(v 5))(rn f h))(rn f c))).
    eapply transitive;[|exact(move _ bill)].
    apply ArithmeticAdditionOrder.left_monotone,ArithmeticSuccessorDeductions.successor_monotone.
    exact(and_right _ _ _ vrows).
Qed.
Print Assumptions from_child.
