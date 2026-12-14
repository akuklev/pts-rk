(** Recover the exact predecessor proof beneath the declaration for an IH
    indexed by context proofs. Decode the singleton physical child list. *)
From Stdlib Require Import List Lia.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Extension Step.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptFormationOperator Require Packet Reserve Side.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptFormationGraph Require RuleGraph MeasuredGraft GraftBudget CutWalk.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticDomainSyntax
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticCallSyntax
 ArithmeticCallCongruence ArithmeticTreeCodes ArithmeticCallBounds ArithmeticClauseRenaming.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation node:=RuleGraph.extend.

Lemma clock G z d D X b c (inc:le G b c)(prior:derives G(Reserve.typed z d D X b)):
 derives G(Reserve.typed z d D X c).
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ prior);intros J f m inner room packet.
 rewrite Reserve.moved;eapply Reserve.put;[exact room|].
 eapply(ManuscriptFormationOperator.Packet.read _ _ _ _ _ _ _ packet);intros K u v a fits data.
 rewrite ManuscriptFormationOperator.Packet.moved;eapply ManuscriptFormationOperator.Packet.put;[exact fits|].
 exact(and_intro _ _ _ (and_left _ _ _ data)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ data))
  (Side.height _ _ _ _ _ _ _ _ (v _ (m _ inc))(and_right _ _ _(and_right _ _ _ data))))).
Qed.
Definition prefix G W R q (a:env) c:=forall J f, mv G J f->forall b j X,
 le J b(rn f c)->derives J(row(rn f W)(rn f R)Tree[b;cj(rn f(a 0))(rn f(a 1))])->
 derives J(row(rn f W)(rn f R)Lookup[rn f(a 1);j;X])->
 derives J(Reserve.typed(rn f q)(rn f(a 0))(rn f(a 1))X b).
Theorem incoming G W R q a c (src:derives G(raw W R))
 (child:derives G(row W R Tree[c;Physical.declaration a]))(ih:prefix G W R q a c):
 Extension.incoming G W R q a c.
Proof.
 pose(found:=Physical.prefix _ _ _ _ _ src child).
 intros J f m j X tail. pose proof(m _ found)as origin;rewrite ArithmeticTypedSourceContextOrigin.found_rename in origin.
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ origin);intros K u b v below wf.
 rewrite Reserve.moved;pose proof(v _ tail)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk.
 repeat rewrite ArithmeticEquality.rename_term_comp in lk;repeat rewrite ArithmeticEquality.rename_term_comp in wf;
 repeat rewrite ArithmeticEquality.rename_term_comp in below;repeat rewrite ArithmeticEquality.rename_term_comp.
 apply(clock _ _ _ _ _ b _ below).
 refine(ih K(fun i=>u(f i)) _ b(rn u j)(rn u X)below wf lk).
 intros F proof;pose proof(v _ (m _ proof))as both;rewrite ArithmeticDomainSyntax.rename_formula_comp in both;exact both.
Qed.
Definition stamp (a:env) cs:=pair_term(RuleGraph.label node a)(pair_term(RuleGraph.key node a)cs).
Lemma stamp_ren a cs f:rn f(stamp a cs)=stamp(act f a)(rn f cs).
Proof. unfold stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.

Theorem rule_extend G W R q a root cs i Y z (src:derives G(raw W R))
 (grow:le G W q)(fee:le G(it Schedule.levels q)z)
 (guard:derives G(RuleGraph.guard W R node a))(wire:derives G(Eq(stamp a cs)root))
 (forest:derives G(row W R Children[cs;codes[Physical.declaration a]]))
 (hit:derives G(row W R Lookup[ext(a 1)(a 4);i;Y]))
 (ih:forall J f,mv G J f->forall c,derives J(Eq(codes[c])(rn f cs))->
 derives J(row(rn f W)(rn f R)Tree[c;Physical.declaration(act f a)])->
 prefix J(rn f W)(rn f R)(rn f q)(act f a)c):
 derives G(Reserve.typed z(a 3)(ext(a 1)(a 4))Y root).
Proof.
 eapply(TagInductionChildren.open_list 1 G W R cs [Physical.declaration a] _ eq_refl src forest).
 intros J f m [|c [|extra rest]] length0 eq trees;try discriminate.
 pose proof(trees 0 ltac:(lia))as tr;cbn [nth]in tr;rewrite Extension.decl_ren in tr.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ fee)as size;cbn [rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 pose(prior:=incoming _ _ _ _ _ _ old tr(ih J f m c eq tr)).
 pose(answer:=Extension.from_child J _ _ _ (act f a)c(rn f i)(rn f Y)(rn f z)old(m _ grow)size gd tr lk prior).
 rewrite Reserve.moved,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ wire)as physical;cbn [rename_formula]in physical;rewrite stamp_ren in physical.
 eapply clock;[|exact answer].
 eapply right_equality;[exact physical|]. eapply right_equality;[|apply reflexive].
 unfold Step.parent,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node,stamp.
 do 2 (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|]);exact eq.
Qed.
Print Assumptions incoming.
Print Assumptions rule_extend.
