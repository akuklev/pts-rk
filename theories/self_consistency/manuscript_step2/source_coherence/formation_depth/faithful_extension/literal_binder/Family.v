(** The second premise of each typing binder lives in the extended context.
    Its actual position supplies comparison for every original-bank offer. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptFaithfulBinderWrites Require Trace.
From ManuscriptFaithfulArbitrary Require Position Physical.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupFull Require Rows.
From ManuscriptLookupInduction Require Query.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation old e op xs:=(fact(e 21)(Succ(e 20))op xs).
Definition rank (k:bool)(a:env):=if k then a 7 else a 8.
Definition label k (a:env):=tj(a 3)(ext(a 1)(a 4))(a 5)(unary TSort(rank k a)).
Lemma second k a:nth_error(RuleGraph.kids(Binders.rule k)a)1=Some(label k a).
Proof. destruct k;reflexivity. Qed.

Section Children.
Context (G:list formula)(W root:term).
Definition visible p:=(derives G(PhysicalOccurrence.occurs W root p)*derives G(Le p W))%type.
Local Lemma right x y(s:visible(pair_term x y)):visible y.
Proof.
 split;[exact(and_right _ _ _(PhysicalOccurrence.children G W root x y(fst s)(snd s)))|].
 exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G x y))(snd s)).
Qed.
Lemma family k a c p tail (s:visible(Binders.parent k a c(p::tail))):derives G(PhysicalOccurrence.occurs W root p).
Proof.
 pose(list:=right _ _ (right _ _ s)).
 pose(rest:=right _ _ list).
 exact(and_left _ _ _(PhysicalOccurrence.children G W root p(codes tail)(fst rest)(snd rest))).
Qed.
End Children.

Theorem literal G k t tags a c p tail source_tags W P V K D E
 (s:Source.data G k t tags a c(p::tail))
 (halves:derives G(Position.halves t))(tagger:derives G(Rows.tags(t 20)source_tags))
 (child:derives G(old t Tree[p;label k a]))
 (measured:derives G(Contract.context t tags(t 20)(t 21)W P V K(a 3)(ext(a 1)(a 4))D E)):
 derives G(Faithful.faithful(t 20)(t 21)source_tags W P V K(a 3)(ext(a 1)(a 4))D E).
Proof.
 pose(guard:=Binders.guard G k _ _ a(Source.guard s)).
 pose(guards:=ManuscriptLookupPhysical.Physical.from_guards _ _ _ _ guard).
 pose(depth:=fst(snd(snd(snd(snd guards))))).
 pose(num:=Trace.number G t tags(Source.world s)_ _ depth).
 pose(occ:=family G(t 20)(t 8)k a c p tail
  (Source.location s,Payment.within _ _ _ _ _ 0(Source.parent s))).
 exact(ManuscriptFaithfulArbitrary.Physical.literal G t tags source_tags W P V K(a 3)(ext(a 1)(a 4))D E
  Query.Origin.type_case(pair_term(a 5)(unary TSort(rank k a)))p(Succ(a 2))(Source.world s)halves tagger num child occ measured).
Qed.
Print Assumptions second.
Print Assumptions literal.
