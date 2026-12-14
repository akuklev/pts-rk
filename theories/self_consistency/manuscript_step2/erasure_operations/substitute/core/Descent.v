(** Spend a real tower digit, allocate its two least models, and obtain a
    bounded donor packet for the recursive binder call. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticModelCarrier
 ArithmeticFiniteSetActions ArithmeticExponentLaws ArithmeticProductComparison ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites CarryState NextWitness.
From ManuscriptErasureSubstitute Require OperandDonor Carry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap t:=(ArithmeticFiniteSetActions.capacity(Succ t)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.

Lemma cap_mono G t u (le:derives G(Le t u)):derives G(Le(cap t)(cap u)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;
 [apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,le]. Qed.

Definition pack G L z F n k w u b r h v
 (max_room:derives G(Le(maximum z)L))(table_room:derives G(Le(cap(maximum z))L))
 (rb:derives G(Le r(cap b)))(hb:derives G(Le h(cap b)))
 (link:derives G(shifted b r w v))(s:derives G(state z F(Succ n)(Succ k)u v b r h)):
 derives G(packet L z F n k w u).
Proof.
 pose(bs:=CarryState.below _ _ _ _ _ _ _ _ _ _ s).
 pose(bL:=transitive _ _ _ _ bs max_room).
 pose(tL:=transitive _ _ _ _ (cap_mono _ _ _ bs)table_room).
 pose(a:=fun j=>nth j[b;r;h;v]Zero).
 apply(NextWitness.put _ _ _ _ _ _ _ _ a).
 - intros [|[|[|[|j]]]] ok;cbn [a nth];try lia.
   + exact bL.
   + exact(transitive _ _ _ _ rb tL).
   + exact(transitive _ _ _ _ hb tL).
   + exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 link))bL).
 - exact(and_intro _ _ _ link s).
Qed.

Definition at_width G L z F n k u w u' b r h B
 (max_room:derives G(Le(maximum z)L))(table_room:derives G(Le(cap(maximum z))L))
 (old:derives G(state z F n k u w b r h))(link:derives G(shifted b r u u'))
 (upper:derives G(Le B(maximum z)))(digit:derives G(selected OperandDonor.stride z(Succ k)B))
 (budget:derives G(Le(it OperandDonor.stride b)B)):
 derives G(packet L z F n k w u').
Proof.
 eapply(OperandDonor.models G B);intros J f rb hb mv br bh raw six.
 rewrite packet_ren.
 pose proof(mv _ old)as s;rewrite state_ren in s.
 pose proof(mv _ link)as l;rewrite Carry.shifted_ren in l.
 pose proof(mv _ digit)as d;rewrite selected_ren in d.
 pose proof(mv _ budget)as paid;cbn[rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 eapply(Carry.advance J _ _ _ _ _ _ _ _ _ _ _ _ _ _ s (mv _ upper)d paid raw six l).
 intros I g v mg shift next;rewrite packet_ren.
 refine(pack I _ _ _ _ _ _ _ _ _ _ v _ _ _ _ shift next).
 Unshelve. all:first[exact(mg _ (mv _ max_room))|exact(mg _ (mv _ table_room))|exact(mg _ br)|exact(mg _ bh)].
Qed.

Theorem enter G L z F R V H n k t a u w u' b r h
 (max_room:derives G(Le(maximum z)L))(table_room:derives G(Le(cap(maximum z))L))
 (tower:derives G(valid z))(horizon:derives G(Le(index OperandDonor.stride z V)(top z)))
 (source:derives G(erases V H(Succ n)t a))(cut:derives G(Le k n))
 (base:derives G(model F R(Succ F)))(full:derives G(shifted F R u u'))(old:derives G(state z F n k u w b r h)):
 derives G(packet L z F n k w u').
Proof.
 pose(l:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (CarryState.include_raw _ _ _ _ _ _ _ _ _ _ old)
   base (CarryState.raw _ _ _ _ _ _ _ _ _ _ old)full).
 eapply(OperandDonor.next _ _ _ _ _ _ _ _ _ _ tower horizon source cut(CarryState.current _ _ _ _ _ _ _ _ _ _ old)).
 intros J f B mv upper digit budget;rewrite packet_ren.
 pose proof(mv _ old)as s;rewrite state_ren in s.
 pose proof(mv _ l)as link;change(derives J(rename_formula f(shifted b r u u')))in link;rewrite Carry.shifted_ren in link.
 exact(at_width J (rn f L)(map_window(rn f)z)(rn f F)(rn f n)(rn f k)(rn f u)(rn f w)(rn f u')(rn f b)(rn f r)(rn f h) B (mv _ max_room)(mv _ table_room)s link upper digit budget).
Qed.
Print Assumptions enter.
