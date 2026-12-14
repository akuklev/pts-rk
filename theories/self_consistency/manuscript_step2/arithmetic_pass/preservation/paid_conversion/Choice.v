(** Choose the actual erasure of a substituted full classifier in the
    receiving bank. Only its full syntax and depth pay for recompression. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallSyntax ArithmeticNaturalTotality ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticFormulaActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureLifting Require Compact Frame.
From ManuscriptFixedSubstitute Require Endpoint.
From ManuscriptErasureSubstitute Require RawWrites.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R (Succ W)). Local Abbreviation six V H W R:=(TypingProgram.model V R (Succ W) H).
Definition amount t:=Exp(Storage.exponent t).
Lemma amount_sub t f:subst_term f(amount t)=amount(subst_term f t).
Proof. unfold amount,Storage.exponent;cbn[subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma erased_size G v t y (size:derives G(Le t(it 512 v)))(paid:derives G(Storage.paid t y)):
 derives G(Le y(it 768 v)).
Proof.
 eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid]|].
 pose proof(ArithmeticTermTowerBounds.expression_bound(amount(Var 0))G(fun _=>t)(it 512 v)(fun _=>size))as b.
 rewrite amount_sub in b;change(derives G(Le(amount t)(it(256+512)v)));rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma room G v:derives G(Le(Workspace.price(amount(it 514 v)))(it 1280 v)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(amount(Var 0))G(fun _=>it 514 v)(it 514 v)(fun _=>reflexive _ _))as b.
 rewrite amount_sub in b.
 change(derives G(Le(it 256(amount(it 514 v)))(it(256+(510+514))v)));rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone;rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem compact G v P L V H W R n t y
 (raw0:derives G(raw W R))(old:derives G(six V H W R))
 (dst:derives G(raw(it 1280 v)P))(joint:derives G(six(it 1536 v)L(it 1280 v)P))
 (depth:derives G(Le n(it 512 v)))(size:derives G(Le t(it 512 v)))(given:derives G(erases V H n t y)):
 derives G(And(Le y(it 768 v))(erases(it 1536 v)L n t y)).
Proof.
 pose (e:=fun i:nat=>nth i[V;H;W;R;it 514 v;it 1280 v;P;it 1536 v;L]Zero).
 pose (rw:=room G v).
 pose (tw:=transitive _ _ _ _ rw(ArithmeticTermTowerBounds.height_monotone 1280 1536 ltac:(lia) G v)).
 assert(inside:Frame.inside G e n t).
 { unfold Frame.inside,Frame.spent;change(derives G(Le(Add n t)(it(2+512)v)));rewrite ArithmeticTermTowerBounds.iterate_add.
   exact(ArithmeticTermTowerBounds.sum_bound G n t _ depth size). }
 pose (frame:=and_intro _ _ _ old (and_intro _ _ _ raw0 (and_intro _ _ _ dst (and_intro _ _ _ joint (and_intro _ _ _ rw tw))))).
 pose (found:=Compact.same G e n t y frame inside given).
 exact(and_intro _ _ _(erased_size G v t y size(and_right _ _ _ found))(and_left _ _ _ found)).
Qed.
Theorem with_substitution G v P L V H W R n k z w t b x Z
 (donor:derives G(raw W R))(given:derives G(six V H W R))(cut:derives G(Le k n))
 (op:derives G(erases V H n z w))(cl:derives G(erases V H(Succ n)t b))(full:derives G(RawWrites.sub W R k z t x))
 (dest:derives G(raw(it 1280 v)P))(receiver:derives G(six(it 1536 v)L(it 1280 v)P))
 (depth:derives G(Le n(it 512 v)))(size:derives G(Le x(it 512 v)))
 (use:forall J f W1 R1 y, moves G J f->derives J(raw W1 R1)->
  derives J(RawWrites.sub W1 R1(rn f k)(rn f w)(rn f b)y)->derives J(Le y(it 768(rn f v)))->
  derives J(erases(it 1536(rn f v))(rn f L)(rn f n)(rn f x)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Endpoint.construct G(Add V W)V H W R n k z w t b x Z (ArithmeticAdditionCancellation.extend_right _ _ _)
   (ArithmeticDigitBounds.extend_left _ _ _)donor given cut op cl full).
 intros J f T H' y mv raw1 six1 limit sub code.
 pose proof(mv _ dest)as dst;rewrite model_rename,ArithmeticTermTowerBounds.iterate_rename in dst.
 pose proof(mv _ receiver)as six';rewrite model_ren,!ArithmeticTermTowerBounds.iterate_rename in six'.
 pose proof(mv _ depth)as nd;pose proof(mv _ size)as xs;cbn[rename_formula]in nd,xs;rewrite ArithmeticTermTowerBounds.iterate_rename in nd,xs.
 pose (receipt:=compact J(rn f v)(rn f P)(rn f L)_ _ _ _(rn f n)(rn f x)y raw1 six1 dst six' nd xs code).
 exact(use J f _ T y mv raw1 sub(and_left _ _ _ receipt)(and_right _ _ _ receipt)).
Qed.
Theorem choose G v P L V H W R n k z w t b x Z
 (donor:derives G(raw W R))(given:derives G(six V H W R))(cut:derives G(Le k n))
 (op:derives G(erases V H n z w))(cl:derives G(erases V H(Succ n)t b))(full:derives G(RawWrites.sub W R k z t x))
 (dest:derives G(raw(it 1280 v)P))(receiver:derives G(six(it 1536 v)L(it 1280 v)P))
 (depth:derives G(Le n(it 512 v)))(size:derives G(Le x(it 512 v)))
 (use:forall J f y, moves G J f->derives J(Le y(it 768(rn f v)))->
  derives J(erases(it 1536(rn f v))(rn f L)(rn f n)(rn f x)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(with_substitution G v P L V H W R n k z w t b x Z donor given cut op cl full dest receiver depth size).
 intros J f _ _ y mv _ _ bound code;exact(use J f y mv bound code).
Qed.
Print Assumptions with_substitution.
Print Assumptions choose.
