(** A standard upper bound on every lambda stamp, including latent ones.
    Its value depends only on the chosen finite decoration. *)
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions.
From ManuscriptDegreeDescent Require CapPrices DegreeCaps.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptArithmeticDecoration Require SubjectTags.
From Pi1Limits Require Export FixedDegreeQuoteRoom.

Fixpoint degree {n} (s:marked n) : nat :=
 match s with mlam a b _ t => Nat.max (ScopedEvaluation.rank a b) (degree t)
 | mapp f u => Nat.max(degree f)(degree u) | _ => 0 end.
Definition marks {n}(s:marked n) := literal(encode_term(labels s)).
Definition full_wire {n}(s:marked n) := SixCode.wire(ActiveLabels.subject s).
Definition capped {n}(s:marked n) d (b:env) :=
 DegreeCaps.cap (b 6)(b 7)(full_wire s)(marks s)(numeral d)(numeral d).

Ltac cap_case tag xs jobs :=
 let all:=constr:((room (Workspace.price(ObserverRows.sum xs)),jobs)) in using_jobs all;
 let m:=match goal with h:derives _ (Bank.models _) |- _ => constr:(h) end in
 apply (CapPrices.funded _ _ _ _ _ tag (ProbeApplication.registers xs)(ObserverRows.sum xs)
          (capmodel _ _ m));[intro j;apply ObserverRows.at_sum|
 match goal with H:widths _ _ _ |- _ => exact(H 6 ltac:(cbn;auto)) end| | |].

Definition realize n (s:marked n) : forall d, degree s<=d -> port(capped s d).
Proof.
 induction s as [n i|n a b A B|n i|n a b A t ih|n f left u right]; intros d fits.
 - cap_case DegreeCaps.sort_node constr:([numeral d;numeral d;nc i]) constr:(tt);
   first [exact tt|apply eq_reflexivity].
 - cap_case DegreeCaps.product_node constr:([numeral d;numeral d;
     TypingProgram.ap(TypingProgram.ap(TypingProgram.sort(nc a))(TypingProgram.sort(nc b)))(SixCode.wire A);
     SixCode.wire B]) constr:(tt);first [exact tt|apply eq_reflexivity].
 - cap_case DegreeCaps.var_node constr:([numeral d;numeral d;nc(fin_number i)]) constr:(tt);
   first [exact tt|apply eq_reflexivity].
 - cbn [degree] in fits.
   cap_case DegreeCaps.lambda_node constr:([numeral d;numeral d;SixCode.wire A;full_wire t;nc a;nc b;
     marks t;numeral d;numeral a;numeral b;numeral(ScopedEvaluation.rank a b)])
    constr:((ih d ltac:(lia),(number_job a,(number_job b,(max_job (S a) b,tt))))).
   + split;[assumption|exact tt].
   + repeat split;first [assumption|exact tt].
   + apply ArithmeticNumeralDeductions.order;lia.
 - cbn [degree] in fits.
   cap_case DegreeCaps.app_node constr:([numeral d;numeral d;full_wire f;full_wire u;marks f;marks u;numeral d])
       constr:((left d ltac:(lia),(right d ltac:(lia),tt))).
   + repeat split;first [assumption|exact tt].
   + exact tt.
   + apply eq_reflexivity.
Defined.
Print Assumptions realize.
