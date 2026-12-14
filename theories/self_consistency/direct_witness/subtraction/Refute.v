(** On every standard input, one of the two uniform observers turns a
    proof of an incorrect output constructor into Bottom. The numerical
    side condition selects the observer. No soundness oracle or bound
    on the fuel occurs in the resulting object term. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks AbstractRewriting DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables DirectRLogic.
From DirectWitness Require Import Machine Run Retained.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Standard.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Agreement Demand Laws AddressLaws.
From DirectSubtraction Require Import Threshold Counter Observe Lockstep Specialize.
Import Core CommonCodes Structural FiniteTables ListNotations.
Infix "∙" := app (at level 29, left associativity).
Definition board k := Observe.reg ∙ (@fuel 0 k).
Definition neg (t:closed_term) := Arrow t Bottom.
Definition identity := lam Bottom V0.
Definition expected (pos:bool) k := Arrow(if pos then Top else neg Bottom)
 (Arrow(if pos then Top else Arrow(board k)Top)(Arrow(neg Bottom)Bottom)).
Lemma board_typed k : Typed ε (board k)(𝓤 2).
Proof. assert(T:Typed ε reg(Arrow Run.cell(𝓤 2))) by Retained.check_term.
 eapply arrow_application;[exact T|unfold fuel;rewrite lift_closed_zero;apply Run.quote_typed]. Qed.
Lemma claim_typed f e y : Typed ε (claim f e y)(𝓤 7).
Proof. assert(T:Typed ε relation(Arrow Algebra.cell(Arrow Algebra.cell(Arrow Algebra.cell(𝓤 7))))) by exact ranked.
 unfold claim,at_;rewrite lift_closed_zero;repeat(eapply arrow_application;[|apply Algebra.quote_typed]);exact T. Qed.
Lemma expected_sorted pos k : exists l,Typed ε (expected pos k)(𝓤 l).
Proof. destruct pos; eexists;unfold expected,neg;
 repeat first [apply top_formation|apply Standard.bottom_sorted|apply board_typed|eapply Standard.arrow_sorted].  Qed.
Lemma read_mark t : mark ∙ Algebra.quote t =ᵝ if Agreement.bit t then Top else Bottom.
Proof. destruct t.
 - exact(Observe.mark0 0 (@Counter.rho 0 [])).
 - exact(Observe.markS 0 (Counter.rho [Run.empty;Run.empty;Algebra.quote t1;Algebra.quote t2])).
Qed.
Lemma exposed pos f e y : Agreement.bit y=pos ->
 (if pos then count e<=count f else count f<count e) ->
 tests pos (fuel(count f))(gen(count f))(Algebra.quote f)(Algebra.quote e)(Algebra.quote y)
 =ᵝ expected pos(count f).
Proof.
 intros sign mismatch;pose proof(read_mark y) as M;rewrite sign in M.
 destruct pos; unfold tests,expected,neg;apply arrow_beta.
 - exact M.
 - apply arrow_beta.
   + assert(Y:0<count y) by (destruct y;cbn in *;try discriminate;lia).
     pose proof(@Observe.fork_result 0 (count f) f y eq_refl Y) as H;
       unfold iterated in H;rewrite !lift_closed_zero in H;exact H.
   + apply arrow_beta;[apply arrow_beta|reflexivity];[|reflexivity].
     pose proof(@Observe.few 0 (count f)e mismatch) as H;
       unfold iterated in H;rewrite !lift_closed_zero in H;exact H.
 - apply arrow_beta;[exact M|reflexivity].
 - apply arrow_beta.
   + apply beta_pi;[reflexivity|].
     pose proof(@Observe.many 1 (count f)e V0 mismatch) as H;unfold use,iterated,fuel,gen in *.
     rewrite <- (lift_closed_zero(Algebra.quote e)) at 1.
     rewrite <- !lift_closed_shift;exact H.
   + apply arrow_beta;[apply arrow_beta|reflexivity];[|reflexivity].
     pose proof(@Observe.few 0 (count f)f (Nat.le_refl _)) as H;
       unfold iterated in H;rewrite !lift_closed_zero in H;exact H.
Qed.
Definition guard pos := if pos:bool then top_proof else identity.
Definition answer pos k := if pos:bool then top_proof else lam(board k)(lift_closed top_proof).
Lemma arguments pos k :
 Typed ε (guard pos)(if pos then Top else neg Bottom) /\
 Typed ε (answer pos k)(if pos then Top else Arrow(board k)Top) /\ Typed ε identity(neg Bottom).
Proof. assert(I:Typed ε identity(neg Bottom)) by Retained.check_term.
 destruct pos;repeat split;try exact top_inhabited;try exact I.
 apply(tLam(board_typed k)). rewrite <- (lift_closed_zero Top),<-lift_closed_shift;apply lift_closed_typed,top_inhabited.
Qed.
Definition program pos f e y :=
 let k:=count f in let run:=apply5 pos(fuel k)(gen k)(Algebra.quote f)(Algebra.quote e)(Algebra.quote y) in
 lam(claim f e y)(shift run ∙ V0 ∙ lift_closed(guard pos) ∙ lift_closed(answer pos k) ∙ lift_closed identity).
Lemma drop_count f e : count(drop f e)=count e-count f.
Proof. revert e;induction f as [|l _ r IH];intro e;[cbn;lia|]. cbn [drop count];rewrite IH;destruct e;cbn;lia. Qed.
Theorem wrong_root f e y : Agreement.bit y <> Agreement.bit(run strip(Machine.fork f e)) ->
 Typed ε (program(Agreement.bit y)f e y)(Arrow(claim f e y)Bottom).
Proof.
 intro wrong;set(pos:=Agreement.bit y). set(k:=count f).
 pose proof(drop_count f e) as D.
 assert(M:if pos then count e<=count f else count f<count e).
 { unfold pos. rewrite <-Lockstep.original in wrong. destruct y;destruct(drop f e);cbn in *;try congruence;lia. }
 destruct(expected_sorted pos k) as [l E]. pose proof(claim_typed f e y) as F.
 pose proof(Specialize.ground pos k f e y) as T.
 assert(H:Typed ε (apply5 pos (fuel k)(gen k)(Algebra.quote f)(Algebra.quote e)(Algebra.quote y)) (Arrow(claim f e y)(expected pos k))).
 { eapply tConv;[exact T|eapply Standard.arrow_sorted;[exact F|exact E]|].
   apply arrow_beta;[reflexivity|apply exposed;[reflexivity|exact M]]. }
 destruct(arguments pos k) as [A [B C]]. apply(tLam F).
 pose proof(weakening RankSorts _ _ (claim f e y) H) as W.
 unfold expected in W;rewrite !NegativeLogic.shift_arrow in W.
 pose proof(arrow_application _ _ _ _ _ W (tV _ fzero)) as W0.
 assert(under:forall t U,Typed ε t U -> Typed (ε & claim f e y)(lift_closed t)(shift U)).
 { intros t U P;rewrite <- (lift_closed_zero U),<-lift_closed_shift;exact(lift_closed_typed _ _ _ P). }
 pose proof(arrow_application _ _ _ _ _ W0 (under _ _ A)) as W1.
 pose proof(arrow_application _ _ _ _ _ W1 (under _ _ B)) as W2.
 exact(arrow_application _ _ _ _ _ W2 (under _ _ C)).
Qed.
Print Assumptions exposed.
Print Assumptions wrong_root.
