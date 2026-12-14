(** Remove the impossible last alternative under the original local evidence
    x <= n. The variable-length continuation telescope is built on its list
    of numeral indices; the impossible branch occurs exactly once. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs DirectRFunctionalBounded.
From Pi1Limits Require Import GroundDegreeChallenge GroundDegreeObservation GroundDegreeObserverRank
 GroundDegreeTableSize GroundDegreeShape.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FiniteTables.
Unset Implicit Arguments.

Definition finite {k}(x:Term nat k) js :=
 map(fun j=>EqAt x(lift_closed(numeral j)))js.
Lemma shift_finite {k}(x:Term nat k) js:map shift(finite x js)=finite(shift x)js.
Proof. unfold finite;rewrite map_map;apply map_ext;intro;rewrite FunctionalBounded.shift_equality,<-lift_closed_shift;reflexivity. Qed.

Fixpoint strip js {k}(x p deny:Term nat k) : Term nat k:=
 match js with
 | []=>app p deny
 | j::rest=>lam(Neg(EqAt x(lift_closed(numeral j))))
   (strip rest (shift x)(app(shift p)V0)(shift deny))
 end.

Lemma strip_typed js:forall k(G:Ctx nat k)x p deny A,
 Typed G x(lift_closed Domain) -> Typed G p(FlatOr(finite x js++[A]))->
 Typed G deny(Neg A)->Typed G(strip js x p deny)(FlatOr(finite x js)).
Proof.
 induction js as [|j rest ih];intros k G x p deny A tx cases refutes.
 - exact(arrow_application _ _ _ _ _ cases refutes).
 - set (B:=EqAt x (lift_closed(numeral j))).
   change (Typed G(lam(Neg B)(strip rest (shift x)(app(shift p)V0)(shift deny)))
      (Arrow(Neg B)(FlatOr(finite x rest)))).
   assert(form:Typed G B(𝓤 6))by(apply FunctionalBounded.equality_formation;[exact tx|apply lift_closed_typed,Foundations.numeral_typed]).
   apply(tLam (neg_formation _ _ _ form));rewrite shift_flat,shift_finite.
   apply(ih _ _ _ _ _ (shift A)).
   + rewrite lift_closed_shift;exact(weakening RankSorts _ _ (Neg B) tx).
   + change (Typed G p(Arrow(Neg B)(FlatOr(finite x rest++[A]))))in cases.
     pose proof(weakening RankSorts _ _ (Neg B) cases)as moved.
     rewrite shift_arrow,shift_flat,map_app,shift_finite in moved.
     exact(arrow_application _ _ _ _ _ moved (tV (G & Neg B) fzero)).
   + rewrite <-shift_neg;exact(weakening RankSorts _ _ (Neg B) refutes).
Qed.

Definition reject {k} n (x gx bound:Term nat k):=
 let lo:=lift_closed(numeral(S n)) in let hi:=lift_closed(numeral n) in
 lam(LeAt lo x)
 (app(lift_closed(no_back n))(table_apply(lift_closed Law_order_trans)
   [shift lo;lift_closed(Kernel.observed_numeral(S n));shift x;shift gx;shift hi;
    lift_closed(Kernel.observed_numeral n);V0;shift bound])).

Lemma compose {k}(G:Ctx nat k)x y z gx gy gz p q:
 Typed G x(lift_closed Domain)->Typed G y(lift_closed Domain)->Typed G z(lift_closed Domain)->
 Typed G gx(GAt x)->Typed G gy(GAt y)->Typed G gz(GAt z)->
 Typed G p(LeAt x y)->Typed G q(LeAt y z)->
 Typed G(table_apply(lift_closed Law_order_trans)[x;gx;y;gy;z;gz;p;q])(LeAt x z).
Proof.
 intros tx ty tz hx hy hz hp hq.
 pose proof(lift_closed_typed G _ _ Foundations.Law_order_trans_typed)as H.
 change (Typed G (lift_closed Law_order_trans)
  (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
     (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
      (Arrow (LeAt (var (fsucc (fsucc fzero))) (var (fsucc fzero)))
        (Arrow (LeAt (var (fsucc fzero)) V0)
         (LeAt (var (fsucc (fsucc fzero))) V0)))))))))) in H.
 Foundations.feed_object H tx. Foundations.feed_arrow H hx.
 Foundations.feed_object H ty. Foundations.feed_arrow H hy.
 Foundations.feed_object H tz. Foundations.feed_arrow H hz.
 Foundations.feed_arrow H hp. Foundations.feed_arrow H hq. exact H.
Qed.
Lemma rank_number {k}(G:Ctx nat k)i:
 Typed G(lift_closed(Kernel.observed_numeral i))(GAt(lift_closed(numeral i))).
Proof. exact(lift_closed_typed G _ _ (Foundations.observed_numeral_typed i)). Qed.
Lemma reject_typed {k}(G:Ctx nat k)n x gx bound:
 Typed G x(lift_closed Domain)->Typed G gx(GAt x)->Typed G bound(LeAt x(lift_closed(numeral n)))->
 Typed G(reject n x gx bound)(Neg(LeAt(lift_closed(numeral(S n)))x)).
Proof.
 intros tx hx ub;unfold reject.
 set(A:=LeAt(lift_closed(numeral(S n)))x).
 apply(tLam (FunctionalBounded.order_formation G _ _ (lift_closed_typed G _ _ (Foundations.numeral_typed _)) tx)).
 rewrite <-lift_closed_shift,<-!lift_closed_shift.
 apply(arrow_application _ _ _ (LeAt(lift_closed(numeral(S n)))(lift_closed(numeral n)))).
 - exact(lift_closed_typed (G & A) _ _ (order_contradiction n)).
 - apply compose;try apply lift_closed_typed,Foundations.numeral_typed;try apply rank_number.
   + rewrite lift_closed_shift;exact(weakening RankSorts _ _ A tx).
   + rewrite <-FunctionalBounded.shift_observed;exact(weakening RankSorts _ _ A hx).
   + pose proof(tV (G & A) fzero)as v;change(Typed(G & A)V0(shift A))in v.
     unfold A in v;now rewrite FunctionalBounded.shift_order,<-lift_closed_shift in v.
   + pose proof(weakening RankSorts _ _ A ub)as v;now rewrite FunctionalBounded.shift_order,<-lift_closed_shift in v.
Qed.
Definition project {k} n (x gx ub branch:Term nat k):=strip(seq 0(S n))x branch(reject n x gx ub).
Theorem project_typed {k}(G:Ctx nat k)n x gx ub branch:
 Typed G x(lift_closed Domain)->Typed G gx(GAt x)->Typed G ub(LeAt x(lift_closed(numeral n)))->
 Typed G branch(CaseAt n x)->Typed G(project n x gx ub branch)(FlatOr(finite x(seq 0(S n)))).
Proof. intros;apply(strip_typed _ _ _ _ _ _ (LeAt(lift_closed(numeral(S n)))x));auto;now apply reject_typed. Qed.

Fixpoint binder_cost {k}(x:Term nat k)js:=match js with
 | []=>0 | j::rest=>3+nodes(Neg(EqAt x(lift_closed(numeral j))))+binder_cost x rest end.
Lemma binder_shift {k}(x:Term nat k) js:binder_cost(shift x)js=binder_cost x js.
Proof. induction js;cbn [binder_cost];auto.
 rewrite IHjs;unfold Neg,Arrow,EqAt;cbn [nodes];unfold shift;rewrite !nodes_rename,!lift_size;reflexivity. Qed.
Theorem strip_size js:forall k(x p deny:Term nat k),
 nodes(strip js x p deny)=binder_cost x js+1+nodes p+nodes deny.
Proof. induction js;intros;cbn [strip binder_cost nodes];[lia|].
 rewrite IHjs,binder_shift;cbn [nodes V0];unfold shift;rewrite !nodes_rename;lia. Qed.
Print Assumptions project_typed.
Print Assumptions strip_size.
