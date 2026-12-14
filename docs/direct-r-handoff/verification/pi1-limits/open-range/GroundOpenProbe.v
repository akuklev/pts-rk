(** One parameter, an actual free PTS variable, and a motive under a further
    quantifier. Expand the handler arguments, head, branch signs and costs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax DirectRFoundations.
From Pi1Limits Require GroundDegreeNormal GroundProofSequent GroundProofArguments
 GroundDegreeBoundedRealizer GroundDegreeBoundedSize GroundOpenCases GroundOpenRange.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition predicate {k} (t a:term k) :=
 universal(implication(less_equal(variable fzero)(trename fsucc t))
                      (less_equal(variable fzero)(trename fsucc a))).
Definition motive:formula 4:=predicate(variable fzero)(variable(fsucc(fsucc(fsucc fzero)))).
Definition at_live:formula 3:=predicate(variable(fsucc fzero))(variable(fsucc(fsucc fzero))).
Definition at_digit:formula 3:=predicate(variable fzero)(variable(fsucc(fsucc fzero))).
Definition grade flag:=Nat.max 45(GroundProofSequent.limit _ _ _ (GroundOpenCases.conflict motive flag)).
Definition code flag:=GroundProofSequent.operator _ _ _ (GroundOpenCases.conflict motive flag).
Definition used {n} flag (a good_a x good_x l r:Term nat n)i:=
 app(app(app(app(app(app(app(app(lift_closed(code flag))a)good_a)x)good_x)
 (lift_closed(Codes.numeral i)))(lift_closed(Foundations.admitted_numeral i)))l)r.
Definition raw {n} flag N (a ga x gx h:Term nat n) l r:=
 fold_left (@app nat n)(map(fun i=>used flag a ga x gx(l i)(r i)i)(seq 0(S N)))
 (app(app(app(lift_closed(GroundDegreeBoundedRealizer.bounded_term N))x)gx)h).
Definition priced {n} flag N (a ga x gx h:Term nat n) C :=
 GroundDegreeBoundedSize.budget N+nodes x+nodes gx+nodes h+3+
 S N*(1+nodes(code flag)+(0+nodes a+nodes ga+2)+nodes x+nodes gx+2+
 3*GroundProofArguments.coefficient*(S N)^2+2+C).
Definition values {n} (x a:Term nat n)i :=
 fin_match(lift_closed(Codes.numeral i))(fin_match x(fin_match a (@GroundProofArguments.vacant n))).
Definition has {n} (G:Ctx nat n) flag t T:=Typed G t T /\ GroundDegreeNormal.live G t(grade flag).

Theorem at_variable {n} (G:Ctx nat n)(j:Fin n) flag N a ga gx h l r C
 (world:@wf nat RankSorts n G)
 (subject:has G flag(var j)(lift_closed Codes.Domain))
 (guard:has G flag gx(Codes.GoodAt(var j)))
 (leq:has G flag h(Codes.LeAt(var j)(lift_closed(Codes.numeral N))))
 (parameter:has G flag a(lift_closed Codes.Domain))(admit_a:has G flag ga(Codes.GoodAt a))
 (rows:forall i,i<=N ->
  has G flag(l i)(translate_formula(if flag then at_live else FunctionalSyntax.neg at_live)(values(var j)a i)) /\
  has G flag(r i)(translate_formula(if flag then FunctionalSyntax.neg at_digit else at_digit)(values(var j)a i)) /\
  S(nodes(l i)+S(nodes(r i)+0))<=C):
 let t:=raw flag N a ga(var j)gx h l r in
 has G flag t(lift_closed Codes.Bottom) /\ nodes t<=priced flag N a ga(var j)gx h C.
Proof.
 pose(env:=fin_match a (@GroundProofArguments.vacant n)).
 pose(ge:=fin_match ga (@GroundProofArguments.vacant n)).
 assert(vars:forall i,has G flag(env i)(lift_closed Codes.Domain)).
 { intros i;dependent elimination i as[fzero|fsucc empty];[exact parameter|inversion empty]. }
 assert(goods:forall i,has G flag(ge i)(Codes.GoodAt(env i))).
 { intros i;dependent elimination i as[fzero|fsucc empty];[exact admit_a|inversion empty]. }
 assert(bills:forall i,i<=N -> Forall2(fun P t=>has G flag t(translate_formula P(values(var j)a i)))
  (GroundOpenCases.ports motive flag)[l i;r i] /\ GroundProofSequent.cost[l i;r i]<=C).
 { intros i small;destruct(rows i small)as[L[R size]]. split;[|exact size].
   destruct flag;constructor;[exact L|constructor;[exact R|constructor]|exact L|constructor;[exact R|constructor]]. }
 destruct(GroundOpenRange.decision motive flag N G (var j) gx h env ge (fun i=>[l i;r i])
  (grade flag) C world (Nat.le_refl _) subject guard leq vars goods bills)as[ty[active bound]].
 exact(conj(conj ty active)bound).
Qed.
Definition forward {n} G (j:Fin n):=at_variable G j true.
Definition backward {n} G (j:Fin n):=at_variable G j false.
Print Assumptions forward.
Print Assumptions backward.
