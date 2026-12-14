(** A fixed ignored operand. Every formed arrow with ground codomain is
    observed with the same operand proof; covering it can force unbounded cost. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
From ObserverExpansion Require DemandWalk MeasuredQuote DemandCost.
Import ListNotations StructuralCodes.
Definition env0 (_:Fin 0) (_:token):=false.
Definition sort0 {n}:Term nat n:=𝓤 0.
Definition operand:Term nat 0:=lam sort0 sort0.
Definition body:Term nat 1:=sort0.
Definition before:=Atom CSort.
Definition operand_proof:=Pair (Atom CAbstraction) before.
Definition demand n:=arrow (repeat ground n) ground.
Definition total xs:=4+2*list_sum(map mass xs)+length xs.
Definition saturated B xs:=forall q e k,
 ArithmeticTreeCodes.encode (encode_token q)<=B -> ArithmeticTreeCodes.encode e<=B ->
 check 0 operand env0 q e=Some k -> In q xs.
Lemma repeat_mass n:list_sum(map mass (repeat ground n))=n.
Proof. induction n as [|n ih];[reflexivity|change (1+list_sum(map mass (repeat ground n))=S n);rewrite ih;lia]. Qed.
Lemma demand_mass n:mass (demand n)=n+2.
Proof. cbn [demand mass];rewrite repeat_mass;lia. Qed.
Lemma wanted n:check 0 operand env0 (demand n) operand_proof=Some (n+3).
Proof. change (Some (mass (demand n)+1)=Some (n+3));rewrite demand_mass;f_equal;lia. Qed.
Lemma operand_charge q e j (H:check 0 operand env0 q e=Some j):j=mass q+1.
Proof. destruct q as [|xs q],e as [t|[t|] w];cbn [operand check] in H;try discriminate;destruct t;try discriminate.
 destruct q as [|ys q],w as [t|];try discriminate;destruct t;try discriminate;inversion H;reflexivity.
Qed.
Lemma payments_exact xs:forall ds j,check_args (check 0 operand env0) xs ds=Some j->j=list_sum(map mass xs)+length xs.
Proof. induction xs as [|q xs ih];intros [t|e ds] j H;cbn [check_args] in H;try discriminate.
 - destruct t;inversion H;reflexivity.
 - destruct (check 0 operand env0 q e) as [h|] eqn:E;try discriminate.
   destruct (check_args _ xs ds) as [s|] eqn:S0;inversion H;subst. rewrite (operand_charge q e h E),(ih ds s S0);change (mass q+1+(list_sum(map mass xs)+length xs)=mass q+list_sum(map mass xs)+S(length xs));lia.
Qed.
Theorem exact xs ds j (paid:check_args (check 0 operand env0) xs ds=Some j):
 check 0 (app(lam sort0 body)operand) env0 ground (Pair (encode_domain xs) (Pair (Pair (Atom CAbstraction) before) ds))=Some(total xs).
Proof. cbn [check];rewrite domain_inverse_all.
 change (match check_args (check 0 operand env0) xs ds with Some k=>Some (1+(mass (arrow xs ground)+1)+k)|None=>None end=Some(total xs)).
 rewrite paid,(payments_exact _ _ _ paid);unfold total;cbn [mass];f_equal;lia.
Qed.
Definition threshold n:=Nat.max (ArithmeticTreeCodes.encode(encode_token(demand n))) (ArithmeticTreeCodes.encode operand_proof).
Lemma in_mass q xs (mem:In q xs):mass q<=list_sum(map mass xs).
Proof. induction xs as [|t xs ih];[contradiction|change (mass q<=mass t+list_sum(map mass xs));destruct mem as [<-|mem];[lia|specialize (ih mem);lia]]. Qed.
Theorem forced n B xs (cap:threshold n<=B) (cover:saturated B xs):2*n+9<=total xs.
Proof. assert (hit:In (demand n) xs) by
 (eapply cover;[eapply Nat.le_trans;[apply Nat.le_max_l|exact cap]|eapply Nat.le_trans;[apply Nat.le_max_r|exact cap]|apply wanted]).
 pose proof (in_mass _ _ hit). rewrite demand_mass in H;unfold total;destruct xs;[contradiction|cbn [length];lia].
Qed.
Theorem no_cost_only_bound limit:exists B,forall xs,saturated B xs->limit<total xs.
Proof. exists (threshold limit);intros xs H;pose proof (forced limit _ _ (Nat.le_refl _) H);lia. Qed.
Theorem pruned:check 0 (subst body operand) env0 ground before=Some 1 /\
 DemandWalk.collect body ground before=Some (DemandWalk.pack [] before) /\
 check 0 (app(lam sort0 body)operand) env0 ground (DemandCost.full (DemandWalk.pack [] before))=Some 4.
Proof. repeat split;reflexivity. Qed.
Print Assumptions exact.
Print Assumptions no_cost_only_bound.
Print Assumptions pruned.
