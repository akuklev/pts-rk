(** Demand-sensitive witnesses in the executable observation checker.
    The bank, both subproofs and the expanded observation share one witness. *)
From Stdlib Require Import List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
Import ListNotations.
Theorem collect_checked selected n (A:Term nat n) (b:Term nat (S n)) u E q d k
 (accepted:check selected (subst b u) E q d=Some k):
 exists xs db ds h j,
 read_domain(encode_domain xs)=Some xs /\
 check selected b (fin_match (member xs) E) q db=Some h /\
 check_args (check selected u E) xs ds=Some j /\ h+j<=2*k /\
 code_size db+3*mass q<=6*h /\ code_size ds<=1+6*j /\
 let total:=mass q+(mass(arrow xs q)+h)+j in
 check selected (app (lam A b) u) E q (Pair(encode_domain xs)(Pair(Pair(Atom CAbstraction)db)ds))=Some total /\ total<=6*k+1.
Proof.
 pose (D:=fun i t c=>E i t=true /\ c=mass t).
 assert (ref:reflects D E) by (unfold reflects,D;intros;reflexivity).
 assert (fund:funded D) by (intros i t c [_ ->];lia).
 pose proof(read_observation selected _ _ _ _ _ _ ref accepted) as before.
 pose proof (proj1(contraction_observation selected b u D q k) before) as in_body.
 assert (atvar:forall i t c,put (observe selected u D) D i t c->
       collected (observe selected u D)(fun l=>extend D l i t)c).
 { intros i t c;dependent elimination i;cbn.
   - intro obs. pose proof(observation_funded selected _ _ _ _ fund obs).
     exists [t],(c+0),(mass t);split;[constructor;auto using pay_nil|].
     split;[intros l incl0;split;[apply incl0;left;reflexivity|reflexivity]|lia].
   - intros h;exists [],0,c;split;[apply pay_nil|split;[intros;exact h|lia]]. }
 destruct (collect_observation selected b _ _ _ atvar _ _ in_body) as [xs[j[h[payments0[body charge]]]]].
 destruct (write_observation selected b _ _ _ _ (reflects_extend D E xs ref) (body xs (incl_refl xs))) as [db[hb sizeb]].
 destruct (write_args _ _ _ _ (fun t c=>write_observation selected u D E t c ref) payments0) as [ds[hs sizes]].
 pose proof(pay_mass selected u D xs j fund payments0).
 pose proof(observation_funded selected _ _ _ _ fund before).
 exists xs,db,ds,h,j;repeat split;auto using domain_inverse_all.
 - cbn [check];rewrite domain_inverse_all,hb,hs;reflexivity.
 - cbn [mass];lia.
Qed.
Print Assumptions collect_checked.
