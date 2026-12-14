(** Agreement with the literal H compiler at every open assignment.
    The continuation tracks the fresh registers created by nested V terms. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories HSetoidSemantics.
From Uniform Require Import Language.
From ModelPacking Require Reflection.
From TableHierarchy Require Check Language.
From LogicalReplay Require Import Finite Assignment.

Section Table.
Variable b:bank.
Variable functional:graph b.
Local Abbreviation tm := (hs_term_denote (model b)).
Local Abbreviation source := (hs_formula_denote (model b)).
Theorem term t : term_wf THFinite t=true -> forall v f names rho k (P:Prop),
 physical b v -> assigned b v f names rho ->
 (forall w g z,keeps v f w g -> z<g -> w(reg z)=val(tm rho t) -> (sat w(k g z)<->P)) ->
 (sat v (L.read_term t f names k)<->P).
Proof.
 induction t as [i|c|c t ih|c s ih t jh];cbn [term_wf];try discriminate.
 - intros _ v f names rho k P area args cont. apply cont;[apply keep_self|apply args|apply args].
 - destruct c;[|discriminate];intros lang v f names rho k P area args cont.
   apply(ih lang v f names rho _ P area args).
   intros u g x prefix live value.
   pose proof(physical_after _ _ _ _ _ area prefix) as au.
   change (Validation.holds u (witness (reg g) (V 0) (Both (Q.expand(Q.vh x g))(Q.expand(k(S g)g)))) <-> P).
   rewrite Reflection.ex_eval by (unfold reg;lia).
   rewrite (au 0 ltac:(lia)).
   assert (row:forall y,sat(set u(reg g)y)(Q.vh x g)<->edge b (val(tm rho t))y).
   { intro y;rewrite(image_at b _ _ _ (physical_after _ _ _ _ _ au (keep_step u g y))).
     rewrite at_new, (proj2(keep_step u g y)(reg x) ltac:(unfold reg;lia)),value;reflexivity. }
   pose (j:=image b(val(tm rho t))).
   pose proof(proj2_sig (tm rho t)) as paid.
   assert (next:sat(set u(reg g)j)(k(S g)g)<->P).
   { apply cont;[eapply keep_after;[exact prefix|apply keep_step]|lia|apply at_new]. }
   split.
   + intros [y [fy [r post]]]. apply row in r.
     apply (proj1(read b _ y functional paid fy)) in r. subst y;now apply next.
   + intro ok;exists j;split;[apply fits|split;[apply row,action;assumption|now apply next]].
Qed.

Theorem formula p : formula_wf THFinite p=true -> forall v f names rho,
 physical b v -> assigned b v f names rho -> (sat v(L.interpret p f names)<->source rho p).
Proof.
 induction p as [s t|c s|c s t|c s t z|p ih q jh|p ih|p ih]; intros lang v f names rho area args;
 cbn [formula_wf] in lang;try discriminate.
 - apply andb_true_iff in lang as [ls lt].
   apply(term s ls v f names rho _ _ area args). intros u g x pr live left.
   apply(term t lt u g names rho _ _ (physical_after _ _ _ _ _ area pr)(named_after _ _ _ _ _ _ _ args pr)).
   intros w j y rest small right.
   change(w(reg x)=w(reg y) <-> val(tm rho s)=val(tm rho t)).
   rewrite (proj2 rest (reg x) ltac:(unfold reg;lia)),left,right;reflexivity.
 - destruct c;[|discriminate]. apply andb_true_iff in lang as [ls lt].
   apply(term s ls v f names rho _ _ area args). intros u g x pr live left.
   pose proof(physical_after _ _ _ _ _ area pr) as au.
   apply(term t lt u g names rho _ _ au (named_after _ _ _ _ _ _ _ args pr)).
   intros w j y rest small right.
   rewrite (member_at b _ _ _ (physical_after _ _ _ _ _ au rest)).
   rewrite (proj2 rest (reg x) ltac:(unfold reg;lia)),left,right;reflexivity.
 - apply andb_true_iff in lang as [a c].
   change((sat v(L.interpret p f names)->sat v(L.interpret q f names))<->(source rho p->source rho q)).
   now rewrite(ih a _ _ _ _ area args),(jh c _ _ _ _ area args).
 - change((~sat v(L.interpret p f names))<-> ~source rho p).
   now rewrite(ih lang _ _ _ _ area args).
 - change(Validation.holds v(within(reg f)(V 0)(Q.expand(L.interpret p (S f)(L.push f names)))) <->
     forall x:point b,source(hs_extend (model b) x rho)p).
   rewrite Reflection.all_eval by (unfold reg;lia). rewrite (area 0 ltac:(lia)).
   split.
   + intros all [x fit];apply(ih lang (set v(reg f)x) (S f)(L.push f names) _ (physical_after _ _ _ _ _ area (keep_step v f x))(pushed b v f names rho x fit args)).
     now apply all.
   + intros all x fit;apply(ih lang _ _ _ _ (physical_after _ _ _ _ _ area (keep_step v f x))(pushed b v f names rho x fit args)),all.
Qed.
End Table.
Print Assumptions term.
Print Assumptions formula.
