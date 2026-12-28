From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A single active pair can sit under private wires. Forwarding those
    wires after the interaction is graph equivalence, never a new step. *)
Section Hit.
Context {S:Set} (pos:S->bool) (table:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive hit : forall {A:Set}, graph S A -> nat -> graph S A -> Prop :=
| firing {A:Set} (x y:term S A) rhs:encounter pos table x y=Some rhs ->hit(equation x y)1 rhs
| bind_hit {A:Set} (g:graph S (option A)) w h:hit g w h->hit(fresh g)w(fresh h)
| finish_hit {A:Set} (g:graph S A) w u h:hit g w u->equivalent u h->hit g w h.
Lemma single {A:Set} (g:graph S A) w h:hit g w h ->
 exposed g /\ root_wires g=nil /\ exists v,scan pos table g w v /\ equivalent v h.
Proof.
 induction 1 as [A x y rhs E|A g w h _ [V [R [v [M Q]]]]|A g w u h _ [V [R [v [M Q]]]] F].
 - destruct x,y;try discriminate;split;[exact I|split;[reflexivity|]].
   exists rhs;split;[apply interact,E|constructor].
 - cbn [exposed root_wires];rewrite R;split;[split;auto;cbn;lia|].
   split;[reflexivity|exists(fresh v);split;[apply inside,M|apply under_wire,Q]].
 - split;[exact V|split;[exact R|exists v;split;[exact M|eapply across;eassumption]]].
Qed.
End Hit.

Section Trace.
Context {S A:Set} (pos:S->bool) (table:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive path : graph S A->nat->nat->graph S A->Prop :=
| idle g:path g 0 0 g
| step g u v n w h:hit pos table g v u->path u n w h->path g (1+n)(v+w)h.
Lemma one g v h:hit pos table g v h->path g 1 v h.
Proof. intro H;replace v with (v+0) at 1 by lia;eapply step;[exact H|constructor]. Qed.
Lemma link g n w h:path g n w h->forall x d v,path h d v x->path g(n+d)(w+v)x.
Proof. induction 1;intros x d v' Run;cbn [Nat.add];[exact Run|rewrite <-Nat.add_assoc;eapply step;eauto]. Qed.
Lemma physical g d v h:path g d v h->RAMPortTrace.path pos table g d v h.
Proof.
 induction 1;[apply RAMPortTrace.idle|];eapply RAMPortTrace.step;[|exact IHpath].
 destruct(single H)as[V [_ [r [M E]]]];eapply sweep;[constructor|exact V|exact M|exact E].
Qed.
End Trace.
Lemma bind_path {S A:Set} pos table (g:graph S (option A)) d w h:
 path pos table g d w h->path pos table(fresh g)d w(fresh h).
Proof. induction 1;[constructor|eapply step;[apply bind_hit;exact H|assumption]]. Qed.

Section Install.
Context {S T:Set}(i:S->T)(ps:S->bool)(pt:T->bool)
(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pt(i s)=ps s)
 (active:forall p n g,src p n=Some g ->dst(i p)(i n)=Some(place i g)).
Lemma install_hit {A B:Set}(f:A->term T B)(g:graph S A)w h:
 hit ps src g w h -> hit pt dst (graft i f g) w (graft i f h).
Proof.
 intro H;revert B f;induction H as[A x y rhs E|A g w h H IH|A g w u h H IH E];intros B f.
 - destruct x as [a|p xs],y as [b|n ys];try discriminate;apply firing.
   change (encounter pt dst (sub_term f (rename i (node p xs))) (sub_term f (rename i (node n ys)))=
     Some(sub_graph f(place i rhs))).
   cbn [rename];rewrite match_nodes;cbn [encounter rename] in E|-*;rewrite !polar;
   destruct(ps p),(ps n);try discriminate;destruct(src _ _)eqn:R;try discriminate;
   injection E as <-;rewrite (active R);cbn [option_map];rewrite <-map_app;f_equal;f_equal;apply (host_load i (node p xs)).
 - apply bind_hit; apply (IH _ (up f)).
 - eapply finish_hit;[apply IH|apply same_graph;exact E].
Qed.
Theorem install {A B:Set}(f:A->term T B):
 forall g d v u,path ps src g d v u->path pt dst(graft i f g)d v(graft i f u).
Proof. intros g d v u H;induction H;[constructor|eapply step;[apply install_hit,H|exact IHpath]]. Qed.
End Install.
Lemma transferred {S T A B:Set}(i:S->T)(f:A->term T B)(ps:S->bool)(pt:T->bool)
(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)):
 (forall s,pt(i s)=ps s)->(forall p n,dst(i p)(i n)=option_map(place i)(src p n))->
 forall g d v u,path ps src g d v u->path pt dst(graft i f g)d v(graft i f u).
Proof. intros P R;apply install;[exact P|intros p n g E;rewrite R,E;reflexivity]. Qed.
Theorem attach {S T A B:Set}(i:S->T)(f:A->term T B)(ps:S->bool)(pt:T->bool)
(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)):
 (forall s,pt(i s)=ps s)->(forall p n,dst(i p)(i n)=option_map(place i)(src p n))->
 forall g d v u,path ps src g d v u->RAMPortTrace.path pt dst(graft i f g)d v(graft i f u).
Proof. intros P R g d v u H;apply physical;exact(@transferred _ _ _ _ i f ps pt src dst P R _ _ _ _ H). Qed.
