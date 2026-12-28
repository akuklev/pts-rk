From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition total(xs:list nat):=fold_right Nat.add 0 xs.
Lemma cat xs ys:total(xs++ys)=total xs+total ys. Proof. unfold total;induction xs;cbn;lia. Qed.
Lemma order xs ys:Permutation xs ys->total xs=total ys. Proof. unfold total;induction 1;cbn;lia. Qed.
Definition mass {S A B:Set}(f:A->term S B)ns:=total(map(fun x=>agents(f x))ns).
Lemma mass_cat {S A B:Set}(f:A->term S B)xs ys:mass f(xs++ys)=mass f xs+mass f ys. Proof. unfold mass;now rewrite map_app,cat. Qed.
Lemma term_size {S A B:Set}(f:A->term S B)(t:term S A):agents(sub_term f t)=agents t+mass f(names t).
Proof. induction t using terms;[unfold mass,total;cbn;lia|cbn [sub_term agents names];rewrite map_map].
 assert(K:forall xs:list(term S A),Forall(fun x=>agents(sub_term f x)=agents x+mass f(names x))xs->
 total(map(fun x=>agents(sub_term f x))xs)=total(map agents xs)+mass f(flat_map names xs)).
 { intros xs0;induction 1;[reflexivity|change(agents(sub_term f x)+total(map(fun x=>agents(sub_term f x))l)=agents x+total(map agents l)+mass f(names x++flat_map names l));rewrite mass_cat,H0,IHForall;lia]. }
 pose proof(K _ H);unfold total in *;lia. Qed.
Lemma fresh_size {S A B:Set}(f:A->term S B)xs:mass(up f)xs=mass f(unbind xs).
Proof. induction xs as[|[x|] xs IH];try reflexivity.
 - cbn [unbind flat_map app];change(agents(raise(f x))+mass(up f)xs=agents(f x)+mass f(unbind xs));unfold raise;rewrite term_size.
   assert(Z:forall(ns:list B),mass(fun x:B=>@var S (option B)(Some x))ns=0)by(intro ns;induction ns;[reflexivity|exact IHns]);rewrite Z,IH;lia.
 - exact IH. Qed.
Lemma graph_size {S A B:Set}(f:A->term S B)(g:graph S A):size(sub_graph f g)=size g+mass f(free_names g).
Proof. revert B f;induction g;intros B f.
 - reflexivity.
 - cbn [size sub_graph free_names];rewrite !term_size,mass_cat;lia.
 - cbn [size sub_graph free_names];rewrite IHg1,IHg2,mass_cat;lia.
 - cbn [size sub_graph free_names];rewrite IHg,fresh_size;reflexivity. Qed.
Lemma plugged_size {S A:Set} (d:term S A)xs(r:graph S nat):
 Permutation(free_names r)(seq 0(length xs))->size(sub_graph(load d xs)r)=size r+total(map agents xs).
Proof. intro P;rewrite graph_size;unfold mass;f_equal;etransitivity;[eapply order,Permutation_map,P|].
 rewrite <-map_map,NetPortDiscipline.lookup;reflexivity. Qed.
(** A linear wire hides no storage. Forwarding it removes its single
    occurrence and inserts the attached term exactly once. *)
Lemma wire_mass {S A:Set} (t:term S A) xs :
 mass (lower t) xs = occurrences xs * agents t.
Proof.
 induction xs as [|[a|]xs IH];[reflexivity|exact IH|].
 change (agents t + mass (lower t) xs = agents t + occurrences xs * agents t).
 now rewrite IH.
Qed.
Lemma raised_size {S A:Set} (t:term S A) : agents (raise t) = agents t.
Proof.
 unfold raise; rewrite term_size.
 assert (Z:forall xs:list A, mass (fun a=>@var S (option A) (Some a)) xs = 0)
   by (intro xs; induction xs; [reflexivity|exact IHxs]).
 now rewrite Z,Nat.add_0_r.
Qed.
Lemma equivalent_size {S A:Set} (g h:graph@{Set Set Set Set} S A) :
 equivalent g h -> size g = size h.
Proof.
 induction 1; cbn [size]; try lia.
 rewrite raised_size, graph_size, wire_mass,H; cbn [agents]; lia.
Qed.
Section Machine.
Context {T:Set}(p:T->bool)(a:T->nat)(table:T->T->option(graph@{Set Set Set Set} T nat))(cap:nat)
 (valid:rules_well_formed p a table cap).
Lemma node_size {A:Set}s t (xs ys:list(term T A)) r back:table s t=Some r->length xs=a s->length ys=a t->
 size(sub_graph(load back(xs++ys))r)<=agents(node s xs)+agents(node t ys)+cap.
Proof. intros E X Y;destruct(@valid _ _ _ E)as[_[_[P[_[_ K]]]]];rewrite <-(X),<-(Y),<-length_app in P;rewrite(@plugged_size _ _ back (xs++ys) r P),map_app,cat;cbn[agents];unfold total in *;lia. Qed.
Theorem step_size {A:Set} x y(g:graph T A):encounter p table x y=Some g->legal a(equation x y)->size g<=size(equation x y)+cap.
Proof. destruct x as[x|s xs],y as[y|t ys];try discriminate;intros E [_ Shape];cbn [graph_arity term_arity]in Shape;rewrite !andb_true_iff,!Nat.eqb_eq in Shape;destruct Shape as[[X AX][Y AY]];cbn [encounter]in E;destruct(p s),(p t);try discriminate.
 - destruct(table s t)as[r|]eqn:R;try discriminate;injection E as <-;cbn [size];eapply node_size;eauto.
 - destruct(table t s)as[r|]eqn:R;try discriminate;injection E as <-;cbn [size];rewrite Nat.add_comm with(n:=agents(node s xs));eapply node_size;eauto. Qed.
Lemma scan_size {A:Set} (g z:graph T A) w :
 scan p table g w z -> legal a g -> size z <= size g + cap*w.
Proof.
 induction 1; intros OK; cbn [size]; try lia.
 - pose proof (step_size H OK) as B. cbn [size] in B; lia.
 - destruct OK as [[Bx By] Shape]; cbn [graph_arity] in Shape.
   apply andb_true_iff in Shape as [Ax Ay].
   specialize (IHscan1 (conj Bx Ax)); specialize (IHscan2 (conj By Ay)); nia.
 - destruct OK as [[B _] A0]; apply IHscan; split; assumption.
Qed.
Theorem wire_size {A:Set}(g z:graph T A)n w:RadixBackendWire.path p table g n w z->legal a g->size z<=size g+cap*w.
Proof.
 induction 1; intros OK; [lia|].
 destruct (RadixBackendWire.single H) as [_ [_ [r [M E]]]].
 pose proof (scan_size M OK) as Size.
 pose proof (@NetPortDiscipline.scanned T p a table cap valid _ _ _ _ M OK) as [_ Shape].
 apply (proj1 (@reconfigured T A a r u E)) in Shape. specialize (IHpath Shape).
 rewrite (equivalent_size E) in Size. nia.
Qed.
End Machine.
Print Assumptions wire_size.
