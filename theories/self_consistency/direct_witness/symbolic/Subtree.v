(** Correctness of one reader on every address and every tree. Keep the
    final algebra arbitrary, including under the three binders of Run.cell. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context AbstractRewriting DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Words Address AddressLaws Laws.
Import Core CommonCodes Structural FiniteTables ListNotations.
Infix "∙" := app (at level 29, left associativity).
Fixpoint pick (p:list bool) (t:tree) := match p,t with
 |[],_=>t|_::_,tip=>tip|b::r,Machine.fork l s=>pick r(if b then s else l) end.
Section Observer.
Context {n:nat} (X z h:Term nat n).
Local Notation C := (@lift_closed n).
Definition env (xs:list(Term nat n))(i:Fin 12) := nth(Run.number i)xs z.
Local Ltac use_law L r g c l t i := let K:=fresh in
 pose proof(L n (env [X;z;h;r;g;c;l;t;i])) as K;cbn [interpret env slot position Run.number nth] in K;exact K.
Definition rep p := C repeated ∙ X ∙ C(word p) ∙ C(generated p).
Definition uniform (c:Term nat n) k := forall v xs,length xs=k ->table_apply(c ∙ v)xs =ᵝ v.
Lemma uniform_rep p : uniform(rep p)(S(length p)).
Proof.
 induction p as [|b p IH];intros a args len;destruct args as [|d args];try discriminate.
 - destruct args;[|discriminate]. pose proof(AddressLaws.rep0 n(env[X;a;h;z;z;z;z;d;z])) as H;exact H.
 - change(table_apply(rep(b::p) ∙ a ∙ d)args =ᵝ a).
   etransitivity;[apply table_apply_congruent;exact(AddressLaws.repS b n(env[X;a;h;C(word p);C(generated p);z;z;d;z]))|].
   apply IH;injection len;auto.
Qed.
Definition stores (v:Term nat n) (xs:list(Term nat n)) := forall i,v ∙ i =ᵝ table_apply i xs.
Definition first p c := C AddressLaws.first_op ∙ X ∙ C(word p) ∙ c.
Definition shrink p c := C AddressLaws.narrow_op ∙ X ∙ z ∙ C(word p) ∙ c.
Definition suffix p v := C AddressLaws.tail_op ∙ X ∙ C(word p) ∙ v.
Lemma narrow c p : uniform c(S(S(length p))) -> uniform(shrink p c)(S(length p)).
Proof.
 intros U v args len;etransitivity;[apply table_apply_congruent;use_law AddressLaws.cut_index (C(word p)) z c z v z|].
 apply (U v(z::args));cbn;congruence.
Qed.
Lemma project p v a vs : stores v(a::vs) -> stores(suffix p v)vs.
Proof.
 intros V i;etransitivity;[use_law AddressLaws.cut_vector (C(word p)) z z v z i|].
 etransitivity;[apply V|].
 change(table_apply (C AddressLaws.skip_op ∙ X ∙ C(word p) ∙ i ∙ a)vs =ᵝ table_apply i vs).
 apply table_apply_congruent;use_law AddressLaws.skip_index (C(word p)) z z z a i.
Qed.
Lemma take p c a vs v : uniform c(length vs) -> stores v(a::vs) -> v ∙ first p c =ᵝ a.
Proof.
 intros U V;etransitivity;[apply V|]. change(table_apply(first p c ∙ a)vs =ᵝ a).
 etransitivity;[apply table_apply_congruent;use_law AddressLaws.head_index (C(word p)) z c z a z|apply U;reflexivity].
Qed.
Fixpoint eval t := match t with tip=>z|Machine.fork l r=>h ∙ eval l ∙ eval r end.
Fixpoint entries p t := eval(pick p t)::match p with []=>[eval t]|_::ps=>entries ps t end.
Lemma parts p t : entries p t=eval(pick p t)::tl(entries p t).
Proof. destruct p;reflexivity. Qed.
Lemma size p t : length(tl(entries p t))=S(length p).
Proof. induction p as [|b p IH];[reflexivity|]. change(length(entries p t)=S(S(length p))).
 rewrite (parts p t);cbn;congruence. Qed.
Definition zero p := C zeros ∙ X ∙ z ∙ h ∙ C(word p) ∙ C(generated p).
Definition join p c := C Address.fork ∙ X ∙ z ∙ h ∙ C(word p) ∙ C(generated p) ∙ c.
Definition obs p t := C(Algebra.quote t) ∙ (C Address.carrier ∙ X ∙ C(word p)) ∙ zero p ∙ join p(rep p).
Lemma zeros_ok p : stores(zero p)(entries p tip).
Proof.
 induction p as [|b p IH];intro i;[use_law AddressLaws.init0 z z z z z i|].
 etransitivity;[use_law (AddressLaws.initS b)(C(word p))(C(generated p))z z z i|apply IH].
Qed.
Lemma joins_ok p : forall c vl vr l r, uniform c(S(length p)) ->
 stores vl(entries p l) -> stores vr(entries p r) ->
 stores(join p c ∙ vl ∙ vr)(entries p (Machine.fork l r)).
Proof.
 induction p as [|b p IH];intros c vl vr l r U L R i.
 - etransitivity;[use_law AddressLaws.next0 z z c vl vr i|].
   assert (getL:vl ∙ first [] c =ᵝ eval l) by (apply take with(vs:=[eval l]);assumption).
   assert (getR:vr ∙ first [] c =ᵝ eval r) by (apply take with(vs:=[eval r]);assumption).
   pose proof(beta_app (beta_app(beta_refl h)getL)getR) as E.
   exact (beta_app (beta_app(beta_refl i)E)E).
 - set (k:=shrink p c);set (u:=suffix p vl);set(v:=suffix p vr).
   assert(K:uniform k(S(length p))) by (apply narrow;exact U).
   assert(L':stores u(entries p l)) by (apply project with(a:=eval(pick(b::p)l));exact L).
   assert(R':stores v(entries p r)) by (apply project with(a:=eval(pick(b::p)r));exact R).
   assert(chosen:(if b then v else u) ∙ first p k =ᵝ eval(pick p(if b then r else l))).
   { destruct b;[apply take with(vs:=tl(entries p r))|apply take with(vs:=tl(entries p l))];
     try (rewrite size;exact K);rewrite <-parts;assumption. }
   etransitivity;[use_law (AddressLaws.nextS b)(C(word p))(C(generated p))c vl vr i|].
   etransitivity;[apply(IH k u v l r K L' R')|].
   destruct b; etransitivity; [apply table_apply_congruent;exact(beta_app(beta_refl i)chosen)|reflexivity|apply table_apply_congruent;exact(beta_app(beta_refl i)chosen)|reflexivity].
Qed.
Lemma observed p t : stores(obs p t)(entries p t).
Proof.
 induction t as [|l L r R];intro i.
 - etransitivity;[exact(beta_app(AddressLaws.observe0 n(env[X;z;h;C(word p);C(generated p)]))(beta_refl i))|apply zeros_ok].
 - etransitivity;[exact(beta_app(AddressLaws.observeS n(env[X;z;h;C(word p);C(generated p);z;C(Algebra.quote l);C(Algebra.quote r)]))(beta_refl i))|].
   apply(joins_ok p(rep p)(obs p l)(obs p r)l r(uniform_rep p)L R).
Qed.
Theorem selected p t : C read ∙ C(word p) ∙ C(generated p) ∙ C(Algebra.quote t) ∙ X ∙ z ∙ h =ᵝ eval(pick p t).
Proof.
 etransitivity;[use_law AddressLaws.final (C(word p))(C(generated p))z (C(Algebra.quote t))z z|].
 apply take with(vs:=tl(entries p t));[rewrite size;apply uniform_rep|rewrite <-parts;apply observed].
Qed.
End Observer.
Print Assumptions selected.
