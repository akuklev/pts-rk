From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Replay Sequent Rule Ports Observer.
From DirectDiagramTests Require GroundFragment.
From DirectDiagramGoals Require Import FiniteSequent PrefixSlice.
Import E ListNotations.
Theorem published e G k t p w :
 verify (pass_ledger e G k t) Observation.Published.A p w
 (GroundFragment.levels (pass_ledger e G k t) Observation.Published.A p w)=true.
Proof. apply verified_pass. Qed.

(** When a physical key is an expression, an actual upper bound in the
    incoming sequent is sufficient for the very same finite rule. *)
Definition body_at n P := Imp(Le(Var 0)(shift_term n))(Imp(Le(Succ(Var 0))(shift_term n)) P).
Lemma with_room r G n k t P (given:In (Le n(Var k)) G) :
 read r zero_env(clause [(G,All(body_at n P))](G,inst t(body_at n P)))=true.
Proof.
 change(read r zero_env(Imp(sentence(G,All(body_at n P)))(sentence(G,inst t(body_at n P))))=true).
 rewrite imp_read,!closed_row;intros all v fit ctx;rewrite instance_read.
 destruct(Nat.leb_spec0(term_value v t)r)as [yes|no].
 - exact ((proj1(all_read _ _ _)(all v fit ctx)) _ yes).
 - apply imp_read;intro low;apply bound_read in low. specialize(ctx _ given).
   change ((term_value v n <=? v k)=true)in ctx;apply Nat.leb_le in ctx;specialize(fit k);lia.
Qed.
Fixpoint num n := match n with 0=>Zero|S k=>Succ(num k)end.
Lemma value_num r v : term_value v(num r)=r.
Proof. induction r;cbn;congruence. Qed.
Theorem overflow r :
 let limit:=num r in let n:=Succ(Succ limit) in let t:=Succ limit in
 let a:=body_at n (Le(Var 0)(shift_term limit)) in
 read r zero_env(clause [([],All a)]([],inst t a))=false.
Proof.
 intros limit n t a.
 assert(pre:holds_row r [] (All a)).
 { intros v fit _;apply all_read;intros x small;apply imp_read;intro;apply imp_read;intro.
   apply bound_read;unfold limit;rewrite value_num;assumption. }
 assert(post:~holds_row r [] (inst t a)).
 { intro h;specialize(h zero_env ltac:(intro;unfold zero_env;lia) ltac:(intros ? [])).
   rewrite instance_read in h;unfold a,body_at in h;rewrite !imp_read in h.
   assert(lo:read r(extend(term_value zero_env t)zero_env)(Le(Var 0)(shift_term n))=true).
   { apply bound_read;unfold t,n,limit;cbn [term_value];rewrite value_num;lia. }
   specialize(h lo).
   assert(hi:read r(extend(term_value zero_env t)zero_env)(Le(Succ(Var 0))(shift_term n))=true).
   { change((S(term_value zero_env t)<=?term_value(extend(term_value zero_env t)zero_env)(shift_term n))=true).
     rewrite shift_term_value;unfold t,n,limit;cbn [term_value];rewrite value_num;apply Nat.leb_le;lia. }
   specialize(h hi);apply bound_read in h;unfold t,limit in h;cbn [term_value] in h;rewrite !value_num in h;lia. }
 apply Bool.not_true_is_false;intro accepted.
 apply post,closed_row;apply (proj1(imp_read _ _ _ _)accepted);apply closed_row,pre.
Qed.
Print Assumptions published.
Print Assumptions with_room.
Print Assumptions overflow.
