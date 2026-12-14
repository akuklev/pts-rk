(** Two adjacent genuine finite H models agree on a common base but select
    different bits for the same separation formula, at arbitrarily high levels. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Syntax Theories HSetoidSemantics.
From AppendixA Require Import FiniteCodes FiniteModel.
Module H:=Hw.Syntax.
Module M:=FiniteModel.
Definition carries:=Theories.mem (H.Var 1)(H.Var 0).
Definition predicate:=H.Ex(H.And carries(H.Ex carries)).
Definition law:=Theories.separation_formula (H.Var 0) predicate.
Definition sees k x:=HSetoidSemantics.hs_formula_denote (M.model k)(fun _=>M.box k x)predicate.
Definition output k b:=M.select_bits k (M.box k b)(fun x=>
 if M.sat_dec k predicate (fun _=>x) then true else false).

Lemma two_steps k x (inside:x<tower(S k)):sees k x <->
 exists z v,z<tower(S k) /\ v<tower(S k) /\ member x z /\ member z v.
Proof.
 unfold sees,predicate;rewrite M.den_ex;split.
 - intros[z h];apply M.den_and in h as [a h];apply M.den_ex in h as [v b].
   exists(M.val k z),(M.val k v);split;[apply M.bound|split;[apply M.bound|]].
   change(member(M.val k(M.box k x))(M.val k z))in a;rewrite M.unbox in a by assumption;auto.
 - intros[z[v[sz[sv[a b]]]]];exists(M.box k z);apply M.den_and;split.
   + change(member(M.val k(M.box k x))(M.val k(M.box k z)));now rewrite !M.unbox.
   + apply M.den_ex;exists(M.box k v);change(member(M.val k(M.box k z))(M.val k(M.box k v)));now rewrite !M.unbox.
Qed.
Lemma selection k b i (base:b<tower(S k))(idx:i<tower(S k)):
 member i(output k b)<->member i b /\ sees k i.
Proof. unfold output;rewrite M.selection_spec,M.unbox by exact base.
 unfold sees;destruct(M.sat_dec k predicate(fun _=>M.box k i));intuition discriminate. Qed.

Theorem changes k :
 let x:=tower(S k) in let b:=tower(S(S k)) in
 ~member x(output(S(S k))b) /\ member x(output(S(S(S k)))b).
Proof.
 intros x b;pose(sx:=tower_step(S k));pose(sb:=tower_step(S(S k)));pose(sv:=tower_step(S(S(S k)))).
 assert(bx:member x b)by(apply Nat.pow2_bits_true).
 split.
 - intro hit;apply selection in hit as [_ seen];try(unfold x,b in *;lia).
   apply two_steps in seen as[z[v[sz[sm[m n]]]]];try(unfold x,b in *;lia).
   assert(B:b<=z).
   { destruct(Nat.lt_ge_cases z b);[|lia]. apply(proj1(low_bits z x)H)in m;lia. }
   assert(tower(S(S(S k)))<=v).
   { destruct(Nat.lt_ge_cases v(tower(S(S(S k)))));[|lia].
     apply(proj1(low_bits v b)H)in n;lia. }
   lia.
 - apply selection;try(unfold x,b in *;lia);split;[exact bx|].
   apply two_steps;try(unfold x,b in *;lia).
   exists b,(tower(S(S(S k))));repeat split;try assumption;try(unfold b;lia).
   apply Nat.pow2_bits_true.
Qed.
Theorem valid k:HSetoidSemantics.hs_formula_denote(M.model k)(fun _=>M.base k)law.
Proof. apply M.valid_separation. Qed.
Print Assumptions changes.
Print Assumptions valid.

Definition matrix:=H.All(H.Iff(Theories.mem(H.Var 0)(H.Var 1))
 (H.And(Theories.mem(H.Var 0)(H.Var 2))(H.ren(H.up_ren S)predicate))).
Lemma layout:law=H.Ex matrix. Proof. reflexivity. Qed.
Definition witness k b y:=HSetoidSemantics.hs_formula_denote(M.model k)
 (HSetoidSemantics.hs_extend(M.model k)y(fun _=>M.box k b))matrix.
Lemma ground_eval k rho rho' (id:rho 0=rho' 0):
 HSetoidSemantics.hs_formula_denote(M.model k)rho predicate <->
 HSetoidSemantics.hs_formula_denote(M.model k)rho' predicate.
Proof.
 unfold predicate;rewrite !M.den_ex;split;intros[z h];apply M.den_and in h as[a h];apply M.den_ex in h as[v h];
 exists z;apply M.den_and;split;try(apply M.den_ex;exists v;exact h).
 - change(M.inc k (rho' 0) z);rewrite <-id;exact a.
 - change(M.inc k (rho 0) z);rewrite id;exact a.
Qed.
Lemma specification k b y (base:b<tower(S k)):witness k b y <->
 forall z:M.element k,member (M.val k z)(M.val k y)<->member (M.val k z)b /\ sees k (M.val k z).
Proof.
 unfold witness,matrix;split;intros h z.
 - specialize(h z);apply M.den_iff in h;rewrite M.den_and,HSetoidSemantics.hs_formula_denote_ren in h.
   erewrite (ground_eval k _ (fun _=>M.box k(M.val k z))) in h.
   2:{ change (z=M.box k (M.val k z));apply M.ext;rewrite M.unbox by apply M.bound;reflexivity. }
   change(member(M.val k z)(M.val k y)<->member(M.val k z)(M.val k(M.box k b)) /\ sees k(M.val k z))in h.
   now rewrite M.unbox in h.
 - apply M.den_iff;rewrite M.den_and,HSetoidSemantics.hs_formula_denote_ren.
   erewrite (ground_eval k _ (fun _=>M.box k(M.val k z))).
   2:{ change (z=M.box k (M.val k z));apply M.ext;rewrite M.unbox by apply M.bound;reflexivity. }
   change(member(M.val k z)(M.val k y)<->member(M.val k z)(M.val k(M.box k b)) /\ sees k(M.val k z)).
   rewrite M.unbox by exact base;apply h.
Qed.
Lemma realizes k b (base:b<tower(S k)):witness k b (M.box k(output k b)).
Proof. apply specification;[assumption|intro z].
 rewrite M.unbox by apply M.selection_bound;apply selection;auto using M.bound. Qed.
Lemma forced k b y (base:b<tower(S k))(row:witness k b y):M.val k y=output k b.
Proof.
 apply Nat.bits_inj;intro i.
 destruct (Nat.lt_ge_cases i(tower(S k)))as [sm|high].
 - pose proof(proj1(specification k b y base)row(M.box k i))as v;rewrite M.unbox in v by exact sm.
   pose proof(selection k b i base sm)as o;unfold member in v,o.
   destruct(Nat.testbit(M.val k y)i),(Nat.testbit(output k b)i);intuition congruence.
 - assert(off:forall a,a<tower(S k)->Nat.testbit a i=false).
   { intros a fit;destruct(Nat.testbit a i)eqn:E;auto;pose proof(member_smaller i a E);lia. }
   rewrite (off _ (M.bound k y)),(off (output k b) (M.selection_bound k _ _));reflexivity.
Qed.
Theorem different_witnesses k y z:
 let b:=tower(S(S k)) in witness (S(S k)) b y ->witness(S(S(S k))) b z->
 M.val(S(S k))y<>M.val(S(S(S k)))z.
Proof.
 intros b small large eq;pose(B:=tower_step(S(S k)));pose(C:=tower_step(S(S(S k)))).
 rewrite(forced _ _ _ B small),(forced _ b z (Nat.lt_trans _ _ _ B C) large)in eq.
 destruct(changes k)as[absent present];apply absent;rewrite eq;exact present.
Qed.
Print Assumptions realizes.
Print Assumptions different_witnesses.
