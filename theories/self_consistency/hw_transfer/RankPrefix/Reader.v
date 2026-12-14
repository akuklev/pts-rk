(** A standard bound on the observer suffices. The input, the height,
    the queried number and every CRT scalar can remain object variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic Selector.
From UniformLogic Require CarrierTest StandardCapacity.
From UniformTarget Require Cut.
From RankCut Require Arithmetic.
From HierarchyTest Require Graphs.
From RankExt Require Powers.
From RankMinimum Require Recovery Restriction.
From RankPrefix Require Restrict.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation num := FunctionalSyntax.numeral.
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Local Abbreviation mp u v := (implication_elim _ _ _ _ u v).

Lemma power_read {n} G (p:term n) i (self:derives G(less_equal p p))
 (P:derives G(Arithmetic.power(num i)p)):derives G(equal p(num(2^i))).
Proof.
 set(e:=set(fun _=>@num n i)1 p).
 set(F:=Both(Le(V 1)(V 1))(Both(Le(N 1)(V 1))(Le(V 0)(V 1)))).
 assert(data:derives G(fm e F))by exact(conjunction_intro _ _ _ _ self(conjunction_intro _ _ _ _ (lhs P)(lhs(rhs P)))).
 eapply implication_elim;[|exact data]. change(derives G(implication(fm e F)(fm e(Eq(V 1)(N(2^i)))))).
 eapply existential_elim;[exact(rhs(rhs P))|].
 eapply existential_elim;[apply here_rule|].
 cbn [frename];rewrite !StandardCapacity.weaken_fm;apply implication_intro.
 pose(u:=up(up e 2)3).
 match goal with |-derives (?M::?T::?J)_=>pose(D:=M::T::J);pose(h:=here_rule (T::J) M);pose(rows:=under _ _ M(here_rule J T))end.
 assert(idx:u 0=num i)by(unfold u,e,up,set;cbn;now rewrite !rename_numeral).
 change(derives D (equal(u 1)(num(2^i)))).
 apply(Powers.read_at i _ (set u 20(u 1))).
 apply conjunction_intro;[apply conjunction_intro;[exact rows|exact(lhs(rhs h))]|].
 apply conjunction_intro;[change(derives D (less_equal(num i)(u 1)));rewrite <-idx;exact(rhs(rhs h))|].
 apply conjunction_intro;[exact(lhs h)|]. apply conjunction_intro.
 - change(derives D (less_equal(num i)(u 0)));rewrite idx;apply numeral_order;lia.
 - rewrite Powers.row_at;change(derives D (CarrierTest.edge(u 2)(u 3)(num i)(u 1)));rewrite <-idx;exact(lhs(rhs(rhs rows))).
Qed.

Definition remainder {n} (p t:term n):=fm(set(set empty 16 t)1 p)
 (Both(Le(V 1)(V 16))Restriction.block).
Lemma remainder_ren {m n} (f:Fin m->Fin n) p t:
 frename f(remainder p t)=remainder(trename f p)(trename f t).
Proof. apply StandardCapacity.fm_ren;intro k;unfold set,empty;destruct(k=?1),(k=?16);reflexivity. Qed.

Lemma observe {n} G (t:term n) i (gt:derives G(Selector.good t))
 (on:derives G(Graphs.bit(num i)t)):derives G(remainder(num(2^i))t).
Proof.
 eapply implication_elim;[|exact gt].
 eapply existential_elim;[exact on|].
 cbn [frename];rewrite Cut.rename_good,remainder_ren,rename_numeral;apply implication_intro.
 match goal with |-derives (?M::?T::?J)_=>pose(D:=M::T::J);pose(g:=here_rule (T::J) M);pose(bits:=under _ _ M(here_rule J T))end.
 pose(p:=@variable (S n) fzero);pose(t':=trename fsucc t).
 pose(gp:=Cut.down D _ _ g (lhs bits)).
 assert(table:derives D(Arithmetic.power(num i)p)).
 { rewrite <-(rename_numeral fsucc i);exact(lhs(rhs bits)). }
 pose(same:=power_read D p i (Cut.reflexive _ _ gp)table).
 apply(replace_name D (set empty 16 t') 1 (Both(Le(V 1)(V 16))Restriction.block) p _ same).
 exact(conjunction_intro _ _ _ _ (lhs bits)(rhs(rhs bits))).
Qed.

Theorem standard_query {n} G (e:nat->term n) i t
 (cert:derives G(fm e Restriction.certificate))(fit:derives G(less_equal(num i)(e 0)))
 (gt:derives G(Selector.good t))(on:derives G(Graphs.bit(num i)t)):
 derives G(fm(Recovery.query e(num i)t)Recovery.fixed).
Proof.
 pose(rem:=observe G t i gt on).
 apply(ex_write _ (Recovery.query e(num i)t) 1 _ (num(2^i)));apply conjunction_intro;[exact(lhs rem)|].
 apply conjunction_intro;[apply conjunction_intro;apply numeral_order;
 pose proof(Nat.pow_nonzero 2 i ltac:(lia));pose proof(Nat.pow_gt_lin_r 2 i ltac:(lia));lia|].
 apply conjunction_intro;[|exact(rhs rem)].
 exact(Restrict.standard_slice G e i cert fit).
Qed.
Lemma transport_query {n} G (e:nat->term n) i j t (same:derives G(equal i j)):
 derives G(fm(Recovery.query e i t)Recovery.fixed)->
 derives G(fm(Recovery.query e j t)Recovery.fixed).
Proof.
 assert(swap:forall x,fm(Recovery.query e x t)Recovery.fixed=
   fm(set(set e 16 t)0 x)Recovery.fixed).
 { intro x;apply fm_ext;intros [|k];[reflexivity|unfold Recovery.query,set;
   destruct(S k=?16);reflexivity]. }
 rewrite !swap;apply replace_name,same.
Qed.

Theorem bounded_query {n} G (e:nat->term n) i t k
 (cert:derives G(fm e Restriction.certificate))(fit:derives G(less_equal i(e 0)))
 (gt:derives G(Selector.good t))(on:derives G(Graphs.bit i t))
 (bounded:derives G(less_equal i(num k))):
 derives G(fm(Recovery.query e i t)Recovery.fixed).
Proof.
 apply(bound_cases G k i);[exact bounded|intros j hj].
 set(D:=equal i(num j)::G);pose(same:=here_rule G(equal i(num j))).
 apply(transport_query D e (num j)i t (eq_sym_rule _ _ _ same)).
 eapply standard_query;[apply under;exact cert| |apply under;exact gt|].
 - exact(replace_name D (set empty 1(e 0)) 0 (Le(V 0)(V 1)) i (num j) same (under _ _ _ fit)).
 - exact(replace_name D (set empty 16 t) 0 Graphs.bit_template i (num j) same (under _ _ _ on)).
Qed.

Theorem missed_above {n} G (e:nat->term n) i t
 (cert:derives G(fm e Restriction.certificate))(fit:derives G(less_equal i(e 0)))
 (gt:derives G(Selector.good t))(on:derives G(Graphs.bit i t))
 (miss:derives G(neg(fm(Recovery.query e i t)Recovery.fixed))):
 forall k,derives G(neg(less_equal i(num k))).
Proof.
 intro k;apply implication_intro;eapply implication_elim;[apply under;exact miss|].
 apply(bounded_query _ e i t k);try apply here_rule;apply under;assumption.
Qed.
Print Assumptions power_read.
Print Assumptions bounded_query.
Print Assumptions missed_above.
