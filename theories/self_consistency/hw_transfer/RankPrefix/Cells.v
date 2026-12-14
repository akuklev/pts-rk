(** Access to an arbitrary old level at a prescribed standard exponent.
    The CRT parameters, height and both ends of the table are open R terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic.
From Uniform Require Standard.
From UniformLogic Require Import StandardCapacity.
From RankMinimum Require Boundary.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation num := FunctionalSyntax.numeral.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).

(** Composition across an arbitrary middle term when the lower endpoint
    is a numeral. R suffices even without a transitivity axiom. *)
Lemma numeral_through {n} G k (a b:term n)
 (lo:derives G(less_equal(num k)a))(hi:derives G(less_equal a b)):
 derives G(less_equal(num k)b).
Proof.
 eapply disjunction_elim;[exact(Standard.compare_at G b k)| |apply here_rule].
 apply(bound_cases _ k b);[apply here_rule|intros j fit].
 match goal with |-derives (?M::?J)_=>pose(E:=here_rule J M)end.
 pose(B:=replace_name _ (set empty 1 a) 0 (Le(V 1)(V 0)) b (num j) E (under _ _ _ (under _ _ _ hi))).
 destruct(Nat.eq_dec k j)as[<-|ne].
 - exact(replace_name _ empty 0 (Le(N k)(V 0)) (num k) b (eq_sym_rule _ _ _ E)(numeral_order _ _ _ (Nat.le_refl k))).
 - apply source_ex_falso.
   apply(bound_cases _ j a);[exact B|intros l small].
   eapply implication_elim;[apply (above_bound _ k l);lia|].
   eapply (replace_name _ empty 0 (Le(N k)(V 0)) a (num l));[apply here_rule|].
   apply under,under,under;exact lo.
Qed.


(** The old increment at i contains real rows even if its scalars are
    nonstandard. For ranks it also pays the bound on the final exponent. *)
Lemma terminal {n} G (e:nat->term n) i
 (world:derives G(fm e setup))(inside:derives G(less_equal(num i)(e 0)))
 (height:derives G(less_equal(e 0)(e 1))):
 derives G(less_equal(num i)(e 9)).
Proof.
 destruct i as[|j];[apply Boundary.zero_below|].
 pose(F:=Both setup(Both(Le(N(S j))(V 0))(Le(V 0)(V 1)))).
 pose(data:=conjunction_intro _ _ _ _ world(conjunction_intro _ _ _ _ inside height)).
 pose(ask:=request G e false j world inside).
 eapply(two_fresh G (fm e F) (fm e(Le(N(S j))(V 9))) _ _ ask data).
 intros D all x y;rewrite !weaken_fm in all|-*.
 pose(v:=raised(raised e));pose(idx:=trename fsucc(trename fsucc(@num n j))).
 assert(ix:idx=num j)by(unfold idx;now rewrite !rename_numeral).
 pose(s:=lhs all);pose(top:=lhs(rhs all));pose(cap:=numeral_through D (S j) _ _ top (rhs(rhs all))).
 pose(new:=rhs(rhs y)).
 assert(val:derives D(edge_at v false (successor idx)(variable fzero)))by exact(lhs new).
 rewrite ix in val.
 pose(eq:=use_row false (S j) _ (ranks(S j)) D v _ s cap(lhs y)top val).
 pose(bound:=move_bound D _ _ _ eq (lhs(rhs(rhs new)))).
 exact(prefix D (v 9) _ _ (HierarchyTest.Arithmetic.height_le(S j)) bound).
Qed.

Lemma numeric_edge {n}(e:nat->term n) i j:
 fm e(power(N i)(N j))=edge_at e true(num i)(num j).
Proof. unfold edge_at,CarrierTest.edge,CarrierTest.row_base,power,row,witness,factor,index;cbn [fm tm];unfold up,set;cbn;now rewrite !rename_numeral. Qed.

Lemma power_cell {n} G (e:nat->term n) i
 (world:derives G(fm e setup))(top:derives G(less_equal(num i)(e 9)))
 (last:derives G(less_equal(e 9)(e 1))):
 derives G(conjunction(less_equal(num(2^i))(e 1))(edge_at e true(num i)(num(2^i)))).
Proof.
 destruct i as[|j];[exact(conjunction_intro _ _ _ _ (rhs world)(lhs(rhs(rhs(lhs world)))))|].
 pose(F:=Both setup(Both(Le(N(S j))(V 9))(Le(V 9)(V 1)))).
 pose(data:=conjunction_intro _ _ _ _ world(conjunction_intro _ _ _ _ top last)).
 pose(Z:=Both(Le(N(2^S j))(V 1))(power(N(S j))(N(2^S j)))).
 rewrite <-numeric_edge.
 eapply(two_fresh G (fm e F) (fm e Z) _ _ (request G e true j world top) data).
 intros D all x y;rewrite !weaken_fm in all|-*.
 pose(v:=raised(raised e));pose(idx:=trename fsucc(trename fsucc(@num n j))).
 assert(ix:idx=num j)by(unfold idx;now rewrite !rename_numeral).
 pose(s:=lhs all);pose(t:=lhs(rhs all));pose(cap:=numeral_through D (S j) _ _ t (rhs(rhs all))).
 assert(val:derives D(edge_at v true (successor idx)(variable fzero)))by exact(lhs(rhs(rhs y))).
 rewrite ix in val.
 pose(eq:=use_row true (S j) _ (powers(S j)) D v _ s cap(lhs y)t val).
 apply conjunction_intro;[exact(move_bound D _ _ _ eq (lhs y))|].
 change(derives D(fm v(power(N(S j))(N(2^S j)))));rewrite numeric_edge.
 change(derives D(edge_at (set v 20 (num(2^S j))) true(num(S j))(set v 20 (num(2^S j))20)));rewrite <-row_at.
 apply(replace_name D v 20 _ (variable fzero)(num(2^S j))eq).
 rewrite row_at;exact val.
Qed.
Print Assumptions terminal.
Print Assumptions power_cell.
