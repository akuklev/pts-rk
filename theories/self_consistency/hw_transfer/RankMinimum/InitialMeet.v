(** In an initial segment of a model of true arithmetic, the ambient binary
    intersection belongs to the segment and remains least for its own readers. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language.
From RankSep Require Import Logic Domain Edges.
From RankMeet Require Import Least.
From RankMinimum Require Import Segments Semantics Recovery.
Import FirstOrder FunctionalSyntax.

Definition covers {M} D (a b x:carrier M):=forall i,D i->bit D i a /\ bit D i b->bit D i x.
Definition exact_mask {M} D (a b x:carrier M):=forall i,D i->(bit D i x <-> bit D i a /\ bit D i b).
Definition least {M} D (a b x:carrier M):=forall y,D y->below y a->covers D a b y->below x y.
Definition chosen:=Logic.ex 4(meet(leq 4 2)(meet exact_bits minimum)).

Lemma cover_at {M n} D (rho:Fin n->carrier M)e j (ne:j<>9):
 sat D rho(read window e(cover j)) <->
 covers D (eval rho(e 2))(eval rho(e 0))(eval rho(e j)).
Proof.
 unfold cover,need,RankMeet.Rows.digit,bin;cbn [read evaluate sat tm];unfold up,set.
 rewrite (proj2(Nat.eqb_neq _ _)ne).
 unfold covers;split;intros h i di both;specialize(h i di).
 all:cbn [Nat.eqb] in *;repeat rewrite bit_read in *;cbn [eval fin_match] in *;repeat rewrite lift in *;tauto.
Qed.
Lemma exact_at {M n} D (rho:Fin n->carrier M)e:
 sat D rho(read window e exact_bits) <-> exact_mask D (eval rho(e 2))(eval rho(e 0))(eval rho(e 4)).
Proof.
 unfold exact_mask,exact_bits,need,RankMeet.Rows.digit,bin;cbn [read evaluate sat tm];unfold up,set;cbn [Nat.eqb].
 split;intros h i di;specialize(h i di);repeat rewrite bit_read in *;cbn [eval fin_match]in *;repeat rewrite lift in *;tauto.
Qed.
Lemma least_at {M n} D (rho:Fin n->carrier M)e:
 sat D rho(read window e minimum) <-> least D (eval rho(e 2))(eval rho(e 0))(eval rho(e 4)).
Proof.
 unfold least,minimum,bounded;cbn [read sat].
 split;intros h y dy;specialize(h y dy).
 all:rewrite cover_at in * by discriminate;unfold leq,bin in *;cbn [read evaluate sat tm] in *;unfold up,set in *;
 cbn [Nat.eqb eval fin_match] in *;repeat rewrite lift in *;exact h.
Qed.
Lemma chosen_at {M n} D (rho:Fin n->carrier M)e:
 sat D rho(read window e chosen) <-> exists x,D x /\ below x(eval rho(e 2)) /\
 exact_mask D (eval rho(e 2))(eval rho(e 0))x /\ least D (eval rho(e 2))(eval rho(e 0))x.
Proof.
 unfold chosen;cbn [read sat];split;intros [x [dx [fit [bits low]]]];exists x;split;[exact dx| |exact dx|].
 all:rewrite exact_at,least_at in *;unfold leq,bin in *;cbn [read evaluate sat tm]in *;
 unfold up,set in *;cbn [Nat.eqb eval fin_match]in *;repeat rewrite lift in *;tauto.
Qed.
Definition pair_env: nat->term 2:=fun j=>if j=?2 then reg 2 0 else reg 2 1.
Lemma ambient_choice {M}(arith:ambient M)(a b:carrier M):
 exists x,below x a /\ exact_mask full a b x /\ least full a b x.
Proof.
 pose(F:=read window pair_env chosen).
 assert(valid:forall rho,@sat naturals 2 full rho F).
 { intro rho;apply chosen_at.
   set(u:=eval rho(pair_env 2));set(v:=eval rho(pair_env 0)).
   exists(Nat.land u v);split;[exact I|split].
   - apply FiniteCodes.subset_le;intros i on;unfold FiniteCodes.member in *.
     rewrite Nat.land_spec in on;now apply andb_true_iff in on as [on _].
   - split.
     + intros i _;rewrite !standard_bit;unfold FiniteCodes.member;rewrite Nat.land_spec,andb_true_iff;reflexivity.
     + intros y _ _ cov;apply FiniteCodes.subset_le;intros i on;unfold FiniteCodes.member in on.
       rewrite Nat.land_spec in on;apply andb_true_iff in on as [l r].
       apply standard_bit,(cov i I);split;apply standard_bit;assumption. }
 destruct(proj1(chosen_at full (fin_match a(fin_match b(fun _:Fin 0=>origin)))pair_env)
    (arith 2 F valid _))as [x [_ pack]];exists x;exact pack.
Qed.
Lemma index_bound {M}(arith:ambient M)(i a:carrier M):bit full i a->below i a.
Proof.
 pose(F:=implication(Graphs.bit(reg 2 0)(reg 2 1))(less_equal(reg 2 0)(reg 2 1))).
 assert(valid:forall r,@sat naturals 2 full r F).
 { intros r h;apply bit_read,standard_bit in h.
   exact(Nat.lt_le_incl _ _(FiniteCodes.member_smaller _ _ h)). }
 intro on;apply(arith 2 F valid(fin_match i(fin_match a(fun _:Fin 0=>origin))));apply bit_read;exact on.
Qed.
Theorem in_segment {M} (arith:ambient M) D (cut:@initial M D)(a b:carrier M)
 (da:D a)(db:D b)(bank:packet D a):
 exists x,D x /\ below x a /\ exact_mask D a b x /\ least D a b x.
Proof.
 destruct(ambient_choice arith a b)as [x [fit [bits minimal]]].
 pose(dx:=down _ cut x a fit da).
 exists x;split;[exact dx|split;[exact fit|split]].
 - intros i di;split.
   + intro on;pose(ambient_bit:=upwards D cut i x di dx on).
     destruct(proj1(bits i I)ambient_bit)as [l r].
     pose(inc:=index_bound arith i a l).
     split;apply (absolute arith D cut a bank);assumption.
   + intros [l r];pose(left_bit:=upwards D cut i a di da l).
     apply(absolute arith D cut a bank i x di dx(index_bound arith i a left_bit)).
     apply(bits i I);split;[exact left_bit|exact(upwards D cut i b di db r)].
 - intros y dy ya cov;apply(minimal y I ya).
   intros i _ [l r];pose(inc:=index_bound arith i a l);pose(di:=down _ cut i a inc da).
   apply(upwards D cut i y di dy),(cov i di);split;apply(absolute arith D cut a bank);assumption.
Qed.
Theorem at_names {M n} (arith:ambient M) D (cut:@initial M D)(rho:Fin n->carrier M)e
 (a:D(eval rho(e 2)))(b:D(eval rho(e 0)))(old:sat D rho(Domain.name true(e 2)(e 3))):
 sat D rho(read window e chosen).
Proof. apply chosen_at,in_segment;try assumption;apply(from_name D rho (e 2)(e 3));try assumption;exact(standard _ cut 0). Qed.
Print Assumptions ambient_choice.
Print Assumptions in_segment.
Print Assumptions at_names.
