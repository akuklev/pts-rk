(** Recover every ambient bit up to an admitted base with the same two
    power-table parameters from the cut's own level certificate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Certificates.
From Uniform Require Validation Selector.
From HierarchyTest Require Graphs Arithmetic.
From ModelPacking Require Import Reflection.
From RankSep Require Domain.
From RankMinimum Require Import Segments Semantics Restriction.
Import FirstOrder FunctionalSyntax.

Definition fixed := witness 1 (V 16) (Both (Both(Le(N 1)(V 1))(Le(V 0)(V 1))) (Both body block)).
Definition fixed_bound:bounded fixed.
Proof. apply b_ex;[discriminate|apply b_both;[apply b_both;apply b_le|apply b_both;[exact body_bound|exact block_bound]]]. Defined.
Definition query {X}(e:nat->X)i t:=set(set e 0 i)16 t.
Definition bounded_bit {M} D (v:nat->carrier M)i t:=holds D(query v i t)fixed.

Lemma standard_recovery v i t (c:Validation.holds v certificate)(fit:i<=v 0)
 (on:Validation.holds (fun j=>if j=?16 then t else i) Graphs.bit_template):
 Validation.holds(query v i t)fixed.
Proof.
 destruct on as [p [le [table tail]]].
 pose proof(proj1(Arithmetic.power_exact _)table)as pow;change(p=2^i)in pow;subst p.
 destruct(prefix v c i fit)as [small rows].
 exists(2^i);split;[exact le|split].
 - split.
   + change(1<=2^i);pose proof(Nat.pow_nonzero 2 i ltac:(lia));lia.
   + change(i<=2^i);pose proof(Nat.pow_gt_lin_r 2 i ltac:(lia));lia.
 - split;[exact rows|exact tail].
Qed.

(** The seven certificate registers and two query arguments occupy nine open slots. *)
Definition slots {X} (v:nat->X) i:=match i with 9=>v 6|_=>v i end.
Fixpoint reg n i : term n:=match n return term n with
| O=>zero | S k=>match i with 0=>variable fzero|S j=>trename fsucc(reg k j)end end.
Definition env:=slots(reg 9).
Definition test:=implication (fm env certificate)
 (implication(less_equal(reg 9 7)(env 0))
 (implication(Graphs.bit(reg 9 7)(reg 9 8))(fm(query env (reg 9 7)(reg 9 8))fixed))).
Lemma transfer {M}(arith:ambient M)(v:nat->carrier M) i t (cert:holds full v certificate)
 (fit:below i(v 0))(on:bit full i t):bounded_bit full v i t.
Proof.
 pose(f:=fun j=>match j with 6=>v 9|7=>i|8=>t|_=>v j end).
 pose(rho:=fin_match (f 0)(fin_match (f 1)(fin_match (f 2)(fin_match(f 3)
 (fin_match(f 4)(fin_match(f 5)(fin_match(f 6)(fin_match(f 7)(fin_match(f 8)(fun _:Fin 0=>origin)))))))))).
 assert(valid:forall r,@sat naturals 9 full r test).
 { intro r;unfold test;cbn [sat];pose(u:=fun j=>eval r(env j)).
   intros c inc b. apply(expand _ fixed r (query env (reg 9 7)(reg 9 8)) (query u(eval r(reg 9 7))(eval r(reg 9 8))) ltac:(intro j;unfold query,set,u;destruct(j=?16),(j=?0);reflexivity)).
   apply std_truth. apply standard_recovery;[apply std_truth,(expand _ certificate r env u ltac:(intro;reflexivity)),c|exact inc|].
   apply std_truth,(bit_read _ r _ _),b. }
 pose(law:=arith _ test valid rho);unfold test in law;cbn [sat]in law.
 set(z:=fun j=>eval rho(env j)).
 assert(c:holds full z certificate)by exact cert.
 assert(on0:sat full rho(Graphs.bit(reg 9 7)(reg 9 8)))by(apply bit_read;exact on).
 pose(out:=law (proj2(expand _ certificate rho env z ltac:(intro;reflexivity))c)fit on0).
 exact(proj1(expand _ fixed rho (query env (reg 9 7)(reg 9 8)) (query z i t) ltac:(intro j;unfold query,set,z;destruct(j=?16),(j=?0);reflexivity))out).
Qed.

Definition packet {M} D (a:carrier M):=exists v, inside D v /\ v 0=a /\ holds D v certificate.
Lemma from_name {M n} D (rho:Fin n->carrier M) x h (dx:D(eval rho x)) (dz:D origin)
 (admitted:sat D rho(Domain.name true x h)):packet D(eval rho x).
Proof.
 assert(g:sat D rho(Selector.good x))by exact(proj1(proj1(proj2(proj1(proj1(proj1 admitted)))))).
 set(u:=set(set(fun _=>origin)0(eval rho x))11(eval rho x)).
 pose(ok:=proj1(expand D Selector.good_template rho (Selector.valuation x) u ltac:(intro j;unfold Selector.valuation,u,set,empty;destruct(j=?11),(j=?0);reflexivity))g).
 destruct (proj2(proj2(proj1 ok))) as [b [db [[m [pos _]] [c [dc [s [ds [f [df [r [dr [l [dl [last table]]]]]]]]]]]]]].
 set(v:=set(set(set(set(set(set u 1 b)2 c)3 s)4 f)5 r)9 l).
 exists v;split.
 - unfold v,u;repeat apply update;auto;intro;exact dz.
 - split;[reflexivity|exact(conj last(conj m(conj pos table)))].
Qed.
Lemma upwards {M} D (cut:@initial M D) i t (di:D i)(dt:D t): bit D i t->bit full i t.
Proof.
 intros [p [dp [le [[pos [lt [c [dc [b [db rows]]]]]] tail]]]].
 exists p;split;[exact I|split;[exact le|split]].
 - split;[exact pos|split;[exact lt|exists c;split;[exact I|exists b;split;[exact I|]]]].
   change(holds full(set(set(set(fun j=>if j=?16 then t else i)1 p)2 c)3 b)body).
   apply(bounded_absolute _ cut _ body_bound);[repeat apply update;auto;intro j;destruct(j=?16);assumption|exact rows].
 - change(holds full(set(fun j=>if j=?16 then t else i)1 p)block).
   apply(bounded_absolute _ cut _ block_bound);[apply update;auto;intro j;destruct(j=?16);assumption|exact tail].
Qed.
Theorem absolute {M} (arith:ambient M) D (cut:@initial M D) a (bank:packet D a)
 i t (di:D i)(dt:D t)(le:below i a):bit D i t <-> bit full i t.
Proof.
 split;[apply upwards;assumption|intro on].
 destruct bank as [v [live [<- cert]]].
 pose(b:=transfer arith v i t (proj1(bounded_absolute _ cut _ cert_bound _ live)cert)le on).
 assert(q:inside D(query v i t))by(unfold query;repeat apply update;assumption).
 destruct(proj2(bounded_absolute _ cut _ fixed_bound _ q)b)as [p [dp [sm [[pos small][rows tail]]]]].
 exists p;split;[exact dp|split;[exact sm|split;[|exact tail]]].
 split;[exact pos|split;[exact small|]].
 exists(v 2);split;[apply live|exists(v 3);split;[apply live|exact rows]].
Qed.
Print Assumptions transfer.
Print Assumptions from_name.
Print Assumptions absolute.
