(** Compare the required predicate to the exact induction instance present
    in Gate.test. The four CRT scalars have no bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates.
From UniformTarget Require Cut.
From RankExt Require Gate Prefix.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Least Diagnostic.
From RankMinimum Require Import Boundary.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Definition entry t i j := witness 10 (V j)
 (bin Id (V j) (Times(V 10)(factor (V i) t (V 26)))).
Definition cell t := witness 26 cap (meet (entry t 21 22)(entry t 23 24)).
Definition apart := no(bin Id(V 12)cap).
Definition step := bounded 12 cap (imp apart (imp(cell(Next(V 12)))(cell(V 12)))).
Definition coded := bounded 12 cap (meet(imp(seen(V 12))(cell(V 12)))
                                         (imp(cell(V 12))(seen(V 12)))).
Local Ltac fetch e H P := constr:(mem window H P ltac:(cbn;tauto) _ e).

Lemma stored : seq window [paid] (imp(cell cap)(imp step(cell(N 0)))).
Proof.
 intros n e;pose(t:=mem window [paid] paid ltac:(cbn;auto) _ e).
 pose(c:=e 32);pose(v:=fun _:nat=>c).
 pose(a:=all_read _ v 21 (All 22(All 23(All 24 Prefix.induction)))(e 21)(lhs(rhs(rhs(rhs(lhs t)))))).
 pose(b:=all_read _ (set v 21(e 21)) 22 (All 23(All 24 Prefix.induction))(e 22)a).
 pose(d:=all_read _ (set(set v 21(e 21))22(e 22)) 23 (All 24 Prefix.induction)(e 23)b).
 exact(all_read _ (set(set(set v 21(e 21))22(e 22))23(e 23))24 Prefix.induction (e 24)d).
Qed.
Lemma advance : seq window [apart;limit;paid] (bin Le(Next(V 12))cap).
Proof.
 intros n e;match goal with |-derives(map _ ?H)_=>
 let t:=fetch e H paid in pose(tab:=t);let r:=fetch e H limit in pose(room:=r);
 let a:=fetch e H apart in pose(ne:=a)end.
 pose(gc:=Edges.good _ _ tab).
 eapply disjunction_elim;[exact(gap _ (e 12)(e 32)(Cut.down _ _ _ gc room))| |apply here_rule].
 apply source_ex_falso;eapply implication_elim;[apply under;exact ne|].
 pose(v:=Uniform.Selector.valuation(e 32)).
 pose(ax:=all_read _ v 12 (Arr(Language.Le(V 12)(V 0))(Arr(Language.Le(V 0)(V 12))(Eq(V 12)(V 0))))(e 12)
 (rhs(rhs(rhs(rhs(lhs(Cut.local_good _ _ gc))))))).
 eapply implication_elim;[apply under;exact(implication_elim _ _ _ _ ax room)|apply here_rule].
Qed.
Definition law := meet(imp(seen(V 12))(cell(V 12)))(imp(cell(V 12))(seen(V 12))).
Lemma down : seq window [coded;paid;no winner;base] step.
Proof.
 intro_all;assume;assume;assume.
 apply(useA _ _(seen(V 12)));[apply(left _ _ _ (imp(cell(V 12))(seen(V 12))));
 apply(useA _ _ limit);[apply(take _ _ 12);hyp|hyp]|].
 apply(have window _ (bin Le(Next(V 12))cap));[inherited advance|].
 apply(have window _ (seen(Next(V 12))));[|inherited predecessor].
 intros n e;match goal with |-derives(map _ ?H)_=>let b:=fetch e H coded in pose(cd:=b);
 let s:=fetch e H (bin Le(Next(V 12))cap) in pose(small:=s);let c:=fetch e H (cell(Next(V 12))) in pose(nowcell:=c)end.
 pose(row0:=all_at window _ e 12 (imp limit law)(successor(e 12))cd).
 exact(implication_elim _ _ _ _ (rhs(implication_elim _ _ _ _ row0 small))nowcell).
Qed.
Lemma above : seq window [coded;paid;fits;base] (cell cap).
Proof.
 apply(have window _ (seen cap));[inherited top|].
 intros n e;match goal with |-derives(map _ ?H)_=>let b:=fetch e H coded in pose(cd:=b);
 let t:=fetch e H paid in pose(tab:=t);let s:=fetch e H (seen cap) in pose(hit:=s)end.
 pose(row0:=all_at window _ e 12 (imp limit law)(e 32)cd).
 exact(implication_elim _ _ _ _ (lhs(implication_elim _ _ _ _ row0 (Cut.reflexive _ _ (Edges.good _ _ tab))))hit).
Qed.
Theorem from_tables : seq window [coded;paid;fits;base] winner.
Proof.
 apply classical_seq.
 apply(have window _ (cell(N 0))).
 { apply(useA _ _ step);[apply(useA _ _(cell cap));[inherited stored|inherited above]|inherited down]. }
 apply(useA _ _(seen(N 0)));[inherited zero_empty|].
 intros n e;match goal with |-derives(map _ ?H)_=>let b:=fetch e H coded in pose(cd:=b);
 let c:=fetch e H (cell(N 0)) in pose(hit:=c)end.
 pose(row0:=all_at window _ e 12 (imp limit law)zero cd).
 exact(implication_elim _ _ _ _ (rhs(implication_elim _ _ _ _ row0(zero_below _ _)))hit).
Qed.
Definition any_codes := ex 21(ex 22(ex 23(ex 24 coded))).
Definition bank := meet paid (bin Le(V 3)cap).
Definition obstruction := ex 32 (meet bank(no any_codes)).
Lemma size : seq window [bank;base] fits.
Proof.
 intros n e;pose(b:=mem window [bank;base] bank ltac:(cbn;auto) _ e).
 pose(a:=mem window [bank;base] base ltac:(cbn;auto) _ e);unfold base in a;rewrite read_name in a by discriminate.
 exact(Cut.below_twice _ (e 32)(e 3)(e 2)(Edges.good _ _ (lhs b))(rhs b)
 (RankExt.Endpoint.band_bound _ _ _ (original _ _ _ _ a))).
Qed.
Theorem every_bank : seq window [no winner;base] (all 32(imp bank(no any_codes))).
Proof.
 intro_all;assume;assume.
 openw 21 (ex 22(ex 23(ex 24 coded)));[hyp|].
 openw 22 (ex 23(ex 24 coded));[hyp|].
 openw 23 (ex 24 coded);[hyp|].
 openw 24 coded;[hyp|].
 apply(useA _ _ winner);[hyp|].
 apply(have window _ fits);[inherited size|].
 apply(have window _ paid);[apply(left _ _ _ (bin Le(V 3)cap));hyp|inherited from_tables].
Qed.
Theorem actual_interval : seq window [no winner;base] obstruction.
Proof.
 openw 32 bank;[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 apply give,pair;[hyp|apply(useA _ _ bank);[apply(take _ _ 32);inherited every_bank|hyp]].
Qed.
Print Assumptions stored.
Print Assumptions from_tables.
Print Assumptions every_bank.
Print Assumptions actual_interval.
