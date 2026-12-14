(** Converting an unbounded numerical common-member search to the original
    set quantifier. A positive bit of the first set pays the witness's rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton Candidate.
From RankMeet Require Import Rows Least Diagnostic.
From RankPrefix Require Bank Policy Patterns Collect.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation C := (Bank.condition Bank.palette).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Ltac fetch e H F:=constr:(mem C H F ltac:(cbn;tauto) _ e).
Local Ltac read_names e H c h id:=
 let nm:=fetch e H (named true c h) in pose(id:=nm);rewrite Bank.read_name in id by discriminate.

Lemma positive H i r a h (rf:r<>32)(hf:h<>32):
 seq C H(named true i r)->seq C H(named true a h)->seq C H(digit i a)->seq C H(member i r a h).
Proof. intros I A b n e;pose(ii:=I n e);pose(aa:=A n e).
 rewrite Bank.read_name in ii,aa by assumption.
 exact(Rows.from_bit _ _ _ _ _ (Bank.original _ _ _ _ ii)(Bank.original _ _ _ _ aa)(b n e)).
Qed.
Lemma visible H i r a h (rf:r<>32)(hf:h<>32):
 seq C H(named true i r)->seq C H(named true a h)->seq C H(member i r a h)->seq C H(digit i a).
Proof. intros I A b n e;pose(ii:=I n e);pose(aa:=A n e).
 rewrite Bank.read_name in ii,aa by assumption.
 exact(bit_from_old _ _ _ _ _ (lhs ii)(lhs aa)(b n e)).
Qed.

Definition raw:=ex 8(meet(digit 8 6)(digit 8 0)).
Definition shared:=andH(member 8 9 6 7)(member 8 9 0 1).
Definition seen:=no(forall_name true 8 9(no shared)).
Lemma member_rank:seq C[digit 8 6;named true 6 7](ex 9(named true 8 9)).
Proof.
 intros n e;read_names e [digit 8 6;named true 6 7] 6 7 a.
 pose(f:=fun j=>match j with 2=>e 6|3=>e 7|_=>e 8 end).
 apply(supply C _ f _ _ (Collect.rank_at Bank.palette));constructor;[|constructor;[|constructor]].
 - exact(Rows.index _ _ _ (admitted_good _ _ _ (Bank.original _ _ _ _ a))(here_rule _ _)).
 - rewrite Bank.read_name by discriminate;exact a.
Qed.
Lemma witness:seq C[raw;named true 6 7;named true 0 1]seen.
Proof.
 openw 8 (meet(digit 8 6)(digit 8 0));[hyp|].
 apply(have C _ (digit 8 6));[apply(left _ _ _(digit 8 0));hyp|].
 openw 9 (named true 8 9);[inherited member_rank|].
 assume;apply(useA _ _ shared).
 - apply(useA _ _(named true 8 9));[apply(take _ _ 9),(take _ _ 8);hyp|hyp].
 - apply hpair;[eapply(positive _ 8 9 6 7);try discriminate;hyp|
   apply(positive _ 8 9 0 1 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|apply(right _ _(digit 8 6));hyp]].
Qed.
Lemma recover:seq C[seen;named true 6 7;named true 0 1]raw.
Proof. apply classical_seq;apply(useA _ _(forall_name true 8 9(no shared)));[hyp|].
 intro_all;intro_all;assume;assume;apply(useA _ _ raw);[hyp|apply give,pair].
 - apply(visible _ 8 9 6 7 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|apply(hleft _ _ _ (member 8 9 0 1));hyp].
 - apply(visible _ 8 9 0 1 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|apply(hright _ _ (member 8 9 6 7));hyp].
Qed.
Print Assumptions member_rank.
Print Assumptions witness.
Print Assumptions recover.
