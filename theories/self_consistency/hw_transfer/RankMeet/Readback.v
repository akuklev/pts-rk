(** Any raw observer with a positive bit obtains an admitted rank from
    the operand itself. Thus a genuine set witness recovers its arithmetic
    mask on *all* indices, even when no observer rank was supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From RankSep Require Import Rules Domain Edges Singleton Candidate.
From RankMeet Require Import Rows Least Endpoint Support Pattern.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation use x y:=(implication_elim _ _ _ _ x y).
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Lemma observer {n} G (i a h:term n) (nm:derives G(name true a h))(bit:derives G(HierarchyTest.Graphs.bit i a)):
 derives G(existential(name true(trename fsucc i)(variable fzero))).
Proof.
 pose(e:=fun j=>match j with 2=>a|3=>h|_=>i end).
 assert(sz:derives G(less_equal i a))by(exact(index _ _ _ (admitted_good _ _ _ nm)bit)).
 pose(p:=supply window _ e G _ rank_output).
 assert(obs:derives G(read window e(ex 5(named true 4 5)))).
 { apply p;repeat first[apply Forall_cons|apply Forall_nil];[exact sz|rewrite read_name by discriminate;exact nm]. }
 change(derives G(existential(read window(up e 5)(named true 4 5))))in obs.
 now rewrite read_name in obs by discriminate.
Qed.
Definition has_rank:=ex 7(named true 6 7).
Local Ltac fetch e H P:=constr:(mem window H P ltac:(cbn;tauto) _ e).
Local Ltac read_names e H c h a :=
 let p:=fetch e H (named true c h) in pose(a:=p);rewrite read_name in a by discriminate.
Lemma lift_bits c h (safe:h<>32):seq window[digit 6 c;named true c h]has_rank.
Proof. intros n e;
 match goal with |-derives ?J _=>change(derives J(existential(read window(up e 7)(named true 6 7))))end.
 rewrite read_name by discriminate.
 match goal with |-derives(map _ ?H)_=>pose(a:=mem window H (named true c h)ltac:(cbn;tauto)_ e);
 let p:=fetch e H (digit 6 c) in pose(b:=p)end.
 rewrite read_name in a by exact safe;exact(observer _ _ _ _ a b).
Qed.
Definition inputs:=[rows;named true 4 5;named true 2 3;named true 0 1].
Lemma exact:seq window inputs exact_bits.
Proof.
 intro_all;apply pair;assume.
 - openw 7 (named true 6 7);[inherited (lift_bits 4 5 ltac:(discriminate))|].
   apply(have window _ both).
   { apply(useA _ _(member 6 7 4 5)).
     - apply(hleft _ _ _ (imp both(member 6 7 4 5))).
       apply(useA _ _(named true 6 7));[apply(take _ _ 7),(take _ _ 6);hyp|hyp].
     - match goal with |-seq _ ?H _=>intros n e;read_names e H 6 7 i;read_names e H 4 5 a;
       let p:=fetch e H (digit 6 4) in exact(from_bit _ _ _ _ _ i a p)end. }
   apply pair;match goal with |-seq _ ?H (digit _ ?c)=>intros n e;read_names e H 6 7 i;
    let h:=eval compute in (S c) in read_names e H c h a;
    let row:=fresh "edge" in assert(row:derives(map(read window e)H)(read window e(member 6 7 c h)))by
      (first[exact(hleft window H _ _ (mem window H both ltac:(cbn;tauto)) n e)|
             exact(hright window H _ _ (mem window H both ltac:(cbn;tauto)) n e)]);
    exact(bit_from_old _ _ _ _ _ (lhs i)(lhs a)row)end.
 - apply(have window _ (digit 6 2));[apply(left _ _ _ (digit 6 0));hyp|].
   openw 7 (named true 6 7);[inherited (lift_bits 2 3 ltac:(discriminate))|].
   apply(have window _ (member 6 7 4 5)).
   { apply(useA _ _ both).
     - apply(hright _ _ (imp(member 6 7 4 5)both)).
       apply(useA _ _(named true 6 7));[apply(take _ _ 7),(take _ _ 6);hyp|hyp].
     - apply hpair;match goal with |-seq _ ?H (member _ _ ?c ?h)=>intros n e;read_names e H 6 7 i;read_names e H c h a;
      let v:=fetch e H (need 6) in first[exact(from_bit _ _ _ _ _ i a(lhs v))|exact(from_bit _ _ _ _ _ i a(rhs v))]end. }
   match goal with |-seq _ ?H _=>intros n e;read_names e H 6 7 i;read_names e H 4 5 a;
    let v:=fetch e H (member 6 7 4 5) in exact(bit_from_old _ _ _ _ _ (lhs i)(lhs a)v)end.
Qed.
Theorem standard_output {n} G (e:nat->term n) x (out:e 4=numeral x)
 (evidence:Forall (fun t=>derives G(read window e t)) inputs):derives G(bounded_support e x).
Proof.
 pose proof(supply window inputs e G _ exact evidence)as p.
 change(derives G(represents(common e)(e 4)))in p.
 rewrite out in p. apply universal_intro,implication_intro.
 pose proof(ModelChoice.Moves.proof _ _ p _ fsucc _ (fun F H=>in_map _ _ _ H))as moved.
 change(derives(map(frename fsucc)G)(universal(frename(Syntax.weak fsucc)(agrees(common e)(numeral x)))))in moved.
 pose proof(universal_elim _ _ _ (variable fzero)moved)as row;rewrite UniformLogic.Branch.open_fresh in row.
 unfold agrees in row;rewrite rename_numeral in row.
 apply(Rows.index _ (variable fzero)(numeral x));[apply Uniform.Standard.all_standard|].
 exact(use(under _ _ _ (rhs row))(here_rule _ _)).
Qed.
Print Assumptions observer.
Print Assumptions exact.
Print Assumptions standard_output.
