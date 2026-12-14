(** An original variable lookup need not return a classifier proof whose
    numeric code is smaller than the original variable proof. Compare the
    checker numbers symbolically without evaluating a unary square tower. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes ContextLookupCodes ExplicitProofChecker ArithmeticCheckerCoverage
 ArithmeticCheckerCoverageBase ArithmeticCheckerProgram ArithmeticTreeCodes StructuralCodes.
Import ListNotations StructuralCodes ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
 ExplicitProofChecker.ExplicitProofChecker ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation number:=ArithmeticTreeCodes.encode.
Fixpoint depth t:=match t with Atom _=>0|Pair a b=>S(Nat.max(depth a)(depth b)) end.
Fixpoint floor d:=match d with 0=>0|S h=>pair 0(floor h)end.
Lemma floor_le a b:a<=b -> floor a<=floor b.
Proof. induction 1;[lia|eapply Nat.le_trans;[exact IHle|];apply Nat.lt_le_incl,(proj1(proj2(pair_bounds 0 _)))]. Qed.
Lemma enclosure t:floor(depth t)<=number t /\ 8*number t+32<=floor(S(S(depth t))).
Proof.
 induction t as [tag|x [lx ux] y [ly uy]].
 - cbn[depth encode];pose proof(tag_bound tag);change (0<=tag_number tag /\ 8*tag_number tag+32<=1056);lia.
 - set(h:=Nat.max(depth x)(depth y));change
    (pair 0(floor h)<=pair(number x)(number y) /\ 8*pair(number x)(number y)+32<=pair 0(floor(S(S h)))).
   split.
   + assert(E:floor h<=number x+number y)by(unfold h;destruct(Nat.max_dec(depth x)(depth y))as [H|H];rewrite H;lia).
     unfold pair;pose proof(Nat.mul_le_mono _ _ _ _ E E);nia.
   +
     assert(X:8*number x+32<=floor(S(S h)))by(eapply Nat.le_trans;[exact ux|apply floor_le;unfold h;lia]).
     assert(Y:8*number y+32<=floor(S(S h)))by(eapply Nat.le_trans;[exact uy|apply floor_le;unfold h;lia]).
     assert(E:4*(number x+number y)+32<=floor(S(S h)))by lia.
     pose proof(Nat.mul_le_mono _ _ _ _ E E);unfold pair;nia.
Qed.
Lemma separated a b:S(S(depth a))<=depth b -> number a<number b.
Proof. intros le;destruct(enclosure a)as[_ hi];destruct(enclosure b)as[lo _];pose proof(floor_le _ _ le);lia. Qed.

Definition u n:=@𝓤 nat n 0.
Definition pi0 n:=@Π nat n (u n)(u(S n)).
Definition universe {n} (G:Ctx nat n)(w:wf G):typ G(u n)(u n):=typ_sort G 0 w.
Definition pi_formation {n}(G:Ctx nat n)(w:wf G):typ G(pi0 n)(𝓤 1):=
 typ_product G (u n)(u(S n)) 0 0 (universe G w)(universe _ (wf_extend G _ 0 (universe G w))).
Definition ctx:=ε & pi0 0.
Definition valid:=wf_extend ε (pi0 0) 1 (pi_formation ε wf_empty).
Definition original:=typ_variable ctx fzero valid.
Definition selected:typ ctx (ctx !! fzero)(𝓤 1):=pi_formation ctx valid.
Theorem reconstructed_larger:number(quote_typing original)<number(quote_typing selected).
Proof. apply separated;vm_compute;lia. Qed.
Lemma row {n}(G:Ctx nat n)t T(p:typ G t T):
 ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Tree
 [number(quote_typing p);number(encode_judgment(TypingJudgment G t T))].
Proof. destruct(typing_quotation_checked _ _ _ _ p)as[E H].
 rewrite <-E;eapply ArithmeticCheckerCoverage.tree_coverage;exact H. Qed.
Theorem actual :
 ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Tree
 [number(quote_typing original);number(encode_judgment(TypingJudgment ctx(var fzero)(ctx!!fzero)))] /\
 ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Tree
 [number(quote_typing selected);number(encode_judgment(TypingJudgment ctx(ctx!!fzero)(𝓤 1)))] /\
 number(quote_typing original)<number(quote_typing selected).
Proof. repeat split;first[apply row|exact reconstructed_larger]. Qed.
Print Assumptions reconstructed_larger.
Print Assumptions actual.

(** The same estimate also makes a rank certificate out of a tree's pairing
    depth. No conversion from a regenerated proof number back to c is used. *)
Definition allowance h:=2^(2^h).
Lemma allowance_step h:allowance(S h)=allowance h * allowance h.
Proof. unfold allowance;change (2^(2*2^h)=2^(2^h)*2^(2^h));replace (2*2^h) with (2^h+2^h) by lia;apply Nat.pow_add_r. Qed.
Lemma floor_paid d:floor d+32<=allowance(3+d).
Proof.
 induction d as [|d ih];[vm_compute;lia|].
 replace (3+S d) with (S(3+d))by lia;rewrite allowance_step.
 change(32+floor d*floor d+0+32<=allowance(3+d)*allowance(3+d)).
 pose proof(Nat.mul_le_mono _ _ _ _ ih ih);nia.
Qed.
Lemma depth_credit p: number p<=allowance(5+depth p).
Proof.
 destruct(enclosure p)as[_ hi];pose proof(floor_paid(S(S(depth p))))as cap.
 replace (3+S(S(depth p))) with (5+depth p) in cap by lia;lia.
Qed.
Lemma depth_below_code p:depth p<=number p.
Proof. induction p as [tag|x hx y hy];[cbn;lia|].
 change (S(Nat.max(depth x)(depth y))<=pair(number x)(number y)).
 destruct(pair_bounds(number x)(number y))as[L[R _]];lia. Qed.
Theorem selected_credit: number(quote_typing selected)<=allowance(number(quote_typing original)).
Proof.
 eapply Nat.le_trans;[apply depth_credit|];unfold allowance;repeat apply Nat.pow_le_mono_r;try lia.
 pose proof(proj1(enclosure(quote_typing original)))as bound.
 assert(lt0:5+depth(quote_typing selected)<=floor 2)by(vm_compute;lia).
 eapply Nat.le_trans;[exact lt0|];eapply Nat.le_trans;[apply floor_le|exact bound].
 vm_compute;lia.
Qed.
Print Assumptions selected_credit.

Inductive subcode (s:code):code->Prop:=
| same_code:subcode s s
| left_part x y:subcode s x->subcode s(Pair x y)
| right_part x y:subcode s y->subcode s(Pair x y).
Local Open Scope bool_scope.
Definition asks_classifier j:=match j with
 |Pair(Atom CVar)(Pair _ (Pair C (Pair t _)))=>
   code_eqb C(ContextLookupCodes.encode_ctx ctx) && code_eqb t(encode_term(ctx!!fzero))
 |_=>false end.
Fixpoint search p:=asks_classifier(claim p) || match p with
 |Atom _=>false|Pair l r=>search l || search r end.
Lemma found p t:subcode p t->asks_classifier(claim p)=true->search t=true.
Proof. intros sub yes;induction sub.
 - destruct p;cbn[search];rewrite yes;reflexivity.
 - cbn[search];repeat rewrite Bool.orb_true_iff;auto.
 - cbn[search];repeat rewrite Bool.orb_true_iff;auto. Qed.
Theorem no_physical_formation g p : subcode p (quote_typing original) ->
 claim p<>encode_judgment(TypingJudgment ctx(ctx!!fzero)(𝓤 g)).
Proof.
 intros sub eq. assert(yes:asks_classifier(claim p)=true).
 { rewrite eq;cbn[encode_judgment asks_classifier];rewrite !code_eqb_refl;reflexivity. }
 pose(hit:=found _ _ sub yes).
 assert(absent:search(quote_typing original)=false)by reflexivity. congruence.
Qed.

Definition basic:=typ_sort ε 0 wf_empty.
Fixpoint padded k:typ ε (u 0)(u 0):=match k with
 |0=>basic
 |S i=>typ_conversion ε (u 0)(u 0)(u 0)0 (padded i)(equal_reflexive _ _ _ basic) end.
Lemma padding_step k:number(quote_typing(padded k))<number(quote_typing(padded(S k))).
Proof.
 cbn[padded quote_typing node encode_list encode].
 eapply Nat.lt_trans;[|apply(proj1(proj2(pair_bounds _ _)))].
 eapply Nat.lt_trans;[|apply(proj1(proj2(pair_bounds _ _)))].
 apply(proj1(pair_bounds _ _)).
Qed.
Theorem arbitrary_formation k:exists p:typ ε (u 0)(u 0),check(quote_typing p)=true /\ k<number(quote_typing p).
Proof.
 exists(padded(S k));split;[apply typing_quotation_checked|].
 assert(H:forall i,i<=number(quote_typing(padded i)))by
  (intros i;induction i;[lia|pose proof(padding_step i);lia]).
 specialize(H(S k));lia.
Qed.
Print Assumptions no_physical_formation.
Print Assumptions arbitrary_formation.
