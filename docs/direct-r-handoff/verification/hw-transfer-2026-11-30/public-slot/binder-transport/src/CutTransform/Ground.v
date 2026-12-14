From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia Logic.ConstructiveEpsilon.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticCallBounds
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticBoundedBlockSubstitution ArithmeticFormulaSubstitution.
Module Ground.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition scan (P:nat->Prop) (d:forall i,{P i}+{~P i}):forall n, {i:nat | i<=n /\ P i}+{forall i,i<=n->~P i}.
Proof.
 induction n as [|n IH];[destruct (d 0) as [yes|no]|destruct (d (S n)) as [yes|no]].
 - left;exists 0;auto.
 - right;intros i H;replace i with 0 by lia;exact no.
 - left;exists (S n);auto.
 - destruct IH as [[i [hi pi]]|none];[left;exists i;split;[lia|exact pi]|right].
   intros i hi;destruct (Nat.eq_dec i (S n)) as [->|ne];[exact no|apply none;lia].
Defined.
Definition negdec P (d:{P}+{~P}):{~P}+{~~P}.
Proof. destruct d;[right;tauto|left;assumption]. Defined.
Definition decision A : forall v,{holds v (embed A)}+{~holds v (embed A)}.
Proof.
 induction A;intro v;cbn [embed holds].
 - destruct p;cbn [embed_atom holds term_value];first [apply Nat.eq_dec|apply le_dec].
 - right;tauto.
 - destruct (IHA1 v),(IHA2 v);cbn [embed] in *;first [left;tauto|right;tauto].
 - destruct (IHA1 v),(IHA2 v);first [left;tauto|right;tauto].
 - destruct (IHA1 v),(IHA2 v);first [left;tauto|right;tauto].
 - change ({forall i,i<=v n->holds (extend i v) (embed A)}+{~(forall i,i<=v n->holds (extend i v) (embed A))}).
   destruct (scan _ (fun i=>negdec _ (IHA (extend i v))) (v n)) as [[i [le no]]|all].
   + right;intro H;apply no,H,le.
   + left;intros i hi;destruct (IHA (extend i v));[assumption|exfalso;apply (all i hi);assumption].
 - change ({exists i,i<=v n /\ holds (extend i v) (embed A)}+{~(exists i,i<=v n /\ holds (extend i v) (embed A))}).
   destruct (scan _ (fun i=>IHA (extend i v)) (v n)) as [[i H]|none];[left;exists i;exact H|right;intros [i [le yes]];exact (none i le yes)].
Defined.
Definition prefix n G B : (forall i,i<n -> derives G (inst (numeral i) B)) -> derives G (ArithmeticInductionSyntax.before B (numeral n)).
Proof.
 induction n as [|n IH];intro H.
 - apply all_intro,imp_intro,imp_intro,false_elim. eapply imp_elim;[apply (successor_impossible _ Zero)|].
   eapply transitive;[apply successor_monotone,zero|apply here].
 - apply ArithmeticPrefixRules.advance;[apply IH;intros;apply H;lia|apply (H n);lia].
Defined.
Definition finite_all n G B (H:forall i,i<=n -> derives G (inst (numeral i) B)):derives G (BAll (numeral n) B).
Proof.
 pose (p:=prefix (S n) G B (fun i hi=>H i ltac:(lia))).
 pose proof (ArithmeticDomainDeductions.fresh_all G _ p) as f.
 apply all_intro,imp_intro. eapply imp_elim;[eapply imp_elim;[apply under;exact f|apply successor_right,here]|apply successor_monotone,here].
Defined.
Definition eliminate_all G b B i (H:derives G (BAll b B)) (le:derives G (Le i b)):derives G (inst i B).
Proof. pose proof (all_elim _ _ i H) as q;cbn [BAll inst subst_formula] in q;rewrite instantiate_shift_term in q;exact (imp_elim _ _ _ q le). Defined.
Definition exists_one G b B i (H:derives G (inst i B)) (le:derives G (Le i b)):derives G (BEx b B).
Proof. apply (ex_intro _ _ i);cbn [inst subst_formula subst_term replace_zero];rewrite instantiate_shift_term;apply and_intro;assumption. Defined.
Definition not_exists G b B (n:derives G (BAll b (Not B))):derives G (Not (BEx b B)).
Proof.
 apply imp_intro; eapply ex_elim;[apply here|].
 pose proof (ArithmeticDomainDeductions.fresh_all _ _ (under _ (BEx b B) _ n)) as all.
 eapply imp_elim;[eapply imp_elim;[apply under;exact all|eapply and_left;apply here]|eapply and_right;apply here].
Defined.
Definition valuation (v:nat->nat) i:=numeral (v i).
Definition form v A:=subst_formula (valuation v) (embed A).
Lemma at_number A v i : inst (numeral i) (subst_formula (lift_subst (valuation v)) (embed A))=form (extend i v) A.
Proof. rewrite ArithmeticBoundedBlockSubstitution.body_inst;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|j];reflexivity. Qed.
Definition calc G v t:derives G (Eq (subst_term (valuation v) t) (numeral (term_value v t))).
Proof.
 induction t;cbn [subst_term term_value];try apply eq_reflexivity.
 - apply successor;exact IHt.
 - eapply ArithmeticEquality.transitivity;[exact (addition G _ _ _ _ IHt1 IHt2)|apply ArithmeticNumeralDeductions.add].
 - eapply ArithmeticEquality.transitivity;[exact (multiplication G _ _ _ _ IHt1 IHt2)|apply ArithmeticNumeralDeductions.multiply].
 - eapply ArithmeticEquality.transitivity;[apply exponential;exact IHt|apply ArithmeticNumeralExponent.power].
Defined.
Definition signed v A := ((holds v (embed A)->forall G,derives G (form v A)) *
 ((~holds v (embed A))->forall G,derives G (Not (form v A))))%type.
Definition eq_yes G v t u (H:term_value v t=term_value v u):derives G (subst_formula (valuation v) (Eq t u)).
Proof. cbn [subst_formula];eapply ArithmeticEquality.transitivity;[apply calc|rewrite H;apply symmetry,calc]. Defined.
Definition eq_no G v t u (H:term_value v t<>term_value v u):derives G (Not (subst_formula (valuation v) (Eq t u))).
Proof. apply imp_intro;eapply imp_elim;[apply ArithmeticCallBounds.numeral_distinct;exact H|].
 eapply ArithmeticEquality.transitivity;[apply symmetry,calc|eapply ArithmeticEquality.transitivity;[apply here|apply calc]].
Defined.
Definition le_yes G v t u (H:term_value v t<=term_value v u):derives G (subst_formula (valuation v) (Le t u)).
Proof. cbn [subst_formula];eapply left_equality;[apply symmetry,calc|]. eapply right_equality;[apply symmetry,calc|apply ArithmeticNumeralDeductions.order;exact H]. Defined.
Definition le_no G v t u (H:~term_value v t<=term_value v u):derives G (Not (subst_formula (valuation v) (Le t u))).
Proof. apply imp_intro;eapply imp_elim;[apply (successor_impossible _ (subst_term (valuation v) u))|].
 eapply transitive;[|apply here]. apply (le_yes _ _ (Succ u) t);cbn [term_value];lia.
Defined.
Definition realize A:forall v,signed v A.
Proof.
 induction A as [a| |A a B b|A a B b|A a B b|n A ih|n A ih];intro v;split; intros H G.
 - destruct a;match goal with |- derives _ (form _ ?p) =>
   let f:=eval cbn [embed embed_atom] in (embed p) in
   lazymatch f with Eq ?t ?u=>exact (eq_yes G v t u H)|Le ?t ?u=>exact (le_yes G v t u H) end end.
 - destruct a;match goal with |- derives _ (Not (form _ ?p)) =>
   let f:=eval cbn [embed embed_atom] in (embed p) in
   lazymatch f with Eq ?t ?u=>exact (eq_no G v t u H)|Le ?t ?u=>exact (le_no G v t u H) end end.
 - exfalso;exact H.
 - apply imp_intro,here.
 - apply imp_intro;destruct (decision A v) as [yes|no].
   + exact (fst (b v) (H yes) _).
   + apply false_elim;eapply imp_elim;[exact (snd (a v) no _)|apply here].
 - apply imp_intro. destruct (decision A v) as [yes|no];[|exfalso;apply H;intro ha;contradiction].
   eapply imp_elim;[apply (snd (b v));intro hb;apply H;exact (fun _=>hb)|].
   eapply imp_elim;[apply here|exact (fst (a v) yes _)].
 - apply and_intro;[exact (fst (a v) (proj1 H) _)|exact (fst (b v) (proj2 H) _)].
 - apply imp_intro;destruct (decision A v) as [yes|no].
   + eapply imp_elim;[apply (snd (b v));intro hb;apply H;split;assumption|eapply and_right;apply here].
   + eapply imp_elim;[exact (snd (a v) no _)|eapply and_left;apply here].
 - destruct (decision A v) as [yes|no];[apply or_left;exact (fst (a v) yes _)|].
   apply or_right;apply (fst (b v));destruct H;tauto.
 - apply imp_intro;eapply or_elim;[apply here| |].
   + eapply imp_elim;[apply (snd (a v));intro ha;apply H;left;exact ha|apply here].
   + eapply imp_elim;[apply (snd (b v));intro hb;apply H;right;exact hb|apply here].
 - apply finite_all;intros i le;rewrite at_number;apply (fst (ih _)),H,le.
 - destruct (scan _ (fun i=>negdec _ (decision A (extend i v))) (v n)) as [[i [le bad]]|none].
   + apply imp_intro;eapply imp_elim;[exact (snd (ih _) bad _)|].
     rewrite <-at_number. eapply eliminate_all;[apply here|apply ArithmeticNumeralDeductions.order;exact le].
   + exfalso;apply H;intros i le;destruct (decision A (extend i v));[assumption|exfalso;apply (none _ le);assumption].
 - destruct (scan _ (fun i=>decision A (extend i v)) (v n)) as [[i [le yes]]|none].
   + apply (exists_one _ _ _ (numeral i));[rewrite at_number;exact (fst (ih _) yes _)|apply ArithmeticNumeralDeductions.order;exact le].
   + exfalso;destruct H as [i [le yes]];exact (none i le yes).
 - apply not_exists,finite_all;intros i le.
   change (derives G (Not (inst (numeral i) (subst_formula (lift_subst (valuation v)) (embed A))))).
   rewrite at_number;apply (snd (ih _));intro yes;apply H;exists i;split;assumption.
Defined.
End Ground.
Print Assumptions Ground.realize.
