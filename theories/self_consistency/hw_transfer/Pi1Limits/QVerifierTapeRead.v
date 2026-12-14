(** Open an arbitrary, possibly nonstandard proof line. The selected rule
    has standard finite arity. Its index, register values and all pointers
    are committed in the digit removed from the supplied word at this line. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories HSetSemantics EARelationalSemantics EARelationalModelLaws
 EARelationalValueHelpers EANativeCodingSyntax EANativeQuotient.
From Pi1Limits Require Import QVerifierRules QVerifierMatrix QVerifierReadback QVerifierTape.
Import ListNotations.
Unset Implicit Arguments.

Definition width c:=slots c+length(premises c)+length(premises c)+2.
Definition info id c := pairing (numeral id)
  (pairing (coords(fields 0 (slots c))) (coords(fields (slots c) (length(premises c))))).
Definition line_digit id c:=pairing (code(head c)) (info id c).
Definition refs c := combine (seq 0 (length(premises c))) (premises c).

Section Read.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma choose_line qp proof rho : er_formula_denote M rho (alternatives qp proof) ->
 exists id c,In (id,c) (numbered qp) /\ proof_fact(head c)=proof /\
 er_formula_denote M rho (instruction_cell proof (id,c)).
Proof.
 unfold alternatives;set(ls:=filter _ (numbered qp)).
 assert (choice:forall l:list(nat*clause),
   er_formula_denote M rho (some(map (instruction_cell proof)l)) ->
   exists ic, In ic l /\ er_formula_denote M rho (instruction_cell proof ic)).
 { intro l;induction l as [|ic tl IH];cbn [map some fold_right].
   - intro bot;exfalso;apply bot;destruct(er_zero_total M A) as [z hz].
     exact(er_eq_same_value M A rho zero zero z hz hz).
   - rewrite(er_or_denote M classic);intros [here|there].
     + exists ic;auto using in_eq.
     + destruct(IH there) as [r [member ok]];exists r;auto using in_cons. }
 intro seen;destruct(choice ls seen) as [[id c] [member ok]];unfold ls in member.
 apply filter_In in member as [included same];cbn [snd] in same.
 exists id,c;split;[exact included|];split;[destruct proof,(proof_fact(head c));cbn in same;congruence|exact ok].
Qed.

Lemma proof_at qp rho i (run:er_formula_denote M rho (accepts qp)) (fits:er_order M i (rho 2)):
 er_formula_denote M (er_extend M i rho) (alternatives qp true).
Proof.
 apply(proj1(enc_bounded_forall_denote M A rho (Var 2) _ (rho 2) (er_var_eval M A _ 2))).
 - apply(proj1(many M classic hm _ rho)run);cbn [In];tauto.
 - exact fits.
Qed.

Theorem proof_step qp rho i (run:er_formula_denote M rho (accepts qp)) (fits:er_order M i (rho 2)):
 exists id c xs digit before after si,
 In (id,c) (numbered qp) /\ proof_fact(head c)=true /\
 length xs=width c /\ Forall (fun a=>er_order M a (rho 3)) xs /\
 let env:=enter M xs (er_extend M i rho) in
 er_term_denote M env (line_digit id c) digit /\
 beta M (rho 0)(rho 1)i digit /\ ~er_order M (rho 9) digit /\
 er_successor M i si /\ beta M (rho 7)(rho 8)i before /\ beta M (rho 7)(rho 8)si after /\
 (exists product,er_multiplication M after (rho 9) product /\ er_addition M product digit before) /\
 (forall jp, In jp (refs c) -> er_formula_denote M env
   (citation true (width c)(slots c)(length(premises c))jp)).
Proof.
 destruct(choose_line _ _ _ (proof_at qp rho i run fits)) as [id [c [inc [kind hit]]]].
 destruct(proj1(witnesses M classic hm (width c) 0 _ _ )hit) as [xs [arity [bounds body]]].
 set(env:=enter M xs (er_extend M i rho)).
 set(k:=width c). set(j:=slots c+length(premises c)+length(premises c)).
 pose proof(proj1(many M classic hm _ env)body) as all.
 assert (ext:forall n,er_term_denote M env (external k n)(rho n)).
 { intro n;unfold external,k;rewrite <-arity;unfold env.
   replace (rho n) with (enter M xs (er_extend M i rho)(length xs+S n)) by (rewrite tail_slot;reflexivity).
   apply er_var_eval,A. }
 assert (index:er_term_denote M env (Var k)i).
 { unfold k;rewrite <-arity;unfold env;replace (length xs) with (length xs+0) by lia.
   replace i with (enter M xs (er_extend M i rho)(length xs+0)) at 2 by (rewrite tail_slot;reflexivity).
   apply er_var_eval,A. }
 destruct(er_term_total M A env (line_digit id c)) as [digit hd].
 destruct(er_unary_total M A 0 i) as [si hs].
 set(before:=env j);set(after:=env(S j)).
 exists id,c,xs,digit,before,after,si;split;[exact inc|];split;[exact kind|].
 split;[exact arity|];split;[exact bounds|].
 split;[exact hd|]. split.
 - apply(proj1(row_read M classic hm env _ _ _ _ _ _ _ _ (ext 0)(ext 1)index hd)).
   apply all;left;reflexivity.
 - split.
   + intros leq. assert (small:er_formula_denote M env (strict (line_digit id c)(external k 9))).
     { apply all;right;left;reflexivity. }
     apply small,(proj2(er_le_values M A env _ _ _ _ (ext 9) hd)),leq.
   + split;[exact hs|]. split.
     * apply(proj1(row_read M classic hm env _ _ _ _ _ _ _ _ (ext 7)(ext 8) index (er_var_eval M A env j))).
       apply all;right;right;left;reflexivity.
     * split.
       -- apply(proj1(row_read M classic hm env _ _ _ _ _ _ _ _ (ext 7)(ext 8)
           (er_fn1_eval M env 0 _ i si index hs)(er_var_eval M A env (S j)))).
          apply all;right;right;right;left;reflexivity.
       -- split.
          ++ destruct(er_binary_total M A 1 after (rho 9)) as [p mult].
             exists p;split;[exact mult|].
             assert (sum:er_formula_denote M env (Eq (Var j)
              (add (mul (Var(S j))(external k 9)) (line_digit id c)))).
             { apply all;do 4 right;left;reflexivity. }
             destruct(er_binary_total M A 0 p digit) as [v hv].
             pose proof(er_fn2_eval M env 0 _ _ p digit v (er_fn2_eval M env 1 _ _ after (rho 9) p
               (er_var_eval M A env (S j)) (ext 9) mult) hd hv) as eval.
             pose proof(proj1(er_eq_values M A env _ _ _ _ (er_var_eval M A env j) eval)sum) as eqn.
             exact(proj2(er_binary_proper M A 0 p p digit digit before v
                  (er_eq_refl M A p)(er_eq_refl M A digit)eqn)hv).
          ++ intros jp member;apply all;cbn [app];do 5 right;apply in_or_app;right;apply in_map,member.
Qed.
(** Decode the exact pointer of an instruction. For a proof premise this
    addresses the earlier Hilbert digit. A syntax premise addresses its
    separate, fully checked table. Both the expected fact and the stored
    justification occur in the very value returned by the beta read. *)
Lemma pointer_read rho i xs c j p
 (arity:length xs=width c)
 (seen:er_formula_denote M (enter M xs (er_extend M i rho))
   (citation true (width c)(slots c)(length(premises c))(j,p))):
 let env:=enter M xs (er_extend M i rho) in let ptr:=env(slots c+j) in
 (if proof_fact p then ~er_order M i ptr else er_order M ptr (rho 6)) /\
 exists value,er_term_denote M env
 (pairing(code p)(Var(slots c+length(premises c)+j))) value /\
 (if proof_fact p then beta M (rho 0)(rho 1)ptr value else beta M (rho 4)(rho 5)ptr value).
Proof.
 intros env ptr. destruct(proj1(er_and_denote M classic _ _ _)seen) as [lt get].
 assert (ext:forall n,er_term_denote M env (external (width c)n)(rho n)).
 { intro n;unfold external;rewrite <-arity;unfold env.
   replace (rho n) with (enter M xs (er_extend M i rho)(length xs+S n)) by (rewrite tail_slot;reflexivity).
   apply er_var_eval,A. }
 assert (index:er_term_denote M env (Var(width c))i).
 { rewrite <-arity;unfold env;replace (length xs) with (length xs+0) by lia.
   replace i with (enter M xs (er_extend M i rho)(length xs+0)) at 2 by (rewrite tail_slot;reflexivity).
   apply er_var_eval,A. }
 set(tp:=pairing (code p)(Var(slots c+length(premises c)+j))).
 destruct(er_term_total M A env tp) as [val hv].
 change (er_formula_denote M env (if Bool.eqb true (proof_fact p)
  then strict (Var(slots c+j)) (Var(width c)) else le (Var(slots c+j))(external(width c)6))) in lt.
 change (er_formula_denote M env (cell (width c)(proof_fact p)(Var(slots c+j))tp)) in get.
 destruct(proof_fact p);cbn [Bool.eqb] in lt;split.
 - intro back;apply lt,(proj2(er_le_values M A env _ _ _ _ index (er_var_eval M A env (slots c+j)))),back.
 - exists val;split;[exact hv|exact(proj1(row_read M classic hm env _ _ _ _ _ _ _ _
     (ext 0)(ext 1)(er_var_eval M A env(slots c+j))hv)get)].
 - exact(proj1(er_le_values M A env _ _ _ _ (er_var_eval M A env(slots c+j))(ext 6))lt).
 - exists val;split;[exact hv|exact(proj1(row_read M classic hm env _ _ _ _ _ _ _ _
     (ext 4)(ext 5)(er_var_eval M A env(slots c+j))hv)get)].
Qed.
End Read.
Print Assumptions proof_step.
Print Assumptions pointer_read.
