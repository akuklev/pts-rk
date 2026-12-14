(** Reflect guarded membership of the literal equation model at standard
    numerals. Both original syntax opcodes are justified by their own least
    checker table. No validity premise for a proposed certificate is used. *)
From Stdlib Require Import List Lia Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization NativeProofCodes CodeSubstitution
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerMeaning
 ArithmeticCheckerOperations ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticHornProofs.
From ManuscriptArithmeticEquations Require Import EquationProgram AgreementSemantics.
Import ListNotations NativeProofCodes.NativeProofCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs.
Local Abbreviation enc := ArithmeticTreeCodes.encode.
Definition tm {n} (t:Term nat n):=enc (encode_term t).
Definition meaning op xs : Prop := match op,xs with
 | Context,[n;c;s;t] => exists p:StepCode n,enc (encode_step p)=c /\ tm (step_source p)=s /\ tm (step_target p)=t
 | Tree,[n;c;s;t] => exists e:EqualityCode n,equality_check e=true /\ enc (encode_equality e)=c /\
                   tm (equality_source e)=s /\ tm (equality_target e)=t
 | _,_=>False end.
Definition correct x:=forall op xs,call op xs=x -> meaning op xs.
Lemma correct_call op xs : correct (call op xs)<->meaning op xs.
Proof. split;[intro H;apply H;reflexivity|intros H q ys E;apply call_injective in E as [-> ->];exact H]. Qed.

Lemma substitute_output n (b:Term nat (S n)) u y :
 ArithmeticCheckerMeaning.meaning Substitute [0;tm u;tm b;y]->tm (subst b u)=y.
Proof.
 intros [v [a [d [V [A [D W]]]]]]. unfold tm in *.
 apply encode_injective in V,A;subst v a.
 rewrite (ArithmeticCheckerOperations.replace_agreement _ _ _ (ArithmeticCheckerOperations.replacement_zero _)) in W.
 change (raw_subst (encode_term b) (encode_term u)=Some d) in W.
 rewrite raw_subst_encode in W;injection W as <-;exact D.
Qed.

Local Ltac unpack :=
 repeat match goal with H:Forall _ (_::_) |- _ =>
   apply Forall_cons_iff in H;destruct H as [? H] end.
Local Ltac evaluate :=
 cbn [EquationProgram.clause recursive external recursive_count body head premises make request child syntax fields operation
     instructions fst snd map length firstn skipn List.app parent_tag left_tag right_tag inside] in *;
 unpack;cbv beta iota zeta delta [request fst snd] in *;
 repeat match goal with H:context[term_value _ (invoke _ _)] |- _ =>rewrite invoke_value in H end;
 rewrite invoke_value;apply correct_call;
 repeat match goal with H:correct (call _ _) |- _ =>apply correct_call in H end;
 repeat match goal with H:ArithmeticCheckerMeaning.correct (call _ _) |- _ =>apply ArithmeticCheckerMeaning.correct_call in H end;
 cbn [map] in *;unfold binary,unary,atom in *;
 repeat first [rewrite pair_value in *|rewrite numeral_value in *];
 cbn [term_value] in *.
Local Ltac extract :=
 repeat match goal with
 | H:meaning Context [_;_;_;_] |- _ => destruct H as [? [? [? ?]]]
 | H:meaning Tree [_;_;_;_] |- _ => destruct H as [? [? [? [? ?]]]]
 | H:ArithmeticCheckerMeaning.meaning Scope [_;_] |- _ => destruct H as [? ?]
 end.
Local Ltac replace_fields :=
 repeat match goal with H : ?x = ?w ?i |- _ => is_var w;rewrite <-H in *;clear H end.
Lemma instruction_valid k w :
 Forall (fun t=>correct (term_value w t)) (recursive (EquationProgram.clause k)) ->
 Forall (fun t=>ArithmeticCheckerMeaning.correct (term_value w t)) (external (EquationProgram.clause k)) ->
 correct (term_value w (head (body (EquationProgram.clause k)))).
Proof.
 destruct k as [|p|p| | | | ];try destruct p;intros C Sx;evaluate;extract.
 - replace_fields. exists (Contract x1 x0 x);repeat split;try reflexivity.
   apply substitute_output;assumption.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (PiLeft s t) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (LamLeft s t) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (AppLeft s t) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (PiRight t s) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (LamRight t s) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _, t:Term nat _ |- _ => exists (AppRight t s) end;repeat split;reflexivity.
 - replace_fields. match goal with t:Term nat _ |- _ => exists (Refl t) end;repeat split;reflexivity.
 - replace_fields. match goal with s:StepCode _ |- _ => exists (Reduce s) end;repeat split;reflexivity.
 - replace_fields. match goal with s:EqualityCode _ |- _ => exists (Symmetry s) end;repeat split;try reflexivity;assumption.
 - replace_fields.
   exists (Transitivity x0 x);repeat split;try reflexivity.
   unfold tm in H6;apply encode_injective in H6.
   apply (f_equal (fun c=>decode_term c (w 0))) in H6;rewrite !term_roundtrip in H6;injection H6 as H6.
   cbn [equality_check];rewrite H,H0;apply term_eqb_correct,H6.
Qed.

Theorem reflect_numerals_nn v V W R m H
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (equations:holds v (EquationProgram.model V R m H)) op xs :
 hit (term_value v H) (S (term_value v V)) (call op xs) -> ~~meaning op xs.
Proof.
 intros Member deny.
 refine (invariant_nn v _ _ _ (fun x=>~~correct x) equations _ _ Member
   (fun Good=>Good (fun proof=>deny ((proj1 (correct_call op xs)) proof)))).
 intros X prior i _ E.
 change (holds v (ArithmeticRelativeHornActions.program_at EquationProgram.program V R m (numeral X) (Succ V) (numeral i))) in E.
 destruct (relative_witness _ _ _ _ _ _ _ _ E) as [r [w [I [Q [C Ext]]]]].
 unfold EquationProgram.program in I;apply in_map_iff in I as [k [<- _]].
 rewrite numeral_value in Q,C;rewrite <-Q.
 intro bad. apply (finite_conjunction _ (fun t=>correct (term_value w t)) (recursive (EquationProgram.clause k)));[eapply Forall_impl;[|exact C];auto|].
 intro Native. apply (finite_conjunction _ (fun t=>ArithmeticCheckerMeaning.correct (term_value w t)) (external (EquationProgram.clause k))).
 - eapply Forall_impl;[|exact Ext];intros t Bit;eapply original_correct_nn;[exact original|exact Bit].
 - intro Original;apply bad,instruction_valid;assumption.
Qed.
Print Assumptions reflect_numerals_nn.

(** A decidable image removes double negation even if the four proposed
    fields are arbitrary naturals. For a pair, sqrt recovers x+y, then the
    residual recovers x. The last test checks the entire input number. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules.
Definition root_sum v:=Nat.sqrt (v-32).
Definition first_field v:=v-32-root_sum v*root_sum v.
Definition second_field v:=root_sum v-first_field v.
Lemma pair_fields a b : first_field (pair a b)=a /\ second_field (pair a b)=b.
Proof.
 assert (R:root_sum (pair a b)=a+b).
 { unfold root_sum,pair;apply Nat.sqrt_unique;nia. }
 unfold second_field,first_field;rewrite R;unfold pair;nia.
Qed.
Fixpoint unpack_tree fuel v : option code := match fuel with
| 0=>None
| S f=>if v <? 32 then option_map StructuralCodes.Atom (nth_error ArithmeticCheckerRules.all_tags v)
  else match unpack_tree f (first_field v),unpack_tree f (second_field v) with
       | Some a,Some b=>Some (Pair a b) | _,_=>None end end.
Lemma unpack_complete c : forall fuel,enc c<fuel -> unpack_tree fuel (enc c)=Some c.
Proof.
 induction c;intros [|fuel] F;try lia;cbn [unpack_tree ArithmeticTreeCodes.encode].
 - destruct t;reflexivity.
 - cbn [ArithmeticTreeCodes.encode] in F.
   pose proof (pair_bounds (enc c1) (enc c2)) as B.
   destruct (pair_fields (enc c1) (enc c2)) as [L R].
   rewrite (proj2 (Nat.ltb_ge (pair (enc c1) (enc c2)) 32) ltac:(lia)),L,R,IHc1,IHc2;auto;lia.
Qed.
Definition step_image n c s t :=
 match unpack_tree (S c) c with Some tree =>
 match decode_step tree n with Some p=>
  (enc (encode_step p)=?c) && (tm (step_source p)=?s) && (tm (step_target p)=?t)
 | None=>false end | None=>false end.
Definition equality_image n c s t :=
 match unpack_tree (S c) c with Some tree =>
 match decode_equality tree n with Some e=>
  equality_check e && (enc (encode_equality e)=?c) && (tm (equality_source e)=?s) && (tm (equality_target e)=?t)
 | None=>false end | None=>false end.
Lemma step_image_iff n c s t : step_image n c s t=true <-> meaning Context [n;c;s;t].
Proof.
 unfold step_image;split.
 - destruct (unpack_tree (S c) c) as [tree|];[|discriminate].
   destruct (decode_step tree n) as [p|];[|discriminate].
   rewrite !andb_true_iff,!Nat.eqb_eq;intros [[C Sx] T];exists p;auto.
 - intros [p [<- [<- <-]]];rewrite unpack_complete,step_roundtrip,!Nat.eqb_refl;auto.
Qed.
Lemma equality_image_iff n c s t : equality_image n c s t=true <-> meaning Tree [n;c;s;t].
Proof.
 unfold equality_image;split.
 - destruct (unpack_tree (S c) c) as [tree|];[|discriminate].
   destruct (decode_equality tree n) as [e|];[|discriminate].
   rewrite !andb_true_iff,!Nat.eqb_eq;intros [[[Q C] Sx] T];exists e;auto.
 - intros [e [Q [<- [<- <-]]]];rewrite unpack_complete,equality_roundtrip,Q,!Nat.eqb_refl;auto.
Qed.
Theorem reflect_table v V W R m H
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (equations:holds v (EquationProgram.model V R m H)) op n c s t :
 hit (term_value v H) (S (term_value v V)) (call op [n;c;s;t]) -> meaning op [n;c;s;t].
Proof.
 intro B;pose proof (reflect_numerals_nn _ _ _ _ _ _ original equations _ _ B) as NN.
 destruct op;try (exfalso;apply NN;intro F;exact F).
 - apply step_image_iff;destruct (step_image n c s t) eqn:Vx;[reflexivity|].
   exfalso;apply NN;intro P;apply step_image_iff in P;congruence.
 - apply equality_image_iff;destruct (equality_image n c s t) eqn:Vx;[reflexivity|].
   exfalso;apply NN;intro P;apply equality_image_iff in P;congruence.
Qed.
Print Assumptions reflect_table.
