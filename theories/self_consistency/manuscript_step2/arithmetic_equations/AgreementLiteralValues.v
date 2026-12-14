(** Identify outputs of actual finite checker rows on quoted syntax. A variable
    compares its digits in a common larger model. The original row is carried
    upwards and the resulting equality is independent of the auxiliary table. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ArithmeticCheckerOperations
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCallSyntax ArithmeticOrderDeductions ArithmeticNumeralDeductions
 ArithmeticRawSubstitutionModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalModelExistence ArithmeticModelCarrier
 ArithmeticOperationLeaves ArithmeticShiftVariableValues ArithmeticSubstitutionVariableValues
 ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCallArguments.
From ManuscriptArithmeticEquations Require Import Agreement AgreementScope AgreementBounds AgreementNames AgreementOriginalInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation under:=ArithmeticLogicalDeductions.under.
Local Abbreviation here:=ArithmeticLogicalDeductions.here.
Local Abbreviation idx:=ArithmeticCheckerOperations.shift_index.
Local Abbreviation env:=ArithmeticCheckerOperations.replacement.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition determines op xs c := forall J W R z, derives J (model W R (Succ W)) ->
 derives J (fact R (Succ W) op (xs++[z])) -> derives J (Eq z (literal c)).
Definition shifted k a b:=determines Shift [numeral k;literal a] b.
Definition replaced k v a b:=determines Substitute [numeral k;literal v;literal a] b.

Definition with_digits J W R k op xs B (M:derives J (model W R (Succ W)))
 (F:derives J (fact R (Succ W) op xs))
 (use:forall G V T, derives G (model V T (Succ V)) -> derives G (Le (scope_width k) V) ->
 derives G (fact T (Succ V) op (map shift_term xs)) -> derives G (shift_formula B)) : derives J B.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model J (Add W (scope_width k)) (Succ (Add W (scope_width k))))|].
 match goal with |- derives (?h::_) _=>pose (large:=and_right _ _ _ (here (map shift_formula J) h)) end.
 pose proof (renaming _ _ S M) as old;rewrite model_rename in old.
 pose proof (renaming _ _ S F) as row;rewrite fact_rename in row.
 eapply (use _ _ _ large).
 - match goal with |- derives ?C _=>change (derives C (Le (scope_width k) (Add (shift_term W) (shift_term (scope_width k))))) end.
   unfold scope_width,shift_term;rewrite ArithmeticCallSyntax.numeral_rename;apply ArithmeticDigitBounds.extend_left.
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|apply under;exact old|exact large|apply under;exact row].
Defined.

Lemma shift_var k i : shifted k (var_code i) (var_code (idx k i)).
Proof.
 intros J W R z M F. set (K:=code_size (encode_nat i)+code_size (encode_nat (S i))).
 eapply (with_digits J W R K Shift [numeral k;literal (var_code i);z] _ M F).
 intros G V T MT room row;unfold shift_formula,shift_term;cbn [rename_formula];rewrite literal_ren.
 cbn [map] in row;unfold shift_term in row;rewrite literal_ren,ArithmeticCallSyntax.numeral_rename in row.
 unfold ArithmeticCheckerOperations.shift_index;destruct (i <? k) eqn:order.
 - eapply ArithmeticShiftVariableValues.below_value;[exact MT| | |exact row].
   + apply (natural_row G K V T MT room);unfold K;lia.
   + exact (ArithmeticNumeralDeductions.order k (S i) (proj1 (Nat.ltb_lt i k) order) G).
 - eapply ArithmeticShiftVariableValues.above_value;[exact MT| | | |exact row].
   + apply (natural_row G K V T MT room);unfold K;lia.
   + exact (natural_row G K V T MT room (S i) ltac:(unfold K;lia)).
   + apply ArithmeticNumeralDeductions.order,Nat.ltb_ge,order.
Defined.
Lemma replace_var k v i b : env k v i=Some b -> replaced k v (var_code i) b.
Proof.
 unfold ArithmeticCheckerOperations.replacement;intro value;intros J W R z M F.
 set (K:=code_size (encode_nat i)+code_size (encode_nat (Nat.pred i))).
 eapply (with_digits J W R K Substitute [numeral k;literal v;literal (var_code i);z] _ M F).
 intros G V T MT room row;unfold shift_formula,shift_term;cbn [rename_formula];rewrite literal_ren.
 cbn [map] in row;unfold shift_term in row;rewrite !literal_ren,ArithmeticCallSyntax.numeral_rename in row.
 destruct (i <? k) eqn:L.
 - injection value as <-. eapply ArithmeticSubstitutionVariableValues.below_value;[exact MT| | |exact row].
   + apply (natural_row G K V T MT room);unfold K;lia.
   + exact (ArithmeticNumeralDeductions.order k (S i) (proj1 (Nat.ltb_lt i k) L) G).
 - destruct (i =? k) eqn:E.
   + injection value as <-;apply Nat.eqb_eq in E;subst k.
     eapply ArithmeticSubstitutionVariableValues.selected_value;[exact MT| |exact row].
     apply (natural_row G K V T MT room);unfold K;lia.
   + apply Nat.ltb_ge in L;apply Nat.eqb_neq in E;destruct i as [|i];[lia|].
     injection value as <-. eapply ArithmeticSubstitutionVariableValues.above_value;[exact MT| | | |exact row].
     * exact (natural_row G K V T MT room (S i) ltac:(unfold K;lia)).
     * apply (natural_row G K V T MT room);unfold K;cbn [Nat.pred];lia.
     * apply ArithmeticNumeralDeductions.order;lia.
Defined.

Definition raw_node q a b := Pair (StructuralCodes.Atom (tag q)) (Pair a b).
Definition descend q k := match q with ArithmeticBinaryConstructors.AppNode=>k|_=>S k end.
Lemma next_numeral q k : next q (numeral k)=numeral (descend q k).
Proof. destruct q;reflexivity. Qed.

Lemma shift_node q k a b x y (left:shifted k a x) (right:shifted (descend q k) b y) :
 shifted k (raw_node q a b) (raw_node q x y).
Proof.
 intros J W R z M F. pose proof (ArithmeticShiftNodeView.node_view J q W R (numeral k) (literal a) (literal b) z M F) as parts.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact parts].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite literal_ren.
 match goal with |- derives (?h::?G) _=>pose (C:=h::G);pose (p:=(here G h:derives C h));
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 W J _ M) as m;
 unfold ArithmeticQuantifierBlocks.raise in m;rewrite model_rename in m;
 pose (mt:=under G h _ m) end.
 pose proof (and_left _ _ _ p) as root;pose proof (and_right _ _ _ p) as both.
 pose proof (and_left _ _ _ both) as l;pose proof (and_right _ _ _ both) as r.
 unfold ArithmeticClauseFormula.up in l,r;rewrite !literal_ren,ArithmeticCallSyntax.numeral_rename in l,r.
 rewrite next_numeral in r.
 eapply ArithmeticEquality.transitivity;[exact root|].
 exact (ArithmeticBinaryConstructors.binary_equal _ (tag q) _ _ _ _ (left _ _ _ _ mt l) (right _ _ _ _ mt r)).
Defined.

Definition link_value q u v:=forall J W R t, derives J (model W R (Succ W)) ->
 derives J (ArithmeticSubstitutionBinaryConstructors.link q R (Succ W) (literal u) t) -> derives J (Eq t (literal v)).
Lemma replace_node q k u v a b x y (link:link_value q u v)
 (left:replaced k u a x) (right:replaced (descend q k) v b y) :
 replaced k u (raw_node q a b) (raw_node q x y).
Proof.
 intros J W R z M F.
 pose proof (ArithmeticSubstitutionNodeView.node_view J q W R (numeral k) (literal u) (literal a) (literal b) z M F) as parts.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact parts].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite literal_ren.
 match goal with |- derives (?h::?G) _=>pose (C:=h::G);pose (p:=(here G h:derives C h));
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 W J _ M) as m;
 unfold ArithmeticQuantifierBlocks.raise in m;rewrite model_rename in m;
 pose (mt:=under G h _ m) end.
 pose proof (and_left _ _ _ p) as root;pose proof (and_right _ _ _ p) as rest.
 pose proof (and_left _ _ _ rest) as linked;pose proof (and_right _ _ _ rest) as both.
 pose proof (and_left _ _ _ both) as l;pose proof (and_right _ _ _ both) as r.
 unfold ArithmeticClauseFormula.up in linked,l,r;rewrite literal_ren in linked;repeat rewrite literal_ren in l;rewrite literal_ren in r.
 rewrite ArithmeticCallSyntax.numeral_rename in l,r;rewrite next_numeral in r.
 pose proof (link _ _ _ _ mt linked) as e.
 eapply ArithmeticEquality.transitivity;[exact root|].
 eapply ArithmeticBinaryConstructors.binary_equal;[eapply left;[exact mt|exact l]|].
 eapply right;[exact mt|];eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|exact e|apply eq_reflexivity|apply eq_reflexivity|exact r].
Defined.

Local Ltac children E :=
 match type of E with context [bind ?l _] => destruct l as [?|] eqn:?;[|discriminate] end;
 cbn [bind] in E;
 match type of E with context [bind ?r _] => destruct r as [?|] eqn:?;[|discriminate] end;
 cbn [bind] in E;injection E as <-.
Lemma shift_value n (t:Term nat n) : forall k d,raw_rename (idx k) (encode_term t)=Some d ->
 shifted k (encode_term t) d.
Proof.
 induction t as [n r|n a A b B|n i|n a A b B|n a A b B];intros k d E;cbn [encode_term raw_rename] in E.
 - rewrite nat_roundtrip in E;injection E as <-;intros J W R z M F.
   exact (ArithmeticOperationLeaves.shift_sort_value J W R _ (numeral k) (nc r) z M F).
 - rewrite (ArithmeticCheckerOperations.rename_agreement (encode_term b) _ (idx (S k)) (ArithmeticCheckerOperations.shift_binder k)) in E.
   children E;eapply (shift_node ArithmeticBinaryConstructors.PiNode);[apply A|apply B];eassumption.
 - rewrite nat_roundtrip in E;injection E as <-;apply shift_var.
 - rewrite (ArithmeticCheckerOperations.rename_agreement (encode_term b) _ (idx (S k)) (ArithmeticCheckerOperations.shift_binder k)) in E.
   children E;eapply (shift_node ArithmeticBinaryConstructors.LamNode);[apply A|apply B];eassumption.
 - children E;eapply (shift_node ArithmeticBinaryConstructors.AppNode);[apply A|apply B];eassumption.
Defined.

Lemma shift_operand n (u:Term nat n) : shifted 0 (encode_term u) (encode_term (shift u)).
Proof. apply shift_value.
 rewrite (ArithmeticCheckerOperations.rename_agreement (encode_term u) _ S ArithmeticCheckerOperations.shift_zero).
 apply raw_shift_encode.
Defined.
Lemma substitute_value n (t:Term nat n) : forall m (u:Term nat m) k d,
 raw_replace (env k (encode_term u)) (encode_term t)=Some d ->
 replaced k (encode_term u) (encode_term t) d.
Proof.
 induction t as [n r|n a A b B|n i|n a A b B|n a A b B];intros m u k d E;cbn [encode_term raw_replace] in E.
 - rewrite nat_roundtrip in E;injection E as <-;intros J W R z M F.
   exact (ArithmeticOperationLeaves.substitution_sort_value J W R _ (numeral k) (quoted_term u) (nc r) z M F).
 - rewrite (ArithmeticCheckerOperations.replace_agreement (encode_term b) _ _
     (ArithmeticCheckerOperations.replacement_binder k _ _ (raw_shift_encode u))) in E.
   children E;eapply (replace_node ArithmeticBinaryConstructors.PiNode _ _ (encode_term (shift u))).
   + intros J W R z M F;exact (shift_operand _ u J W R z M F).
   + apply A;eassumption.
   + apply B;eassumption.
 - rewrite nat_roundtrip in E;apply replace_var;exact E.
 - rewrite (ArithmeticCheckerOperations.replace_agreement (encode_term b) _ _
     (ArithmeticCheckerOperations.replacement_binder k _ _ (raw_shift_encode u))) in E.
   children E;eapply (replace_node ArithmeticBinaryConstructors.LamNode _ _ (encode_term (shift u))).
   + intros J W R z M F;exact (shift_operand _ u J W R z M F).
   + apply A;eassumption.
   + apply B;eassumption.
 - children E;eapply (replace_node ArithmeticBinaryConstructors.AppNode _ _ (encode_term u)).
   + intros J W R z M F;apply ArithmeticEquality.symmetry;exact F.
   + apply A;eassumption.
   + apply B;eassumption.
Defined.

Theorem identifies_beta n (b:Term nat (S n)) (u:Term nat n) J W R
 (M:derives J (model W R (Succ W))) :
 identifies J W R (quoted_term u) (quoted_term b) (quoted_term (subst b u)).
Proof.
 assert (value:raw_replace (env 0 (encode_term u)) (encode_term b)=Some (encode_term (subst b u))).
 { rewrite (ArithmeticCheckerOperations.replace_agreement _ _ _ (ArithmeticCheckerOperations.replacement_zero _));apply raw_subst_encode. }
 unfold identifies,output_branch,quoted_term,shift_term;rewrite !literal_ren.
 pose proof (renaming _ _ S M) as mt;rewrite model_rename in mt.
 eapply (substitute_value _ b _ u 0 _ value);[apply under;exact mt|eapply and_right;apply here].
Defined.

Theorem original_rows_from_model J W R D F (M:derives J (model W R (Succ W)))
 (room:derives J (Le (ArithmeticRawSubstitutionModelSyntax.target (scope_width (D+F))) W)) :
 Agreement.original_rows J R (Succ W) D F.
Proof.
 apply (original_inputs J W R D F M room);intros;apply identifies_beta,M.
Defined.
Print Assumptions shift_value.
Print Assumptions substitute_value.
Print Assumptions identifies_beta.
Print Assumptions original_rows_from_model.
