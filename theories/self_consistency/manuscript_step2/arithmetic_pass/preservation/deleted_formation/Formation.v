(** Write the product-formation judgment after deleting one declaration.
    Its proof has four data fields and no recursive typing certificates. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticTermTowerBounds ArithmeticOperationLeaves
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticFactTransport ArithmeticEquality.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassCertificateCost Require Physical Pricing Writes.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptPassSignedWalk Require Install.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPaidConversion Require Choice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation env := RoundLogic.env.
Local Abbreviation moved f e := (RoundLogic.mapped (rn f) e).
Local Abbreviation W e := (it 1280 (e 0)).
Local Abbreviation V e := (it 1536 (e 0)).
Local Abbreviation credit e := (it 768 (e 0)).
(** v, raw table, six table, label width and table, n,D,E, a,b,A,B,
    i,j,r, written rank, and the actual subject/label/type outputs. *)
Definition cert a b A B := node CProduct [a;b;A;B].
Definition old (e:env) := cert (e 8)(e 9)(e 10)(e 11).
Definition result (e:env) := Install.result (e 3)(e 4)(V e)(e 2)(e 5)(e 6)(e 7)
 (e 16)(e 17)(e 18) Zero (Add (credit e) (old e)).
Definition data (e:env) i := nth i [e 6;e 7;e 8;e 9;e 12;e 13;e 14;e 15] Zero.
Record site G (e:env) := Site {
 raw : derives G (model (W e)(e 1)(Succ (W e)));
 six : derives G (TypingProgram.model (V e)(e 1)(Succ (W e))(e 2));
 marks : derives G (CertificateLabels.model (e 3)(e 4));
 label_room : derives G (Le (V e)(e 3));
 small : forall i, derives G (Le (data e i) (credit e));
 depth : derives G (Le (Succ (e 5))(it 512 (e 0)));
 size : derives G (Le (e 16)(it 512 (e 0)));
 source_size : derives G (Le (old e)(W e));
 well : derives G (VariablePremises.wf (V e)(e 2)(e 5)(e 6)(e 7));
 left_rank : derives G (fact (e 1)(Succ (W e)) Natural [e 8;e 12]);
 right_rank : derives G (fact (e 1)(Succ (W e)) Natural [e 9;e 13]);
 maximum : derives G (fact (e 1)(Succ (W e)) Maximum [Succ (e 12);e 13;e 14]);
 literal : derives G (fact (e 1)(Succ (W e)) Natural [e 15;e 14])
}.
Lemma old_ren e f : rn f (old e) = old (moved f e).
Proof. unfold old,cert;rewrite LabelViews.code_ren;reflexivity. Qed.
Lemma result_ren e f : rename_formula f (result e) = result (moved f e).
Proof. unfold result;rewrite Install.result_ren;cbn[rename_term];rewrite old_ren,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma data_ren e f i : rn f (data e i) = data (moved f e) i.
Proof. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];first[reflexivity|destruct i;reflexivity]. Qed.
Lemma zero_sort_ren f : rn f SubjectTags.zero_sort = SubjectTags.zero_sort.
Proof. unfold SubjectTags.zero_sort;rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition move G J f e (mv:moves G J f) (s:site G e) : site J (moved f e).
Proof.
 destruct s as [r m l lr d nd sz old0 wf a b mx q].
 Local Ltac carry mv h := let v:=fresh in pose proof (mv _ h) as v;
  rewrite ?model_rename,?TypingViews.model_ren,?VariablePremises.wf_ren,?fact_rename in v;
  cbn[rename_formula rename_term map] in v;
  rewrite ?ArithmeticTermTowerBounds.iterate_rename,?data_ren,?old_ren,?zero_sort_ren in v;exact v.
 constructor;try solve [carry mv r|carry mv m|carry mv lr|intro i;carry mv (d i)|carry mv nd|carry mv sz|carry mv old0|
  carry mv wf|carry mv a|carry mv b|carry mv mx|carry mv q].
 - pose proof(mv _ l)as l';unfold CertificateLabels.model in l';
   rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in l';exact l'.

Qed.
Lemma components G a b X Y z t (shape:derives G (Eq z (prod a b X Y))) (sz:derives G (Le z t)):
 derives G (And (Le X t) (Le Y t)).
Proof.
 pose (whole:=left_equality _ _ _ _ shape sz).
 pose (spine:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TPi (ap (ap (sort a)(sort b)) X) Y)).
 apply and_intro; eapply transitive;[|exact whole| |exact whole].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact spine].
 - apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
Qed.
Definition registers (e:env) X Y U L i := nth i
 [e 5;e 6;e 7;e 8;e 9;X;Y;e 12;e 13;e 14;e 15;U;L] Zero.
Theorem resident G e X Y U L (s:site G e)
 (shape:derives G (Eq(e 16)(prod(e 8)(e 9)X Y)))
 (hy:derives G(Eq(e 17)SubjectTags.zero_sort))(ht:derives G(Eq(e 18)(sort(e 15))))
 (domain:derives G(erases(V e)(e 2)(e 5)X U))
 (codomain:derives G(erases(V e)(e 2)(Succ(e 5))Y L)):derives G(result e).
Proof.
 pose (nd:=ArithmeticCallBounds.forget_successor _ _ _ (depth _ _ s)).
 pose (xy:=components _ _ _ _ _ _ _ shape (size _ _ s)).
 pose (x:=and_left _ _ _ xy). pose (y:=and_right _ _ _ xy).
 pose (recover:=Choice.compact G (e 0)(e 1)(e 2)(V e)(e 2)(W e)(e 1)).
 pose (u:=and_left _ _ _ (recover _ _ _ (raw _ _ s)(six _ _ s)(raw _ _ s)(six _ _ s) nd x domain)).
 pose (l:=and_left _ _ _ (recover _ _ _ (raw _ _ s)(six _ _ s)(raw _ _ s)(six _ _ s)(depth _ _ s)y codomain)).
 pose (up:=ArithmeticTermTowerBounds.height_monotone 512 768 ltac:(lia) G (e 0)).
 pose (limit:=ArithmeticTermTowerBounds.height_monotone 768 1280 ltac:(lia) G (e 0)).
 pose (x0:=transitive _ _ _ _ x up). pose (y0:=transitive _ _ _ _ y up).
 pose (d:=small _ _ s).
 assert (price:derives G(Storage.paid(Add(credit e)(old e))(cert(e 8)(e 9)X Y))).
 { apply Physical.rebuild;[cbn;lia|];intros [|[|[|[|i]]]] t occ;cbn in occ;try(destruct i;discriminate);
   injection occ as <-;apply Physical.raw_field;first[exact(d 2)|exact(d 3)|exact x0|exact y0]. }
 assert (register_bounds:Pricing.raw_room G (W e) SubjectTags.product_case (registers e X Y U L)).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]] within _;cbn [Pricing.rule TypingRows.arity] in within;try lia.
   all: eapply transitive;[|exact limit].
   all: first[exact(transitive _ _ _ _ nd up)|exact(d 0)|exact(d 1)|exact(d 2)|exact(d 3)|
    exact x0|exact y0|exact(d 4)|exact(d 5)|exact(d 6)|exact(d 7)|exact u|exact l]. }
 assert (room:derives G(Le(it 256(W e))(V e))) by (rewrite <-ArithmeticTermTowerBounds.iterate_add;apply reflexive).
 pose (write:=Writes.install G (W e)(e 1)(V e)(e 2)(e 3)(e 4) SubjectTags.product_case (registers e X Y U L)
   Zero Zero (credit e)(old e)(six _ _ s)(marks _ _ s)room(transitive _ _ _ _ room(label_room _ _ s))register_bounds
   (zero _ _)(zero _ _)(Pricing.bill G _ _ _ limit(source_size _ _ s))price).
 eapply Install.put;apply and_intro;[exact price|].
 eapply BinderInstall.change_wires;[exact shape|exact hy|exact ht|].
 apply write.
 - exact(and_intro _ _ _ (well _ _ s)(and_intro _ _ _ domain(and_intro _ _ _ codomain(eq_reflexivity _ _)))).
 - exact(and_intro _ _ _ (left_rank _ _ s)(and_intro _ _ _ (right_rank _ _ s)(and_intro _ _ _ (maximum _ _ s)
     (and_intro _ _ _ (literal _ _ s)(eq_reflexivity _ _))))).
 - apply eq_reflexivity.
Qed.
Print Assumptions resident.
