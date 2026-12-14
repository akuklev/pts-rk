(** Install the algebra-first success proof inside the quantified classifier.
    The extra generator is for the literal claim assembled from earlier
    fields. It is constructible on rejected and accepted standard inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Graph Retained Observation.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Language Formula Evaluate Dictionary Unpack Literal Parse Classifier Standard Control Second.
From DirectWord Require Import Normalize.
From DirectPremise Require Import History Execution Hybrid.
From DirectAlgebra Require Import Algebra Raise Published.
Import CommonCodes Core Structural ListNotations.
Local Abbreviation v := NVar.
Definition prior := firstn 10 Hybrid.conditions.
Definition claimN := Run.nodeN (v 2)(Run.nodeN (Classifier.raw(v 5)(v 6))Classifier.output).
Definition success := NApp(NClosed(Algebra.relation implications))(napps(NClosed Raise.term)[claimN;v 72]).
Definition fields := prior++[(72,Shape.gen claimN);(70,success)].
Definition template := close(nlams(Hybrid.cells Hybrid.static)(npis(Hybrid.cells Hybrid.ports++fields)(NClosed Bottom))) eq_refl.
Lemma template_rank : Typed ε template Hybrid.template_type.
Proof. Retained.check_term. Qed.
Definition use_at {n}(d b s i f:Term nat n) := app(app(app(app(app(lift_closed template)d)b)s)i)f.
Definition classifier q :=
 let book:=Standard.package(Standard.image q) in
 use_at (@Literal.term 0 (code(fst book))) (@Literal.term 0(snd book))
 (@Literal.term 0(code Parse.parser)) (@Literal.term 0(code Unpack.integer))
 (@Literal.term 0(code Normalize.normalize)).
Local Opaque Standard.package Evaluate.compiler Formula.query.
Lemma ranked q : Typed ε (classifier q)(𝓤 9).
Proof. unfold classifier,use_at;rewrite lift_closed_zero.
 repeat(eapply arrow_application;[|apply Literal.ranked]);apply template_rank. Qed.

Definition subject {n}(e:nat->Term nat n) := Run.combine(e 2)(Run.combine
 (Run.combine(e 6)(Run.combine(e 5)(lift_closed Run.empty)))(lift_closed(Run.quote(num 1)))).
Definition tail {n}(e:nat->Term nat n) :=
 Π (Shape.G(subject e))
 (Arrow(Algebra.at_row implications(Raise.promote(shift(subject e))V0))
 (Arrow(shift(use_at(e 0)(e 1)(e 7)(e 9)(e 13)))(lift_closed Bottom))).
Definition expected {n}(e:nat->Term nat n) :=
 fold_right Arrow (tail e)(firstn 10(Hybrid.obligations e)).
Definition consumer := Hybrid.compile14(nlams(fields++[(71,napps(NClosed template)(map v Hybrid.static))])
 (napps(v 71)(map v(Hybrid.ports++map fst fields)))).
Lemma open_consumer : Typed (Run.context 14) consumer(expected Hybrid.env).
Proof. eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Lemma ground xs : Typed ε (replace(fun i=>Run.values xs(Run.number i))consumer)(expected(Run.values xs)).
Proof.
 pose proof(typing_replace _ _ _ open_consumer 0 ε (fun i=>Run.values xs(Run.number i))) as H.
 specialize(H ltac:(intro i;rewrite Run.context_type;unfold Run.cell_at;rewrite replace_lift_closed,lift_closed_zero;apply Run.quote_typed)).
 unfold expected,Hybrid.obligations in *;cbn [firstn fold_right] in *;repeat rewrite replace_arrow in H.
 unfold tail,subject,use_at,Shape.G,Hybrid.history,History.at_row,Algebra.at_row,Raise.promote,Run.combine in *.
 rewrite replace_product in H;repeat rewrite replace_arrow in H.
 repeat (rewrite replace_application in H || rewrite replace_lift_closed in H || rewrite replace_shift in H).
 exact H.
Qed.
Definition instance q p w : {f:closed_term|Typed ε f
 (Arrow(Published.observation implications q p w)(Arrow(classifier q)Bottom))}.
Proof.
 pose proof (ground (Hybrid.registers q p w)) as T.
 unfold expected,Hybrid.obligations in T;cbn [fold_right firstn] in T.
 pose (a:=Dictionary.number p);pose (b:=Dictionary.number w).
 pose (prog:=Evaluate.compiler(query q));pose(book:=Standard.package(Standard.image q)).
 destruct (Execution.full(fst book)(snd book)) as [book_proof D].
 assert(dec:run(fst book)(snd book)=Standard.image q) by apply Standard.accurate.
 unfold claim in D;rewrite dec in D.
 destruct (Execution.full Normalize.normalize a) as [na A], (Execution.full Normalize.normalize b) as [nb B].
 unfold a in A;rewrite Normalize.fixed in A. unfold b in B;rewrite Normalize.fixed in B.
 destruct(Execution.full Unpack.integer a) as [ua IA],(Execution.full Unpack.integer b) as [ub IB].
 unfold a in IA;rewrite Unpack.integer_ok in IA. unfold b in IB;rewrite Unpack.integer_ok in IB.
 destruct(Execution.full Parse.parser a) as [src S],(Execution.full prog(Machine.input p w)) as [out O].
 let feed P := let next:=fresh in pose proof (arrow_application _ _ _ _ _ T P) as next;clear T;rename next into T in
 feed (Shape.provided a);feed (Shape.provided b);feed D;feed A;feed B;feed IA;feed IB;
 feed (Shape.provided(run Parse.parser a));feed S;feed O.
 set(j:=Published.argument q p w).
 pose proof(tApp T (Shape.provided j)) as H.
 set (K:=use_at(Run.quote(code(fst book)))(Run.quote(snd book))(Run.quote(code Parse.parser))
  (Run.quote(code Unpack.integer))(Run.quote(code Normalize.normalize))).
 match type of H with Typed _ ?h _ =>
 change(Typed ε h (subst (Arrow(Algebra.at_row implications(Raise.promote(shift(Run.quote j))V0))
  (Arrow(shift K)(lift_closed Bottom)))(Shape.provide j))) in H end.
 unfold Algebra.at_row,Raise.promote in H;rewrite !subst_arrow,!subst_app,!subst_closed,!substitute_shift,subst_V0 in H.
 eexists;eapply tConv;[exact H| |].
 - eapply Standard.arrow_sorted;[unfold Published.observation,Algebra.at_row;rewrite lift_closed_zero;
   eapply arrow_application;[apply Algebra.ranked|apply Algebra.quote_typed]|
   eapply Standard.arrow_sorted;[apply ranked|apply Standard.bottom_sorted]].
 - apply arrow_beta;[unfold Algebra.at_row;apply beta_app;[reflexivity|apply Raise.canonical]|].
   apply arrow_beta;[|reflexivity]. unfold classifier,K,use_at.
   repeat(apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.
Definition attack q p w ok :=
 let '(exist _ f F):=instance q p w in let '(exist _ h H):=Published.positive implications q p w ok in
 exist(fun t=>Typed ε t(Arrow(classifier q)Bottom))(app f h)(arrow_application _ _ _ _ _ F H).
Theorem use_bottom p w (ok:accepts Observation.Published.A p w=true) t (T:Typed ε t(classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(attack Op.BottomQuery p w ok))t)Bottom.
Proof. exact(arrow_application _ _ _ _ _ (proj2_sig(attack Op.BottomQuery p w ok)) T). Qed.
Definition genuine j := attack Op.ProofQuery (Check.quote(Second.before j))
 (proj1_sig(Control.witness j))(proj2_sig(Control.witness j)).
Print Assumptions ranked.
Print Assumptions instance.
Print Assumptions use_bottom.
Print Assumptions genuine.
