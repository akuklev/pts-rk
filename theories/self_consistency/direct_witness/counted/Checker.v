(** The binary word, decoder, parser and independent witness bound are shared by both marked execution ports. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Graph Retained Observation.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Language Formula Evaluate Dictionary Unpack Literal Parse Classifier Standard.
From DirectWord Require Import Normalize.
From DirectPremise Require Import History Execution Hybrid.
From DirectCounted Require Import Gate Plan Trace Execute.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition marked p x y := NApp(NClosed Trace.family)(Run.nodeN p(Run.nodeN x y)).
Definition conditions := firstn 9 Hybrid.conditions++
 [(69,marked(v 2)(raw(v 5)(v 6))(v 12));(70,marked(v 2)(raw(v 5)(v 6))Classifier.output)].
Definition template := close (nlams (cells static)
 (npis (cells ports++conditions) (NClosed Bottom))) eq_refl.
Definition template_type := fold_right Arrow (𝓤 9) (repeat Run.cell 5).
Lemma template_rank : Typed ε template template_type.
Proof. Retained.check_term. Qed.
Definition use_at {n} (d b s i f:Term nat n) :=
 app(app(app(app(app(lift_closed template)d)b)s)i)f.
Definition image q := Plan.code(Plan.compile(Evaluate.compiler(query q))).
Definition classifier q :=
 let book:=Standard.package(image q) in
 use_at (@Literal.term 0 (Graph.code(fst book))) (@Literal.term 0 (snd book))
 (@Literal.term 0 (Graph.code Parse.parser)) (@Literal.term 0(Graph.code Unpack.integer))
 (@Literal.term 0(Graph.code Normalize.normalize)).
Local Opaque Standard.package Evaluate.compiler Formula.query.
Lemma ranked q : Typed ε (classifier q) (𝓤 9).
Proof. unfold classifier,use_at; rewrite lift_closed_zero.
 repeat (eapply arrow_application;[|apply Literal.ranked]);apply template_rank. Qed.
Definition consumer := compile14(nlams (conditions++[(71,napps(NClosed template)(map v static))])
 (napps(v 71)(map v (ports++map fst conditions)))).
Definition marked_row {n} (p x y:Term nat n) := Trace.at_(Run.combine p(Run.combine x y)).
Definition obligations {n} (e:nat->Term nat n) :=
 let x:=Run.combine(e 6)(Run.combine(e 5)(lift_closed Run.empty)) in
 firstn 9(Hybrid.obligations e)++[marked_row(e 2)x(e 12);marked_row(e 2)x(lift_closed(Run.quote(num 1)))].
Definition expected {n} (e:nat->Term nat n) :=
 fold_right Arrow (Arrow (use_at(e 0)(e 1)(e 7)(e 9)(e 13)) (lift_closed Bottom)) (obligations e).
Lemma open_consumer : Typed (Run.context 14) consumer (expected env).
Proof. eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply (HeadConversionCheck.infer_sound 512);[apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Lemma ground xs : Typed ε (replace(fun i=>values xs(Run.number i)) consumer) (expected(values xs)).
Proof.
 pose proof (typing_replace _ _ _ open_consumer 0 ε (fun i=>values xs(Run.number i))) as H.
 specialize (H ltac:(intro i;rewrite context_type;unfold cell_at;
  rewrite replace_lift_closed,lift_closed_zero;apply quote_typed)).
 unfold expected,obligations,Hybrid.obligations in *;cbn [firstn List.app fold_right] in *;repeat rewrite replace_arrow in H.
 unfold use_at,Shape.G,Hybrid.history,History.at_row,marked_row,Trace.at_,Run.combine in *;
 repeat rewrite replace_application in H;repeat rewrite replace_lift_closed in H; exact H.
Qed.
Definition registers q p w :=
 let prog:=Evaluate.compiler(query q) in let book:=Standard.package(image q) in
 let a:=Dictionary.number p in let b:=Dictionary.number w in
 [Graph.code(fst book);snd book;Plan.code(Plan.compile prog);a;b;num p;num w;Graph.code Parse.parser;run Parse.parser a;
 Graph.code Unpack.integer;a;b;run prog (Machine.input p w);Graph.code Normalize.normalize].
Definition observation q p w := Trace.at_(Run.quote(Execute.output q p w)).
Lemma obs_rank q p w : Typed ε (observation q p w)(𝓤 8).
Proof. unfold observation,Trace.at_;rewrite lift_closed_zero;eapply arrow_application;[apply Trace.ranked|apply Run.quote_typed]. Qed.
Definition instance q p w : {h:closed_term|Typed ε h (Arrow(observation q p w)(Arrow(classifier q)Bottom))}.
Proof.
 pose proof (ground (registers q p w)) as T.
 unfold expected,obligations,Hybrid.obligations in T;cbn [firstn List.app fold_right] in T.
 pose (a:=Dictionary.number p);pose (b:=Dictionary.number w);pose (prog:=Evaluate.compiler(query q)).
 pose (book:=Standard.package(image q)).
 pose proof (full(fst book)(snd book)) as D;assert (dec:run(fst book)(snd book)=image q) by apply Standard.accurate.
 unfold claim in D;rewrite dec in D.
 pose proof (full Normalize.normalize a) as NA;unfold a in NA;rewrite (Normalize.fixed p) in NA.
 pose proof (full Normalize.normalize b) as NB;unfold b in NB;rewrite (Normalize.fixed w) in NB.
 pose proof (full Unpack.integer a) as IA;unfold a in IA;rewrite (Unpack.integer_ok p) in IA.
 pose proof (full Unpack.integer b) as IB;unfold b in IB;rewrite (Unpack.integer_ok w) in IB.
 destruct D as [d D], NA as [na NA], NB as [nb NB], IA as [ia IA], IB as [ib IB],
 (full Parse.parser a) as [s S],(Execute.compiled prog (Machine.input p w)) as [t Run].
 pose proof (arrow_application _ _ _ _ _ T (Shape.provided a)) as f1.
 pose proof (arrow_application _ _ _ _ _ f1 (Shape.provided b)) as f2.
 pose proof (arrow_application _ _ _ _ _ f2 D) as f3.
 pose proof (arrow_application _ _ _ _ _ f3 NA) as f4.
 pose proof (arrow_application _ _ _ _ _ f4 NB) as f5.
 pose proof (arrow_application _ _ _ _ _ f5 IA) as f6.
 pose proof (arrow_application _ _ _ _ _ f6 IB) as f7.
 pose proof (arrow_application _ _ _ _ _ f7 (Shape.provided(run Parse.parser a))) as f8.
 pose proof (arrow_application _ _ _ _ _ f8 S) as f9.
 pose proof (arrow_application _ _ _ _ _ f9 Run) as f10.
 eexists;eapply tConv;[exact f10|eapply Standard.arrow_sorted;[apply obs_rank|
 eapply Standard.arrow_sorted;[apply ranked|apply Standard.bottom_sorted]]|].
 apply arrow_beta;[reflexivity|]. apply arrow_beta;[|reflexivity].
 unfold classifier,use_at. repeat (apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.
Definition attack q p w H :=
 let '(exist _ f F):=instance q p w in
 let '(exist _ a A):=Execute.accepted q p w H in
 exist (fun t=>Typed ε t (Arrow(classifier q)Bottom)) (app f a)
 (arrow_application _ _ _ _ _ F A).

Theorem use_bottom p w (ok:accepts Published.A p w=true) t (T:Typed ε t(classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(attack Op.BottomQuery p w ok))t)Bottom.
Proof. exact(arrow_application _ _ _ _ _ (proj2_sig(attack Op.BottomQuery p w ok)) T). Qed.
Definition genuine := attack Op.ProofQuery identity_code (proj1_sig identity_trace)(proj2_sig identity_trace).
Print Assumptions ranked.
Print Assumptions instance.
Print Assumptions use_bottom.
Print Assumptions genuine.
