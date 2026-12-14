(** Vary only the compiled evaluator image and its truthful dictionary.
    Parsing, normalization and both marked evaluations remain genuine. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.Combinatory Require NativeCanonicity.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Observation.
From DirectBinder Require Import Shape Source.
From DirectBinary Require Import Dictionary Standard Parse Unpack.
From DirectWord Require Normalize.
From DirectPremise Require Import Execution Hybrid.
From DirectCounted Require Import Plan Checker Execute.
Import Core CommonCodes Structural ListNotations.
Definition alternate := Machine.one.
Definition book := Standard.package(Plan.code(Plan.compile alternate)).
Definition data p w :=
 let a:=Dictionary.number p in let b:=Dictionary.number w in
 [Graph.code(fst book);snd book;Plan.code(Plan.compile alternate);a;b;num p;num w;Graph.code Parse.parser;
 run Parse.parser a;Graph.code Unpack.integer;a;b;num 1;Graph.code Normalize.normalize].
Definition selected p w := let e:=Run.values(data p w) in
 @Checker.use_at 0 (e 0)(e 1)(e 7)(e 9)(e 13).
Lemma alternate_output x : run alternate x=num 1.
Proof. reflexivity. Qed.
Theorem all_ports p w : {u | Typed ε u (Arrow(selected p w)Bottom)}.
Proof.
 pose proof (Checker.ground(data p w)) as T.
 unfold Checker.expected,Checker.obligations,Hybrid.obligations in T;cbn [firstn List.app fold_right] in T.
 pose(a:=Dictionary.number p);pose(b:=Dictionary.number w).
 pose proof(Execution.full(fst book)(snd book))as D.
 assert(dec:run(fst book)(snd book)=Plan.code(Plan.compile alternate))by apply Standard.accurate.
 unfold Graph.claim in D;rewrite dec in D.
 pose proof(Execution.full Normalize.normalize a)as NA;unfold a in NA;rewrite Normalize.fixed in NA.
 pose proof(Execution.full Normalize.normalize b)as NB;unfold b in NB;rewrite Normalize.fixed in NB.
 pose proof(Execution.full Unpack.integer a)as IA;unfold a in IA;rewrite Unpack.integer_ok in IA.
 pose proof(Execution.full Unpack.integer b)as IB;unfold b in IB;rewrite Unpack.integer_ok in IB.
 destruct D as [d D],NA as [na NA],NB as [nb NB],IA as [ia IA],IB as [ib IB],
 (Execution.full Parse.parser a)as [s S],(Execute.compiled alternate(Machine.input p w))as [t exec].
 rewrite alternate_output in exec.
 pose proof(arrow_application _ _ _ _ _ T (Shape.provided a))as f1.
 pose proof(arrow_application _ _ _ _ _ f1 (Shape.provided b))as f2.
 pose proof(arrow_application _ _ _ _ _ f2 D)as f3.
 pose proof(arrow_application _ _ _ _ _ f3 NA)as f4.
 pose proof(arrow_application _ _ _ _ _ f4 NB)as f5.
 pose proof(arrow_application _ _ _ _ _ f5 IA)as f6.
 pose proof(arrow_application _ _ _ _ _ f6 IB)as f7.
 pose proof(arrow_application _ _ _ _ _ f7 (Shape.provided(run Parse.parser a)))as f8.
 pose proof(arrow_application _ _ _ _ _ f8 S)as f9.
 pose proof(arrow_application _ _ _ _ _ f9 exec)as f10.
 eexists;exact(arrow_application _ _ _ _ _ f10 exec).
Defined.
Theorem no_checker_independent_rejection p w t : ~Typed ε t(selected p w).
Proof. intro H;destruct(all_ports p w)as [u f];exact(NativeCanonicity.NativeCanonicity.void_empty _ (arrow_application _ _ _ _ _ f H)). Qed.
Lemma no_source_at_zero w : ~ (accepts (Source.query false) 0 w=true).
Proof. intro ok;destruct(Source.accepted_source _ _ _ ok)as [c [decode check]];rewrite Source.Binary.zero_rejected in decode;discriminate. Qed.
Print Assumptions all_ports.
Print Assumptions no_checker_independent_rejection.
Print Assumptions no_source_at_zero.
