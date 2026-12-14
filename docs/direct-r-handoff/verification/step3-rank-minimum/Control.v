From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Language Certificates.
From RankSep Require Logic Domain Edges Sentences.
From RankMeet Require Least.
From RankMinimum Require Boundary Tables Segments Semantics Recovery InitialMeet Sound Sentence.
Import FirstOrder FunctionalSyntax ListNotations.

Example existing_tables : Logic.seq Edges.window
 [Tables.coded;Logic.unary Logic.Extra Logic.cap;Logic.bin Logic.Le(Language.V 2)Logic.cap;Domain.named true 2 3]
 Least.winner.
Proof. exact Tables.from_tables. Qed.
Example no_table_on_any_paid_interval : Logic.seq Edges.window [Logic.no Least.winner;Domain.named true 2 3]
 (Logic.all 32(Logic.imp(Logic.meet(Logic.unary Logic.Extra Logic.cap)
   (Logic.bin Logic.Le(Language.V 3)Logic.cap))(Logic.no(Logic.ex 21(Logic.ex 22(Logic.ex 23(Logic.ex 24 Tables.coded))))))).
Proof. exact Tables.every_bank. Qed.
Example pair_of_rows t : Tables.cell t = Logic.witness 26 Logic.cap
 (Logic.meet(Tables.entry t 21 22)(Tables.entry t 23 24)).
Proof. reflexivity. Qed.

Example bit_equivalence {M n} (arith:Semantics.ambient M) D (cut:Segments.initial D)
 (rho:Fin n->Segments.carrier M) a h (named:Semantics.sat D rho(Domain.name true a h))
 (ad:D(Semantics.eval rho a)) i t (id:D i)(td:D t)(ib:Segments.below i (Semantics.eval rho a)):
 Semantics.bit D i t <-> Semantics.bit Segments.full i t.
Proof. apply(Recovery.absolute arith D cut (Semantics.eval rho a));auto.
 apply(Recovery.from_name D rho a h);auto;exact(Segments.standard _ cut 0).
Qed.
Example same_code {M n} (arith:Semantics.ambient M) D (cut:Segments.initial D)
 (rho:Fin n->Segments.carrier M)e (a:D(Semantics.eval rho(e 2)))(b:D(Semantics.eval rho(e 0)))
 (admitted:Semantics.sat D rho(Domain.name true(e 2)(e 3))):
 Semantics.sat D rho (Logic.read Edges.window e (Logic.ex 4(Logic.meet(Least.leq 4 2)
  (Logic.meet Least.exact_bits (Logic.bounded 10(Language.V 2)(Logic.imp(Least.cover 10)(Least.leq 4 10))))))).
Proof. exact(InitialMeet.at_names arith D cut rho e a b admitted). Qed.
Module H:=Hw.Syntax.
Example literal_sentence {M} (arith:Semantics.ambient M) (D:Segments.carrier M->Prop) (cut:Segments.initial D)(em:Sound.dne):
 Semantics.sat D Sentence.nil_env(Sentences.sentence true(H.All(H.All(H.Ex(H.All(H.Iff
 (Theories.mem(H.Var 0)(H.Var 1))
 (H.And(Theories.mem(H.Var 0)(H.Var 2))(Theories.mem(H.Var 0)(H.Var 3))))))))).
Proof. exact(Sentence.intersection arith D cut em). Qed.

Definition predecessor_query:=Language.witness 0(Language.V 1)(Language.Eq(Language.Next(Language.V 0))(Language.V 1)).
Example omitted_predecessor :
 @Segments.holds Segments.naturals Segments.full (fun _=>13) predecessor_query /\
 ~ @Segments.holds Segments.naturals (fun x=>x<>12)(fun _=>13)predecessor_query.
Proof. split;[exists 12;split;[exact I|split;[change(12<=13);lia|reflexivity]]|intros [x [skip [small eqn]]];change(S x=13)in eqn;lia]. Qed.
Print Assumptions existing_tables.
Print Assumptions no_table_on_any_paid_interval.
Print Assumptions pair_of_rows.
Print Assumptions bit_equivalence.
Print Assumptions same_code.
Print Assumptions literal_sentence.
Print Assumptions omitted_predecessor.
