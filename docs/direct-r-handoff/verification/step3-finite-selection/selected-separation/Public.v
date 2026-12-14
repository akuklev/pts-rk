From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Hilbert Theories ProofCode.
From RankCountermodel Require Split Cofinal Certificate Eventual.
From ModelChoice Require Virtual Choice.
From ModelQuery Require World Syntax Encode.
From ModelData Require QueryColumn.
From Algebraic Require Admission Domain Selection Lines Endpoint Separation.
From HSepAdapter Require Spine.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Abbreviation stop := (Virtual.stopped (Choice.law Admission.criterion 18)).

Lemma any_formula {n} G (b:term n) xs (chosen:Admission.report G b xs)
 (a:H.term) (p:H.formula) (in_H:Theories.term_wf Theories.TH a=true) :
 Lines.valid (Domain.world G xs) (Theories.separation_formula a p).
Proof. exact (Separation.valid G b xs chosen a p in_H). Qed.

(** Increase the number of distinct loose parameter indices independently of
    the number of hierarchy applications in the term bounding separation. *)
Fixpoint parameters k : H.formula :=
 match k with
 | 0 => H.Eq (H.Var 0) (H.Var 1)
 | S i => H.And (parameters i) (H.Eq (H.Var 0) (H.Var (S (S i))))
 end.
Lemma unbounded_family m k i :
 @derives 0 [] (implication stop (Selection.sentence
   (Theories.separation_formula (Spine.term m i) (parameters k)))).
Proof.
 apply Separation.stopped. induction m as [|m IH]; [reflexivity|exact IH].
Qed.

Local Abbreviation pred := (H.Eq (H.Var 0) (H.Var 2)).
Local Abbreviation ax := (Theories.HSep (H.Var 0) pred).
Local Abbreviation law := (H.Ex (H.All (H.Iff (Theories.mem (H.Var 0) (H.Var 1))
 (H.And (Theories.mem (H.Var 0) (H.Var 2)) (H.Eq (H.Var 0) (H.Var 3)))))).
Local Abbreviation claim := (H.All (H.All law)).
Local Abbreviation three := [Hilbert.Line law (Hilbert.Ax ax);
                             Hilbert.Line (H.All law) (Hilbert.Gen 0);
                             Hilbert.Line claim (Hilbert.Gen 1)].

Lemma singleton_packet :
 Hilbert.check (Theories.axiom_formula Theories.THFinite) three claim = true /\
 ProofCode.check_code_for Theories.THFinite claim
   (ProofCode.encode_packet_code (ProofCode.Packet Theories.THFinite claim three)) = true /\
 @derives 0 [] (implication stop (Selection.sentence claim)).
Proof. exact Separation.singleton. Qed.

Lemma replay_used {T} (oracle:T->option H.formula) cert goal
 (ok:Hilbert.check oracle cert goal=true)
 (hits:forall n G (b:term n) xs, Admission.report G b xs ->
   forall t p, In (@Hilbert.Line T p (Hilbert.Ax t)) cert -> oracle t=Some p ->
     Lines.valid (Domain.world G xs) p) :
 @derives 0 [] (implication stop (Selection.sentence goal)).
Proof. exact (Algebraic.Endpoint.from_lines oracle cert goal ok hits). Qed.

Lemma singleton_replayed :
 @derives 0 [] (implication stop (Selection.sentence claim)).
Proof.
 apply (replay_used (Theories.axiom_formula Theories.THFinite) three claim eq_refl).
 intros n G b xs chosen t p used ok.
 destruct used as [ax_line|[gen0|[gen1|[]]]]; try discriminate.
 inversion ax_line; subst. exact (any_formula G b xs chosen (H.Var 0) pred eq_refl).
Qed.

Lemma selected_column {n} G (b:term n) xs q ps a
 (chosen:Admission.report G b xs) (sc:ModelQuery.Syntax.scoped q (S (length ps)))
 (args:Encode.admitted (Domain.world G xs) ps)
 (cap:derives G(less_equal a(Admission.bank xs 0))) :
 derives G(QueryColumn.answer(Admission.bank xs)q ps a).
Proof. exact (Algebraic.Endpoint.column G b xs chosen q ps a sc args cap). Qed.

Lemma augmented_split : exists K, forall k, K<k -> Eventual.dne ->
 ~Split.sat (Cofinal.code k) Split.origin RankCountermodel.Certificate.translated /\
 Split.sat (Cofinal.code k) Split.origin stop /\
 Split.sat (Cofinal.code k) Split.origin (Selection.sentence RankCountermodel.Certificate.claim).
Proof. exact Domain.exercised. Qed.

Print Assumptions any_formula.
Print Assumptions unbounded_family.
Print Assumptions singleton_packet.
Print Assumptions replay_used.
Print Assumptions singleton_replayed.
Print Assumptions selected_column.
Print Assumptions augmented_split.
