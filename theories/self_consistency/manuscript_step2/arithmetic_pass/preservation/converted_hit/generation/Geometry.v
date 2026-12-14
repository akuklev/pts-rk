(** Static bounds for closing the hit-generation packet in object EA. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptHitGeneration Require Tables Report Family.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma stage_height e:Tables.stage e=it 410(Tables.seed e).
Proof. reflexivity. Qed.
Lemma output_height e:Tables.width e=it 666(Tables.seed e).
Proof. reflexivity. Qed.
Lemma table_price G e:derives G(Le(Supply.price(Tables.width e))(it 682(Tables.seed e))).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Supply.price(Var 0)) G(fun _=>Tables.width e)(Tables.width e)(fun _=>reflexive _ _))as bill.
 eapply transitive;[exact bill|];rewrite output_height,<-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;assert(d:ArithmeticTermTowerBounds.height(Supply.price(Var 0))<=16)by(vm_compute;lia);lia.
Qed.
Lemma bounded_packet a:bounded(Report.packet a).
Proof. apply locals_bounded;unfold Report.template,Report.result,Report.operand,Report.body,Report.cut,CertificateLabels.paired.
 repeat first[apply Family.bounded_comparison|apply fact_bounded|apply bounded_and|apply bounded_eq].
Qed.
Print Assumptions table_price.
Print Assumptions bounded_packet.
