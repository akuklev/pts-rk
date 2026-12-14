(** Recover both original typing judgments recorded by the registered
    signed nodes, including the type of the replacement itself. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticDevelopedSourcePolicy ArithmeticOriginalApplicationOccurrences.
Module ArithmeticDevelopedRegisteredTyping.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Lemma at_node G X Z n D t T l (m:derives G(chart X Z))(mark:derives G(node X Z n D t T l)):derives G(ty(obs X)n D t T).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert_bounded G X Z n D t T l _ m mark).
 intros J f r s more size en ec et eT el header kids;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 assert(old:derives J(ty(obs(ArithmeticSelectedStampWitness.ren f X))(s 17)(s 18)(ArithmeticFusedSelectedTypedMark.term0 r s)(s 2))).
 { destruct r as [b|b|];[exact header|destruct b;[exact(and_left _ _ _ (and_left _ _ _ header))|exact(and_left _ _ _ header)]|].
   exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ header))). }
 eapply ArithmeticFactTransport.transport;[|exact old];repeat first[split|exact tt|apply symmetry;assumption].
Qed.
Theorem from_grant G X Z P w Q U D V T oh th(paid:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th)):
 derives G(And(ty(obs X)(w 3)D(w 5)V)(ty(obs X)(w 0)(w 1)(w 12)T)).
Proof.
 assert(table:derives G(chart X Z))by(field paid).
 assert(op:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field paid).
 assert(decl:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 0)(w 1)(w 12)T Zero(w 13)th))by(field paid).
 apply and_intro;[exact(at_node G X Z _ _ _ _ _ table(and_right _ _ _ op))|exact(at_node G X Z _ _ _ _ _ table(and_right _ _ _ decl))].
Qed.
End ArithmeticDevelopedRegisteredTyping.
Print Assumptions ArithmeticDevelopedRegisteredTyping.from_grant.
