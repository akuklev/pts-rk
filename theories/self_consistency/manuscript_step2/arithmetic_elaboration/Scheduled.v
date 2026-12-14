From SourceInduction Require Export Certificate.
From ManuscriptArithmeticElaboration Require SourcePacket.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation raw W R c j := (fact R (Succ W) Tree [c;j]).

Theorem scheduled G e c d D t A p l Z (md:certificate G e) (seg:derives G(PacketSchedule.frame e))
 (src:derives G(source e c (tj d D t A))) (binary:derives G(SourceLengths.binary_row (e 0)(e 1)c p l))
 (fits:derives G(Le (SourceLengths.index 814 (e 6) l)(e 2)))
 (use:forall J f,extends G J f->forall q,derives J(Le q (rn f (e 3)))->
   derives J(OriginalPackets.completed q (rn f c)(tj (rn f d)(rn f D)(rn f t)(rn f A)))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (out:=Certificate.scheduled_root 814 ltac:(lia) _ e c (tj d D t A) p l md seg src binary fits).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact out].
 match goal with |-derives (?B::?J) _=>pose (act:=under_block 1 G (e 3) B);
   apply (use _ _ act (Var 0));[|exact(and_right _ _ _ (here J B))] end.
 apply under,here.
Qed.
Print Assumptions scheduled.
