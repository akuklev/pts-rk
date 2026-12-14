(** A paid selected occurrence after entering a younger declaration. The
    caller supplies the old paired operand and the physical raw operations.
    All insertion tables and the rewritten certificate are constructed. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticTreeCodes.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptOperandWeakening Require Install.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptDeletedOperand Require Selected.
From ManuscriptDeletedCompound Require Paid.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation row W T:=(fact T (Succ W)).
Definition registers W V H B c idx X O T L n F E x y Z g i := nth i
 [W;V;H;B;c;VariablePremises.proof_of idx;X;O;T;L;n;F;E;x;y;Z;g] Zero.
Theorem write G W0 R0 V0 H0 LV LH z W R T L X O n D E C j c s h A g u v A'
  B0 R1 M P C0 k idx B' x y Z TW TV TH credit d height left right (side:bool)
 (v0:derives G(Le V0 z))(w0:derives G(Le W0 z))
 (rw:derives G(Le(Endpoint.width z)W))(tw:derives G(Le(Endpoint.width z)T))(lw:derives G(Le(Endpoint.width z)X))
 (old_raw:derives G(model W0 R0(Succ W0)))(old_six:derives G(TypingProgram.model V0 R0(Succ W0)H0))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model T R(Succ W)L))
 (old_labels:derives G(CertificateLabels.model LV LH))(labels:derives G(CertificateLabels.model X O))
 (visible:Install.fit G z[C;j;ext D C;ext E j])(wf:derives G(VariablePremises.wf T L(Succ n)(ext D C)(ext E j)))
 (operand:derives G(CertificateLabels.paired LV LH V0 H0 n D E c s h A g))
 (su:derives G(graph W0 R0 Zero s u))(sv:derives G(graph W0 R0 Zero h v))(st:derives G(graph W0 R0 Zero A A'))
 (check:derives G(model M P(Succ M)))(cut:derives G(SelectedLookup.invariant B0 R1 M P k C0 A'))
 (lookup:derives G(row B0 R1 Lookup[C0;k;B']))(number:derives G(row M P Natural[idx;k]))
 (full:derives G(row M P Substitute[k;u;var idx;x]))(mark:derives G(row M P Substitute[k;v;var idx;y]))
 (family:derives G(row M P Substitute[k;u;B';Z]))
 (table:derives G(Rewrite.table TV TH))(trace_room:derives G(Le(it 256 TW)TV))
 (source:derives G(Le(pair_term left right)(Q height)))
 (slot:derives G(Le(VariablePremises.proof_of idx)(if side then left else right)))
 (budget:derives G(Le credit(Q d)))(active:derives G(Le c(Q d)))
 (space:derives G(Le(Q(Double.score d height))(it 32 TW))):
 derives G(Paid.packet(registers TW TV TH credit c idx X O T L (Succ n)(ext D C)(ext E j)x y Z g)).
Proof.
 pose(op:=Endpoint.younger G V0 H0 W0 R0 z W R T L LV LH X O n D E C j c s h A g u v A' v0 w0 rw tw lw
   old_raw old_six raw six old_labels labels visible wf operand su sv st).
 pose(out:=Selected.reuse G B0 R1 M P X O T L(Succ n)(ext D C)(ext E j)C0 k idx c u v A' B' x y Z g
   check cut lookup number full mark family op).
 exact(Paid.from_child G(registers TW TV TH credit c idx X O T L(Succ n)(ext D C)(ext E j)x y Z g)d height left right side
   table trace_room source slot budget active space out).
Qed.
Print Assumptions write.
