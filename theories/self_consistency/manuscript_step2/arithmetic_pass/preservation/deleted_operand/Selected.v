(** The selected variable reuses the actual weakened operand number.
    Preserve its square bound even when the operand proof has conversions. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticArgumentPruning.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptErasureShift Require Carrier.
From ManuscriptOperandConstructors Require Receiver.
From ManuscriptOperandWeakening Require Result Install VariableEndpoint.
From ManuscriptPassDeleted Require SelectedLookup DeletedIndex.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row W T:=(fact T(Succ W)).
Local Abbreviation raw W T:=(model W T(Succ W)).
Theorem reuse G B R W T LV LH TV TH n D E C k idx c u v A U x y F g
 (check:derives G(raw W T))(cut:derives G(SelectedLookup.invariant B R W T k C A))
 (read:derives G(row B R Lookup[C;k;U]))(number:derives G(row W T Natural[idx;k]))
 (left:derives G(row W T Substitute[k;u;var idx;x]))(right:derives G(row W T Substitute[k;v;var idx;y]))
 (family:derives G(row W T Substitute[k;u;U;F]))(q:derives G(Result.proof_at LV LH TV TH n D E c u v A g)):
 derives G(Result.proof_at LV LH TV TH n D E c x y F g).
Proof.
 pose(inserted:=SelectedLookup.use G B R W T k C A U cut read).
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ q);intros J f mv p bound op.
 rewrite Result.proof_ren;apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ p bound).
 pose proof(mv _ check)as m;rewrite model_rename in m.
 pose proof(mv _ number)as num;pose proof(mv _ inserted)as sh;pose proof(mv _ left)as l;pose proof(mv _ right)as r;
 pose proof(mv _ family)as sub;rewrite fact_rename in num,sh,l,r,sub;cbn[map]in l,r;
 unfold var in l,r;rewrite ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename in l,r.
 exact(DeletedIndex.selected J(rn f W)(rn f T)(rn f LV)(rn f LH)(rn f TV)(rn f TH)(rn f n)(rn f D)(rn f E)
  (rn f k)(rn f idx)p(rn f u)(rn f v)(rn f A)(rn f U)(rn f x)(rn f y)(rn f F)(rn f g)m num sh l r sub op).
Qed.
Theorem variable G V H W R z U P TV TH LV LH X O n D E C j c index marks A g u v A'
  B R0 M T C0 k idx h x y F
 (v0:derives G(Le V z))(w0:derives G(Le W z))
 (r0:derives G(Le(Carrier.receiver z)U))(t0:derives G(Le(Carrier.receiver z)TV))(x0:derives G(Le(Carrier.receiver z)X))
 (base:derives G(raw W R))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(raw U P))(six:derives G(TypingProgram.model TV P(Succ U)TH))
 (lm:derives G(CertificateLabels.model LV LH))(xm:derives G(CertificateLabels.model X O))
 (room:Install.fit G z(VariableEndpoint.visible n D E C j g))
 (decl:derives G(row U P Code[C]))(wf:derives G(VariablePremises.wf TV TH(Succ n)(TypingProgram.extend D C)(TypingProgram.extend E j)))
 (source:derives G(CertificateLabels.paired LV LH V H n D E c(var index)marks A g))
 (us:derives G(row W R Shift[Zero;var index;u]))(vs:derives G(row W R Shift[Zero;marks;v]))(cs:derives G(row W R Shift[Zero;A;A']))
 (check:derives G(raw M T))(cut:derives G(SelectedLookup.invariant B R0 M T k C0 A'))
 (lookup:derives G(row B R0 Lookup[C0;k;h]))(number:derives G(row M T Natural[idx;k]))
 (left:derives G(row M T Substitute[k;u;var idx;x]))(right:derives G(row M T Substitute[k;v;var idx;y]))
 (family:derives G(row M T Substitute[k;u;h;F])):
 derives G(Result.proof_at X O TV TH(Succ n)(TypingProgram.extend D C)(TypingProgram.extend E j)c x y F g).
Proof.
 exact(reuse G B R0 M T X O TV TH(Succ n)(TypingProgram.extend D C)(TypingProgram.extend E j)C0 k idx c u v A' h x y F g
  check cut lookup number left right family (Receiver.variable G V H W R z U P TV TH LV LH X O n D E C j c index marks A g u v A'
   v0 w0 r0 t0 x0 base old dst six lm xm room decl wf source us vs cs)).
Qed.
Print Assumptions reuse.
Print Assumptions variable.
