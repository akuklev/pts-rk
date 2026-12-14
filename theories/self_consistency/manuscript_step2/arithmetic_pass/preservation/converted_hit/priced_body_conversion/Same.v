(** Price a body classifier equation after substituting the same operand
    on both sides. The operand Code supplies both its scope and the exact
    ERefl key used by the comparison. *)
From ManuscriptPricedBodyConversion Require Cost.
From ManuscriptPricedJoin Require Family Private.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptHitFamilies Require Cuts Edges.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptErasureLifting Require Donor.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassCertificateCost Require Double.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition cut W R u A T := fact R(Succ W)Substitute[Zero;u;A;T].
Definition use G n T Y h Z := forall J f,moves G J f->forall U P X K x y p,
 derives J(raw U P)->derives J(six X K U P)->le J p(Family.price(Cost.digits(rn f h)))->
 derives J(erases X K(rn f n)(rn f T)x)->derives J(erases X K(rn f n)(rn f Y)y)->
 derives J(SignedRows.row X K(rn f n)p x y)->derives J(rename_formula f Z).

Theorem equation G V H W R n u A B T Y w a b e h Z
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (op:derives G(erases V H n u w))(ca:derives G(erases V H(Succ n)A a))(cb:derives G(erases V H(Succ n)B b))
 (edge:derives G(SignedRows.row V H(Succ n)e a b))(left:derives G(cut W R u A T))(right:derives G(cut W R u B Y))
 (up:le G u(Q h))(ap:le G A(Q h))(bp:le G B(Q h))(ep:le G e(Q h))(go:use G n T Y h Z):derives G Z.
Proof.
 pose(z:=Add V W);pose(U:=it 512 z).
 pose(vz:=ArithmeticAdditionCancellation.extend_right G V W);pose(wz:=ArithmeticDigitBounds.extend_left G V W).
 eapply(Donor.aux G U);intros J f m P K raw1 six1.
 pose proof(m _ old)as o;rewrite model_rename in o;pose proof(m _ joint)as j;rewrite model_ren in j.
 pose proof(m _ op)as cu;pose proof(m _ ca)as al;pose proof(m _ cb)as bl;rewrite erases_ren in cu,al,bl.
 pose proof(m _ edge)as tr;unfold SignedRows.row in tr;rewrite fact_rename in tr.
 pose proof(m _ left)as l;pose proof(m _ right)as r;unfold cut in l,r;rewrite fact_rename in l,r.
 assert(cap:le J(it 512(rn f z))(rn f U))by(unfold U;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive).
 pose(small:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 J(rn f z))cap).
 pose(wu:=transitive _ _ _ _ (m _ wz)small);pose(vu:=transitive _ _ _ _ (m _ vz)small).
 pose(copy:=fun k xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ k xs o raw1 wu j six1 vu).
 pose(sc:=Edges.scoped J(rn f z)(rn f V)(rn f H)(rn f W)(rn f R)(rn f U)P
  (m _ vz)(m _ wz)o j raw1 cap (rn f n)(rn f u)(rn f w)cu).
 pose(reg:=SignedRows.regs[rn f n;rn f w]).
 assert(fit:Workspace.small J reg(rn f z)).
 { intros [|[|i]];first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 cu)(m _ vz))|
    exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 cu)(m _ vz))|destruct i;apply zero]. }
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) J(rn f z))cap).
 pose(diag:=fst(EquationStorage.store J (rn f U)P(Succ(rn f U))K (rn f z) EquationProgram.refl reg six1 fit fee
  (eq_reflexivity _ _)(and_intro _ _ _ sc(eq_reflexivity _ _)))).
 pose(cut0:=fun xs=>ArithmeticModelCarrier.original_fact J (rn f W)(rn f U)(rn f R)P Substitute xs wu o raw1).
 pose(lc:=and_intro _ _ _ (copy _ _ cu)(and_intro _ _ _(copy _ _ al)(cut0 _ l))).
 pose(rc:=and_intro _ _ _ (copy _ _ cu)(and_intro _ _ _(copy _ _ bl)(cut0 _ r))).
 pose(wp:=Erasure.bound _ _ _ _ _ _ _ _ _ o j cu(m _ up)).
 pose(asize:=Erasure.bound _ _ _ _ _ _ _ _ _ o j al(m _ ap)).
 pose(bsize:=Erasure.bound _ _ _ _ _ _ _ _ _ o j bl(m _ bp)).
 pose(raise:=fun v (p:le J v(Q(Price.height(rn f h))))=>transitive _ _ _ _ p(Cost.erase J(rn f h))).
 eapply(Private.construct J(rn f U)K(rn f U)P(rn f n)(rn f u)(rn f A)(rn f T)(rn f w)(rn f a)
  (rn f u)(rn f B)(rn f Y)(rn f w)(rn f b)(rn f e)(unary ERefl(rn f w))(Cost.digits(rn f h))_
  raw1 six1 lc rc(copy _ _ tr)diag(raise _ asize)(raise _ wp)(raise _ bsize)(raise _ wp)
  (transitive _ _ _ _(m _ ep)(Cost.proof _ _))(Cost.diagonal _ _ _ wp)).
 intros I g mv W1 R1 V1 H1 x y p orig eqs price cx cy signed.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite ArithmeticEquality.rename_term_comp in cx.
 repeat rewrite ArithmeticEquality.rename_term_comp in cy.
 rewrite ArithmeticEquality.rename_term_comp in signed.
 change(le I p(Family.price(Cost.digits(rn g(rn f h)))))in price.
 rewrite ArithmeticEquality.rename_term_comp in price.
 exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) W1 R1 V1 H1 x y p orig eqs price cx cy signed).
Qed.
Print Assumptions equation.
