(** The principal and caller families coincide. Open the erasure of the
    actual tagged product to obtain its codomain Code under the binder. *)
From ManuscriptHitFamilies Require Import Transport.
From AgreementIntegration Require AgreementProductView.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews TypingProgram.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Theorem from_product G z V H W R U P X K n u v B T Y w w' a c A L
 (vz:derives G(Le V z))(wz:derives G(Le W z))(old:derives G(md W R))(source:derives G(six V H W R))
 (dst:derives G(md U P))(joint:derives G(six X K U P))(rw:derives G(Le(Bank.raw_width z)U))
 (sw:derives G(Le(Bank.width z)X))
 (product_code:derives G(erases V H n(prod a c A B)L))
 (left:derives G(sub W R Zero u B T))(right:derives G(sub W R Zero v B Y))
 (lo:derives G(erases V H n u w))(ro:derives G(erases V H n v w'))(op:Edges.edge G V H n w w'):
 derives G(Rows.result(Bank.width z)X K n T Y).
Proof.
 eapply(AgreementProductView.open_product _ _ _ _ _ _ _ _ _ _ _ _ source product_code).
 intros J f slots m view;pose(b:=AgreementProductView.codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view).
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite sub_ren in l,r.
 pose proof(m _ lo)as ol;pose proof(m _ ro)as or';rewrite erases_ren in ol,or'.
 pose proof(m _ old)as raw;pose proof(m _ dst)as dest;rewrite model_rename in raw,dest.
 pose proof(m _ source)as src;pose proof(m _ joint)as tgt;rewrite model_ren in src,tgt.
 pose proof(m _ rw)as ur;pose proof(m _ sw)as xr;cbn [rename_formula] in ur,xr.
 unfold Bank.raw_width in ur;unfold Bank.width in xr;rewrite ArithmeticTermTowerBounds.iterate_rename in ur,xr.
 rewrite Rows.result_ren;unfold Bank.width;rewrite ArithmeticTermTowerBounds.iterate_rename.
 exact(Transport.from_edges J (rn f z) _ _ _ _ _ _ _ _ (m _ vz)(m _ wz)raw src dest tgt ur xr
  _ _ _ _ _ _ _ _ _ _ _ (and_intro _ _ _ ol(and_intro _ _ _ b l))(and_intro _ _ _ or'(and_intro _ _ _ b r))
  (Edges.equal _ _ _ _ _ _ (eq_reflexivity _ _))(Edges.move _ _ _ _ _ _ _ _ m op)).
Qed.
Print Assumptions from_product.
