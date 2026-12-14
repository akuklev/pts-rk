(** Principal conversion after deleting any telescope slot. The operator's
    actual earlier equation, the two independent erased substitutions and
    the structural trace of its new signed proof feed the joint writer. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPaidConversion Require Seed Choice Choices Payment OperandScope.
From ManuscriptPassSignedWalk Require Install RoundFunds.
From ManuscriptSignedSubstitution Require Actual Answer Bank Frame Window Receipt Receiver ConversionUse.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term. Local Abbreviation env:=RoundLogic.env.
Local Abbreviation act f e:=(RoundLogic.mapped(rn f)e).
Local Abbreviation sc W R n z:=(fact R(Succ W)Scope[n;z]).
Definition params(e:env)P S D:=Window.params(e 0)(e 1)(e 2)(e 3)(e 4)P S(it 1280(e 0))(e 5)(it 1536(e 0))(e 6)
 (it 1536(e 0))D(e 14)Zero.
Lemma payload G e:derives G(Le(Payment.base e)(it 1280(e 0))).
Proof. unfold Payment.base,Window.leaves,Window.calls,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma rooms G e:derives G(Le(it 256(it 1280(e 0)))(it 1536(e 0))).
Proof. rewrite <-ArithmeticTermTowerBounds.iterate_add;apply reflexive. Qed.
(** The standalone receiver exposes the signed number without exporting
    any of its local tables. The installation below also uses its trace. *)
Theorem signed G e Wz Rz Wl Rl x Wr Rr y (h:Seed.inputs G e)(bound:derives G(Le(e 14)(e 0)))
 (raw:derives G(model Wz Rz(Succ Wz)))(scope:derives G(sc Wz Rz(e 11)(e 14)))
 (left:Choices.evidence G e false Wl Rl x)(right:Choices.evidence G e true Wr Rr y):
 derives G(Receipt.packet true(it 1120(e 0))(Payment.base e)(it 1536(e 0))(e 6)(e 11)(e 23)x y).
Proof.
 exact(Receiver.at_receiver G true(e 0)(e 1)(e 2)(e 3)(e 4)(it 1280(e 0))(e 5)(it 1536(e 0))(e 6)
  Wz Rz Wl Rl Wr Rr(e 11)(e 12)(e 14)(e 23)(e 19)(e 20)x y (Seed.syntax _ _ h)(Seed.original _ _ h)
  (Seed.destination _ _ h)(Seed.joint _ _ h)(Seed.old_six _ _ h)(Seed.old_raw _ _ h)bound(reflexive _ _)(reflexive _ _)
  raw(Choices.source _ _ _ _ _ _ left)(Choices.source _ _ _ _ _ _ right)(Seed.at_cut _ _ h)scope(Seed.given _ _ h)
  (Choices.change _ _ _ _ _ _ left)(Choices.change _ _ _ _ _ _ right)).
Qed.
Lemma in_bank G e P S D Wz Rz Wl Rl x Wr Rr y (h:Seed.inputs G e)(p:Payment.charges G e)
 (bank:derives G(Frame.setup(params e P S D)))(raw:derives G(model Wz Rz(Succ Wz)))(scope:derives G(sc Wz Rz(e 11)(e 14)))
 (left:Choices.evidence G e false Wl Rl x)(right:Choices.evidence G e true Wr Rr y):derives G(Payment.result e).
Proof.
 pose(b:=params e P S D).
 pose(out:=Actual.from_rows G b true Wz Rz Wl Rl Wr Rr (e 11)(e 12)(e 14)(e 23)(e 19)(e 20)x y
  bank(Seed.given _ _ h)raw(Choices.source _ _ _ _ _ _ left)(Choices.source _ _ _ _ _ _ right)
  (Seed.at_cut _ _ h)scope(reflexive _ _)(Choices.change _ _ _ _ _ _ left)(Choices.change _ _ _ _ _ _ right)).
 eapply(Answer.take G b true(e 11)(e 23)x y _ out);intros J f mv r fit row trace;rewrite Payment.result_ren.
 pose(e':=act f e). pose(b':=act f b). pose(q:=Payment.move G J f e mv p).
 pose(l:=Choices.carry _ _ _ _ _ _ _ _ mv left). pose(a:=Choices.carry _ _ _ _ _ _ _ _ mv right).
 pose proof(mv _ bank)as ready;rewrite Frame.setup_ren in ready.
 eapply Install.put.
 exact(ConversionUse.install J b'(e' 31)(e' 32)(e' 11)(e' 24)(e' 25)(e' 15)(e' 16)(e' 29)(e' 23)(e' 17)(e' 18)
  (e' 30)r(e' 26)(e' 27)(e' 28)(rn f x)(rn f y)ready(Payment.marks _ _ q)(rooms _ e')(Payment.mark_room _ _ q)
  (payload _ e')(Payment.source_size _ _ q)(Payment.with_erased J e' _ _ q(Choices.size _ _ _ _ _ _ l)(Choices.size _ _ _ _ _ _ a))
  (Payment.child_price _ _ q)(Payment.child _ _ q)(Choices.selected _ _ _ _ _ _ l)(Choices.selected _ _ _ _ _ _ a)row trace).
Qed.
Lemma at_scope G e Wz Rz (h:Seed.inputs G e)(p:Payment.charges G e)(bound:derives G(Le(e 14)(e 0)))
 (raw:derives G(model Wz Rz(Succ Wz)))(scope:derives G(sc Wz Rz(e 11)(e 14))):derives G(Payment.result e).
Proof.
 eapply(Choices.both G e _ h);intros J f Wl Rl x Wr Rr y mv l r;rewrite Payment.result_ren.
 pose(a:=act f e). pose(src:=Seed.move G J f e mv h). pose(fee:=Payment.move G J f e mv p).
 pose proof(mv _ raw)as m;rewrite model_rename in m. pose proof(mv _ scope)as sc0;rewrite fact_rename in sc0.
 eapply(Bank.with_bank J(a 0)(a 1)(a 2)(a 3)(a 4)(it 1280(a 0))(a 5)(it 1536(a 0))(a 6)(a 14)_
  (Seed.syntax _ _ src)(Seed.original _ _ src)(Seed.destination _ _ src)(Seed.joint _ _ src)(Seed.old_six _ _ src)
  (Seed.old_raw _ _ src)(mv _ bound)(reflexive _ _)(reflexive _ _)).
 intros I g mg P S D ready;rewrite Payment.result_ren.
 pose(a':=act g a). pose proof(mg _ m)as m';rewrite model_rename in m'. pose proof(mg _ sc0)as sc';rewrite fact_rename in sc'.
 exact(in_bank I a' P S D (rn g(rn f Wz))(rn g(rn f Rz))(rn g Wl)(rn g Rl)(rn g x)(rn g Wr)(rn g Rr)(rn g y)
   (Seed.move J I g a mg src)(Payment.move J I g a mg fee)ready m' sc'
   (Choices.carry _ _ _ _ _ _ _ _ mg l)(Choices.carry _ _ _ _ _ _ _ _ mg r)).
Qed.
Theorem write G e (h:Seed.inputs G e)(p:Payment.charges G e)(bound:derives G(Le(e 14)(e 0))):derives G(Payment.result e).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(RoundFunds.basis(e 0))(Succ(RoundFunds.basis(e 0))))|].
 match goal with |-derives (?F::?I) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);
    pose proof(and_right _ _ _(here I F))as m end.
 unfold shift_term,RoundFunds.basis in m;rewrite ArithmeticTermTowerBounds.iterate_rename in m.
 pose(a:=act S e). pose(v:=Seed.move _ _ _ _ mv h).
 pose(w:=transitive _ _ _ _ (mv _ bound)(ArithmeticTermTowerBounds.increasing 16 _ (a 0))).
 pose(room:=OperandScope.fits _ (a 0)(a 11)(a 14)(Seed.depth_at _ _ 16 v)w).
 pose(scope:=OperandScope.recover _ (a 7)(a 8)(a 9)(a 10)(a 11)(a 13)(a 14)(RoundFunds.basis(a 0))(Var 0)
   (Seed.donor_raw _ _ v)(Seed.donor_six _ _ v)(Seed.operand _ _ v)m room).
 unfold shift_formula;rewrite Payment.result_ren;exact(at_scope _ a _ _ v(Payment.move _ _ _ _ mv p)(mv _ bound)m scope).
Qed.
Print Assumptions signed.
Print Assumptions write.
