(** Subject readback at a converted hit. The cut may live in a different
    original model from both child paths. The destination tables are supplied
    by the caller so the subject and the typed result can meet there. *)
From ManuscriptHitSubject Require Window Join Children.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Rows.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptPassPreservation Require Firing.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac original m h := let row:=fresh "raw" in pose proof(m _ h)as row;rewrite model_rename in row;exact row.
Local Ltac typing m h := let row:=fresh "six" in pose proof(m _ h)as row;rewrite model_ren in row;exact row.
Local Ltac bound m h := let q:=fresh "fee" in pose proof(m _ h)as q;cbn [rename_formula]in q;
 unfold Window.width,Window.raw_width in q;rewrite ?ArithmeticTermTowerBounds.iterate_rename in q;exact q.
Local Ltac path_at m h := let q:=fresh "child" in pose proof(m _ h)as q;rewrite Edge.path_ren in q;
 rewrite ?ArithmeticBinaryConstructors.binary_rename in q;exact q.

Lemma copy G W R V H U P D K n s t (old:derives G(md W R))(joint:derives G(six V H W R))
 (dst:derives G(md U P))(next:derives G(six D K U P))(wu:le G W U)(vd:le G V D)
 (child:derives G(Edge.path V H n s t)): derives G(Edge.path D K n s t).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ child);intros J j m l r e left right signed;rewrite Edge.path_ren.
 assert(store:forall op xs,derives J(fact(rn j H)(Succ(rn j V))op xs)->derives J(fact(rn j K)(Succ(rn j D))op xs)).
 { intros op xs h;eapply AgreementRebase.store;[original m old|original m dst|exact(m _ wu)|typing m joint|typing m next|exact(m _ vd)|exact h]. }
 exact(Edge.put J _ _ _ _ _ l r e(store _ _ left)(store _ _ right)(store _ _ signed)).
Qed.
Lemma endpoint G V H n f F a b (eqn:derives G(Eq F(lam a b)))(child:derives G(Edge.path V H n f F)):
 derives G(Edge.path V H n f(lam a b)).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ child);intros J j m l r e left right signed;rewrite Edge.path_ren.
 exact(Edge.put J _ _ _ _ _ l r e left(transport_input J _ _ _ _ _ _ _(eq_reflexivity _ _)(m _ eqn)right)signed).
Qed.
Theorem from_cut G z W R V H U P D K n f u a b v x
 (old:derives G(md W R))(joint:derives G(six V H W R))(dst:derives G(md U P))(next:derives G(six D K U P))
 (w:le G W z)(s:le G V z)(raw_fee:le G(Window.raw_width z)U)(six_fee:le G(Window.width z)D)
 (cut:derives G(sub W R Zero v b x))(op:derives G(Edge.path V H n f(lam a b)))(arg:derives G(Edge.path V H n u v)):
 derives G(Edge.path D K n(ap f u)x).
Proof.
 eapply(StageAllocation.open_at G z 2112 3 Window.levels);intros J j m A L group;rewrite Edge.path_ren,ArithmeticBinaryConstructors.binary_rename.
 assert(frame:Window.frame J(rn j z)(rn j V)(rn j H)(rn j W)(rn j R)A L).
 { constructor;[exact(m _ s)|exact(m _ w)|original m old|typing m joint|exact group]. }
 pose(combine:=Children.from_children _ _ _ _ _ _ _ _ frame(rn j n)(rn j f)(rn j u)(rn j x)(rn j v)(rn j a)(rn j b)).
 eapply(copy J (Window.raw_width(rn j z))A(Window.width(rn j z))(L 2));[exact(Window.raw_model _ _ _ _ _ _ _ _ frame)|
 exact(Window.member _ _ _ _ _ _ _ _ frame 2 ltac:(lia))|original m dst|typing m next|bound m raw_fee|bound m six_fee|].
 apply combine;[path_at m op|path_at m arg|Join.carried m cut].
Qed.
Theorem from_hit G z W R V H Wg Pg U P D K n f u F a b v x
 (old:derives G(md W R))(joint:derives G(six V H W R))(generated:derives G(md Wg Pg))
 (dst:derives G(md U P))(next:derives G(six D K U P))
 (w:le G W z)(s:le G V z)(g:le G Wg z)(raw_fee:le G(Window.raw_width z)U)(six_fee:le G(Window.width z)D)
 (head:derives G(Eq F(lam a b)))(cut:derives G(sub Wg Pg Zero v b x))
 (op:derives G(Edge.path V H n f F))(arg:derives G(Edge.path V H n u v)):
 derives G(Edge.path D K n(ap f u)x).
Proof.
 pose(fn:=endpoint _ _ _ _ _ _ _ _ head op).
 eapply(StageAllocation.open_at G z 0 1 (fun _=>0));intros J j m B L group;rewrite Edge.path_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(raw:=StageModels.raw_model _ _ _ _ _ _ group).
 pose(ts:=snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 assert(rebase:forall n t t',derives G(Edge.path V H n t t')->
   derives J(Edge.path(rn j z)(L 0)(rn j n)(rn j t)(rn j t'))).
 { intros k t t' child;eapply copy;[original m old|typing m joint|exact raw|exact ts|exact(m _ w)|exact(m _ s)|path_at m child]. }
 eapply(from_cut J(rn j z)(rn j z)B(rn j z)(L 0)(rn j U)(rn j P)(rn j D)(rn j K)
  (rn j n)(rn j f)(rn j u)(rn j a)(rn j b)(rn j v)(rn j x));
 [exact raw|exact ts|original m dst|typing m next|apply reflexive|apply reflexive|bound m raw_fee|bound m six_fee| | |exact(rebase _ _ _ arg)].
 - eapply ArithmeticModelCarrier.original_fact;[exact(m _ g)|original m generated|exact raw|Join.carried m cut].
 - pose proof(rebase _ _ _ fn)as call;rewrite ArithmeticBinaryConstructors.binary_rename in call;exact call.
Qed.
Theorem from_link G z W R V H Wg Pg S T U P D K n d f u a b tag marks v vl x y
 (old:derives G(md W R))(joint:derives G(six V H W R))(generated:derives G(md Wg Pg))
 (pass:derives G(DegreeProgram.table S Wg Pg T))(dst:derives G(md U P))(next:derives G(six D K U P))
 (w:le G W z)(s:le G V z)(g:le G Wg z)(raw_fee:le G(Window.raw_width z)U)(six_fee:le G(Window.width z)D)
 (hit:derives G(DegreeProgram.link S T d(lam a b)(lam tag marks)v vl x y(Succ Zero)))
 (op:derives G(Edge.path V H n f(lam a b)))(arg:derives G(Edge.path V H n u v)):
 derives G(Edge.path D K n(ap f u)x).
Proof.
 pose(physical:=Firing.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass hit).
 exact(from_hit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old joint generated dst next w s g raw_fee six_fee
  (eq_reflexivity _ _)(and_left _ _ _ physical)op arg).
Qed.
Print Assumptions from_cut.
Print Assumptions from_hit.
Print Assumptions from_link.
