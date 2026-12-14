(** Closed object-EA form. From the two source models alone, EA chooses a
    common receiving pair and bounds the table numbers and the three rows. *)
From ManuscriptHitFamilies Require Import Transport.
From ManuscriptUntaggedEquality Require StageAllocation StageModels StagePrices.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticTermTowerBounds
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation joint V H W R := (TypingProgram.model V R(Succ W)H).

Definition storage z:=it 4234 z.
Definition contents z n T Y P K:=And(md(Bank.raw_width z)P)
 (And(joint(Bank.width z)K(Bank.raw_width z)P)(Rows.result(Bank.width z)(Bank.width z)K n T Y)).
Definition matrix (a:env):=contents(a 2)(a 3)(a 4)(a 5)(a 0)(a 1).
Definition result z n T Y:=locals 2 (storage z)(matrix Var)[z;n;T;Y](fun _=>Zero).
Lemma contents_sub z n T Y P K f:subst_formula f(contents z n T Y P K)=
 contents(st f z)(st f n)(st f T)(st f Y)(st f P)(st f K).
Proof.
 unfold contents,TypingProgram.model;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,
 ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst.
 unfold Rows.result;rewrite locals_sub;cbn [map subst_term];unfold Bank.raw_width,Bank.width;rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma bounds G z t(b:derives G(Le t(Bank.width z))):derives G(Le(Supply.price t)(storage z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Supply.price(Var 0))G(fun _=>t)(Bank.width z)(fun _=>b))as h.
 eapply transitive;[exact h|];apply StagePrices.advance;vm_compute;lia.
Qed.
Lemma put G z n T Y P K(r:derives G(Le P(storage z)))(s:derives G(Le K(storage z)))
 (rows:derives G(contents z n T Y P K)):derives G(result z n T Y).
Proof.
 apply(introduce G 2 _ (matrix Var) [z;n;T;Y] (fun _=>Zero)(fields[P;K](fun _=>Zero))).
 - intros [|[|i]] bound;cbn [fields];try lia;assumption.
 - unfold RoundLogic.call,matrix;rewrite contents_sub;exact rows.
Qed.
Lemma result_ren z n T Y f:rename_formula f(result z n T Y)=result(rn f z)(rn f n)(rn f T)(rn f Y).
Proof. unfold result;rewrite locals_ren;unfold storage;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Theorem construct G V H W R n u B T w' b v D Y w d
 (raw:derives G(md W R))(six:derives G(joint V H W R))
 (left:derives G(Cuts.side V H W R n u B T w' b))(right:derives G(Cuts.side V H W R n v D Y w d))
 (body:Edges.edge G V H(Succ n)b d)(arg:Edges.edge G V H n w' w):derives G(result(Add V W)n T Y).
Proof.
 eapply(StageAllocation.open_at G (Add V W) 2560 4 Bank.levels);intros J f m P K tables;rewrite result_ren.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ raw)as o;rewrite model_rename in o;pose proof(m _ six)as h;rewrite model_ren in h.
 pose(z:=rn f(Add V W)).
 pose(out:=Bank.compare _ z _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)
  (ArithmeticDigitBounds.extend_left _ _ _)o h tables _ _ _ _ _ _ _ _ _ _ _ l r
  (Edges.move _ _ _ _ _ _ _ _ m body)(Edges.move _ _ _ _ _ _ _ _ m arg)).
 destruct(StageModels.members _ _ _ _ _ _ tables 3 ltac:(lia))as [fee six3].
 apply(put _ z _ _ _ P(K 3)).
 - eapply transitive;[exact(StageModels.raw_bound _ _ _ _ _ _ tables)|];apply bounds,ArithmeticTermTowerBounds.height_monotone;lia.
 - eapply transitive;[exact fee|];apply bounds,reflexive.
 - exact(and_intro _ _ _ (StageModels.raw_model _ _ _ _ _ _ tables)(and_intro _ _ _ six3 out)).
Qed.

(** Registers 0–3 are V,H,W,R, register 4 is depth. Each side
    contributes its full operand, family, result and their two erasures.
    Registers 15 and 16 are the original signed family and operand proofs. *)
Definition inference(a:env):=
 let V:=a 0 in let H:=a 1 in let W:=a 2 in let R:=a 3 in let n:=a 4 in
 Imp(And(md W R)(And(joint V H W R)
 (And(Cuts.side V H W R n(a 5)(a 6)(a 7)(a 8)(a 9))
 (And(Cuts.side V H W R n(a 10)(a 11)(a 12)(a 13)(a 14))
 (And(SignedRows.row V H(Succ n)(a 15)(a 9)(a 14))(SignedRows.row V H n(a 16)(a 8)(a 13)))))))
 (result(Add V W)n(a 7)(a 12)).
Definition sentence:=ArithmeticQuantifierBlocks.alls 17(inference Var).
Theorem universal:derives [] sentence.
Proof.
 do 17 apply all_intro;apply imp_intro.
 match goal with |-derives (?A::?C)_=>pose(p:=here C A)end.
 pose(p1:=and_right _ _ _ p);pose(p2:=and_right _ _ _ p1);pose(p3:=and_right _ _ _ p2);pose(p4:=and_right _ _ _ p3).
 eapply construct;[exact(and_left _ _ _ p)|exact(and_left _ _ _ p1)|exact(and_left _ _ _ p2)|exact(and_left _ _ _ p3)|
 eapply Edges.written;exact(and_left _ _ _ p4)|eapply Edges.written;exact(and_right _ _ _ p4)].
Qed.
Print Assumptions construct.
Print Assumptions universal.
