(** Shift a source equality packet at any cutoff. The incoming existential
    models are opened and copied into the same pair used by erasure Shift.
    Only the final raw and signed model codes escape. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require Raising CutPacket.
From ManuscriptUntaggedEquality Require Sites Family StageShare StageModels StageAllocation StagePacket Midpoint TranslatedCut.
From ManuscriptErasureShift Require Carrier.
From ManuscriptSignedShift Require Schedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sites:=Raising.sites_of.
Local Abbreviation moved:=Raising.moved.

Record inputs G (p:nat->term):={
 original:derives G(raw(p 0)(p 1)); tables:derives G(Sites.tables(sites p));
 choose_raw:derives G(Le(Midpoint.fee(p 0))(p 3)); choose_six:derives G(Le(Midpoint.fee(p 0))(p 5));
 site_raw:derives G(Le(p 3)(p 7)); site_six:derives G(Le(p 5)(p 7))
}.
Lemma move_inputs G J f p (m:mv G J f)(I:inputs G p):inputs J(moved f p).
Proof.
 destruct I as [o tbl cw cv w v];constructor.
 - pose proof(m _ o)as A;rewrite model_rename in A;exact A.
 - pose proof(m _ tbl)as A;rewrite Sites.tables_ren in A;unfold Sites.tables in A;rewrite !Raising.sites_moved in A;exact A.
 - pose proof(m _ cw)as A;cbn[rename_formula]in A;rewrite Midpoint.fee_ren in A;exact A.
 - pose proof(m _ cv)as A;cbn[rename_formula]in A;rewrite Midpoint.fee_ren in A;exact A.
 - exact(m _ w).
 - exact(m _ v).
Qed.

Definition frame (p:nat->term) P L R H i:=
 match i with
 |8|10|12=>it 832(p 7)|9=>P|11=>L|13|15=>it 1408(p 7)|14=>R|16=>H|_=>p i end.
Lemma in_tables G p P L R H n k t x s y (z:=p 7)(data:inputs G p)
 (mid:derives G(raw(it 832 z)P))(small:derives G(six(it 832 z)L(it 832 z)P))
 (last:derives G(raw(it 1408 z)R))(big:derives G(six(it 1408 z)H(it 1408 z)R))
 (kn:derives G(Le k n))(st:derives G(row(p 0)(p 1)Scope[n;t]))(ss:derives G(row(p 0)(p 1)Scope[n;s]))
 (tx:derives G(row(p 0)(p 1)Shift[k;t;x]))(sy:derives G(row(p 0)(p 1)Shift[k;s;y]))
 (child:derives G(StagePacket.packet(sites p)z n t s)):
 derives G(Family.family(sites p)(it 1408 z)H(it 1408 z)(Succ n)x y).
Proof.
 pose(q:=frame p P L R H).
 pose(first:=and_left _ _ _ (Carrier.heights G z)).
 pose proof(and_left _ _ _ (Schedule.heights G (it 832 z)))as second.
 rewrite <-ArithmeticTermTowerBounds.iterate_add in second.
 assert(bank:Raising.funding G q).
 { destruct data as [og F cw cv w v];constructor;
   first[exact og|exact F|exact cw|exact cv|exact mid|exact small|exact last|exact big|exact w|exact v|
   exact first|exact second|apply reflexive|exact(transitive _ _ _ _ (TranslatedCut.raw_room G(p 0))cw)]. }
 apply(Raising.from_scopes G q n k t x s y(it 832 z)bank kn st ss tx sy).
 eapply StagePacket.take;[exact child|]. intros J f m a fit state;rewrite Family.family_ren.
 pose proof(m _ mid)as r;rewrite model_rename in r.
 pose proof(m _ small)as h;rewrite TypingViews.model_ren in h.
 pose(grow:=m _ (ArithmeticTermTowerBounds.increasing 832 G z)).
 exact(StageShare.share _ _ _ _ _ _ _ _ _ _ r h
   (transitive _ _ _ _ (fit 0 ltac:(lia))grow)(transitive _ _ _ _ (fit 2 ltac:(lia))grow)state).
Qed.

Lemma store G z : derives G(Le(ArithmeticFiniteSetActions.capacity(Succ(it 1408 z)))(it 1416 z)).
Proof.
 pose(h:=ArithmeticTermTowerBounds.expression_bound(ArithmeticFiniteSetActions.capacity(Succ(Var 0)))
    G(fun _=>it 1408 z)(it 1408 z)(fun _=>reflexive _ _)).
 eapply transitive;[exact h|]. rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Definition conclusion p n x y:=StagePacket.packet(sites p)(it 1416(p 7))(Succ n)x y.
Lemma conclusion_ren p n x y f:rename_formula f(conclusion p n x y)=
 conclusion(moved f p)(rn f n)(rn f x)(rn f y).
Proof. unfold conclusion;rewrite CutPacket.packet_move,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Theorem from_rows G p n k t x s y (data:inputs G p)(kn:derives G(Le k n))
 (st:derives G(row(p 0)(p 1)Scope[n;t]))(ss:derives G(row(p 0)(p 1)Scope[n;s]))
 (tx:derives G(row(p 0)(p 1)Shift[k;t;x]))(sy:derives G(row(p 0)(p 1)Shift[k;s;y]))
 (child:derives G(StagePacket.packet(sites p)(p 7)n t s)):derives G(conclusion p n x y).
Proof.
 eapply(StageAllocation.open_at G(p 7)832 1(fun _=>832));intros I f m P L bank.
 rewrite conclusion_ren. pose(v:=rn f(p 7)).
 eapply(StageAllocation.open_at I v 1408 1(fun _=>1408));intros J g l R H final.
 rewrite conclusion_ren. pose(q:=moved g(moved f p)). pose(z:=q 7).
 pose(mid:=StageModels.raw_model _ _ _ _ _ _ bank);pose(small:=snd(StageModels.members _ _ _ _ _ _ bank 0 ltac:(lia))).
 pose proof(l _ mid)as mr;rewrite model_rename in mr;unfold StageAllocation.widths in mr;rewrite !ArithmeticTermTowerBounds.iterate_rename in mr.
 pose proof(l _ small)as ms;change(derives J(rename_formula g(six(it 832 v)(L 0)(it 832 v)P)))in ms;
   rewrite TypingViews.model_ren,!ArithmeticTermTowerBounds.iterate_rename in ms.
 pose(dst:=StageModels.raw_model _ _ _ _ _ _ final).
 destruct(StageModels.members _ _ _ _ _ _ final 0 ltac:(lia))as [paid big].
 pose(regs:=fun i=>nth i[it 1408 z;R;it 1408 z;H 0]Zero).
 apply(StagePacket.put J _ regs).
 - intros [|[|[|[|j]]]] b;try lia;cbn[regs nth].
   + apply ArithmeticTermTowerBounds.height_monotone;lia.
   + exact(transitive _ _ _ _ (StageModels.raw_bound _ _ _ _ _ _ final)(store J z)).
   + apply ArithmeticTermTowerBounds.height_monotone;lia.
   + exact(transitive _ _ _ _ paid(store J z)).
 - apply and_intro;[exact dst|apply and_intro;[exact big|]].
   pose(push:=fun A (step:derives G A)=>l _ (m _ step)).
   pose proof(push _ st)as a;pose proof(push _ ss)as b;pose proof(push _ tx)as c;pose proof(push _ sy)as d;
     rewrite !fact_rename in a,b,c,d.
   pose proof(push _ child)as lower;rewrite !CutPacket.packet_move in lower.
   exact(in_tables J q (rn g P)(rn g(L 0))R(H 0) _ _ _ _ _ _
     (move_inputs _ _ _ _ l(move_inputs _ _ _ _ m data))mr ms dst big(push _ kn)a b c d lower).
Qed.
Print Assumptions from_rows.
