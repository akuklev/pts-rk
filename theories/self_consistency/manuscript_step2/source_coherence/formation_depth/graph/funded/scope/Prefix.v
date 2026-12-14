(** In an offset traversal the lifted replacement lives at the stored cut
    prefix. Its tape, depth code and operand are w6, w10 and w12. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board Tip.
From ManuscriptCutTip Require Endpoint Scoped Step.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutBranches CutCodomain.
From ManuscriptArithmeticPass Require PassFunding Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticShiftEnvelopes ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row e op xs:=(fact(e 2)(Succ(e 1))op xs).
Definition registers(w:env):env:=fun i=>nth i[w 8;w 9;w 10;w 11;w 12;w 7]Zero.
Theorem borrowed G e w tape seed base Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (trace:derives G(CutFrames.traces false e w tape seed))
 (number:derives G(row e Natural[e 12;base]))(scope:derives G(row e Scope[base;e 16]))
 (reserve:derives G(Le(Board.price(e 1))(e 7)))
 (use:forall J f,mv G J f->forall R,derives J(raw(Scoped.width(rn f(e 1)))R)->
  derives J(Endpoint.result(mapped(rn f)e)R(rn f(w 7))(rn f(w 10))(rn f(w 12)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(history:=and_right _ _ _ trace);pose(v:=registers w).
 assert(cut:derives G(CutFrames.traces true e v(w 6)(CutCodomain.context e))).
 { exact(and_intro _ _ _ (eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ history))). }
 pose(length:=and_left _ _ _ history);pose(fees:=and_left _ _ _ setup).
 pose(orig:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _ fees).
 pose(word:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fees))).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))word).
 pose(room:=transitive _ _ _ _ (snd(Board.prices G(e 1)))(transitive _ _ _ _ reserve bq)).
 eapply(PassFunding.open_original G(Scoped.width(e 1)));intros J f m R r _.
 rewrite Scoped.width_ren in r;apply(use J f m R r).
 pose proof(m _ cut)as tr;rewrite Tip.trace_ren in tr.
 pose proof(m _ geo)as gm;rewrite Tip.geometry_ren in gm.
 assert(src:derives G(raw(e 1)(e 2)))by exact orig.
 assert(recv:derives G(raw(e 5)(e 6)))by exact dst.
 pose proof(m _ src)as raw0;pose proof(m _ recv)as raw1;rewrite model_rename in raw0,raw1.
 pose proof(m _ number)as num;rewrite fact_rename in num.
 pose proof(m _ scope)as op;rewrite fact_rename in op.
 assert(shift:derives J(Le(ArithmeticShiftEnvelopes.limit(Scoped.width(rn f(e 1))))(rn f(e 5)))).
 { rewrite <-Scoped.width_ren,<-ArithmeticShiftEnvelopes.limit_rename;exact(m _ room). }
 assert(keep:derives J(Le(CutSpine.word(mapped(rn f)e))(rn f(e 5)))).
 { unfold CutSpine.word,Workspace.price,mapped;rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact(m _ word). }
 eapply(Endpoint.from_frame J true(mapped(rn f)e)(mapped(rn f)v) R(rn f(w 6))(rn f(CutCodomain.context e))(rn f base)).
 - exact(and_intro _ _ _ raw1(and_intro _ _ _ r(and_intro _ _ _ shift keep))).
 - exact gm.
 - exact raw0.
 - exact num.
 - exact op.
 - exact(m _ length).
 - exact tr.
Qed.
Print Assumptions borrowed.
