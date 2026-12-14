(** Recover the funded source tower and the previous operand clock from
    the actual arithmetic extension in a physical constructor. The sweep's
    observer and the independently bought source tables agree on the two
    coordinates used by the ordinary history. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticDevelopedSourceClock ArithmeticDevelopedHistoryClock ArithmeticDevelopedHistoryMonitor ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticTermTowerBounds
 ArithmeticTypedSourceParallelContractum ArithmeticSourcePremiseInduction ArithmeticHereditaryNormalSetup.
Module ArithmeticDevelopedPhysicalSourceClock.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation fs:=(nat->term).
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line. Local Abbreviation book:=ArithmeticDevelopedSourceClock.account.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation rm:=rename_parameters. Local Abbreviation rn:=rename_term.
Record budget G A p d v Q:=Budget{
 tower:fs; stage:ArithmeticSourceLocations.location; length:term; tables:fs;
 window:win G tower stage length v; source_bound:derives G(Le(normal_bound Q)(src stage));
 available:derives G(Le(Succ d)length); supplied:derives G(ready(dst v)tables);
 smaller:derives G(line A p(runs(dst v))(tables 4)d) }.
Arguments Budget {G A p d v Q}.
Lemma later G A p d v Q J f (more:ArithmeticSourceModelWitnesses.extends G J f)(b:budget G A p d v Q):
 budget J A(ArithmeticParallelPassObservation.ren f p)(rn f d)(rn f v)(rm f Q).
Proof.
 destruct b as [e mid len pass0 w0 bound time tab small].
 refine(Budget _ _ _ (act f pass0)(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w0)_ (more _ time)_ _).
 - pose proof(more _ bound)as z;cbn[rename_formula]in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - pose proof(more _ tab)as z;rewrite ArithmeticParallelPassBounds.ready_rename in z;unfold dst in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
 - pose proof(more _ small)as z;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in z;unfold dst in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
Qed.
Arguments later {G A p d v Q J f} _ _.
Theorem at_constructor Root A X Z P w K Y addr D n k arg original limit tower0 stage0 v0 pass
 (M:=mon A X Z P w K Y addr D n k arg)(observer:=sh(dst v0)pass)
 (fund:win Root tower0 stage0 limit v0)(tab:derives Root(ready(dst v0)pass))
 G p q d (account:book Root M original observer limit G p q d)
 (f:=ArithmeticDevelopedSourceClock.index _ _ _ _ _ _ _ _ _ account):
 budget G A p d(rn f v0)(rm f(ArithmeticSourceLocations.at_model stage0)).
Proof.
 unfold f;destruct account as [j more same slots time paid];cbn[ArithmeticDevelopedSourceClock.index].
 pose(win1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more fund).
 refine(Budget _ _ _ (act j pass)win1 _ time _ _).
 - rewrite ArithmeticSourceLocations.at_model_rename;exact(ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ win1).
 - pose proof(more _ tab)as h;rewrite ArithmeticParallelPassBounds.ready_rename in h;unfold dst in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(ArithmeticDevelopedHistoryMonitor.preceding (A:=A)(X:=X)(Z:=Z)(P:=P)(w:=w)(K:=K)(Y:=Y)(addr:=addr)(D:=D)(n:=n)(k:=k)(arg:=arg) _ _ _ _ _ paid)as h.
   rewrite (slots 0),(slots 5)in h by repeat constructor.
   change (derives G(line A p(rn j(runs(dst v0)))(rn j(pass 4))d))in h.
   rewrite ArithmeticParallelPassBounds.runs_rename in h;unfold dst in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
Qed.
End ArithmeticDevelopedPhysicalSourceClock.
Print Assumptions ArithmeticDevelopedPhysicalSourceClock.at_constructor.
