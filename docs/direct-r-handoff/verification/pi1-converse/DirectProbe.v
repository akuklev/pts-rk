From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From DirectWindow Require Import Specialize Ground Window Ports Replay.
From DirectCutReading Require Counterlabel.
Import ListNotations.
Theorem raw_names (em:forall P:Prop,P \/ ~P):
 (exists t,@typ nat RankSorts 0 ε t(K(Counterlabel.title Counterlabel.negative)Counterlabel.wire0)) /\
 ~writable(Counterlabel.title Counterlabel.negative)Counterlabel.wire0 /\
 ~inhabited(A.derives [] (S.relativize D.domain Counterlabel.negative)).
Proof.
 split;[destruct(Counterlabel.raw_term Counterlabel.negative)as [t h];now exists t|].
 split;[apply Counterlabel.rejected_ledger|apply Counterlabel.raw_counterexample];assumption.
Qed.
Print Assumptions raw_names.
