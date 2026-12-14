From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptPassSize Require SourcePhases.
Lemma position start l c r:
 ComparisonQuery.pos(SourcePhases.compare_base start l c)r =
 SourcePhases.comparison(SourcePhases.compare_base start l c)r.
Proof. reflexivity. Qed.
Lemma last start l c:
 ComparisonQuery.pos(SourcePhases.compare_base start l c)(SourcePhases.twice c)=SourcePhases.typing_base start l c.
Proof. reflexivity. Qed.
Print Assumptions last.
