(** At an actual lambda return the auxiliary signed-operand book contributes
    no extra pair of prices. This includes requests reached by any shifts and
    registered passes, rather than just requests at the initial occurrence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseAssignments ArithmeticSourceModelWitnesses
 ArithmeticUniformSweepSite ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticRankedRedexCases
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyQuerySpan
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineDemand
 ArithmeticFusedOccurrenceCopySpineReturn ArithmeticDevelopedSignedNeutral ArithmeticDevelopedSourcePolicy ArithmeticLiftedPassRows ArithmeticLiftedPassStorage
 ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyMotive ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedIndexedReturn.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation index:=ArithmeticFusedSelectedQuery.motive.
Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive.
Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.

Section Observer.
Context (X:ArithmeticSelectedStampWitness.settings) (Z:term)
 (P:ArithmeticOffsetSubstitutionSetup.parameters) (w base:nat->term) (Q U D V T oh th:term).
Local Abbreviation policy:=(permit X Z P w base Q U D V T oh th).

Lemma initial G p q n t l i j (allow:derives G(allowed policy p q))(bound:derives G(Le t(rank p)))
 (requested:derives G(key(canon seed)true p n t l i j)):derives G(key(canon(grant index))true p n t l i j).
Proof.
 eapply or_elim;[exact requested|apply or_left,here|].
 match goal with |-derives (?H::?K) _=>pose(both:=here K H)end.
 pose(neg:=imp_elim _ _ _ (and_right _ _ _ both)(eq_reflexivity _ Zero)).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[|exact neg].
 eapply or_elim;[exact(and_left _ _ _ both)|apply or_left,here|].
 apply or_right,and_intro;[apply eq_reflexivity|].
 eapply(ArithmeticDevelopedSignedNeutral.at_site _ X Z P w base Q U D V T oh th p q n t l i j);
 [do 2 apply under;exact allow|eapply and_right;apply here|do 2 apply under;exact bound|apply under;exact neg].
Qed.

Lemma restrict G p q book i j (allow:derives G(allowed policy p q))(closed:derives G(laws(grant index)p book i j)):
 derives G(laws seed p book i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(J:=ArithmeticBoundedQuantifierBlocks.context 7(rank p)G).
 assert(m:ArithmeticSourceModelWitnesses.extends G J f)by(intros A v;exact(ArithmeticBoundedQuantifierBlocks.push 7(rank p)G A v)).
 assert(room:forall h,h<7->derives J(Le(Var h)(rank(ren f p))))by(intros h b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 pose proof(m _ closed)as c;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_ren in c.
 pose(next:=ArithmeticFusedOccurrenceCopyQuerySpan.apply_laws J(grant index)(ren f p)(rn f book)(rn f i)(rn f j)Var room c).
 apply and_intro;[apply imp_intro;eapply imp_elim;[apply under;exact(and_left _ _ _ next)|]|exact(and_right _ _ _ next)].
 eapply(initial _ (ren f p)(ren f q));[apply under;lift m allow ArithmeticUniformSweepSite.allowed_ren|apply under;apply room;lia|apply here].
Qed.

Lemma reachable G p q n t l i j(allow:derives G(allowed policy p q))(s:derives G(span seed p n t l i j)):
 derives G(span(grant index)p n t l i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f B m small closed.
 eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact small|lift m s ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|].
 eapply(restrict J(ren f p)(ren f q));[lift m allow ArithmeticUniformSweepSite.allowed_ren|exact closed].
Qed.

Lemma granted G p q n t l i j(allow:derives G(allowed policy p q))(ask:derives G(key(fixed seed)true p n t l i j)):
 derives G(key(fixed(grant index))true p n t l i j).
Proof.
 eapply or_elim;[exact ask|apply or_left,here|].
 match goal with |-derives (?H::?K) _=>pose(both:=here K H)end.
 apply or_right,and_intro;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter|exact(and_right _ _ _ both)].
 eapply(reachable _ p q);[apply under;exact allow|eapply imp_elim;[exact(and_left _ _ _ (and_left _ _ _ both))|apply eq_reflexivity]].
Qed.

Theorem answers_at G p q n t l u a d g h(allow:derives G(allowed policy p q))
 (pass:derives G(ArithmeticLiftedPassStorage.ready p q))(edge:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (source:derives G(ArithmeticRankedRedexCases.entry(ArithmeticUniformRankedNodes.pars p)d n t l g h))
 (indexed:derives G(answers(fixed index)p n t l u a)):derives G(answers(fixed seed)p n t l u a).
Proof.
 pose(wide:=ArithmeticFusedOccurrenceCopySpineReturn.response G index p q n t l u a d g h pass edge source indexed).
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j m bi bj ask.
 pose proof(m _ wide)as prices;unfold answers in prices;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in prices.
 eapply ArithmeticFusedOccurrenceCopyRequests.use;[exact prices|exact bi|exact bj|].
 eapply(granted J(ren f p)(ren f q));[lift m allow ArithmeticUniformSweepSite.allowed_ren|exact ask].
Qed.
End Observer.
End ArithmeticDevelopedIndexedReturn.
Print Assumptions ArithmeticDevelopedIndexedReturn.answers_at.
