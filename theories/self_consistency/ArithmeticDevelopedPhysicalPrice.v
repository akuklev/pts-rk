(** A physical price may stay due across any number of neutral passes. The
    two transition laws suffice to preserve every old answer at a sweep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniformSweepActions
 ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySpineImage
 ArithmeticRankedCompactRows ArithmeticUniformSweepSite ArithmeticRankedRedexProgram ArithmeticUniformRankedNodes ArithmeticUniformSweepProvenance
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedFilteredDeadline ArithmeticUniformSweepBetaSource ArithmeticDevelopedRegisteredPrices
 ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedObservedNode ArithmeticLiftedPassInvariant ArithmeticCheckerFacts
 ArithmeticFusedPathClosure ArithmeticDevelopedPathInvariant ArithmeticSourceModelWitnesses ArithmeticDevelopedQueryInclusion ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation motive:=ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation table:=ArithmeticFusedOccurrenceCopySpineImage.book.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation offset:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass. Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Record credit (Q:motive):=Credit {
  debt : (nat->term)->term->term->term->formula;
  debt_bounded : forall p x i j,bounded(debt p x i j);
  debt_ext : forall p q x i j,(forall k,p k=q k)->debt p x i j=debt q x i j;
  debt_ren : forall p x i j f,rename_formula f(debt p x i j)=debt(ren f p)(rn f x)(rn f i)(rn f j);
  debt_sub : forall p x i j f,subst_formula f(debt p x i j)=debt(sub f p)(st f x)(st f i)(st f j);
  offset_debt : forall G p i j s,room G p s->derives G(ArithmeticDevelopedQueryPath.shift p s)->
    derives G(debt p(vertex(s 0)(s 1)(s 2))i j)->derives G(debt p(vertex(s 3)(s 4)(s 2))i j);
  pass_debt : forall G p i j s,room G p s->derives G(pass p s)->
    derives G(debt p(vertex(s 0)(s 1)(s 2))i j)->
    derives G(Or(key(fixed Q)true p(s 0)(s 4)(s 5)i j)(And(Not(head(s 4)))(debt p(vertex(s 0)(s 4)(s 5))i j)))
}.
Section Prices.
Variable Q:motive.
Variable C:credit Q.
Local Abbreviation due:=(debt Q C).
Local Abbreviation due_bounded:=(debt_bounded Q C).
Local Abbreviation due_ext:=(debt_ext Q C).
Local Abbreviation due_ren:=(debt_ren Q C).
Local Abbreviation due_sub:=(debt_sub Q C).
Local Abbreviation offset_due:=(offset_debt Q C).
Local Abbreviation pass_due:=(pass_debt Q C).
Definition query p d n t l i j:=Or(test Q p d n t l i j)(And(Eq d Zero)(due p(vertex n t l)i j)).
Definition extended:=ArithmeticRankedOccurrenceInduction.Motive(query)
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_and;[apply bounded_eq|apply due_bounded]]))
 (fun p q d n t l i j eq=>ltac:(unfold query;rewrite(ArithmeticRankedOccurrenceInduction.test_ext Q p q _ _ _ _ _ _ eq),(due_ext p q _ _ _ eq);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn[rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,due_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn[subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,due_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Lemma included:ArithmeticDevelopedQueryInclusion.included Q(extended).
Proof. intros G p n t l i j h;apply or_left;exact h. Qed.
Theorem offer G p n t l i j (rs:bounds G p n t l)(neutral:derives G(Not(head t)))(paid:derives G(due p(vertex n t l)i j)):
 derives G(key(fixed(extended))true p n t l i j).
Proof. destruct rs as [[bn bt] bl];apply ArithmeticFusedOccurrenceCopyShiftQuery.source;[exact bn|exact bt|exact bl|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_right,and_intro;[apply eq_reflexivity|exact paid]|exact neutral]. Qed.

Local Definition covered p (_:term)n t l i j:=Or(span Q p n t l i j)(due p(vertex n t l)i j).
Local Definition image:=ArithmeticRankedOccurrenceInduction.Motive(covered)
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply ArithmeticFusedOccurrenceCopyQuerySpan.span_bounded|apply due_bounded]))
 (fun p q d n t l i j eq=>ltac:(unfold covered;rewrite(ArithmeticFusedOccurrenceCopyQuerySpan.span_ext Q p q _ _ _ _ _ eq),(due_ext p q _ _ _ eq);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold covered;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren,due_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold covered;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_sub,due_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Local Lemma seed G p n t l i j (rs:bounds G p n t l)(h:derives G(key(canon(extended))true p n t l i j)):
 derives G(covered p Zero n t l i j).
Proof.
 destruct rs as [[bn bt] bl];eapply or_elim;[exact h|apply or_left|].
 - apply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[apply under;exact bn|apply under;exact bt|apply under;exact bl|apply or_left,here].
 - match goal with |-derives (?F::_) _=>pose(old:=here G F)end.
   eapply or_elim;[exact(and_left _ _ _ old)|apply or_left|apply or_right;eapply and_right;apply here].
   apply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[do 2 apply under;exact bn|do 2 apply under;exact bt|do 2 apply under;exact bl|].
   apply or_right,and_intro;[apply here|apply under;exact(and_right _ _ _ old)].
Qed.
Local Lemma advance G p s i j bit (rs:room G p s)(edge:derives G(ArithmeticDevelopedPathInvariant.motion p s bit))
 (prev:derives G(covered p Zero(s 0)(s 1)(s 2)i j)):
 derives G(covered p Zero(ArithmeticDevelopedPathInvariant.depth s bit)(s 4)(ArithmeticDevelopedPathInvariant.label s bit)i j).
Proof.
 destruct bit; eapply or_elim;[exact prev|apply or_left|apply or_right|exact prev|apply or_left|].
 - eapply ArithmeticFusedOccurrenceCopyQuerySpan.step;[intros k h;apply under;exact(rs k h)|apply under;exact(and_left _ _ _ edge)|
   apply under;exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))|apply under;exact(and_left _ _ _ (and_right _ _ _ edge))|
   apply under;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))|apply here].
 - eapply offset_due;[intros k h;apply under;exact(rs k h)|apply under;exact edge|apply here].
 - eapply ArithmeticFusedOccurrenceCopyQuerySpan.pass;[intros k h;apply under;exact(rs k h)|apply under;exact(and_left _ _ _ edge)|apply under;exact(and_right _ _ _ edge)|apply here].
 - match goal with |-derives (?F::_) _=>pose(d0:=here G F)end.
   pose(choice:=pass_due _ p i j s ltac:(intros k h;apply under;exact(rs k h))(under _ _ _ edge)d0).
   eapply or_elim;[exact choice|apply or_left|apply or_right;eapply and_right;apply here].
   eapply ArithmeticFusedOccurrenceCopyShiftQuery.extract;[do 2 apply under;apply rs;lia|do 2 apply under;apply rs;lia|do 2 apply under;apply rs;lia|apply here].
Qed.
Local Lemma laws G p i j Z (book:derives G(table(image)p i j Z)):
 derives G(ArithmeticFusedOccurrenceCopyQuerySpan.laws(extended)p Z i j).
Proof.
 assert(flow:ArithmeticDevelopedPathInvariant.advances G(image)p i j)by(intros J f s bit m rs edge prev;exact(advance J (ren f p)s(rn f i)(rn f j)bit rs edge prev)).
 pose(cl:=ArithmeticDevelopedPathInvariant.closed G(image)p i j Z book flow).
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(J:=context 7(rank p)G).
 assert(m:mv G J f)by(intros F h;apply push;exact h).
 assert(rs:room J(ren f p)Var)by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 apply and_intro.
 - apply imp_intro;eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (image)(ren f p)(rn f i)(rn f j)(rn f Z)(Var 0)(Var 1)(Var 2));
   [apply under;pose proof(m _ book)as h;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in h;exact h|
    apply under;apply rs;lia|apply under;apply rs;lia|apply under;apply rs;lia|].
   eapply seed;[repeat split;apply under;apply rs;lia|apply here].
 - apply(ArithmeticDevelopedQueryPath.at_set J(ren f p)(rn f Z)Var rs);pose proof(m _ cl)as h;rewrite ArithmeticDevelopedQueryPath.closed_ren in h;exact h.
Qed.
Theorem split_span G p n t l i j (rs:bounds G p n t l)(ask:derives G(span(extended)p n t l i j)):
 derives G(Or(span Q p n t l i j)(due p(vertex n t l)i j)).
Proof.
 destruct rs as [[bn bt] bl];eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G(image)p i j);intros J f Z more size book.
 cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren,due_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(ArithmeticFusedOccurrenceCopySpineImage.read J(image)(ren f p)(rn f i)(rn f j)Z(rn f n)(rn f t)(rn f l));[exact book|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bn)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bt)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bl)|].
 eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact size|pose proof(more _ ask)as h;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren in h;exact h|exact(laws _ _ _ _ _ book)].
Qed.
Theorem classify G p n t l i j (rs:bounds G p n t l)(ask:derives G(key(fixed(extended))true p n t l i j)):
 derives G(Or(key(fixed Q)true p n t l i j)(And(Not(head t))(due p(vertex n t l)i j))).
Proof.
 eapply or_elim;[exact ask|apply or_left,or_left,here|].
 match goal with |-derives (?F::_) _=>pose(old:=here G F)end.
 pose(sp:=imp_elim _ _ _ (and_left _ _ _ (and_left _ _ _ old))(eq_reflexivity _ Zero)).
 pose(neg:=imp_elim _ _ _ (and_right _ _ _ old)(eq_reflexivity _ Zero)).
 destruct rs as [[bn bt] bl];eapply or_elim;[eapply(split_span _ p n t l i j);[repeat split;apply under;assumption|exact sp]|apply or_left|apply or_right,and_intro;[apply under;exact neg|apply here]].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter,here|apply under;exact neg].
Qed.
Theorem split_key G p n t l i j (rs:bounds G p n t l)(ask:derives G(key(fixed(extended))true p n t l i j)):
 derives G(Or(key(fixed Q)true p n t l i j)(due p(vertex n t l)i j)).
Proof. eapply or_elim;[exact(classify _ _ _ _ _ _ _ rs ask)|apply or_left,here|apply or_right;eapply and_right;apply here]. Qed.
(** Every answer already earned at the current physical edge also settles
    the extended requests. The extra case reads the actual output mark. *)
Theorem answer G p (s:nat->term) (rs:room G p s)(edge:derives G(pass p s))
 (old:derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed Q)p(s 0)(s 1)(s 2)(s 4)(s 5))):
 derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed(extended))p(s 0)(s 1)(s 2)(s 4)(s 5)).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j m bi bj ask.
 assert(rs1:room J(ren f p)(ren f s))by(intros k hk;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ (rs k hk))).
 assert(small:bounds J(ren f p)(rn f(s 0))(rn f(s 1))(rn f(s 2)))by(repeat split;first[exact(rs1 0 ltac:(lia))|exact(rs1 1 ltac:(lia))|exact(rs1 2 ltac:(lia))]).
 eapply or_elim;[exact(split_key _ _ _ _ _ i j small ask)| |].
 - eapply (ArithmeticFusedOccurrenceCopyRequests.use _ (fixed Q) true);[apply under;pose proof(m _ old)as h;
   unfold ArithmeticFusedOccurrenceCopyMotive.answers in h;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in h;exact h|apply under;exact bi|apply under;exact bj|apply here].
 - match goal with |-derives (?F::_) _=>pose(d0:=here J F)end.
   pose proof(m _ edge)as e;rewrite ArithmeticDevelopedQueryPath.pass_ren in e.
   pose(choice:=pass_due _ (ren f p)i j(ren f s)ltac:(intros k h;apply under;exact(rs1 k h))(under _ _ _ e)d0).
   apply imp_intro;eapply or_elim;[apply under;exact choice|eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda;[apply here|apply under,here]|].
   apply false_elim;eapply imp_elim;[eapply and_left;apply here|apply under,here].
Qed.
(** Use the new operator requests at the production beta constructor. Only
    the earlier family of answers is needed at the source application. *)
Theorem rules P (sites:ArithmeticDevelopedFilteredDeadline.sites_with(extended)Q P):
 ArithmeticUniformSweepProvenance.rules(ArithmeticFusedOccurrenceCopyPolicy.observed
    (fixed(ArithmeticDevelopedFilteredDeadline.grant(extended)))P).
Proof.
 apply ArithmeticDevelopedFilteredDeadline.assemble;intros G p q d old s r L cert a h allow site edges call frame cp post.
 destruct(sites G p q d old s r L cert a h allow site edges call frame cp post)as [operators replies];split;[exact operators|].
 pose(physical:=ArithmeticDevelopedRegisteredPrices.registered G (ArithmeticDevelopedFilteredDeadline.grant(extended))p q d old s r L cert a h site edges call frame cp post).
 pose(input:=and_left _ _ _ (ArithmeticUniformSweepSite.parent site));pose(output:=and_left _ _ _ (and_left _ _ _ post)).
 pose(fields:=fun k=>ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)_ _ _ _ _ _ k input).
 pose(ends:=fun k=>ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)_ _ _ _ _ _ k output).
 pose(v:=fun k=>nth k[s 1;ArithmeticUniformSweepBetaSource.app s;ArithmeticUniformSweepBetaSource.label s;s 1;r 9;a](s 1)).
 eapply(answer G p v);[|apply and_intro;[exact physical|eapply ArithmeticDevelopedObservedNode.at_entry;exact output]|exact replies].
 intros k hk;do 7(destruct k as[|k];[first[exact(fields 1)|exact(fields 2)|exact(fields 3)|exact(ends 2)|exact(ends 3)]|]);lia.
Qed.
End Prices.
(** Compose two independently justified credits. An intermediate paid key may
    settle immediately or resume the first credit at its actual neutral output. *)
Definition joined Q (C:credit Q)(D:credit(extended Q C)):credit Q.
Proof.
 refine(Credit Q (fun p x i j=>Or(debt Q C p x i j)(debt _ D p x i j)) _ _ _ _ _ _).
 - intros;apply bounded_or;apply debt_bounded.
 - intros p q x i j eq;rewrite !(debt_ext _ _ p q _ _ _ eq);reflexivity.
 - intros;cbn[rename_formula];rewrite !debt_ren;reflexivity.
 - intros;cbn[subst_formula];rewrite !debt_sub;reflexivity.
 - intros G p i j s rs e prior;eapply or_elim;[exact prior|apply or_left|apply or_right].
   all:eapply offset_debt;[intros k b;apply under;exact(rs k b)|apply under;exact e|apply here].
 - intros G p i j s rs e prior;eapply or_elim;[exact prior| |].
   + match goal with |-derives (?F::_) _=>pose(d:=here G F)end.
     eapply or_elim;[exact(pass_debt Q C _ p i j s ltac:(intros k b;apply under;exact(rs k b))(under _ _ _ e)d)|apply or_left,here|].
     apply or_right,and_intro;[eapply and_left;apply here|apply or_left;eapply and_right;apply here].
   + match goal with |-derives (?F::_) _=>pose(d:=here G F)end.
     eapply or_elim;[exact(pass_debt _ D _ p i j s ltac:(intros k b;apply under;exact(rs k b))(under _ _ _ e)d)| |].
     * eapply or_elim;[eapply(classify Q C _ p (s 0)(s 4)(s 5)i j);[repeat split;do 2 apply under;first[exact(rs 0 ltac:(lia))|exact(rs 4 ltac:(lia))|exact(rs 5 ltac:(lia))]|apply here]|apply or_left,here|].
       apply or_right,and_intro;[eapply and_left;apply here|apply or_left;eapply and_right;apply here].
     * apply or_right,and_intro;[eapply and_left;apply here|apply or_right;eapply and_right;apply here].
Defined.
End ArithmeticDevelopedPhysicalPrice.
Print Assumptions ArithmeticDevelopedPhysicalPrice.classify.
Print Assumptions ArithmeticDevelopedPhysicalPrice.rules.
Print Assumptions ArithmeticDevelopedPhysicalPrice.joined.
