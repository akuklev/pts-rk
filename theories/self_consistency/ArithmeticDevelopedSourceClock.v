(** Keep the original source context and its paid deadline available at
    every physical constructor. The table indices and the preceding
    all-history induction hypothesis refer to that same constructor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepInduction
 ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepSite ArithmeticUniformSweep ArithmeticDevelopedHistoryClock ArithmeticDevelopedClockedSweep ArithmeticDevelopedLocalCall ArithmeticDevelopedLocalSweep.
Module ArithmeticDevelopedSourceClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term).
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line. Local Abbreviation conf:=ArithmeticUniformSweepInduction.config.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed. Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Section Root.
Context (Root:list formula) (A:ArithmeticRankedOccurrenceInduction.motive) (original observer:fs)(limit:term).
Record account G (p q:fs) d:=Account {
 index:nat->nat; context:mv Root G index;
 same_stamps:forall i,p i=rn index(original i); same_pass:forall i,i<8->q i=rn index(observer i);
 within:derives G(Le(Succ d)(rn index limit)); preceding:derives G(line A p(q 0)(q 5)d) }.
Arguments Account {G p q d}.
Lemma later G p q d J f (move:mv G J f)(a:account G p q d):account J(ren f p)(ren f q)(rn f d).
Proof.
 destruct a as [j old left right time small].
 refine(Account(fun i=>f(j i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ old move)_ _ _ _).
 - intro i;unfold ren;rewrite left;apply rename_term_comp.
 - intros i b;unfold ren;rewrite right by exact b;apply rename_term_comp.
 - pose proof(move _ time)as h;cbn[rename_formula rename_term]in h;rewrite rename_term_comp in h;exact h.
 - pose proof(move _ small)as h;rewrite ArithmeticDevelopedHistoryClock.line_ren in h;exact h.
Qed.
Definition weaken G H p q d (a:account G p q d):account(H::G)p q d.
Proof. destruct a as [j old left right time small];refine(Account j _ left right(under _ _ _ time)(under _ _ _ small));intros B s;apply under,old,s. Defined.
Definition evidence:=ArithmeticDevelopedLocalCall.Evidence account later weaken.
Lemma pass_slot p q d i (bound:i<8):pass(conf p q d)i=q i.
Proof. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;reflexivity. Qed.
Theorem histories d (cash:derives Root(ArithmeticUniformSweepSite.supplied original observer limit))
 (ok0:derives Root(ArithmeticUniformSweepSite.allowed A original observer))
 (laws:ArithmeticDevelopedLocalSweep.methods (support:=evidence) A)(duration:derives Root(Le d limit)):
 derives Root(line A original(observer 0)(observer 5)d).
Proof.
 eapply(ArithmeticDevelopedClockedSweep.histories Root A original observer limit d cash ok0);[|exact duration].
 intros J f prior more time small.
 apply(ArithmeticDevelopedLocalSweep.sites _ _ _ laws).
 intros L j e next config.
 pose(full:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 assert(ps:forall i,fixed e i=rn j(rn f(original i))).
 { intro i;unfold fixed;rewrite config;change (rn j(fixed(conf(ren f original)(ren f observer)prior)i)=rn j(rn f(original i))).
   rewrite ArithmeticUniformSweep.fixed_slot;reflexivity. }
 assert(qs:forall i,i<8->pass e i=rn j(rn f(observer i))).
 { intros i b;unfold pass;rewrite config;change(rn j(pass(conf(ren f original)(ren f observer)prior)i)=rn j(rn f(observer i))).
   rewrite pass_slot by exact b;reflexivity. }
 assert(td:e 4=rn j prior)by exact(config 4).
 refine(Account(fun i=>j(f i))full _ _ _ _).
 - intro i;rewrite ps;apply rename_term_comp.
 - intros i b;rewrite qs by exact b;apply rename_term_comp.
 - rewrite td,<-(rename_term_comp limit j f);exact(next _ time).
 - pose proof(next _ small)as h;rewrite ArithmeticDevelopedHistoryClock.line_ren in h.
   rewrite td,(qs 0),(qs 5)by lia.
   erewrite(ArithmeticDevelopedHistoryClock.line_ext A _ (ren j(ren f original)));[exact h|exact ps].
Qed.
End Root.
End ArithmeticDevelopedSourceClock.
Print Assumptions ArithmeticDevelopedSourceClock.histories.
