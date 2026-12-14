(** Actual zero-cut inputs from a principal paired operator. The caller's
    registers 0..13 have their rule-6 meaning. The remaining fields name
    F,L,u,hm,s,m,b,bodyKey,operandKey in that order. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSourceStageSelection ArithmeticSuccessorDeductions
 ArithmeticStandardProgressSetup ArithmeticDomainSyntax ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram PassRows GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptOperandWeakening Require Result.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionWalk Require Abstraction.
From ManuscriptDeletionConversion Require Bank Case.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptSignedSubstitution Require Frame.
From ManuscriptReachPrincipal Require PrincipalBody PhysicalCuts ClassifierCut.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation pair:=CertificateLabels.paired.
Local Abbreviation ready:=ManuscriptDeletionConversion.Bank.ready.

Definition operator(p a:env):=pair(p 18)(p 19)(p 0)(p 1)(a 0)(a 1)(a 2)
 (PrincipalBody.key(a 3)(a 4)(a 5)(a 20)(a 6)(a 21))(a 14)(a 15)(prod(a 3)(a 4)(a 5)(a 6))(a 13).
Definition operand LV K V H (a:env):=pair LV K V H(a 0)(a 1)(a 2)(a 22)(a 16)(a 17)(a 5)(a 11).
Definition body(p a:env) hb:=pair(p 18)(p 19)(p 0)(p 1)(Succ(a 0))(TypingProgram.extend(a 1)(a 5))
 (TypingProgram.extend(a 2)(a 11))(a 21)(a 20)hb(a 6)(a 12).
Definition before(p a:env) hb:=And(body p a hb)(And(operand(p 16)(p 17)(p 14)(p 15)a)
 (PhysicalCuts.both(p 12)(p 13)(a 16)(a 20)(a 18)(a 17)hb(a 19))).
Definition packet(p a:env) hb T:=And(before p a hb)
 (And(PhysicalCuts.sub(p 12)(p 13)(a 16)(a 6)T)(Le T(p 20))).
Lemma before_ren p a hb f:rename_formula f(before p a hb)=before(act f p)(act f a)(rn f hb).
Proof. unfold before,body,operand;cbn[rename_formula];rewrite !Result.pair_ren,PhysicalCuts.both_ren.
 unfold TypingProgram.extend;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem copy_pair G W R V H LV K U P S L X N n D E c s h T g
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model LV K))
 (out:derives G(model U P(Succ U)))(dst:derives G(TypingProgram.model S P(Succ U)L))(marks:derives G(CertificateLabels.model X N))
 (wr:derives G(Le W U))(ws:derives G(Le V S))(wl:derives G(Le LV X))
 (given:derives G(pair LV K V H n D E c s h T g)):derives G(pair X N S L n D E c s h T g).
Proof.
 apply and_intro.
 - eapply(ManuscriptRoundPropagation.Bank.copy_fact _ TypingProgram.program);[exact ws|
   apply ArithmeticSuccessorDeductions.successor_monotone;exact wr|
   exact(ArithmeticModelCarrier.original_included _ _ _ _ _ wr raw out)|exact six|exact dst|exact(and_left _ _ _ given)].
 - eapply(ManuscriptRoundPropagation.Bank.copy_fact _ CertificateLabels.program);[exact wl|apply reflexive|
   apply ArithmeticStandardProgressSetup.included_identity|exact labels|exact marks|exact(and_right _ _ _ given)].
Qed.

Definition consume G (p a:env) Z:=forall J f,moves G J f->forall hb T,
 derives J(packet(act f p)(act f a)hb T)->derives J(rename_formula f Z).

Theorem from_pairs G (p a:env) V H W R degree Z
 (E:derives G(fixed p))(fund:derives G(ready p))(lab:derives G(Le(p 18)(p 16)))
 (pass_raw:derives G(model W R(Succ W)))(room:derives G(Le W(p 12)))
 (tab:derives G(DegreeProgram.table V W R H))
 (hit:derives G(DegreeProgram.link V H degree(a 14)(a 15)(a 16)(a 17)(a 18)(a 19)(Succ Zero)))
 (i:derives G(fact(p 2)(Succ(p 3))Natural[a 3;a 11]))
 (g:derives G(fact(p 2)(Succ(p 3))Natural[a 4;a 12]))
 (fn:derives G(operator p a))(arg:derives G(operand(p 18)(p 19)(p 0)(p 1)a))
 (use:consume G p a Z):derives G Z.
Proof.
 pose(banks:=raw_banks _ p E);pose(src:=model_at banks 0 ltac:(cbn;auto));pose(dst:=model_at banks 10 ltac:(cbn;tauto)).
 pose(old:=ManuscriptSignedSubstitution.Frame.get _ (Case.machine p) Frame.six0(and_left _ _ _ fund)).
 pose(labels:=receiver _ p 2 _ eq_refl E).
 pose(read:=PrincipalBody.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src old i g(and_left _ _ _ fn)).
 pose(copy:=copy_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src old labels dst
  (receiver _ p 0 _ eq_refl E)(receiver _ p 1 _ eq_refl E)
  (transitive _ _ _ _(sz _ _ banks)(zw _ _ banks))(receiver _ p 10 _ eq_refl E)lab arg).
 eapply(LabelViews.lambda _ _ _ _ _ _ _ _ _ _ _ labels(and_right _ _ _ fn)).
 intros J f m hb kid shape. pose(pp:=act f p);pose(aa:=act f a).
 pose proof(m _ read)as row;rewrite PrincipalBody.view_ren in row.
 pose proof(m _ dst)as dest;unfold LookupBanks.old in dest;rewrite model_rename in dest.
 pose proof(m _ pass_raw)as oracle;rewrite model_rename in oracle.
 pose proof(m _ tab)as table;rewrite PassRows.table_ren in table.
 pose proof(m _ hit)as flag;unfold DegreeProgram.link in flag;rewrite fact_rename in flag.
 pose(rows:=PhysicalCuts.from_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oracle dest(m _ room)table flag(and_left _ _ _ row)shape).
 pose proof(m _ copy)as received;rewrite Result.pair_ren in received.
 pose proof(m _ arg)as operand0;unfold operand in operand0;rewrite Result.pair_ren in operand0.
 pose proof(m _ E)as fixed0;rewrite Abstraction.fixed_ren in fixed0.
 pose proof(m _ fund)as ready0;rewrite ManuscriptDeletionConversion.Bank.ready_ren in ready0.
 assert(complete:derives J(before pp aa hb)).
 { exact(and_intro _ _ _ (and_intro _ _ _ (and_right _ _ _ row)kid)(and_intro _ _ _ received rows)). }
 eapply(ClassifierCut.select J pp _ _ _ _ _ _ _ _ _ _ _ _ fixed0 ready0(and_right _ _ _ row)(and_left _ _ _ operand0)).
 intros K h mh T paid cut;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)(rn h hb)T).
 pose proof(mh _ complete)as cert;rewrite before_ren in cert.
 unfold packet;apply and_intro.
 - unfold before,body,operand,PhysicalCuts.both,PhysicalCuts.sub,pp,aa,mapped in cert|-*;
   repeat rewrite rename_term_comp in cert;exact cert.
 - unfold pp,mapped in cut,paid;unfold aa,mapped in cut;repeat rewrite rename_term_comp in cut;repeat rewrite rename_term_comp in paid.
   exact(and_intro _ _ _ cut paid).
Qed.
Print Assumptions from_pairs.
