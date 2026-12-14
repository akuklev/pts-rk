(** Install the physical old conversion, the operand Code and two independently
    recorded classifier cuts in a single raw and six-rule service. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require SeedTyping SeedRows.
From ManuscriptErasureLifting Require Donor.
From ManuscriptPricedBodyConversion Require Same.
From ManuscriptPricedReturn Require Shell.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition outer V H n D E domain i A B k ep b g:=typed V H(Succ n)(TypingProgram.extend D domain)
 (TypingProgram.extend E i)(Shell.key A B k ep)b B g.
Lemma outer_ren V H n D E domain i A B k ep b g f:rename_formula f(outer V H n D E domain i A B k ep b g)=
 outer(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f domain)(rn f i)(rn f A)(rn f B)(rn f k)(rn f ep)(rn f b)(rn f g).
Proof. unfold outer,typed,TypingProgram.extend;rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,Shell.key_ren;reflexivity. Qed.
Lemma cut_ren W R u A T f:rename_formula f(Same.cut W R u A T)=Same.cut(rn f W)(rn f R)(rn f u)(rn f A)(rn f T).
Proof. unfold Same.cut;rewrite fact_rename;reflexivity. Qed.
Definition width V W WT WY:=Add(SeedRows.capacity(Add V W))(Add WT WY).
Theorem with_rows G W R V H WT RT WY RY n D E domain i A B k ep b g qu u T Y Z
 (rw:derives G(raw W R))(joint:derives G(six V H W R))
 (parent:derives G(outer V H n D E domain i A B k ep b g))
 (operand:derives G(typed V H n D E qu u domain i))
 (rt:derives G(raw WT RT))(left:derives G(Same.cut WT RT u A T))
 (ry:derives G(raw WY RY))(right:derives G(Same.cut WY RY u B Y))
 (use:forall J f,moves G J f->forall U P S w,derives J(raw U P)->derives J(six U S U P)->
  derives J(outer U S(rn f n)(rn f D)(rn f E)(rn f domain)(rn f i)(rn f A)(rn f B)(rn f k)(rn f ep)(rn f b)(rn f g))->
  derives J(erases U S(rn f n)(rn f u)w)->derives J(Same.cut U P(rn f u)(rn f A)(rn f T))->
  derives J(Same.cut U P(rn f u)(rn f B)(rn f Y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(U:=width V W WT WY).
 pose(fee:=ArithmeticAdditionCancellation.extend_right G(SeedRows.capacity(Add V W))(Add WT WY)).
 pose(last:=ArithmeticDigitBounds.extend_left G(SeedRows.capacity(Add V W))(Add WT WY)).
 pose(base:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Add V W))
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Workspace.price(Add V W)))fee)).
 pose(vb:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G V W)base).
 pose(wb:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G V W)base).
 pose(tb:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G WT WY)last).
 pose(yb:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G WT WY)last).
 eapply(ManuscriptErasureLifting.Donor.aux G U);intros J f m P S raw1 six1.
 pose proof(m _ rw)as raw0;pose proof(m _ rt)as rawT;pose proof(m _ ry)as rawY;rewrite model_rename in raw0,rawT,rawY.
 pose proof(m _ joint)as six0;rewrite model_ren in six0.
 pose proof(m _ operand)as arg;unfold typed in arg;rewrite fact_rename in arg.
 pose proof(m _ parent)as old;rewrite outer_ren in old.
 pose(copied:=AgreementRebase.store J _ _ _ _ _ _ _ _ _ _ raw0 raw1(m _ wb)six0 six1(m _ vb)old).
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite cut_ren in l,r.
 pose(lo:=ArithmeticModelCarrier.original_fact J _ _ _ _ _ _ (m _ tb)rawT raw1 l).
 pose(hi:=ArithmeticModelCarrier.original_fact J _ _ _ _ _ _ (m _ yb)rawY raw1 r).
 clearbody copied lo hi.
 assert(space:le J(SeedRows.capacity(Add(rn f V)(rn f W)))(rn f U)).
 { pose proof(m _ fee)as v;cbn [rename_formula]in v;unfold SeedRows.capacity,Workspace.price at 1 in v.
   rewrite !ArithmeticTermTowerBounds.iterate_rename in v;exact v. }
 pose(got:=SeedTyping.at_receiver J(rn f V)(rn f H)(rn f W)(rn f R)(rn f U)P S
  (rn f n)(rn f D)(rn f E)(rn f qu)(rn f u)(rn f domain)(rn f i)raw0 six0 raw1 six1 space arg).
 eapply(SeedTyping.read _ _ _ _ _ got);intros I j mv w _ code.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)(rn j(rn f U))(rn j P)(rn j S)w).
 - pose proof(mv _ raw1)as v;rewrite model_rename in v;exact v.
 - pose proof(mv _ six1)as v;rewrite model_ren in v;exact v.
 - change(derives J(outer(rn f U)S(rn f n)(rn f D)(rn f E)(rn f domain)(rn f i)(rn f A)(rn f B)
      (rn f k)(rn f ep)(rn f b)(rn f g)))in copied.
   pose proof(mv _ copied)as v;rewrite outer_ren in v;repeat rewrite ArithmeticEquality.rename_term_comp in v;rewrite ArithmeticEquality.rename_term_comp;exact v.
 - cbn [nth] in code;repeat rewrite ArithmeticEquality.rename_term_comp in code;rewrite ArithmeticEquality.rename_term_comp;exact code.
 - change(derives J(Same.cut(rn f U)P(rn f u)(rn f A)(rn f T)))in lo.
   pose proof(mv _ lo)as v;rewrite cut_ren in v;repeat rewrite ArithmeticEquality.rename_term_comp in v;rewrite ArithmeticEquality.rename_term_comp;exact v.
 - change(derives J(Same.cut(rn f U)P(rn f u)(rn f B)(rn f Y)))in hi.
   pose proof(mv _ hi)as v;rewrite cut_ren in v;repeat rewrite ArithmeticEquality.rename_term_comp in v;rewrite ArithmeticEquality.rename_term_comp;exact v.
Qed.
Print Assumptions with_rows.
