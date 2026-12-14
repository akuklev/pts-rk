(** Cut the two classifier fields of a physical body conversion. The
    recursive child contributes its selected pair and its own height. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticCallBounds
 ArithmeticTreeDeductions ArithmeticTreeCodes.
From ManuscriptPricedBodyConversion Require Same AtCut.
From ManuscriptPricedReturn Require Shell.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassLabels Require LabelViews CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptOperandWeakening Require Result.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Lemma open_key G V H W R n D E A B child e subject grade Z
 (joint:derives G(six V H W R))
 (parent:derives G(typed V H n D E(Shell.key A B child e)subject B grade))
 (use:forall J f,moves G J f->forall x y,
   derives J(erases(rn f V)(rn f H)(rn f n)(rn f A)x)->
   derives J(erases(rn f V)(rn f H)(rn f n)(rn f B)y)->
   derives J(SignedRows.row(rn f V)(rn f H)(rn f n)(rn f e)x y)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family joint parent).
 intros k valid;destruct k;cbn in valid;try solve[exfalso;intuition discriminate].
 all:intros J f a mv head rows orig.
 1-5:apply false_elim;pose(different:=head 3);
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ CSort CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CVar CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CProduct CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CAbstraction CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CApplication CConversion);[discriminate|exact different]].
 assert(fields:derives J(Eq(codes[a 3;a 4;a 5;a 6])
                          (codes[rn f A;rn f B;rn f child;rn f e])))
 by(apply(ArithmeticTreeDeductions.unary_injective _ CConversion);exact(head 3)).
 pose(slot:=fun i=>LabelViews.component _ _ _ i fields eq_refl).
 eapply(use J f mv (a 9)(a 10)).
 - eapply ArithmeticCallArguments.three_equal;[exact(head 0)|exact(slot 0)|apply eq_reflexivity|exact(rows 1 _ _ eq_refl)].
 - eapply ArithmeticCallArguments.three_equal;[exact(head 0)|exact(slot 1)|apply eq_reflexivity|exact(rows 2 _ _ eq_refl)].
 - eapply ArithmeticCallArguments.four_equal;[exact(head 0)|exact(slot 3)|apply eq_reflexivity|apply eq_reflexivity|exact(rows 3 _ _ eq_refl)].
Qed.

Theorem construct G W R V H OW OR OV OH L K n D E domain i A B oldChild e oldSubject grade
 c s marks u w T Y ch h Z
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (parent:derives G(typed V H(Succ n)(TypingProgram.extend D domain)(TypingProgram.extend E i)
   (Shell.key A B oldChild e)oldSubject B grade))
 (src:Models.models G OW OR OV OH L K)
 (child:derives G(CertificateLabels.paired L K OV OH n D E c s marks T grade))
 (operand:derives G(erases V H n u w))
 (left:derives G(Same.cut W R u A T))(right:derives G(Same.cut W R u B Y))
 (up:le G u(Q h))(key_price:le G(Shell.key A B oldChild e)(Q h))(cp:le G c(Q ch))
 (go:AtCut.consume G n D E c s marks T Y grade ch h Z):derives G Z.
Proof.
 pose(field:=fun j (ok:j<4)=>transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (GradeInduction.child_code G CConversion[A;B;oldChild;e]j ok))key_price).
 eapply(open_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ joint parent).
 intros J f mv x y ca cb eqn.
 pose proof(mv _ old)as o;rewrite model_rename in o.
 pose proof(mv _ joint)as j;rewrite TypingViews.model_ren in j.
 pose proof(mv _ child)as selected;rewrite Result.pair_ren in selected.
 pose proof(mv _ operand)as op;rewrite erases_ren in op.
 pose proof(mv _ left)as l;pose proof(mv _ right)as r;unfold Same.cut in l,r;rewrite fact_rename in l,r.
 exact(AtCut.from_rows J (rn f W)(rn f R)(rn f V)(rn f H)(rn f OW)(rn f OR)(rn f OV)(rn f OH)(rn f L)(rn f K)
  (rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f marks)(rn f u)(rn f A)(rn f B)(rn f T)(rn f Y)(rn f w)
  x y(rn f e)(rn f grade)(rn f ch)(rn f h)(rename_formula f Z)
  o j(Models.move _ _ _ _ _ _ _ _ _ mv src)selected op ca cb eqn l r
  (mv _ up)(mv _ (field 0 ltac:(lia)))(mv _ (field 1 ltac:(lia)))(mv _ (field 3 ltac:(lia)))(mv _ cp)
  (AtCut.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv go)).
Qed.
Print Assumptions construct.
