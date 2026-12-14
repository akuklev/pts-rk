(** Both selected child sites of an arbitrary selected original application
    are available at a limit fixed by the original and joint table widths. *)
From ManuscriptSourceSix Require Export ApplicationView.
From ManuscriptArithmeticDecoration Require TagInductionRules SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ap:=(binary TApp).
Definition fields e f u x h a b:=And(SignedFamily.selected e f a)(And(SignedFamily.selected e u b)
 (And(Eq x(ap(SignedFamily.full a)(SignedFamily.full b)))(Eq h(ap(SignedFamily.marks a)(SignedFamily.marks b))))).
Definition parts e f u x h:=ArithmeticBoundedQuantifierBlocks.exists_block 10(SelectionBounds.width(e 0)(e 3))
 (fields(SignedFamily.act(up 10)e)(up 10 f)(up 10 u)(up 10 x)(up 10 h)(from_slots Var 0)(from_slots Var 5)).
Lemma fields_sub e f u x h a b z:subst_formula z(fields e f u x h a b)=
 fields(SignedFamily.act(st z)e)(st z f)(st z u)(st z x)(st z h)(map_site(st z)a)(map_site(st z)b).
Proof. unfold fields;cbn[subst_formula];rewrite !sel_sub;reflexivity. Qed.
Lemma parts_ren e f u x h z:rename_formula z(parts e f u x h)=parts(SignedFamily.act(rn z)e)(rn z f)(rn z u)(rn z x)(rn z h).
Proof.
 unfold parts;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold fields;cbn[rename_formula];rewrite !sel_ren.
 unfold SignedFamily.selected,SignedFamily.act,SelectionBounds.width;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma small e f u x h:bounded(parts e f u x h).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold fields;apply bounded_and;[apply selected_small|].
 apply bounded_and;[apply selected_small|apply bounded_and;constructor]. Qed.
Lemma put G e f u x h a b (P:derives G(fields e f u x h a b)):derives G(parts e f u x h).
Proof.
 pose(bounds:=SelectionBounds.both _ _ _ _ _ _ (and_left _ _ _ P)(and_left _ _ _ (and_right _ _ _ P))).
 eapply (ArithmeticWitnessAssignments.witnesses _ 10 _ _ (SignedFamily.registers a b));[exact bounds|].
 rewrite fields_sub;unfold fields,SignedFamily.selected,SignedFamily.act;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up.
 destruct a,b;exact P.
Qed.
Lemma choose G e f u x h Z (P:derives G(parts e f u x h))
 (use:forall J z,extends G J z->forall a b, derives J(fields(SignedFamily.act(rn z)e)(rn z f)(rn z u)(rn z x)(rn z h)a b)->
 derives J(rename_formula z Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P].
 apply(use _ _ (under_block 10 G _ _)(from_slots Var 0)(from_slots Var 5));apply here.
Qed.
Theorem from_selected G Q R Tag S H W O n d C f u T c X h y
 (e:=SignedRows.regs[Q;R;Tag;S;H;O;Succ W;n;d;C])
 (joint:derives G(TypingProgram.model S O(Succ W)H))(raw:derives G(model W O(Succ W)))
 (original:derives G(model Q R(Succ Q)))(tags:derives G(SubjectTags.model(Storage.ceiling Q)Tag))
 (parent:derives G(SignedFamily.selected e(ap f u)(occ T c X h y))):derives G(parts e f u X h).
Proof.
 eapply(ApplicationView.with_head G e Q R Tag d C f u T c X h y _ original tags parent).
 intros J z mv A B T' p q kids sel;rewrite parts_ren.
 pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as O0;rewrite model_rename in O0.
 pose proof(mv _ original)as R0;rewrite model_rename in R0.
 pose proof(mv _ tags)as T0;rewrite TagInductionRules.model_ren in T0.
 eapply(ApplicationChildren.from_original J (rn z Q)(rn z R)(rn z Tag)(rn z S)(rn z H)(rn z W)(rn z O)(rn z n)
 (rn z d)(rn z C)(rn z f)(rn z u) A B T' p q(rn z X)(rn z h)(rn z y)_ M O0 R0 T0 kids sel).
 intros K k more F h1 U h2 b t L R1 E J0 Y;rewrite parts_ren.
 eapply put. apply and_intro;[exact L|apply and_intro;[exact R1|apply and_intro;assumption]].
Qed.
Print Assumptions small.
Print Assumptions choose.
Print Assumptions from_selected.
