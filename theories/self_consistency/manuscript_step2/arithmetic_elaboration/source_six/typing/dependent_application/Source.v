(** The argument of the reconstructed formation is the actual second
    source proof. Its tag and label are taken from the same parent view. *)
From Stdlib Require Import List Lia.
From ManuscriptDependentApplication Require Action Family.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptSourceTyping Require FormationSites Faithful.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptGeneratedComparison Require PhysicalRead.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerRules ArithmeticHornProofs ArithmeticCallSyntax
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticTypedSourceApplicationRules ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation r6:=SubjectTags.application_case.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort). Local Abbreviation ap:=(binary TApp).
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.height {G e tags p d C s T x l k a b}.
Definition regs(a t:nat->term) C0 F level pf h i:=nth i[a 0;a 1;a 2;a 4;C0;F;a 7;level;pf;t 8;h]Zero.
Lemma context_row G W R a (F:derives G(FormationSites.premises W R ArithmeticCheckerRules.rule_application a)):
 derives G(row W R Context[a 2;a 1]).
Proof.
 unfold FormationSites.premises in F;cbn[ArithmeticCheckerRules.rule_application ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values]in F;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]in F.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in F;exact(and_left _ _ _(and_right _ _ _ F)).
Qed.
Section Site.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t:nat->term).
Variable view:CaseContext.site G e tags c d C s T x l r6 a t.
Variables F F' FF hf C0 level pf h base g U0 Z:term.
Let v:=regs a t C0 F level pf h. Let Q:=e 0. Let R:=e 1.
(* An original family typing F : Pi (a 4). C0 and the primitive action
   C0[u] = U_level. The latter is constructed by Family.sort_family for
   C0 = U_level. The field below is strictly smaller than the new graft. *)
Record data:=inputs{
 raw:derives G(model Q R(Succ Q)); heights:derives G(Depth.model(e 18)(e 19)); tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags);
 bound:Workspace.small G v base; raw_room:derives G(Le(Family.fee base)Q); height_room:derives G(Le(Family.fee base)(e 18));
 bank:derives G(model U0 Z(Succ U0)); shifted:derives G(row U0 Z Shift[Zero;F;F']);
 family_shape:derives G(Eq(a 5)(Action.body F'));
 fn_scope:derives G(row Q R Scope[a 2;F]); cod_scope:derives G(row Q R Scope[Succ(a 2);C0]);
 cod_cut:derives G(row Q R Substitute[Zero;a 7;C0;U level]); number:derives G(row Q R Natural[level;g]);
 fn_tree:derives G(row Q R Tree[pf;tj(a 0)(a 1)F(binary TPi(a 4)C0)]);
 fn_height:derives G(DepthView.below(e 18)(e 19)pf h); parent_height:derives G(Depth.tree(e 18)(e 19)c h);
 fn_tag:RuleStorage.ready G Q tags pf FF hf;
 arg_paid:derives G(Storage.paid(t 8)(t 11)); label_paid:derives G(Storage.paid(t 8)(t 12))
}.
Theorem formation (D:data):
 derives G(And(Faithful.formed Q R tags d C T level(Family.proof v)(ap FF(t 11))(ap hf(t 12))g)
  (Depth.tree(e 18)(e 19)(Family.proof v)h)).
Proof.
 destruct D as [md dim tg small rq rh bm shift shape sf sc cut num fn fh hp fr up lp].
 pose(P:=SelectedNode.premises view). pose(ins:=ApplicationPair.inspect _ _ _ _ P).
 pose(rest:=and_right _ _ _ ins). pose(args:=and_right _ _ _(and_right _ _ _ rest)).
 assert(sub:derives G(row Q R Substitute[Zero;a 7;Action.body F';a 8])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 7;a 5;a 8]);[|exact(and_right _ _ _ args)].
   repeat split;first[exact shape|apply eq_reflexivity|exact tt]. }
 pose(cancel:=Action.value _ _ _ _ _ _ _ _ _ bm md shift sub).
 pose(child:=SelectedNode.children view 1 ltac:(cbn;lia)).
 pose(hc:=CaseContext.height view _ hp).
 pose(uh:=PhysicalRead.physical_child _ _ _ _ _ [t 7;t 8] 1 (t 8) h eq_refl dim hc).
 assert(ur:RuleStorage.ready G Q tags(t 8)(t 11)(t 12))by(constructor;[exact(SelectedNode.tag_rows view 1 _ eq_refl)|exact up|exact lp]).
 pose(built:=Family.build G Q R(e 18)(e 19)tags base v FF hf (t 11)(t 12)g md dim tg small rq rh
  (and_left _ _ _ ins)(context_row _ _ _ _ P)(and_left _ _ _ rest)sc sf(and_left _ _ _ args)cut num fn child fh uh fr ur).
 destruct(CaseContext.fields view)as [dd [cc [_ yy]]].
 pose(same:=ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ cancel)yy).
 pose(formed:=and_left _ _ _ built).
 apply and_intro;[|exact(and_right _ _ _ built)]. apply and_intro;[|exact(and_right _ _ _ formed)].
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dd cc same(eq_reflexivity G(U level)))(and_left _ _ _ formed)).
Qed.
End Site.
Print Assumptions formation.
