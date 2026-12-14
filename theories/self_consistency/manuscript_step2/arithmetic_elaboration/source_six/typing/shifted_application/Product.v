(** Supply the two shift rows to Write.from_provenance at an actual pair
    of original product formations. The outside proof, regenerated proof,
    their tags, and the two children on each side are those of choose. *)
From Stdlib Require Import List.
From ManuscriptShiftedApplication Require Cut.
From ManuscriptAssignmentWeakening Require SelectedProduct Constructor.
From ManuscriptComparisonNodes Require ClauseView.
From ManuscriptSourceTyping Require FormationSites ProductLift Faithful.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeCodes ArithmeticCallCongruence ArithmeticFactTransport ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pc:=SubjectTags.product_case.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation subject:=SelectedProduct.subject.
Local Abbreviation full:=SelectedProduct.full.
Lemma formed G Q O tags a p x
 (c:=Constructor.proof pc a p)(l:=Constructor.registers pc a p x)
 (table:derives G(SubjectTags.model(Storage.ceiling Q)tags))(before:RuleStorage.previous G Q tags pc l)
 (tree:derives G(row Q O Tree[c;ClauseView.judgment_of pc a]))
 (number:derives G(row Q O Natural[a 11;a 10])):
 derives G(Faithful.formed Q O tags(a 0)(a 1)(subject a)(a 11)c(full a x)(SubjectTags.marks pc l)(a 10)).
Proof.
 pose(ready:=RuleStorage.seal G Q tags pc l table(Payment.within _ _ _ _ _ 0 tree)before).
 destruct ready as [tag cost1 cost2].
 exact(and_intro _ _ _ tree(and_intro _ _ _ number(and_intro _ _ _ tag(and_intro _ _ _ cost1 cost2)))).
Qed.
Theorem from_children G Q O tags V H B W R a b p q x y h
 (a':=SelectedProduct.at_depth a b(a 2))(c:=Constructor.proof pc a p)(v:=Constructor.proof pc a' q)
 (l:=Constructor.registers pc a p x)(r:=Constructor.registers pc a' q y)(js:=ClauseView.subjudgments pc a')
 (raw_source:derives G(raw Q O))(height:derives G(Depth.model V H))(table:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (raw_shift:derives G(raw W R))(rw:derives G(Le(Workspace.price B)Q))(dw:derives G(Le(Workspace.price B)V))
 (ws:derives G(Le(Workspace.price(Storage.ceiling Q))W))
 (old:derives G(row Q O Tree[c;ClauseView.judgment_of pc a]))
 (before:RuleStorage.previous G Q tags pc l)(after:RuleStorage.previous G Q tags pc r)
 (origin:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (target_frame:derives G(SelectedProduct.frame Q O(a 2)b))
 (fit:derives G(Le v B))(jfit:derives G(Le(codes js)B))(hfit:derives G(Le h B))
 (kids:forall i w s,nth_error(Constructor.children pc q)i=Some w->nth_error js i=Some s->derives G(row Q O Tree[w;s]))
 (below:forall i w,nth_error(Constructor.children pc q)i=Some w->derives G(DepthView.below V H w h))
 (domain:derives G(row W R Shift[Zero;a 4;b 4]))(body:derives G(row W R Shift[Succ Zero;a 5;b 5]))
 (domain_tag:derives G(row W R Shift[Zero;x 0;y 0]))(body_tag:derives G(row W R Shift[Succ Zero;x 2;y 2])):
 derives G(And(Cut.provenance Q O tags(a 0)(a 1)(subject a)(a 11)c(full a x)(SubjectTags.marks pc l)(a 10)
                    W R(subject b)(full a y))
  (And(Depth.tree V H v h)(Faithful.formed Q O tags(b 0)(b 1)(subject b)(a 11)v(full a y)(SubjectTags.marks pc r)(a 10)))).
Proof.
 pose(link:=SelectedProduct.choose G Q O tags V H B W R Zero a b p q x y h raw_source height table raw_shift
  rw dw ws(zero _ _)old before after origin target_frame fit jfit hfit kids below domain body domain_tag body_tag).
 pose(n:=ProductLift.numbers G Q O a origin).
 pose(number:=and_right _ _ _(and_right _ _ _(and_right _ _ _ n))).
 pose(new:=and_left _ _ _ link). pose(dep:=and_right _ _ _ link).
 pose(shifts:=and_right _ _ _(and_right _ _ _(and_right _ _ _ dep))).
 apply and_intro.
 - exact(and_intro _ _ _ (formed G Q O tags a p x table before old number)
    (and_intro _ _ _ (and_left _ _ _ shifts)(and_left _ _ _(and_right _ _ _ shifts)))).
 - exact(and_intro _ _ _ (and_left _ _ _ dep)(formed G Q O tags a' q y table after new number)).
Qed.
Print Assumptions from_children.

(** Parsed application registers need only EA equalities to the selected
    product fields, including its original and fully tagged codomain. *)
Theorem for_site G Q O tags d C T b p X l g W R B Y d' C' b' B' Y'
 (src:derives G(Cut.provenance Q O tags d C T b p X l g W R B Y))
 (dd:derives G(Eq d d'))(cc:derives G(Eq C C'))(grade:derives G(Eq b b'))
 (raw_body:derives G(Eq B B'))(tag_body:derives G(Eq Y Y')):
 derives G(Cut.provenance Q O tags d' C' T b' p X l g W R B' Y').
Proof.
 pose(F:=and_left _ _ _ src). pose(S:=and_right _ _ _ src).
 apply and_intro.
 - apply and_intro.
   + eapply two_equal;[apply eq_reflexivity| |exact(and_left _ _ _ F)].
     apply ArithmeticTypedSourceApplicationRules.tj_equal;[exact dd|exact cc|apply eq_reflexivity|].
     apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact grade].
   + pose(N:=and_right _ _ _ F). apply and_intro;[|exact(and_right _ _ _ N)].
     exact(two_equal _ _ _ _ _ _ _ _ grade(eq_reflexivity _ _)(and_left _ _ _ N)).
 - apply and_intro.
   + eapply(ArithmeticFactTransport.transport _ _ _ Shift [Zero;T;B]);[|exact(and_left _ _ _ S)].
     repeat split;first[exact raw_body|apply eq_reflexivity|exact tt].
   + eapply(ArithmeticFactTransport.transport _ _ _ Shift [Zero;X;Y]);[|exact(and_right _ _ _ S)].
     repeat split;first[exact tag_body|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions for_site.
