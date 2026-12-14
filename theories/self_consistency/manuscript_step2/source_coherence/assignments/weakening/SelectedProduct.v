(** A chosen weakening of an original product. The output code is built
    from the selected children. Its original grades and maximum register
    come from the source. Three actual raw Shift rows are written. *)
From Stdlib Require Import List Lia.
From ManuscriptAssignmentWeakening Require Constructor ShiftNodes.
From ManuscriptSourceAssignments Require ProductTags.
From ManuscriptComparisonNodes Require ClauseView.
From ManuscriptSourceTyping Require FormationSites ProductLift.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptObservationCost Require CostProgram Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticShiftConstructors ArithmeticClauseFormula
 ArithmeticModelCarrier ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pc:=SubjectTags.product_case.
Local Abbreviation U:=TypingProgram.sort.
Local Abbreviation ap:=TypingProgram.ap.
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sh:=ShiftNodes.shift.
Definition retained (src dst:nat->term)i:=match i with
 |6|7|8|9|10|11=>src i|_=>dst i end.
Definition subject (a:nat->term):=pi(a 4)(a 5).
Definition full (a x:nat->term):=prod(a 6)(a 7)(x 0)(x 2).
Lemma fields G Q O c d D t A (tree:derives G(row Q O Tree[c;tj d D t A])):
 (derives G(Le t Q)*derives G(Le A Q))%type.
Proof.
 pose(f:=Payment.within _ _ _ _ _ 1 tree).
 pose(tail:=Construct.right_bound _ _ _ _ (Construct.right_bound _ _ _ _ (Construct.right_bound _ _ _ _ f))).
 exact(Construct.left_bound _ _ _ _ tail,Construct.right_bound _ _ _ _ tail).
Qed.
Definition frame Q O n (b:nat->term):=
 And(row Q O Natural[b 0;Succ n])(And(row Q O Context[Succ n;b 1])
 (And(row Q O Scope[Succ n;b 4])(And(row Q O Scope[Succ(Succ n);b 5])
 (row Q O Natural[b 3;Succ(Succ n)])))).
Definition at_depth (a b:nat->term)n i:=match i with 2=>Succ n|_=>retained a b i end.
Lemma formation G Q O n a b
 (old:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (ctx:derives G(frame Q O n b)):
 let r:=at_depth a b n in
 ((forall i,i<ArithmeticClauseFormula.local_count ArithmeticCheckerRules.rule_product->derives G(Le(r i)Q)) *
 derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product r))%type.
Proof.
 intros r. pose(nums:=ProductLift.numbers _ _ _ _ old).
 pose(na:=and_left _ _ _ nums). pose(nb:=and_left _ _ _(and_right _ _ _ nums)).
 pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ nums))).
 pose(rank:=and_right _ _ _(and_right _ _ _(and_right _ _ _ nums))).
 pose(number:=and_left _ _ _ ctx). pose(context:=and_left _ _ _(and_right _ _ _ ctx)).
 pose(domain:=and_left _ _ _(and_right _ _ _(and_right _ _ _ ctx))).
 pose(fam:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ctx)))).
 pose(next:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ctx)))).
 split.
 - intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] lim;
    first[exact(Payment.within _ _ _ _ _ 0 number)|exact(Payment.within _ _ _ _ _ 1 number)|
      exact(Payment.within _ _ _ _ _ 1 context)|exact(Payment.within _ _ _ _ _ 1 domain)|
      exact(Payment.within _ _ _ _ _ 1 fam)|exact(Payment.within _ _ _ _ _ 0 next)|
      exact(Payment.within _ _ _ _ _ 0 na)|exact(Payment.within _ _ _ _ _ 1 na)|
      exact(Payment.within _ _ _ _ _ 0 nb)|exact(Payment.within _ _ _ _ _ 1 nb)|
      exact(Payment.within _ _ _ _ _ 0 rank)|exact(Payment.within _ _ _ _ _ 1 rank)|cbn in lim;lia].
 - exact(CostProgram.values G Q O [(Natural,[b 0;Succ n]);(Context,[Succ n;b 1]);(Scope,[Succ n;b 4]);
    (Scope,[Succ(Succ n);b 5]);(Natural,[a 6;a 8]);(Natural,[a 7;a 9]);(Natural,[b 3;Succ(Succ n)]);
    (Maximum,[Succ(a 8);a 9;a 10]);(Natural,[a 11;a 10])]
   (number,(context,(domain,(fam,(na,(nb,(next,(mx,(rank,tt)))))))))).
Qed.
Section Tags.
Variables (G:list formula)(W R B k:term).
Context (M:derives G(raw W R))(space:derives G(Le(Workspace.price B)W))(bounded_k:derives G(Le k B)).
Lemma numeral a i (num:derives G(row W R Natural[a;i]))(paid:derives G(Le(U a)B)):
 derives G(sh W R k(U a)(U a)).
Proof. exact(ArithmeticShiftConstructors.copy G false W R k a i M num(eq_reflexivity _ _)
 (ShiftNodes.address _ _ _ _ _ _ bounded_k paid paid space)). Qed.
Lemma tag_row a b i j A A' D D' (na:derives G(row W R Natural[a;i]))(nb:derives G(row W R Natural[b;j]))
 (domain:derives G(sh W R k A A'))(family:derives G(sh W R(Succ k)D D'))
 (old:derives G(Le(prod a b A D)B))(new:derives G(Le(prod a b A' D')B)):
 derives G(sh W R k(prod a b A D)(prod a b A' D')).
Proof.
 pose(gr:=ap(U a)(U b)).
 pose(l:=fst(ProductTags.components G B TPi (ap gr A)D old)).
 pose(r:=fst(ProductTags.components G B TPi (ap gr A')D' new)).
 pose(g:=fst(ProductTags.components G B TApp gr A l)).
 destruct(ProductTags.components G B TApp(U a)(U b)g)as [sa sb].
 pose(pair:=ArithmeticShiftConstructors.node G AppNode W R k _ _ _ _ M(numeral _ _ na sa)(numeral _ _ nb sb)
   (ShiftNodes.address _ _ _ _ _ _ bounded_k g g space)).
 pose(prefix:=ArithmeticShiftConstructors.node G AppNode W R k _ _ _ _ M pair domain
   (ShiftNodes.address _ _ _ _ _ _ bounded_k l r space)).
 exact(ArithmeticShiftConstructors.node G PiNode W R k _ _ _ _ M prefix family(ShiftNodes.address _ _ _ _ _ _ bounded_k old new space)).
Qed.
End Tags.

Theorem choose G Q O T V H B W R k a b p q x y h
 (a':=at_depth a b(a 2))(c:=Constructor.proof pc a p)(v:=Constructor.proof pc a' q)
 (l:=Constructor.registers pc a p x)(r:=Constructor.registers pc a' q y)
 (js:=ClauseView.subjudgments pc a')
 (raw_source:derives G(raw Q O))(height:derives G(Depth.model V H))(tags:derives G(SubjectTags.model(Storage.ceiling Q)T))
 (raw_shift:derives G(raw W R))(rw:derives G(Le(Workspace.price B)Q))(dw:derives G(Le(Workspace.price B)V))
 (ws:derives G(Le(Workspace.price(Storage.ceiling Q))W))(bk:derives G(Le k Q))
 (old:derives G(row Q O Tree[c;ClauseView.judgment_of pc a]))
 (before:RuleStorage.previous G Q T pc l)(after:RuleStorage.previous G Q T pc r)
 (origin:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (target_frame:derives G(frame Q O(a 2)b))
 (fit:derives G(Le v B))(jfit:derives G(Le(codes js)B))(hfit:derives G(Le h B))
 (kids:forall i w s,nth_error(Constructor.children pc q)i=Some w->nth_error js i=Some s->derives G(row Q O Tree[w;s]))
 (below:forall i w,nth_error(Constructor.children pc q)i=Some w->derives G(DepthView.below V H w h))
 (domain:derives G(sh W R k(a 4)(b 4)))(body:derives G(sh W R(Succ k)(a 5)(b 5)))
 (domain_tag:derives G(sh W R k(x 0)(y 0)))(body_tag:derives G(sh W R(Succ k)(x 2)(y 2))):
 derives G(And(row Q O Tree[v;tj(b 0)(b 1)(subject b)(U(a 11))])
 (And(Depth.tree V H v h)(And(SubjectTags.row(Storage.ceiling Q)T c(full a x)(SubjectTags.marks pc l))
 (And(SubjectTags.row(Storage.ceiling Q)T v(full a y)(SubjectTags.marks pc r))
 (And(sh W R k(subject a)(subject b))(And(sh W R k(full a x)(full a y))(sh W R k(U(a 11))(U(a 11))))))))).
Proof.
 destruct(formation G Q O(a 2)a b origin target_frame)as [regs guards].
 pose(out:=Constructor.typed G Q O V H T B pc a' q y h raw_source height tags rw dw regs(eq_reflexivity _ _)guards
    fit jfit hfit kids below after).
 pose(tree:=and_left _ _ _ out). pose(depth:=and_left _ _ _(and_right _ _ _ out)). pose(right:=and_right _ _ _(and_right _ _ _ out)).
 pose(before_tag:=RuleStorage.seal G Q T pc l tags(Payment.within _ _ _ _ _ 0 old)before).
 pose(left:=RuleStorage.present _ _ _ _ _ _ before_tag).
 pose(cap:=RuleStorage.carrier G Q). pose(bk':=transitive _ _ _ _ bk cap).
 pose(wide:=transitive _ _ _ _ cap(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Storage.ceiling Q))ws)).
 pose(nums:=ProductLift.numbers G Q O a' guards).
 pose(na:=and_left _ _ _ nums). pose(nb:=and_left _ _ _(and_right _ _ _ nums)).
 pose(nm:=and_right _ _ _(and_right _ _ _(and_right _ _ _ nums))).
 pose(nums_a:=ArithmeticModelCarrier.original_fact G Q W O R _ _ wide raw_source raw_shift na).
 pose(nums_b:=ArithmeticModelCarrier.original_fact G Q W O R _ _ wide raw_source raw_shift nb).
 pose(nums_m:=ArithmeticModelCarrier.original_fact G Q W O R _ _ wide raw_source raw_shift nm).
 destruct(fields _ _ _ _ _ _ _ _ old)as [so co]. destruct(fields _ _ _ _ _ _ _ _ tree)as [sn cn].
 apply and_intro;[exact tree|apply and_intro;[exact depth|apply and_intro;[exact left|apply and_intro;[exact right|apply and_intro]]]].
 - exact(ArithmeticShiftConstructors.node G PiNode W R k _ _ _ _ raw_shift domain body
    (ShiftNodes.address _ _ _ _ _ _ bk'(transitive _ _ _ _ so cap)(transitive _ _ _ _ sn cap)ws)).
 - apply and_intro.
   + exact(tag_row G W R _ k raw_shift ws bk' _ _ _ _ _ _ _ _ nums_a nums_b domain_tag body_tag
       (Payment.within _ _ _ _ _ 1 left)(Payment.within _ _ _ _ _ 1 right)).
   + exact(numeral G W R _ k raw_shift ws bk' _ _ nums_m(transitive _ _ _ _ co cap)).
Qed.
Print Assumptions choose.
