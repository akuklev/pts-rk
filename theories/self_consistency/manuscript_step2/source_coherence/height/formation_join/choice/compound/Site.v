(** The independent result is compared to the principal product containing
    the very certificate selected for the lifted operand. *)
From Stdlib Require Import List.
From ManuscriptCompoundWeak Require Readback Actions.
From ManuscriptArithmeticElaboration Require SortOccurrence.
From ManuscriptSourceSix Require VariableSelection.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptSourceCoherence Require ShiftCode.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticOrderDeductions
 ArithmeticSerializationBounds ArithmeticModelCarrier ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pc:=SubjectTags.product_case.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation v:=(unary TVar).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation prod:=TypingProgram.prod.

Record view G (e a:nat->term) H s t p F := {
 at_depth:term; telescope:term; classifier:term; marks:term; height:term;
 principal_type:term; principal_height:term; n:term; slot:term;
 family_depth:term;
 comparison:Readback.occurrence G e H at_depth telescope(pi(U s)t)p classifier F marks height
   (SubjectTags.node pc a)principal_type principal_height n slot;
 domain:derives G(row(e 0)(e 1)Tree[a 7;tj at_depth telescope(U s)(U(a 5))]);
 family:derives G(row(e 0)(e 1)Tree[a 8;tj family_depth(binary GExtend telescope(U s))t(U(a 6))])
}.
Local Arguments comparison {G e a H s t p F} _.
Local Arguments family {G e a H s t p F} _.
Local Arguments marks {G e a H s t p F} _.
Local Arguments Readback.selected {G e H d C t p T F l h q S k n z} _.
Local Arguments Readback.comparison {G e H d C t p T F l h q S k n z} _.
Local Arguments Readback.models {G e H d n h k z} _.
Lemma reference G e a H s t p F Y l (site:view G e a H s t p F)
 (child:derives G(TagPackets.ready_formula(e 0)H(a 8)Y l)):
 Readback.reference G(pi(U s)t)F(prod(a 5)(a 6)(U s)Y).
Proof.
 destruct site as [d C T m h S k n z ds views dom cod].
 pose(banks:=Readback.models(Readback.comparison views)).
 pose(raw0:=ManuscriptHeightEquality.Resources.original _ _(and_left _ _ _ banks)).
 pose(tags:=and_left _ _ _(and_right _ _ _ banks)).
 pose(node:=Readback.principal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ views).
 refine(Readback.Build_reference _ _ _ _ e H d C p T m h _ S k n z SubjectTags.zero_sort views _).
 exact(Readback.sort_domain _ _ _ _ _ _ _ _ _ _ _ raw0 tags(Payment.within _ _ _ _ _ 0 node)dom child).
Qed.
Lemma variable G e a H s i p F (site:view G e a H s(v i)p F):
 Readback.reference G(pi(U s)(v i))F(prod(a 5)(a 6)(U s)(v i)).
Proof.
 pose(banks:=Readback.models(Readback.comparison(comparison site))).
 eapply reference;[exact site|].
 eapply VariableSelection.from_tree;[exact(ManuscriptHeightEquality.Resources.original _ _(and_left _ _ _ banks))|
 exact(and_left _ _ _(and_right _ _ _ banks))|exact(family site)].
Qed.
Definition grades W R (a:nat->term)i j:=And(row W R Natural[a 5;i])(row W R Natural[a 6;j]).

Theorem at_binder G e H a b c d k i (old_i new_i:term) op p q U0 L F Y
 B W R Z P Q alpha beta gamma delta sigma
 (operand:view G e a H k(v old_i)op U0)
 (lifted:view G e b H k(v new_i)(d 8)L)
 (body:view G e c H i(v(nc 1))p F)
 (out:view G e d H i(pi(U k)(v new_i))q Y)
 (source:derives G(raw W R))(target:derives G(raw Z P))
 (shift_room:derives G(Le(Workspace.price B)W))(cut_room:derives G(Le(Workspace.price Q)Z))
 (copy_room:derives G(Le W Z))(serial:derives G(Le(ArithmeticSerializationBounds.limit W)Z))
 (old_ranks:derives G(grades W R a alpha beta))(new_ranks:derives G(grades W R b alpha beta))
 (before:derives G(grades Z P c gamma delta))(after:derives G(grades Z P d gamma delta))
 (sort:derives G(row Z P Natural[i;sigma]))(one:derives G(row Z P Natural[nc 1;Succ Zero]))
 (edge:derives G(row W R Shift[Zero;pi(U k)(v old_i);pi(U k)(v new_i)]))
 (code:derives G(row Z P Code[U0]))(size:derives G(Le U0 B))(new_size:derives G(Le L B))
 (fund:derives G(Le U0 Q))(nonempty:derives G(Le(Succ Zero)Q))
 (left_size:derives G(Le F Q))(right_size:derives G(Le Y Q)):
 derives G(And(row W R Shift[Zero;U0;L])(row Z P Substitute[Zero;U0;F;Y])).
Proof.
 pose(up:=Actions.shift source shift_room Zero _ _ _ _ _ _ _ _ _ _ _
   (variable _ _ _ _ _ _ _ _ operand)(variable _ _ _ _ _ _ _ _ lifted)edge
   (and_left _ _ _ old_ranks)(and_left _ _ _ new_ranks)(and_right _ _ _ old_ranks)
   (and_right _ _ _ new_ranks)(zero _ _)size new_size).
 pose(recv:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ copy_room source target up).
 pose(lcode:=ShiftCode.code _ _ _ _ _ _ _ _ source target serial up).
 pose(selected_child:=Readback.tag(Readback.selected(comparison lifted))).
 pose(new:=reference _ _ _ _ _ _ _ _ _ _ out selected_child).
 apply and_intro;[exact up|].
 exact(Actions.substitute target cut_room Zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (variable _ _ _ _ _ _ _ _ body)new recv code lcode (and_left _ _ _ before)(and_left _ _ _ after)
   (and_right _ _ _ before)(and_right _ _ _ after)sort one nonempty fund left_size right_size).
Qed.
Print Assumptions at_binder.
