(** Re-use the genuine declaration as the sole child of context extension.
    The sort rank value is decoded from the old formation, including when
    its final typing rule was conversion. *)
From Stdlib Require Import List.
From ManuscriptSingleWeakening Require Tags Graft SortOccurrence.
From ManuscriptArithmeticElaboration Require Classifier SourceGrade.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptFormationDepth Require SymbolicRules.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require CostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation price:=Workspace.price.
Local Abbreviation ctx:=SymbolicRules.extend.
Local Abbreviation env:=(nat->term).
Definition output W R V H (x:env):=And(row W R Tree[Graft.key x;tj(x 3)(ext(x 1)(x 4))(U(x 9))(U(nc 0))])
 (Depth.tree V H(Graft.key x)(Graft.height x)).
Lemma decode G W R V H B (x:env)
 (raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
 (rw:derives G(Le(price(price B))W))(dw:derives G(Le(price(price(price B)))V))
 (fit:Workspace.small G x B)(guards:CostProgram.facts G W R(SymbolicRules.guards ctx x))
 (decl:derives G(row W R Tree[x 7;SymbolicRules.premise ctx x]))
 (ht:derives G(Depth.tree V H(x 7)(x 8)))(number:derives G(SourceGrade.value W R(x 9))):
 derives G(output W R V H x).
Proof.
 apply(Classifier.with_value G W R(x 9)_ number);intros J f move v decoded.
 pose(y:=RoundLogic.mapped(rn f)x).
 pose proof(move _ raw)as M;rewrite model_rename in M.
 pose proof(move _ measures)as D;rewrite Depth.model_ren in D.
 pose proof(move _ rw)as small;pose proof(move _ dw)as large.
 unfold price in small,large;cbn [rename_formula]in small,large;
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in small;
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in large.
 destruct guards as [num [context [scope [grade [next _]]]]].
 assert(gs:CostProgram.facts J(rn f W)(rn f R)(SymbolicRules.guards ctx y)).
 { assert(push:forall op t u,derives G(row W R op[t;u])->derives J(row(rn f W)(rn f R)op[rn f t;rn f u])).
   { intros op t u old;pose proof(move _ old)as z;rewrite fact_rename in z;exact z. }
   exact(push _ _ _ num,(push _ _ _ context,(push _ _ _ scope,(push _ _ _ grade,(push _ _ _ next,tt))))). }
 pose proof(move _ decl)as child;rewrite fact_rename in child.
 pose proof(move _ ht)as height;unfold Depth.tree in height;rewrite DepthView.row_ren in height.
 unfold output;cbn [rename_formula];unfold Depth.tree;rewrite fact_rename,DepthView.row_ren.
 exact(Graft.write J(rn f W)(rn f R)(rn f V)(rn f H)(rn f B)y v M D small large(fun i=>move _ (fit i))gs decoded child height).
Qed.

Definition inputs(b:env)n ds T a g q h u:=SymbolicRules.get[b 10;b 11;n;ds;T;a;g;q;h;u].
Theorem chosen G (b:env) n ds T a g q full marks dh u t' p A l level h B
 (x:=inputs b n ds T a g q dh u)
 (after:=BinderStep.next b ds T full g)
 (orig:derives G(model(b 0)(b 1)(Succ(b 0))))(tagger:derives G(SubjectTags.model(Storage.ceiling(b 0))(b 2)))
 (depth:derives G(Depth.model(b 4)(b 5)))(dest:derives G(model(b 6)(b 7)(Succ(b 6))))
 (shift_room:derives G(Le(b 0)(b 6)))(rw:derives G(Le(price(price B))(b 0)))
 (dw:derives G(Le(price(price(price B)))(b 4)))(fit:Workspace.small G x B)
 (cap:derives G(Le(Succ(Succ dh))(b 3)))
 (num:derives G(row(b 0)(b 1)Natural[b 10;n]))(cx:derives G(row(b 0)(b 1)Context[n;b 11]))
 (scope:derives G(row(b 0)(b 1)Scope[n;T]))(next:derives G(row(b 0)(b 1)Natural[ds;Succ n]))
 (declaration:derives G(BinderStep.chosen b T a q full marks g dh))
 (old:derives G(BinderStep.chosen b(U u)(nc 0)p A l level h))(shift:derives G(row(b 0)(b 1)Shift[Zero;U u;t'])):
 derives G(And(BinderStep.chosen after t' (nc 0)(Graft.key x)(U u)SubjectTags.zero_sort level(Graft.height x))
 (row(b 6)(b 7)Shift[Zero;A;U u])).
Proof.
 pose(F:=and_left _ _ _ old);pose(E:=and_left _ _ _ declaration).
 pose(info:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ orig tagger(and_left _ _ _ F)).
 pose(action:=Tags.sort _ _ _ _ _ _ _ _ _ _ orig tagger dest shift_room old shift).
 pose(rows:=decode G(b 0)(b 1)(b 4)(b 5)B x orig depth rw dw fit
 (num,(cx,(scope,(and_left _ _ _(and_right _ _ _ E),(next,tt))))) (and_left _ _ _ E)
 (and_left _ _ _(and_right _ _ _ declaration))(and_right _ _ _ info)).
 pose(written:=and_left _ _ _ rows).
 pose(packet:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ orig tagger written).
 apply and_intro;[|exact(and_right _ _ _(and_right _ _ _ action))].
 apply and_intro;[|exact(and_intro _ _ _ (and_right _ _ _ rows)cap)].
 apply and_intro.
 - eapply two_equal;[apply eq_reflexivity| |exact written].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;try apply eq_reflexivity.
   exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _ action)).
 - exact(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ F))(and_left _ _ _ packet)).
Qed.
Print Assumptions chosen.
