(** Write an original application's two selected tagger wires. Its typed
    children can come from independent raw, six-rule and label checkers. *)
From Stdlib Require Import List.
From ManuscriptSourceWrites Require ApplicationWrite.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptReachPrincipal Require PrincipalInput.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptUntaggedEquality Require StagePrices.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticModelCarrier ArithmeticSubstitutionModelRecovery
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation pair:=CertificateLabels.paired.
Record bank G (p:env):Type:=Bank {
 original:derives G(raw(p 0)(p 1));
 typing:derives G(TypingProgram.model(p 2)(p 1)(Succ(p 0))(p 3));
 marks:derives G(CertificateLabels.model(p 4)(p 5))
}.
Arguments original {_ _}.
Arguments typing {_ _}.
Arguments marks {_ _}.
Record within G (p:env) z:Type:=Within {rw:le G(p 0)z;sw:le G(p 2)z;lw:le G(p 4)z}.
Arguments rw {_ _ _}.
Arguments sw {_ _ _}.
Arguments lw {_ _ _}.
Definition equal_width w r h k i:=nth i[w;r;w;h;w;k]Zero.
Definition registers (a t:env) D E ac bc A B cp cq i j r k:=nth k[a 2;D;E;ac;bc;A;B;t 9;t 11;cp;cq;i;j;r]Zero.
Lemma transport G V H L K n D E c s x l m T g
 (one:derives G(Eq s x))(two:derives G(Eq l m))(P:derives G(pair L K V H n D E c s l T g)):
 derives G(pair L K V H n D E c x m T g).
Proof.
 apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;T;g]);[repeat split;first[exact one|apply eq_reflexivity|exact tt]|exact(and_left _ _ _ P)].
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)two(and_right _ _ _ P)).
Qed.
Theorem from_site G e tags c d C s T x l a t D E ac bc A B cp cq i j r f u dst base Q O H K Z
 (v:=registers a t D E ac bc A B cp cq i j r)
 (view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (src:derives G(raw(e 0)(e 1)))(num:derives G(ApplicationWrite.grades(e 0)(e 1)v))
 (fn_bank:bank G f)(arg_bank:bank G u)(mid:bank G(equal_width Q O H K))(dest:bank G dst)
 (fn_size:within G f base)(arg_size:within G u base)(old:le G(e 0)Q)(grow:le G base Q)
 (scope_bill:le G(ArithmeticSubstitutionModelRecovery.syntax_limit base)Q)
 (cut_bill:le G(ArithmeticTermTowerBounds.iterate StagePrices.raw Q)(dst 0))
 (vfit:le G(PhysicalWrites.width(dst 0))(dst 2))(lfit:le G(PhysicalWrites.width(dst 0))(dst 4))
 (fn:derives G(ApplicationWrite.fn(f 4)(f 5)(f 2)(f 3)v(t 10)))
 (arg:derives G(ApplicationWrite.arg(u 4)(u 5)(u 2)(u 3)v(t 12)))
 (use:forall J h X,mv G J h->le J X(rn h(dst 0))->derives J(ApplicationWrite.cut(rn h(dst 0))(rn h(dst 1))(act h v)X)->
 derives J(pair(rn h(dst 4))(rn h(dst 5))(rn h(dst 2))(rn h(dst 3))(rn h(a 2))(rn h D)(rn h E)
  (rn h(ApplicationWrite.proof v))(rn h x)(rn h l)X(rn h j))->derives J(rename_formula h Z)):derives G Z.
Proof.
 pose(F:=and_left _ _ _ fn). pose(U:=and_left _ _ _ arg).
 pose(fw:=fun i (h:le G i base)=>transitive _ _ _ _ h grow).
 pose(fn':=PrincipalInput.copy_pair _ _ _ _ _ _ _ Q O Q H Q K _ _ _ _ _ _ _ _
   (original fn_bank)(typing fn_bank)(marks fn_bank)(original mid)(typing mid)(marks mid)
   (fw _ (rw fn_size))(fw _ (sw fn_size))(fw _ (lw fn_size))fn).
 pose(arg':=PrincipalInput.copy_pair _ _ _ _ _ _ _ Q O Q H Q K _ _ _ _ _ _ _ _
   (original arg_bank)(typing arg_bank)(marks arg_bank)(original mid)(typing mid)(marks mid)
   (fw _ (rw arg_size))(fw _ (sw arg_size))(fw _ (lw arg_size))arg).
 pose(paidF:=fun k=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ k F)(sw fn_size)).
 pose(paidU:=fun k=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ k U)(sw arg_size)).
 pose(product:=ApplicationScope.recover G true _ _ _ _ Q O base _ _ _ _ _ _ _ (original fn_bank)(typing fn_bank)F
  (original mid)scope_bill(paidF 0)(paidF 5)).
 pose(sc:=ApplicationScope.recover G false _ _ _ _ Q O base _ _ _ _ _ _ _ (original arg_bank)(typing arg_bank)U
  (original mid)scope_bill(paidU 0)(paidU 4)).
 pose(body:=and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode Q O(a 2)_ B(original mid)product)).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G(e 0)Q(e 1)O k xs old src(original mid)).
 assert(grades:derives G(ApplicationWrite.grades Q O v)).
 { exact(and_intro _ _ _ (copy _ _ (and_left _ _ _ num))(and_intro _ _ _ (copy _ _ (and_left _ _ _(and_right _ _ _ num)))(copy _ _ (and_right _ _ _(and_right _ _ _ num))))). }
 eapply(ApplicationWrite.from_scopes G Q O Q H Q K Q(dst 0)(dst 1)(dst 2)(dst 3)(dst 4)(dst 5)v(t 10)(t 12)Z
  (original mid)(original dest)(typing mid)(typing dest)(marks mid)(marks dest)(reflexive _ _)(reflexive _ _)(reflexive _ _)cut_bill vfit lfit fn' arg' grades sc body).
 intros J h X m bound cut written;apply(use J h X m bound cut).
 pose proof(m _ (SelectedNode.full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view))as sx.
 pose proof(m _ (SelectedNode.labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view))as sl.
 change(derives J(Eq(rn h(TypingProgram.ap(t 9)(t 11)))(rn h x)))in sx.
 change(derives J(Eq(rn h(TypingProgram.ap(t 10)(t 12)))(rn h l)))in sl.
 unfold TypingProgram.ap in sx,sl;rewrite ArithmeticBinaryConstructors.binary_rename in sx,sl.
 unfold ApplicationWrite.proof;rewrite LabelViews.code_ren.
 exact(transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sl written).
Qed.
Print Assumptions from_site.
