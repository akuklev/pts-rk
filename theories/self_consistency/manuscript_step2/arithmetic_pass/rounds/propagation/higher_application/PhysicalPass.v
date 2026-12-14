(** Replay the literal degree-three pass rows, in dependency order. Only
    original Natural, Maximum and Substitute calls are external. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticNumeralDeductions ArithmeticCallArguments ArithmeticAdditionOrder ArithmeticDigitBounds.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require Quotation.
From ManuscriptWeakHead Require ScopedEvaluation.
From ManuscriptHigherApplication Require ExampleTerms.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ap:=TypingProgram.ap. Local Abbreviation lam:=TypingProgram.lam.
Definition entry:=(instruction*list term)%type.
Definition regs (w:entry) i:=nth i(snd w)Zero.
Definition head (w:entry):=(operation(fst w),project(regs w)(fst w)).
Definition req (w:entry):=inner(fst w)(regs w).
Definition calls (w:entry):=original(fst w)(regs w).
Definition fee w:=Add(invoke(fst(head w))(snd(head w)))(Quotation.sum(snd w)).
Definition budget ws:=Quotation.sum(map fee ws).
Definition supported G W R ws:=forall w,In w ws->forall q,In q(calls w)->derives G(fact R(Succ W)(fst q)(snd q)).
Definition d:=numeral 3. Definition z:=TypingProgram.var(nc 0).
Definition a0:=SixCode.wire(@ExampleTerms.base 0). Definition a2:=SixCode.wire(@ExampleTerms.second 0).
Definition aw:=SixCode.wire(@ExampleTerms.argument 0). Definition vw:=SixCode.wire(@ExampleTerms.value 0).
Definition tag a b:=SubjectTags.grades(nc a)(nc b).
Definition vh:=lam(tag 0 0)z. Definition ah:=lam(tag 1 1)z.
Definition fb:=ap z vw. Definition fh:=ap z vh.
Definition ex:=lam a2 fb. Definition eh:=lam(tag 2 1)fh.
Definition gn:=lam a0 ex. Definition gh:=lam(tag 0 3)eh.
Definition idrow A h:entry:=(body_pass,[d;A;z;h;z;z;z;Zero]).
Definition binder A h s l c:entry:=(body_pass,[d;A;s;h;l;s;l;c]).
Definition approw f h u v f' h' i u' v' j x y flag:entry:=
 (children_pass,[d;f;u;h;v;f';h';i;u';v';j;x;y;flag]).
Definition hit A a b body marks u v x y:entry:=
 (compare DegreeProgram.hit,[d;A;body;nc a;nc b;marks;u;v;numeral a;numeral b;d;x;y]).
Definition total flag j i:=Add flag(Add j i).
Definition bcount:=total Zero Zero Zero.
Definition icount:=total(numeral 1)Zero bcount.
Definition count:=total(numeral 1)Zero icount.
Definition output:=ap aw vw. Definition output_marks:=ap ah vh.
Definition stages:list entry:=[
 (frozen index,[d;nc 0;Zero;z]);idrow a0(tag 0 0); idrow(SixCode.wire(@ExampleTerms.first 0))(tag 1 1);
 (rigid index,[d;nc 0;Zero;z;vw;vh]);approw z z vw vh z z Zero vw vh Zero fb fh Zero;
 binder a2(tag 2 1)fb fh bcount;binder a0(tag 0 3)ex eh bcount;
 (frozen universe,[d;nc 0;Zero;a0]);
 hit a0 0 3 ex eh a0 a0 ex eh;approw gn gh a0 a0 gn gh bcount a0 a0 Zero ex eh(numeral 1);
 hit a2 2 1 fb fh aw ah output output_marks;
 approw(ap gn a0)(ap gh a0)aw ah ex eh icount aw ah Zero output output_marks(numeral 1)].
Lemma project_facts G H m qs (get:forall q,In q qs->derives G(fact H m(fst q)(snd q))):
 derives G(PassRows.facts H m qs).
Proof. induction qs as [|p qs ih];[apply eq_reflexivity|apply and_intro;[apply(get p);left;reflexivity|apply ih;intros q h;apply get;right;exact h]]. Qed.
Definition post G V H w:=derives G(fact H(Succ V)(fst(head w))(snd(head w))).
Lemma emit G V H W R w (M:derives G(table V W R H))(ok:valid(fst w))(space:derives G(Le(fee w)V))
 (tested:derives G(condition(fst w)(regs w)))(original:forall q,In q(calls w)->derives G(fact R(Succ W)(fst q)(snd q)))
 (children:forall q,In q(req w)->derives G(fact H(Succ V)(fst q)(snd q))):post G V H w.
Proof. eapply PassRows.install;[exact ok|exact M| | |apply project_facts,children|apply project_facts,original|exact tested].
 - intros i _;exact(transitive _ _ _ _(Quotation.inside G(snd w)i)(transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ _ _)space)).
 - exact(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)space).
Qed.
Fixpoint ordered (history:list entry) (ws:list entry):Prop:=match ws with []=>True|w::rest=>
 (forall q,In q(req w)->In q(map head history)) /\ ordered(w::history)rest end.
Definition query:=(opcode*list term)%type.
Lemma equal_query(x y:query):{x=y}+{x<>y}.
Proof. decide equality;[apply list_eq_dec;decide equality;apply PeanoNat.Nat.eq_dec|decide equality]. Defined.
Lemma cons_rows G V H p ps (one:derives G(fact H(Succ V)(fst p)(snd p)))
 (more:forall q:query,In q ps->derives G(fact H(Succ V)(fst q)(snd q))):
 forall q:query,In q(p::ps)->derives G(fact H(Succ V)(fst q)(snd q)).
Proof. intros q loc;destruct(equal_query p q)as [<-|different];[exact one|apply more;destruct loc;congruence]. Qed.
Fixpoint valid_list G ws:Type:=match ws with []=>unit|w::rest=>
 ((valid(fst w)*derives G(condition(fst w)(regs w)))*valid_list G rest)%type end.
Lemma run G V H W R history ws (M:derives G(table V W R H))(fund:derives G(Le(budget ws)V))
 (tested:valid_list G ws)(original:supported G W R ws)(plan:ordered history ws)
 (past:forall q:query,In q(map head history)->derives G(fact H(Succ V)(fst q)(snd q))):
 forall q:query,In q(map head ws)->derives G(fact H(Succ V)(fst q)(snd q)).
Proof. revert history plan past;induction ws as [|w ws ih];intros history plan past;[intros q h;contradiction|].
 destruct plan as [prior rest]. destruct tested as [[ok check] more]. assert(current:post G V H w).
 { apply(emit _ _ _ _ _ _ M ok);[|exact check|apply original;left;reflexivity|intros q h;apply past,prior,h].
   exact(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)fund). }
 apply cons_rows;[exact current|].
 apply(ih (transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ _ _)fund)more(fun t l=>original t(or_intror l))(w::history)rest).
 apply cons_rows;assumption.
Qed.
Lemma checked_order:ordered [] stages.
Proof. unfold stages;cbn [ordered];repeat split;try exact I;
 intros q h;cbn [req idrow binder approw hit inner regs fst snd nth In]in h;
 repeat destruct h as [<-|h];try contradiction;cbn [map In];intuition (solve [reflexivity]).
Qed.
Lemma conditions G:valid_list G stages.
Proof. unfold stages;cbn [valid_list];repeat split;try exact tt;try apply eq_reflexivity;
 unfold valid,instructions;cbn;intuition congruence. Qed.
Definition parent:=approw(ap gn a0)(ap gh a0)aw ah ex eh icount aw ah Zero output output_marks(numeral 1).
Definition operator_step:=approw gn gh a0 a0 gn gh bcount a0 a0 Zero ex eh(numeral 1).
Definition literal_result V H:=And
 (pass V H d(ap gn a0)(ap gh a0)ex eh icount)
 (And(link V H d ex eh aw ah output output_marks(numeral 1))
 (pass V H d (SixCode.wire(@ExampleTerms.source 0))(Quotation.labelled(ExampleTerms.source_proof ScopedEvaluation.empty))
 (SixCode.wire(@ExampleTerms.residual 0))(Quotation.labelled(ExampleTerms.residual_proof ScopedEvaluation.empty))count)).
Theorem replay G W R V H (M:derives G(table V W R H))(fund:derives G(Le(budget stages)V))
 (orig:supported G W R stages):derives G(literal_result V H).
Proof. pose(all:=run G V H W R [] stages M fund(conditions G)orig checked_order ltac:(intros w h;contradiction)).
 apply and_intro;[apply(all(head operator_step))|apply and_intro;[apply(all(head(hit a2 2 1 fb fh aw ah output output_marks)))|apply(all(head parent))]];
 unfold stages;cbn [map In];intuition (solve [reflexivity]).
Qed.
Lemma exact_count G:derives G(Eq count(numeral 2)).
Proof.
 assert(b:derives G(Eq bcount Zero))by(eapply ArithmeticEquality.ArithmeticEquality.transitivity;
 [apply ArithmeticEquality.ArithmeticEquality.addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero]).
 assert(i:derives G(Eq icount(numeral 1)))by(eapply ArithmeticEquality.ArithmeticEquality.transitivity;
 [apply ArithmeticEquality.ArithmeticEquality.addition_right,ArithmeticEquality.ArithmeticEquality.addition_right,b|
 eapply ArithmeticEquality.ArithmeticEquality.transitivity;[apply ArithmeticEquality.ArithmeticEquality.addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero]]).
 unfold count,total;eapply ArithmeticEquality.ArithmeticEquality.transitivity;
 [apply ArithmeticEquality.ArithmeticEquality.addition_right,ArithmeticEquality.ArithmeticEquality.addition_right,i|].
 eapply ArithmeticEquality.ArithmeticEquality.transitivity;
 [apply ArithmeticEquality.ArithmeticEquality.addition_right;exact(ArithmeticNumeralDeductions.add 0 1 G)|exact(ArithmeticNumeralDeductions.add 1 1 G)].
Qed.
