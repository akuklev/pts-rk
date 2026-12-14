(** Church erasures of all binder domains used in the grade-three example. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticOrderDeductions.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows SixCode.
From ManuscriptPassLabels Require Quotation.
From ManuscriptHigherApplication Require ExampleTerms Certificates PhysicalPass RawServices.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation posted:=Certificates.posted.
Definition base n:Certificates.entry:=(TypingProgram.erase_sort,[numeral n;nc 0;Zero;nc 3]).
Definition square n a (s:expr 0):Certificates.entry:=
 let A:=SixCode.wire s in let E:=SixCode.erased s in
 (TypingProgram.erase_pi,[numeral n;nc a;nc a;A;A;numeral a;numeral a;nc(TaggedSyntax.index a);nc(TaggedSyntax.index a);
 E;E;E;TypingProgram.lam TypingProgram.dummy E]).
Definition first n:=square n 0 ExampleTerms.base.
Definition second n:=square n 1 ExampleTerms.first.
Definition stages:=[base 0;base 1;base 2;base 3;first 0;first 1;first 2;second 0;second 1].
Definition budget:=Quotation.sum(map Certificates.fee stages).
Definition donors:=[RawServices.natural 0;RawServices.natural 3;RawServices.natural 1;RawServices.natural 4;
 RawServices.shift(erase (@ExampleTerms.base 0));RawServices.shift(abs(erase (@ExampleTerms.base 1)));
 RawServices.shift(erase (@ExampleTerms.first 0));RawServices.shift(abs(erase (@ExampleTerms.first 1)))].
Fixpoint ordered history (ws:list Certificates.entry):Prop:=match ws with []=>True|w::rest=>
 (forall q,In q(Certificates.children w)->In q history) /\ ordered(Certificates.head w::history)rest end.
Local Ltac choose_member:=cbn [In map];repeat first[left;reflexivity|right];reflexivity.
Lemma order:ordered [] stages.
Proof. unfold stages;cbn [ordered];repeat split;try exact I;intros q m;
 cbn [Certificates.children base first second square fst snd TypingProgram.recursive_rows Certificates.regs nth In]in m;
 repeat destruct m as [<-|m];try contradiction;choose_member. Qed.
Lemma originals w q:In w stages->In q(Certificates.calls w)->In q(map RawServices.ask donors).
Proof. intro wloc;cbn [stages In]in wloc;repeat destruct wloc as [<-|wloc];try contradiction;intro m;
 cbn [Certificates.calls TypingProgram.original base first second square fst snd Certificates.regs nth In]in m;
 repeat destruct m as [<-|m];try contradiction;unfold donors;choose_member. Qed.
Lemma conditions w:In w stages->TypingRows.condition(fst w)(Certificates.regs w)=Eq Zero Zero.
Proof. intro m;cbn [stages In]in m;repeat destruct m as [<-|m];first[reflexivity|contradiction]. Qed.
Lemma replay G W R V H (six:derives G(TypingProgram.model V R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (room:derives G(Le(RawServices.cost donors)W)): forall ws history,
 (forall w,In w ws->In w stages)->ordered history ws->derives G(Le(Quotation.sum(map Certificates.fee ws))V)->
 (forall q,In q history->posted G V H q)->forall q,In q(map Certificates.head ws)->posted G V H q.
Proof. induction ws as [|w ws ih];intros history incl plan fit past;[intros q m;contradiction|].
 destruct plan as [deps more]. pose(wloc:=incl w(or_introl eq_refl)).
 assert(this:posted G V H(Certificates.head w)).
 { apply(Certificates.emit G V H W R w six (RawServices.left _ _ _ _ fit)).
   - rewrite(conditions w wloc);apply eq_reflexivity.
   - intros q m;apply(RawServices.deliver G W R donors raw room q),(originals _ _ wloc m).
   - intros q m;apply past,deps,m. }
 apply PhysicalPass.cons_rows;[exact this|].
 apply(ih(Certificates.head w::history)(fun u m=>incl u(or_intror m))more(RawServices.right _ _ _ _ fit)).
 apply PhysicalPass.cons_rows;assumption.
Qed.
Lemma domains w q:In w Certificates.stages->In q(Certificates.children w)->fst q=Code->In q(map Certificates.head stages).
Proof. intro loc;cbn [Certificates.stages Certificates.trace Certificates.contexts Certificates.newest
 ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof ExampleTerms.body_proof
 ExampleTerms.value_proof ExampleTerms.argument_proof ExampleTerms.residual_proof List.app In]in loc;
 repeat destruct loc as [<-|loc];try contradiction;intro m;
 cbn [Certificates.children Certificates.register Certificates.regs SixCode.rule_of SixCode.locals TypingProgram.recursive_rows fst snd nth In]in m;
 repeat destruct m as [<-|m];try contradiction;intro op;try discriminate;unfold stages;choose_member.
Qed.
Theorem from_models G W R V H(raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (room:derives G(Le(RawServices.cost donors)W))(space:derives G(Le budget V)):Certificates.codes G V H.
Proof. intros w loc q m op;apply(replay G W R V H six raw room stages [] (fun _ x=>x) order space ltac:(intros t f;contradiction)),
 (domains w q loc m op). Qed.
Print Assumptions from_models.
