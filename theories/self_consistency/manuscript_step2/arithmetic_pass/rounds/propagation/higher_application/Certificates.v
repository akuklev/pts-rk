(** A finite six-rule replay for the closed example. Telescope and grade
    rows are written here. The private donor supplies only the indicated
    Code rows for binder domains, and the original checker supplies raw calls. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.
From ManuscriptArithmeticTyping Require TypingProgram SixCode TypingRows.
From ManuscriptPassLabels Require Quotation CertificateLabels.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptHigherApplication Require ExampleTerms PhysicalPass.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation query:=PhysicalPass.query.
Definition entry:=(TypingProgram.instruction*list term)%type.
Definition regs(w:entry)i:=nth i(snd w)Zero.
Definition head(w:entry):=TypingProgram.head_row(fst w)(regs w).
Definition calls(w:entry):=TypingProgram.original(fst w)(regs w).
Definition children(w:entry):=TypingProgram.recursive_rows(fst w)(regs w).
Definition fee w:=Add(EquationProgram.request(head w))(Quotation.sum(snd w)).
Definition register {n D s T g}(j:@judgment n D s T g):entry:=(SixCode.rule_of j,
 numeral n::SixCode.type_context D::SixCode.grade_context D::SixCode.locals j).
Fixpoint contexts {n}(D:telescope n):list entry:=match D with
 |empty=>[(TypingProgram.ctx_nil,[])]
 |@ScopedEvaluation.extend m E A a=>contexts E++[(TypingProgram.ctx_cons,[numeral m;SixCode.type_context E;SixCode.grade_context E;
 SixCode.wire A;nc a;numeral a;SixCode.erased A])]
 end.
Definition newest {n}(D:telescope n):list entry:=match D with empty=>[]|ScopedEvaluation.extend E A a=>
 [(TypingProgram.grade_zero,[SixCode.grade_context E;numeral a])] end.
Fixpoint trace {n D s T g}(j:@judgment n D s T g):list entry:=(match j with
 |ax_var E _=>contexts E++newest E|ax_sort E _=>contexts E|ax_product E _ _ _ _=>contexts E
 |intro_abs _ _ _ _ _ _ b=>trace b|elim_app _ _ _ _ _ _ _ f u=>trace f++trace u|convert p _=>trace p
 end)++[register j].
Definition stages:=trace(ExampleTerms.source_proof empty)++trace(ExampleTerms.residual_proof empty)++trace(ExampleTerms.exposed_proof empty).
Definition budget:=Quotation.sum(map fee stages).
Definition raw_calls G W R:=forall w,In w stages->forall q,In q(calls w)->derives G(fact R(Succ W)(fst q)(snd q)).
Definition codes G V H:=forall w,In w stages->forall q,In q(children w)->fst q=Code->derives G(fact H(Succ V)(fst q)(snd q)).
Definition posted G V H (q:query):=derives G(fact H(Succ V)(fst q)(snd q)).
Fixpoint ordered (history:list query)(ws:list entry):Prop:=match ws with []=>True|w::rest=>
 (forall q,In q(children w)->fst q=Code \/ In q history) /\ ordered(head w::history)rest end.
Lemma emit G V H W R w (m:derives G(TypingProgram.model V R(Succ W)H))(fit:derives G(Le(fee w)V))
 (test:derives G(TypingRows.condition(fst w)(regs w)))
 (old:forall q,In q(calls w)->derives G(fact R(Succ W)(fst q)(snd q)))
 (kids:forall q,In q(children w)->posted G V H q):posted G V H(head w).
Proof. apply(TypingRows.install G V R(Succ W)H(fst w)(regs w)m).
 - intros i _;exact(transitive _ _ _ _(Quotation.inside G(snd w)i)(transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ _ _)fit)).
 - apply PhysicalPass.project_facts,kids.
 - apply PhysicalPass.project_facts,old.
 - exact test.
 - exact(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)fit).
Qed.
Definition is_code(q:query):{fst q=Code}+{fst q<>Code}.
Proof. destruct q as [op fs];destruct op;first[left;reflexivity|right;discriminate]. Defined.
Lemma replay G W R V H (model:derives G(TypingProgram.model V R(Succ W)H)) (orig:raw_calls G W R)(er:codes G V H):
 forall ws history,(forall w,In w ws->In w stages)->ordered history ws->
 (forall w,In w ws->TypingRows.condition(fst w)(regs w)=Eq Zero Zero)->
 derives G(Le(Quotation.sum(map fee ws))V)->(forall q,In q history->posted G V H q)->
 forall q,In q(map head ws)->posted G V H q.
Proof. induction ws as [|w ws ih];intros history included order conditions room past;[intros q h;contradiction|].
 destruct order as [deps rest]. pose(member:=included w(or_introl eq_refl)).
 assert(current:posted G V H(head w)).
 { apply(emit _ _ _ _ _ _ model);[exact(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)room)|
 rewrite(conditions w(or_introl eq_refl));apply eq_reflexivity|exact(orig w member)|].
 intros q h;destruct(is_code q)as [code|other];[exact(er w member q h code)|apply past;destruct(deps q h)as [c|m];[exact(False_rect _ (other c))|exact m]]. }
 apply PhysicalPass.cons_rows;[exact current|].
 apply(ih(head w::history)(fun t l=>included t(or_intror l))rest(fun t l=>conditions t(or_intror l))
 (transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ _ _)room)).
 apply PhysicalPass.cons_rows;assumption.
Qed.
Local Ltac list_step:=cbn [stages trace contexts newest ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof
 ExampleTerms.body_proof ExampleTerms.value_proof ExampleTerms.argument_proof ExampleTerms.residual_proof List.app].
Lemma well_ordered:ordered [] stages.
Proof. list_step;cbn [ordered];repeat split;try exact I;intros q loc;
 cbn [children register regs SixCode.rule_of SixCode.locals TypingProgram.recursive_rows fst snd nth In]in loc;
 repeat destruct loc as [<-|loc];try contradiction;first[left;reflexivity|right;cbn [In];repeat first[left;reflexivity|right];reflexivity].
Qed.
Lemma conditions w:In w stages->TypingRows.condition(fst w)(regs w)=Eq Zero Zero.
Proof. intro loc;unfold stages in loc;cbn [trace contexts newest ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof ExampleTerms.body_proof ExampleTerms.value_proof ExampleTerms.argument_proof ExampleTerms.residual_proof List.app]in loc;cbn [In]in loc;repeat destruct loc as [<-|loc];first[reflexivity|contradiction]. Qed.
Definition all G W R V H(m:derives G(TypingProgram.model V R(Succ W)H))(old:raw_calls G W R)(domain:codes G V H)
 (space:derives G(Le budget V)):=replay G W R V H m old domain stages [] (fun _ x=>x)well_ordered conditions space ltac:(intros q h;contradiction).

