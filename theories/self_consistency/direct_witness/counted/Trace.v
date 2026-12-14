(** Eleven ordinary rules and four guarded counted rules. The value in
    the guard occurs literally in the child judgment and parent result. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectBinder Require Import Shape.
From DirectCounted Require Import Gate.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition input paired := if paired:bool then Graph.node(Graph.arg 1)(Graph.arg 2) else Graph.zero.
Definition bound paired := if paired:bool then Graph.arg 1 else Graph.zero.
Definition sub paired := Graph.goal(Graph.arg 0)(input paired)(Graph.arg 3).
Definition out paired ok := Graph.goal(Graph.instr 7(Graph.arg 0))(input paired)(Graph.node(Graph.arg 3)(Graph.lit(num(encode_bool ok)))).
Definition names paired := if paired:bool then [0;1;2;3] else [0;3].
Definition generators paired := [(14,Shape.gen(pattern(bound paired)v));(15,Shape.gen(v 3))].
Definition test paired := napps(NClosed Gate.term)[pattern(bound paired)v;v 14;v 3;v 15].
Definition ok_at ok x := if ok:bool then x else nArrow x (NClosed Bottom).
Definition tag paired ok := if paired:bool then (if ok:bool then 51 else 52) else (if ok then 53 else 54).
Definition guards paired ok :=
 [(16,ok_at ok(test paired))].
Definition counted_method paired ok :=
 npis(Retained.fields(names paired)++generators paired++guards paired ok)
 (nArrow(judgment(sub paired))(judgment(out paired ok))).
Definition extra paired ok := (tag paired ok,counted_method paired ok).
Definition cases := (30,nArrow Run.C(NSort 5))::map(fun r=>(ntag r,rule_type r))ops++
 [extra true true;extra true false;extra false true;extra false false].
Definition arguments := map(fun x=>v(fst x))cases.
Definition family := close(NLam 70 Run.C(npis cases(NApp(v 30)(v 70))))eq_refl.
Definition at_ {n}(j:Term nat n) := app(lift_closed family)j.
Definition premise p := NApp(NClosed family)(pattern p v).
Lemma ranked : Typed ε family(Arrow Run.cell(𝓤 8)).
Proof. Retained.check_term. Qed.

Definition ordinary r :=
 nlams(List.combine(hypotheses r)(map premise(earlier(schema r)))++cases)
 (napps(v(ntag r))(map v(Run.args r)++map(fun i=>napps(v i)arguments)(hypotheses r))).
Definition statement {n}(rho:nat->Term nat n) r :=
 fold_right Arrow (at_(Run.interpret rho(conclusion(schema r))))
 (map(fun p=>at_(Run.interpret rho p))(earlier(schema r))).
Lemma open_rule r : Typed (Run.context 7)(Run.compile_open(ordinary r))(statement Run.variable r).
Proof. destruct r. all: eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Lemma ground r xs : Typed ε (replace(fun i=>Run.values xs(Run.number i))(Run.compile_open(ordinary r)))
 (statement(Run.values xs)r).
Proof.
 pose proof(typing_replace _ _ _ (open_rule r) 0 ε (fun i=>Run.values xs(Run.number i))) as H.
 specialize(H ltac:(intro i;rewrite Run.context_type;unfold cell_at;rewrite replace_lift_closed,lift_closed_zero;apply Run.quote_typed)).
 destruct r;cbn [statement schema earlier conclusion map fold_right Run.interpret] in *;
 repeat rewrite replace_arrow in H;unfold at_,Run.combine in *;repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H;exact H.
Qed.
Definition certified j := {t:closed_term|Typed ε t(at_(Run.quote j))}.
Fixpoint feed xs ps j f (T:Typed ε f(fold_right Arrow(at_(Run.quote j))(map(fun p=>at_(Run.quote(fill p xs)))ps)))
 (kids:proofs certified xs ps) : certified j.
Proof. destruct ps;[exact(exist _ f T)|]. destruct kids as [[q Q] rest].
 exact(feed xs ps j(app f q)(arrow_application _ _ _ _ _ T Q)rest). Defined.
Definition put r xs (_:length xs=arity(schema r)) (kids:proofs certified xs(earlier(schema r))) :
 certified(fill(conclusion(schema r))xs).
Proof. pose proof(ground r xs) as T;unfold statement in T;rewrite fill_quote in T.
 erewrite map_ext in T by (intro;rewrite fill_quote;reflexivity). exact(feed xs _ _ _ T kids). Defined.
Print Assumptions ranked.
Print Assumptions put.
