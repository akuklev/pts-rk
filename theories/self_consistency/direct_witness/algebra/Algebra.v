(** Evaluate the data fields in the observer's algebra before applying a
    Horn method. The eleven clauses, programs, and inputs are unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Graph Retained.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.

Definition algebra := [(80,NSort 2);(81,v 80);(82,nArrow(v 80)(nArrow(v 80)(v 80)))].
Definition cell := close (npis algebra (v 80)) eq_refl.
Definition C := NClosed cell.
Definition read x := napps x (map v [80;81;82]).
Definition empty := close(nlams algebra(v 81)) eq_refl.
Definition fork_term := close(nlams ([(0,C);(1,C)]++algebra) (napps(v 82)[read(v 0);read(v 1)])) eq_refl.
Definition join {n}(l r:Term nat n) := app(app(lift_closed fork_term)l)r.
Fixpoint quote t : closed_term := match t with tip=>empty|fork l r=>join(quote l)(quote r) end.
Lemma empty_typed : Typed ε empty cell. Proof. Retained.check_term. Qed.
Lemma fork_typed : Typed ε fork_term (Arrow cell(Arrow cell cell)). Proof. Retained.check_term. Qed.
Lemma quote_typed t : Typed ε (quote t) cell.
Proof.
 induction t;[apply empty_typed|]. cbn [quote];unfold join;rewrite lift_closed_zero.
 eapply arrow_application;[eapply arrow_application;[apply fork_typed|exact IHt1]|exact IHt2].
Qed.

Fixpoint field (p:pat) (rho:nat->named) := match p with
 | lit x=>read(NClosed(quote x)) | Graph.arg i=>rho i
 | node l r=>napps(v 82)[field l rho;field r rho] end.
Definition conclusion_at rho p := NApp(v 83)(field p rho).
Definition rule_args r := map (fun i=>(i,v 80))(Run.args r).
Definition method r := npis (rule_args r)
 (fold_right nArrow (conclusion_at v (conclusion(schema r))) (map (conclusion_at v)(earlier(schema r)))).
Inductive reading := shallow | implications.
Definition level k := match k with shallow=>1|implications=>5 end.
Definition slots k := algebra ++ [(83,nArrow(v 80)(NSort(level k)))] ++ map (fun r=>(ntag r,method r))ops.
Definition relation k := close(NLam 70 C (npis (slots k)(NApp(v 83)(read(v 70))))) eq_refl.
Definition at_row k {n}(j:Term nat n) := app(lift_closed (relation k))j.
Definition row {n} := @at_row shallow n.
Definition premise k (p:pat) := NApp(NClosed (relation k))
 ((fix syntax (p:pat) := match p with lit x=>NClosed(quote x)|Graph.arg i=>v i
   |node l r=>napps(NClosed fork_term)[syntax l;syntax r] end) p).
Definition instantiate k r := nlams (List.combine(hypotheses r)(map (premise k)(earlier(schema r))) ++ slots k)
 (napps(v(ntag r))(map (fun i=>read(v i))(Run.args r) ++
 map(fun i=>napps(v i)(map(fun s=>v(fst s))(slots k)))(hypotheses r))).
Lemma ranked k : Typed ε (relation k) (Arrow cell(𝓤 (match k with shallow=>4|implications=>7 end))).
Proof. destruct k;Retained.check_term. Qed.

Fixpoint context k : Ctx nat k := match k with 0=>ε|S i=>context i & lift_closed cell end.
Fixpoint syntax {n} (rho:nat->Term nat n) p := match p with
 |lit x=>lift_closed(quote x)|Graph.arg i=>rho i|node a b=>join(syntax rho a)(syntax rho b) end.
Definition statement k {n} (rho:nat->Term nat n) r :=
 fold_right Arrow (at_row k (syntax rho(conclusion(schema r))))
 (map(fun p=>at_row k (syntax rho p))(earlier(schema r))).
Lemma open_rule k r : Typed (context 7) (Run.compile_open(instantiate k r))(statement k Run.variable r).
Proof.
 destruct r,k. all: eapply (HeadConversionCheck.infer_from_sorted 1024);
 [apply (RkCheck.check_ctx_sound 1024);vm_compute;reflexivity
 |eapply (HeadConversionCheck.infer_sound 1024);[apply (RkCheck.check_ctx_sound 1024);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity].
Qed.
Definition values xs i := quote(nth i xs tip).
Lemma lookup k (i:Fin k) : context k !! i=lift_closed cell.
Proof.
 induction i;[symmetry;apply lift_closed_shift|]. change(shift(context _ !! i)=lift_closed cell).
 rewrite IHi;symmetry;apply lift_closed_shift.
Qed.
Lemma ground k r xs : Typed ε (replace(fun i=>values xs (Run.number i))(Run.compile_open(instantiate k r)))
 (statement k (values xs)r).
Proof.
 pose proof(typing_replace _ _ _ (open_rule k r) 0 ε (fun i=>values xs (Run.number i))) as H.
 specialize(H ltac:(intro i;rewrite lookup,replace_lift_closed,lift_closed_zero;apply quote_typed)).
 destruct r;cbn [statement schema conclusion earlier map fold_right syntax] in *;
 unfold at_row,join in *;repeat rewrite replace_arrow in H;repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H;exact H.
Qed.
Lemma filled xs p : syntax(values xs)p=quote(fill p xs).
Proof. induction p;cbn;[apply lift_closed_zero|reflexivity|now rewrite IHp1,IHp2]. Qed.
Definition evidence k j := {t:closed_term|Typed ε t(at_row k (quote j))}.
Fixpoint supply k xs ps j f (T:Typed ε f(fold_right Arrow(at_row k (quote j))(map(fun p=>at_row k (quote(fill p xs)))ps)))
 (kids:proofs (evidence k) xs ps) : evidence k j.
Proof.
 destruct ps;[exact(exist _ f T)|]. destruct kids as [[x X] rest].
 exact(supply k xs ps j (app f x)(arrow_application _ _ _ _ _ T X)rest).
Defined.
Definition put k r xs (_:length xs=arity(schema r)) (kids:proofs (evidence k) xs(earlier(schema r))) :
 evidence k (fill(conclusion(schema r))xs).
Proof.
 pose proof(ground k r xs) as T;unfold statement in T;rewrite filled in T.
 erewrite map_ext in T by (intro;rewrite filled;reflexivity).
 exact(supply k xs _ _ _ T kids).
Defined.
Definition evaluation k := Graph.evaluate (evidence k) (put k).
Definition actual := evaluation shallow.
Print Assumptions ranked.
Print Assumptions open_rule.
Print Assumptions evaluation.
