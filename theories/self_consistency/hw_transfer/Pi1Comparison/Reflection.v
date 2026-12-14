(** Tests can have internal bounded quantifiers and may reuse variables.
    The finite independence condition asks for actual numerical inputs for
    each Boolean row. It says nothing about either proof system. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
From Hw Require Import Theories Syntax Hilbert TheoryHilbertContext ArithmeticSemantics
 HSetSemantics HFiniteMarginSemantics EAInterpretation RelationalInterpretation.
From Pi1Reflection Require StandardPart Predicate Equations.
From EqualityPatterns Require Standard Equivalence Logic.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require UniversalOrder.
From Pi1Comparison Require Import Diagram.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma evaluate atoms p v :
 Predicate.characteristic(body atoms p)v=eval(fun j=>Predicate.characteristic(atoms j)v)p.
Proof. induction p;cbn [body eval Predicate.characteristic];congruence. Qed.

Lemma local_eval v w p (same:forall i,i<width p->v i=w i) :eval v p=eval w p.
Proof.
 induction p;cbn [eval];[apply same;cbn;lia|rewrite IHp;auto|].
 rewrite IHp1,IHp2;[reflexivity| |];intros;apply same;cbn;lia.
Qed.

Definition independent n atoms p := forall v:nat->bool,exists xs:list nat,
 length xs=n /\ forall i,i<width p-> Predicate.characteristic(atoms i)(Ground.assignment xs)=v i.

Lemma bounded_body atoms p (bp:forall i,bounded(atoms i)):bounded(body atoms p).
Proof. induction p;cbn;auto using B_Not,B_Imp. Qed.
Lemma language T atoms p (wf:forall i,formula_wf T(atoms i)=true):formula_wf T(body atoms p)=true.
Proof. induction p;cbn;now rewrite ?IHp,?IHp1,?IHp2. Qed.
Lemma scoped_body n atoms p (sc:forall i,scoped n(atoms i)=true):scoped n(body atoms p)=true.
Proof. induction p;cbn;now rewrite ?IHp,?IHp1,?IHp2. Qed.

Definition proposition n atoms p := hfm_prefix n(body atoms p).
Theorem from_ea two n atoms p (bp:forall i,bounded(atoms i)) (ind:independent n atoms p)
 (source:Provable TEA((if two:bool then ea_double_superexp_translation else ea_superexp_translation)
    (proposition n atoms p))) : forall v,eval v p=true.
Proof.
 intro v;destruct(ind v)as [xs [len same]].
 rewrite <-(local_eval _ v p same),<-evaluate. apply Predicate.correct;[apply bounded_body,bp|].
 apply (Equivalence.open_ea n _ (fun i=>Ground.assignment xs(n+i)) (Ground.assignment xs));[reflexivity|].
 destruct two;[apply ea_double_superexp_translation_standard|apply ea_superexp_translation_standard];apply Standard.sound,source.
Qed.

Theorem from_stage (classic:h_classical) n atoms p m b
 (bp:forall i,bounded(atoms i))(wf:forall i,formula_wf TPred(atoms i)=true)
 (sc:forall i,scoped n(atoms i)=true)(ind:independent n atoms p)
 (value:Transfer.closed_at(Transfer.classifier(proposition n atoms p)m b)) :
 forall v,eval v p=true.
Proof.
 intro v;destruct(ind v)as [xs [len same]]. rewrite <-(local_eval _ v p same),<-evaluate.
 pose(q:=body atoms p). assert (bounds:bounded q)by(apply bounded_body,bp).
 apply Predicate.correct;[exact bounds|].
 apply(proj1(Equations.equation q bounds _)).
 apply(Equations.from_inhabitant classic m b xs q bounds (language _ _ _ wf)).
 - rewrite len;apply scoped_body,sc.
 - unfold Ground.sentence;rewrite len;exact value.
Qed.

Section Hilbert.
Variable T : theory.
Variable atoms : nat->formula.
Hypothesis wf : forall i,formula_wf T(atoms i)=true.
Local Abbreviation D := (theory_context_derives T).
Lemma signs p v G :
 (forall i,i<width p->D G (Logic.lit(v i)(atoms i))) ->
 D G (Logic.lit(eval v p)(body atoms p)).
Proof.
 induction p as [i|p ih|p ih q jh];intro given.
 - apply given;cbn;lia.
 - specialize(ih given). cbn [eval body]. destruct(eval v p);cbn [Logic.lit negb] in *;[|exact ih].
   apply Logic.deny;[apply language,wf|]. eapply Logic.contra;[apply Logic.push;exact ih|apply Logic.top,language,wf].
 - specialize(ih ltac:(intros;apply given;cbn;lia)).
   specialize(jh ltac:(intros;apply given;cbn;lia)).
   cbn [eval body];destruct(eval v p),(eval v q);cbn [Logic.lit negb orb] in *.
   + apply theory_context_weaken;[apply language,wf|exact jh].
   + apply Logic.deny;[cbn;now rewrite !(language T atoms _ wf)|].
     eapply Logic.contra;[eapply TC_mp;[apply Logic.top;cbn;now rewrite !(language T atoms _ wf)|apply Logic.push,ih]|apply Logic.push,jh].
   + apply theory_context_weaken;[apply language,wf|exact jh].
   + apply theory_context_deduction;[apply language,wf|]. apply Logic.absurd;[apply language,wf|].
     apply(Logic.contra T _ (body atoms p));[apply Logic.top,language,wf|apply Logic.push,ih].
Qed.
Lemma prove_body p (yes:forall v,eval v p=true):Provable T(body atoms p).
Proof.
 assert(go:forall j v G,j<=width p->(forall i,j<=i<width p->D G(Logic.lit(v i)(atoms i)))->D G(body atoms p)).
 { induction j as [|j ih];intros v G fit fixed.
   - pose proof(signs p v G ltac:(intros;apply fixed;lia))as h;now rewrite yes in h.
   - apply(Logic.split_case T _ (atoms j));[apply wf|apply language,wf| |];
     [set(bit:=true)|set(bit:=false)];apply(ih(fun i=>if i=?j then bit else v i));[lia| |lia|];
     intros i range;destruct(Nat.eqb_spec i j);subst;cbn [bit Logic.lit];
     first [apply Logic.top;cbn;apply wf|apply Logic.push,fixed;lia]. }
 apply theory_context_empty_provable,(go(width p)(fun _=>false));[lia|intros;lia].
Qed.
End Hilbert.

Lemma map_flat atoms p : StandardPart.flat(body atoms p)=body(fun i=>StandardPart.flat(atoms i))p.
Proof. induction p;cbn [StandardPart.flat body];congruence. Qed.
Lemma map_guard I atoms p :translate I(body atoms p)=body(fun i=>translate I(atoms i))p.
Proof. induction p;cbn [body translate];congruence. Qed.

Theorem proofs n atoms p (wf:forall i,formula_wf TPred(atoms i)=true)(yes:forall v,eval v p=true):
 Provable TEA(StandardPart.flat(proposition n atoms p)) /\
 Provable TEA(ea_superexp_translation(proposition n atoms p)) /\
 Provable TEA(ea_double_superexp_translation(proposition n atoms p)).
Proof.
 split.
 - unfold proposition;induction n;[cbn [hfm_prefix];rewrite map_flat;apply prove_body;auto using StandardPart.language|apply D_Gen,IHn].
 - split;apply UniversalOrder.close;try reflexivity;rewrite map_guard;apply prove_body;try exact yes;
   intro i;apply ea_arithmetic_translate_language;auto;reflexivity.
Qed.

Definition forward two n atoms p m b bp ind source :=
 @Diagram.compile m atoms p n b (@from_ea two n atoms p bp ind source).
Definition reverse (classic:h_classical) n atoms p m b bp wf sc ind value :=
 proofs n atoms p wf (@from_stage classic n atoms p m b bp wf sc ind value).
Print Assumptions forward.
Print Assumptions reverse.

From EqualityPatterns Require FiniteTruth.
From FiniteArithmetic Require Quantifiers.
Lemma core_body atoms p (core:forall i,Quantifiers.core(atoms i)) : Quantifiers.core(body atoms p).
Proof. induction p;cbn;[apply core|apply Quantifiers.negative;assumption|apply Quantifiers.implication;assumption]. Qed.

Theorem from_core n atoms p m b (core:forall i,Quantifiers.core(atoms i))
 (sc:forall i,scoped n(atoms i)=true)(ind:independent n atoms p)
 (typed:Transfer.closed_at(Transfer.classifier(proposition n atoms p)m b)):
 forall v,eval v p=true.
Proof.
 intro v;destruct(ind v)as [xs [len same]].
 destruct(eval v p)eqn:result;[reflexivity|exfalso].
 pose(q:=body atoms p).
 assert(bad:~predicate_arithmetic_denote(Ground.assignment xs)q).
 { rewrite <-(Predicate.correct q (Quantifiers.bounded_core _ (core_body atoms p core))).
   unfold q;rewrite evaluate,(local_eval _ v p same),result;discriminate. }
 apply(Quantifiers.countertuple m xs q (core_body _ _ core) ltac:(rewrite len;apply scoped_body,sc) bad).
 apply(@FiniteTruth.every_level (Ground.sentence xs q) m b);unfold Ground.sentence;rewrite len;exact typed.
Qed.
Print Assumptions from_core.
