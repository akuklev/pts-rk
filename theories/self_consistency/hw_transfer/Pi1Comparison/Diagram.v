(** Propositional combinations of arithmetic tests, compiled directly in the
    existing finite-diagram reading. Every valuation proof is in object R.
    In particular, object-level cases introduce no Rocq classical axiom. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Import Theories Syntax EAInterpretation HFiniteMarginSemantics
 FullNATInterpretation RelationalInterpretation ArithmeticSemantics.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Inductive circuit := input (i:nat) | denial (p:circuit) | arrow (p q:circuit).
Fixpoint width p := match p with input i=>S i|denial a=>width a|arrow a b=>Nat.max(width a)(width b) end.
Fixpoint eval (v:nat->bool) p := match p with input i=>v i|denial a=>negb(eval v a)
 | arrow a b=>negb(eval v a)||eval v b end.
Fixpoint body (atoms:nat->Hw.Syntax.formula) p := match p with
 | input i=>atoms i|denial a=>Not(body atoms a)|arrow a b=>Imp(body atoms a)(body atoms b) end.
Definition signed {k} (b:bool)(a:FirstOrder.formula k) := if b then a else neg a.

Lemma valuation_proof {k} (G:list(FirstOrder.formula k)) top period data env m atoms v p :
 let read := fun a=>Reading.read top period data env(full_nat_translation m a) in
 (forall i,i<width p->derives G(signed(v i)(read(atoms i)))) ->
 derives G(signed(eval v p)(read(body atoms p))).
Proof.
 intros read. induction p as [i|p ih|p ih q jh];intro given.
 - apply given;cbn;lia.
 - specialize(ih given). change(derives G(signed(negb(eval v p))(neg(read(body atoms p))))).
   destruct(eval v p);cbn [signed negb] in *;[|exact ih]. apply implication_intro.
   apply(implication_elim _ _ _ _ (here_rule _ _) (under _ _ _ ih)).
 - specialize(ih ltac:(intros;apply given;cbn;lia)).
   specialize(jh ltac:(intros;apply given;cbn;lia)).
   change(derives G(signed(negb(eval v p)||eval v q)(implication(read(body atoms p))(read(body atoms q))))).
   destruct(eval v p),(eval v q);cbn [signed negb orb] in *.
   + apply implication_intro,under,jh.
   + apply implication_intro. eapply implication_elim;[apply under,jh|].
     eapply implication_elim;[apply here_rule|apply under,ih].
   + apply implication_intro,under,jh.
   + apply implication_intro,source_ex_falso. eapply implication_elim;[apply under,ih|apply here_rule].
Qed.

Lemma cases {k} G (a goal:FirstOrder.formula k):
 derives(a::G)goal -> derives(neg a::G)goal -> derives G goal.
Proof.
 intros pos no. apply classical,implication_intro.
 eapply implication_elim;[apply here_rule|].
 eapply implication_elim;[apply under,implication_intro,no|].
 apply implication_intro. eapply implication_elim;[apply under,here_rule|].
 eapply implication_elim;[apply under,under,implication_intro,pos|apply here_rule].
Qed.

Lemma exhaust {k} (rows:nat->FirstOrder.formula k) goal n G :
 (forall v (D:list(FirstOrder.formula k)),(forall i,i<n->derives D(signed(v i)(rows i)))->derives D goal) ->
 derives G goal.
Proof.
 intro use. assert (go:forall j v D,j<=n->
   (forall i,j<=i<n->derives D(signed(v i)(rows i)))-> derives D goal).
 { induction j as [|j ih];intros v D fit fixed.
   - apply(use v);intros;apply fixed;lia.
   - apply(cases _ (rows j));[set(bit:=true)|set(bit:=false)];
     apply(ih(fun i=>if i=?j then bit else v i));[lia| |lia|];
     intros i range;destruct(Nat.eqb_spec i j);subst;cbn [bit signed];
     first [apply here_rule|apply under,fixed;lia]. }
 apply(go n (fun _=>false));[lia|intros;lia].
Qed.

Theorem compile m atoms p n b (valid:forall v,eval v p=true):
 Transfer.closed_at(Transfer.classifier(hfm_prefix n(body atoms p))m b).
Proof.
 apply DirectRTheorem7.Theorem7.effective_deduction.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 assert (open_body : forall k (G:list(FirstOrder.formula k)) top c d env,
   derives G(Reading.read top c d env(full_nat_translation m(hfm_prefix n(body atoms p))))).
 { induction n as [|n ih];intros k G top c d env.
   - apply (exhaust (fun i=>Reading.read top c d env(full_nat_translation m(atoms i))) _ (width p)).
     intros v D lits. pose proof(valuation_proof D top c d env m atoms v p lits)as out.
     rewrite valid in out;exact out.
   - apply universal_intro,implication_intro,implication_intro,ih. }
 apply open_body.
Defined.
Print Assumptions compile.
