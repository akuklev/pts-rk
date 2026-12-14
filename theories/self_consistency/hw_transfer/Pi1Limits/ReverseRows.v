(** Compare complete finite rows of bounded tests.  Arithmetic relations
    between columns are allowed.  A cut countermodel must realize one
    whole row which no single standard tuple realizes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HSetSemantics HFiniteMarginSemantics EARelationalSemantics EARelationalModelLaws
 SumRelationalSemantics EASumSemantics EACutSumSemantics EAPredicateCut
 EAPredicateFinitePrefix EAModelCompleteness.
From CutTransfer Require Ground Transfer.
From Pi1Reflection Require StandardPart Ordinary Equations Towers.
From Pi1Reification Require Cuts Numerals.
From Pi1Comparison Require Diagram Reflection Padding.
Unset Implicit Arguments.

Definition reading M rho := sum_rel_denote M (fun _ => True) rho.

Definition matches M rho n atoms k :=
 exists xs : list nat, length xs = n /\ forall i, i < k ->
 (reading M rho (atoms i) <-> predicate_arithmetic_denote (Ground.assignment xs) (atoms i)).

Lemma agreement M rho atoms p xs :
 (forall i, i < Diagram.width p ->
  (reading M rho (atoms i) <-> predicate_arithmetic_denote (Ground.assignment xs) (atoms i))) ->
 (reading M rho (Diagram.body atoms p) <->
  predicate_arithmetic_denote (Ground.assignment xs) (Diagram.body atoms p)).
Proof.
 induction p as [i|p ih|p ih q jh];intro row.
 - apply row;cbn;lia.
 - cbn [Diagram.body reading sum_rel_denote predicate_arithmetic_denote] in *;now rewrite ih.
 - specialize (ih ltac:(intros;apply row;cbn;lia)).
   specialize (jh ltac:(intros;apply row;cbn;lia)).
   cbn [Diagram.body reading sum_rel_denote predicate_arithmetic_denote] in *;tauto.
Qed.

Lemma standard_row (classic:h_classical) n atoms p m b
 (bd:forall i,bounded(atoms i)) (wf:forall i,formula_wf TPred(atoms i)=true)
 (sc:forall i,scoped n(atoms i)=true)
 (term:Transfer.closed_at(Transfer.classifier(Reflection.proposition n atoms p)m b))
 xs (len:length xs=n) : predicate_arithmetic_denote (Ground.assignment xs)(Diagram.body atoms p).
Proof.
 pose proof (Reflection.bounded_body _ p bd) as bounds.
 apply (proj1(Equations.equation _ bounds _)).
 apply (Equations.from_inhabitant classic m b xs _ bounds (Reflection.language _ _ p wf)).
 - rewrite len;apply Reflection.scoped_body,sc.
 - unfold Ground.sentence;now rewrite len.
Qed.

Lemma syntax n q (bd:bounded q)(wf:formula_wf TPred q=true)(sc:scoped n q=true):
 pi1_pred_sentenceb(hfm_prefix n q)=true.
Proof.
 unfold pi1_pred_sentenceb,closed. destruct(hfm_prefix_shape n q) as [lang scope].
 rewrite lang,scope,Nat.add_0_r,wf,sc. cbn [andb].
 clear sc scope lang. induction n;[destruct q;cbn [hfm_prefix pi1_matrixb];
 rewrite (@boundedb_complete _ bd);reflexivity|cbn [hfm_prefix pi1_matrixb];now rewrite IHn,orb_true_r].
Qed.

Definition inside M two n rho := forall i, i<n -> eas_domain M (Cuts.domain two) (rho i).

Lemma cut_semantics (classic:h_classical) two n q (bd:bounded q)
 (wf:formula_wf TPred q=true)(sc:scoped n q=true):
 Provable TEA(Cuts.on_cut two (hfm_prefix n q)) <->
 forall M,er_model M -> forall rho,inside M two n rho -> reading M rho q.
Proof.
 rewrite (Padding.provability classic two n q bd wf sc).
 destruct(Padding.legal two n q wf sc) as [lang cls].
 assert (local:forall M (hm:er_model M) rho, inside M two n rho ->
   (sum_rel_denote M (eas_domain M (Cuts.domain two)) rho q <-> reading M rho q)).
 { intros M hm rho ins. refine (epn_bounded_absolute M _ q _ bd wf n rho sc ins).
   destruct two;[apply Ordinary.downward_double|intros x y leq hy;apply (eas_superexp_downward M classic hm x y hy leq)];auto. }
 split.
 - intros h M hm rho ins. apply (proj1(local M hm rho ins)).
   pose proof(proj1(Padding.padding_semantics M classic hm two n q bd wf sc)
      (er_provable_sound M classic hm _ h)) as all.
   apply (proj1(eapf_prefix_denote _ _ _ _ _)(all(fun i=>rho(n+i))) rho ins);reflexivity.
 - intro holds. apply (@ea_model_semantic_completeness classic _ lang cls).
   intros M hm. apply(proj2(Padding.padding_semantics M classic hm two n q bd wf sc)).
   intro base. apply(proj2(eapf_prefix_denote _ _ _ _ _)).
   intros rho ins _. apply(proj2(local M hm rho ins)),holds;assumption.
Qed.

Lemma ordinary_valid (classic:h_classical) n q
 (legal:formula_wf TPred q=true)(scope:scoped n q=true)
 (valid:forall M,er_model M -> forall rho,reading M rho q):
 Provable TEA(StandardPart.flat(hfm_prefix n q)).
Proof.
 assert (flat:StandardPart.flat(hfm_prefix n q)=hfm_prefix n(StandardPart.flat q)).
 { clear -n q. induction n;cbn [hfm_prefix StandardPart.flat];congruence. }
 rewrite flat. apply(@ea_model_semantic_completeness classic).
 - assert (L:forall k,formula_wf TEA(hfm_prefix k (StandardPart.flat q))=true).
   { intro k;induction k;cbn [hfm_prefix formula_wf];auto using StandardPart.language. }
   apply L.
 - unfold closed;rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;now apply StandardPart.scope.
 - intros M hm. apply(proj2(Padding.all_prefix M hm (StandardPart.flat q) n)).
   intro rho. apply (proj2(StandardPart.model M (er_model_algebra M hm) q legal rho)).
   apply valid,hm.
Qed.

Section Reverse.
Variable classic:h_classical.
Variables n:nat.
Variable atoms:nat->formula.
Variable p:Diagram.circuit.
Variable m b:nat.
Hypothesis bd:forall i,bounded(atoms i).
Hypothesis wf:forall i,formula_wf TPred(atoms i)=true.
Hypothesis sc:forall i,scoped n(atoms i)=true.
Let phi:=Reflection.proposition n atoms p.
Variable term:Transfer.closed_at(Transfer.classifier phi m b).

Lemma matched M rho (row:matches M rho n atoms (Diagram.width p)):
 reading M rho (Diagram.body atoms p).
Proof.
 destruct row as [xs [len bits]]. apply(proj2(agreement M rho atoms p xs bits)).
 exact(standard_row classic n atoms p m b bd wf sc term xs len).
Qed.

Theorem cut two
 (cover:forall M,er_model M -> forall rho,inside M two n rho -> matches M rho n atoms (Diagram.width p)):
 Provable TEA(Cuts.on_cut two phi).
Proof.
 apply(proj2(cut_semantics classic two n _ (Reflection.bounded_body _ _ bd)
   (Reflection.language _ _ _ wf)(Reflection.scoped_body _ _ _ sc))).
 intros;apply matched,cover;assumption.
Qed.

Theorem counterrow two (absent:~Provable TEA(Cuts.on_cut two phi)):
 exists M,er_model M /\ exists rho, inside M two n rho /\
   ~reading M rho (Diagram.body atoms p) /\ ~matches M rho n atoms (Diagram.width p).
Proof.
 apply classic;intro none. apply absent.
 apply(proj2(cut_semantics classic two n _ (Reflection.bounded_body _ _ bd)
   (Reflection.language _ _ _ wf)(Reflection.scoped_body _ _ _ sc))).
 intros M hm rho ins. apply classic;intro bad. apply none;exists M;split;[exact hm|].
 exists rho;repeat split;try assumption. intro row;apply bad,matched,row.
Qed.

Theorem ordinary (cover:forall M,er_model M -> forall rho,matches M rho n atoms (Diagram.width p)):
 Provable TEA(StandardPart.flat phi).
Proof.
 apply (ordinary_valid classic n _ (Reflection.language _ _ p wf)(Reflection.scoped_body _ _ p sc)).
 intros M hm rho;apply matched,cover,hm.
Qed.
End Reverse.

(** Every actual H deduction at any fixed margin pays the single cut. *)
Theorem from_H (classic:h_classical) phi (ok:pi1_pred_sentenceb phi=true) m
 (deduction:Provable TH (FullNATInterpretation.full_nat_translation m phi)):
 Provable TEA(ea_superexp_translation phi).
Proof. apply(proj2(Numerals.single_cut classic phi ok));exists m;now apply Numerals.include_h. Qed.

Print Assumptions cut.
Print Assumptions counterrow.
Print Assumptions ordinary.
Print Assumptions from_H.
