(** On the stopped branch the two original Hw generalizations and every
    requested finite ordinal use the very same selected table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories ProofCode.
From Uniform Require Import Language.
From RankCountermodel Require Certificate Endpoint Eventual Split Cofinal.
From TableHierarchy Require Language Endpoint.
From ModelChoice Require Choice Virtual Selected.
From ModelData Require Extensional.
From OrdinalTable Require Endpoint.
From ModelPacking Require Registers.
From SelectedModel Require Certificate Selection Retest Statement.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Module Source := RankCountermodel.Certificate.
Module Lang := TableHierarchy.Language.
Local Abbreviation tr p := (Registers.later(Lang.sentence p)).
Theorem hierarchy : @derives 0 [] (implication Selection.stopped (Selection.sentence Source.claim)).
Proof.
 apply Selection.from_report. intros n G b xs chosen.
 exact(TableHierarchy.Endpoint.from_checked G _ (proj1(C.facts G b xs chosen))).
Qed.
Theorem extensionality : @derives 0 [] (implication Selection.stopped (Selection.sentence Extensional.claim)).
Proof.
 apply Selection.from_report; intros n G b xs chosen.
 destruct(C.facts G b xs chosen)as [check [anti _]];exact(Extensional.from_checked G _ check anti).
Qed.
Theorem signed_retest :
 Theories.check_proof Theories.TH Source.lines Source.claim=true /\
 ProofCode.check_code_for Theories.TH Source.claim
 (ProofCode.encode_packet_code(ProofCode.Packet Theories.TH Source.claim Source.lines))=true /\
 exists K,forall k,K<k->Eventual.dne->
 ~Split.sat(Cofinal.code k)Split.origin Source.translated /\
 Split.sat(Cofinal.code k)Split.origin Selection.stopped /\
 Split.sat(Cofinal.code k)Split.origin (Selection.sentence Source.claim).
Proof.
 destruct Source.accepted as [lines code];split;[exact lines|split;[exact code|]].
 destruct(Retest.exercised C.limit (Choice.standard _ _) _ hierarchy)as[K actual].
 exists K;intros k past classical;split;[apply RankCountermodel.Endpoint.fails|now apply actual].
Qed.

Definition family k := Source.claim :: Extensional.claim :: map OrdinalTable.Endpoint.claim (seq 0 (S k)).
Definition section_at k := fold_right Both (Eq(N 0)(N 0)) (map (fun p=>tr p)(family k)).
Theorem shared k : @derives 0 [] (implication Selection.stopped
 (Statement.assertion C.check 10 (section_at k))).
Proof.
 unfold Selection.stopped,C.limit.
 refine(Statement.from_stopped C.check (section_at k) 0 (C.fields 0)(C.seed 0) _).
 intros n G b xs report.
 assert(one:forall p,In p(family k)->derives G(fm(C.table xs)(Lang.sentence p))).
 { intros p [<-|[<-|rest]].
   - apply TableHierarchy.Endpoint.from_checked;exact(proj1(C.facts G b xs report)).
   - apply Extensional.from_checked;[exact(proj1(C.facts G b xs report))|exact(proj1(proj2(C.facts G b xs report)))].
   - apply in_map_iff in rest as[i [<- _]];exact(OrdinalTable.Endpoint.from_report G b xs i report). }
 unfold section_at; generalize dependent (family k). intros ys one;induction ys as [|p ps ih].
 - apply equality_refl.
 - apply conjunction_intro.
   + change(derives G(fm(Selected.registers xs)(tr p))).
     rewrite (Registers.formula_at _ n _ (C.table xs) (fun _=>eq_refl));apply one;now left.
   + apply ih;intros;apply one;now right.
Qed.
Print Assumptions hierarchy.
Print Assumptions extensionality.
Print Assumptions signed_retest.
Print Assumptions shared.
