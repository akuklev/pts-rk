(** The four fixed standard derivations use one decoration of Domain,
    Good, zero and successor. Their grades are those of the native PTS. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Context.
From Interpretation_of_R Require Import DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations.
From Pi1Limits Require Import FixedDegreeEmitStock FixedDegreeQuoteTyping FixedDegreeQuoteRanks FixedDegreeQuoteCompiler
 FixedDegreeQuoteCodec FixedDegreeQuoteCheck.
Import StructuralCodes.
Definition up {n} (x:expr n) := ren fsucc x.
Definition outer P s : expr 1 :=
 product 12 12 (application (up P) (variable fzero))
   (up (application (up P) (application (up s) (variable fzero)))).
Record stock := Stock {
 number : FixedDegreeEmitStock.stock;
 pred : expr 0; init : expr 0; step : expr 0;
 pred_source : forget pred=Codes.Good;
 init_source : forget init=Codes.good_zero_proof;
 step_source : forget step=Codes.good_succ_proof;
 initial : judgment empty init (application pred(z number)) 12;
 action : judgment empty step (product 3 13 (dom number)(outer pred(s number))) 13
}.
Local Abbreviation good := Codes.Good.
Local Abbreviation suc := Codes.successor.
Lemma once t v (e:tagged ε t v):
 tagged (ε & Codes.Domain) (Codes.lift_closed t) (up v).
Proof. unfold Codes.lift_closed;replace (up v) with (ren (@Codes.empty_renaming 1) v).
 - apply (FixedDegreeQuoteRanks.renamed _ _ _ _ e);intros i;inversion i.
 - apply ren_ext;intros i;inversion i.
Qed.
Lemma formed0:ty 0 ε Codes.good_zero_type (𝓤 12).
Proof. RkCheck.certify_with 256. Qed.
Lemma formed1:ty 0 ε Codes.good_succ_type (𝓤 13).
Proof. RkCheck.certify_with 256. Qed.
Lemma guard_formed : ty 1 (ε & Codes.Domain) (Codes.GoodAt Codes.V0) (𝓤 12).
Proof. RkCheck.certify_with 256. Qed.
Lemma body_formed : ty 2 ((ε & Codes.Domain) & Codes.GoodAt Codes.V0)
 (Syntax.shift(Codes.GoodAt(Syntax.app(Codes.lift_closed suc)Codes.V0))) (𝓤 12).
Proof. RkCheck.certify_with 256. Qed.
Lemma tagged_stock : exists q:stock, tagged ε Codes.Domain (dom(number q)) /\ tagged ε Codes.Good (pred q).
Proof.
 destruct (choose _ _ _ _ Foundations.domain_formation)as [A ann],
 (choose _ _ _ _ Foundations.zero_typed)as [z zv],
 (choose _ _ _ _ Foundations.successor_typed)as [s sv],
 (choose _ _ _ _ Foundations.good_formation)as [P pv],
 (choose _ _ _ _ Foundations.good_zero_typed)as [i iv],
 (choose _ _ _ _ Foundations.good_successor_typed)as [h hv].
 assert(emp:aligned ε empty)by(intros v;inversion v).
 pose proof(FixedDegreeQuoteRanks.renamed _ _ _ _ ann _ _ fsucc (typed_ren_shift _ Codes.Domain))as Au.
 pose proof(Typing.weakening Ranks.RankSorts _ _ Codes.Domain Foundations.domain_formation)as wu.
 pose(pr:=product_tag ε _ _ 3 3 A (up A) Foundations.domain_formation wu ann Au).
 destruct(elaborate _ _ _ _ Foundations.zero_typed _ wf_empty emp _ _ _ zv ann Foundations.domain_formation)as [zj],
 (elaborate _ _ _ _ Foundations.successor_typed _ wf_empty emp _ _ 4 sv pr
 (typ_Π 3 3 4 Foundations.domain_formation wu eq_refl))as [sj].
 assert(gz:tagged ε Codes.good_zero_type (application P z)).
 { unfold Codes.good_zero_type,Codes.GoodAt;rewrite Structural.lift_closed_zero;constructor;assumption. }
 assert(gx:tagged (ε & Codes.Domain) (Codes.GoodAt Codes.V0) (application(up P)(variable fzero))).
 { constructor;[apply once,pv|constructor]. }
 assert(gs:tagged (ε & Codes.Domain) (Codes.GoodAt(Syntax.app(Codes.lift_closed suc)Codes.V0))
 (application(up P)(application(up s)(variable fzero)))).
 { constructor;[apply once,pv|constructor;[apply once,sv|constructor]]. }
 assert(gt:tagged ε Codes.good_succ_type (product 3 13 A(outer P s))).
 { apply product_tag;[exact Foundations.domain_formation|apply(typ_Π 12 12 13 guard_formed body_formed eq_refl)|exact ann|].
   apply product_tag;[exact guard_formed|exact body_formed|exact gx|].
   eapply FixedDegreeQuoteRanks.renamed;[exact gs|apply typed_ren_shift]. }
 destruct(elaborate _ _ _ _ Foundations.good_zero_typed _ wf_empty emp _ _ 12 iv gz formed0)as [ij],
 (elaborate _ _ _ _ Foundations.good_successor_typed _ wf_empty emp _ _ 13 hv gt formed1)as [hj].
 exists(Stock (FixedDegreeEmitStock.Stock A z s (original _ _ _ _ ann)(original _ _ _ _ zv)
 (original _ _ _ _ sv)zj sj) P i h(original _ _ _ _ pv)(original _ _ _ _ iv)(original _ _ _ _ hv)ij hj);split;assumption.
Qed.
Lemma available : inhabited stock.
Proof. destruct tagged_stock as [q _];constructor;exact q. Qed.
Print Assumptions available.
