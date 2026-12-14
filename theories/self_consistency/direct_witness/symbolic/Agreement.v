From PTSrk.NormalizationComplexity Require Import Morphisms.
From Equations Require Import Equations.
(** Compare two symbolic trees at a supplied address. At that address
    the two possible root constructors act on arbitrary types A and B.
    Quantifying the address internally adds the rank of its generator. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing DefEq Inversions Ranks AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables DirectRCheck.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From Interpretation_of_R Require Import DirectRLogic.
From DirectBinary Require Import Standard.
From DirectSymbolic Require Import Address Words Subtree.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition trees := [(70,Algebra.C);(71,Algebra.C)].
Definition signs := [(4,NSort 1);(5,NSort 1)].
Definition addr := [(0,Run.C);(1,Shape.gen(v 0))].
Definition tag x := napps(NClosed Address.read)
 [v 0;v 1;x;NSort 1;v 4;nlams[(6,NSort 1);(7,NSort 1)](v 5)].
Definition point x y := npis signs(nArrow(tag x)(tag y)).
Definition all_at x y := npis addr(point x y).
Definition family := close(nlams trees(all_at(v 70)(v 71)))eq_refl.
Definition at_point := close(nlams(trees++addr)(point(v 70)(v 71)))eq_refl.
Definition lands k := close(npis trees(NSort k))eq_refl.
Lemma full_rank : Typed ε family (lands 7).
Proof. Retained.check_term. Qed.
Lemma point_rank : Typed ε at_point (close(npis(trees++addr)(NSort 2))eq_refl).
Proof. Retained.check_term. Qed.
Theorem outside_success_motive : ~Typed ε family (lands 5).
Proof.
 intro H;pose proof(uniqueness_of_typing _ _ _ _ full_rank H) as E.
 do 2 apply equiv_Π_inversion in E as [_ E]. apply equiv_𝓤_inversion in E;discriminate.
Qed.
Definition self := close(nlams ([(70,Algebra.C)]++addr++signs++[(8,tag(v 70))])(v 8))eq_refl.
Lemma reflexive : Typed ε self (close(npis[(70,Algebra.C)](all_at(v 70)(v 70)))eq_refl).
Proof. Retained.check_term. Qed.
Definition same x y := app(app family (Algebra.quote x))(Algebra.quote y).
Definition bit t := match t with tip=>false|Machine.fork _ _=>true end.
Definition tree_dec (x y:tree) : {x=y}+{x<>y}. Proof. decide equality. Defined.
Fixpoint different x : forall y,x<>y->{p:list bool | bit(pick p x)<>bit(pick p y)}.
Proof.
 destruct x as [|l r];intros [|u v] ne;try (exfalso;apply ne;reflexivity);try (exists [];discriminate).
 destruct (tree_dec l u) as [->|N].
 - destruct(different r v ltac:(congruence)) as [p P];exists(true::p);exact P.
 - destruct(different l u N) as [p P];exists(false::p);exact P.
Defined.
Definition ordered (yes:bool) := if yes then Top else Bottom.
Definition constant (B:closed_term) : closed_term := lam (𝓤 1)(lam (𝓤 1)(lift_closed B)).
Definition observed p t A B := app(app(app(app(app(app Address.read(word p))(generated p))
 (Algebra.quote t))(𝓤 1))A)(constant B).
Lemma root_bit p t A B : observed p t A B =ᵝ if bit(pick p t) then B else A.
Proof.
 pose proof(Subtree.selected (𝓤 1) A (constant B) p t) as E;rewrite !lift_closed_zero in E.
 etransitivity;[exact E|].
 destruct(pick p t);[reflexivity|]. cbn [eval bit].
 etransitivity;[eapply beta_app;[apply beta_contract|reflexivity]|].
 unfold constant,subst. cbn [replace];rewrite replace_lift_closed.
 etransitivity;[apply beta_contract|]. rewrite subst_closed,lift_closed_zero;reflexivity.
Qed.
Definition tag_at {n}(p g t:Term nat n)(A B:closed_term) :=
 app(app(app(app(app(app(lift_closed Address.read)p)g)t)(𝓤 1))(lift_closed A))(lift_closed(constant B)).
Definition comparison {n}(s t:Term nat n) := app(app(lift_closed family)s)t.
Definition a4 := @var nat 4 (fsucc fzero).
Definition g4 := @var nat 4 fzero.
Definition s4 := @var nat 4 (fsucc(fsucc(fsucc fzero))).
Definition t4 := @var nat 4 (fsucc(fsucc fzero)).
Definition ctx4 := ε & Algebra.cell & lift_closed Algebra.cell & lift_closed Run.cell & Shape.G V0.
Definition call (b:bool) := lam (comparison s4 t4) (app(app(app(app V0(shift a4))(shift g4))
  (lift_closed(ordered b)))(lift_closed(ordered(negb b)))).
Definition sig4 b := Arrow (comparison s4 t4)
 (Arrow(tag_at a4 g4 s4(ordered b)(ordered(negb b)))(tag_at a4 g4 t4(ordered b)(ordered(negb b)))).
Lemma at_fields b : Typed ctx4 (call b)(sig4 b).
Proof. destruct b. all: eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition packing p s t (i:Fin 4) := nth (Run.number i)
 [generated p;word p;Algebra.quote t;Algebra.quote s] Run.empty.
Lemma selected_at p s t b : Typed ε (replace(packing p s t)(call b))
 (Arrow(same s t)(Arrow(observed p s(ordered b)(ordered(negb b)))(observed p t(ordered b)(ordered(negb b))))).
Proof.
 pose proof(typing_replace _ _ _ (at_fields b) 0 ε (packing p s t)) as H.
 specialize(H ltac:(intro i;repeat depelim i;
   first [change(Typed ε (generated p)(Shape.G(word p)));apply Shape.provided
         |apply Run.quote_typed|apply Algebra.quote_typed])).
 unfold sig4,comparison,tag_at in H;rewrite !replace_arrow in H;repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H;repeat rewrite lift_closed_zero in H;exact H.
Qed.
Lemma sorted x y : Typed ε (same x y)(𝓤 7).
Proof. assert(F:Typed ε family(Arrow Algebra.cell(Arrow Algebra.cell(𝓤 7)))) by Retained.check_term. eapply arrow_application;[eapply arrow_application;[exact F|apply Algebra.quote_typed]|apply Algebra.quote_typed]. Qed.
Definition evidence A := {t:closed_term|Typed ε t A}.
Definition reject x y (unequal:x<>y) : evidence(Arrow(same x y)Bottom).
Proof.
 destruct(different x y unequal) as [p diff].
 pose (b:=negb(bit(pick p x))).
 pose (s:=replace(packing p x y)(call b)).
 assert (S:Typed ε s(Arrow(same x y)(Arrow Top Bottom))).
 { eapply tConv;[exact(selected_at p x y b)| |].
   - apply Standard.arrow_sorted;[apply sorted|apply Standard.arrow_sorted;[apply top_formation|apply Standard.bottom_sorted]].
   - apply arrow_beta;[reflexivity|]. apply arrow_beta.
     + etransitivity;[apply root_bit|]. unfold b;destruct(bit(pick p x));reflexivity.
     + etransitivity;[apply root_bit|]. unfold b;destruct(bit(pick p x)),(bit(pick p y));
       first [exfalso;apply diff;reflexivity|reflexivity]. }
 exists(lam (same x y)(app(app(shift s)V0)(lift_closed top_proof))).
 apply(tLam(sorted x y)). pose proof(weakening RankSorts _ _ (same x y) S) as W.
 rewrite !NegativeLogic.shift_arrow in W;change(Typed (ε & same x y)(app(app(shift s)V0)(lift_closed top_proof))(shift Bottom)).
 eapply arrow_application;[eapply arrow_application;[exact W|exact(tV _ fzero)]|].
 rewrite <- (lift_closed_zero Top),<- lift_closed_shift;apply lift_closed_typed,top_inhabited.
Defined.
Print Assumptions outside_success_motive.
Print Assumptions point_rank.
Print Assumptions reflexive.
Print Assumptions reject.
