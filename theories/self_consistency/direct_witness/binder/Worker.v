(** Execute the newly exposed beta redex on codes. In the variable case the
    selected argument survives; in the constant case the original body does.
    The two readings are taken from different sides of the physical proof. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectREval.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape Cursor Fields Changed.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Definition read x := napps x (map v [20;21;22]).
Definition eta_code := close (NLam 0 C (nlams Run.fields (read (v 0)))) eq_refl.
Definition variant := close (nlams ([(0,C);(1,C);(2,C)] ++ Run.fields)
 (napps (v 0) [v 20;read (v 2);nlams [(30,v 20);(31,v 20)] (read (v 1))])) eq_refl.
Lemma variant_typed : Typed ε variant (Arrow Run.cell (Arrow Run.cell (Arrow Run.cell Run.cell))).
Proof. Retained.check_term. Qed.

Definition call {n} (flag x y:Term nat n) := app (app (app (lift_closed variant) flag) x) y.
Definition eta {n} (x:Term nat n) := app (lift_closed eta_code) x.
Ltac open_beta := apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity.
Lemma choice_schema b :
 call (lift_closed (Run.quote (if b:bool then num 1 else tip))) (@Cursor.X) Cursor.Y
 =ᵝ eta (if b then Cursor.X else Cursor.Y).
Proof. destruct b; open_beta. Qed.
Lemma choice b x y : @call 0 (Run.quote (if b:bool then num 1 else tip)) x y
 =ᵝ eta (if b then x else y).
Proof.
 pose (env:=fin_match x (fin_match y (fin_match y (fin_match x (fun i:Fin 0=>match i with end))))).
 pose proof (replace_equiv env _ _ (choice_schema b)) as H.
 destruct b; unfold call,eta in *; structural_substitution_in H; try rewrite lift_closed_zero in H; exact H.
Qed.
Lemma eta_quotes t : eta (Run.quote t) =ᵝ Run.quote t.
Proof.
 destruct t as [|a b]; [open_beta|].
 assert (E:eta (Run.combine Cursor.X Cursor.Y) =ᵝ Run.combine Cursor.X Cursor.Y) by open_beta.
 pose (env:=fin_match Run.empty (fin_match Run.empty (fin_match (Run.quote b)
  (fin_match (Run.quote a) (fun i:Fin 0=>match i with end))))).
 pose proof (replace_equiv env _ _ E) as H. unfold eta,Run.combine in *; structural_substitution_in H; exact H.
Qed.
Definition literal {n} c : Term nat n := lift_closed (Fields.encode c).
Definition binary {n} tag (a b:Term nat n) := Run.combine (literal (Atom tag)) (Run.combine a b).
Definition output {n} (value:Term nat n) :=
 let domain:=binary TPi (literal (encode_term (@𝓤 nat 0 0))) value in
 let head:=literal (encode_term (@var nat 1 fzero)) in
 Run.combine (binary TLam domain (binary TApp head value)) (binary TPi domain value).
Definition exposed {n} (g:Term nat n) := call (observe variable_bit 0 g)
 (observe parameter_path 0 g) (observe arg_body 0 g).
Definition program := lam Run.cell (lam (Shape.G V0) (output (exposed V0))).
Theorem program_typed : Typed ε program reader_type.
Proof. Retained.check_term. Qed.

Lemma physical_exposure j i : exposed (provide (data j i)) =ᵝ
 Fields.encode (encode_term (@𝓤 nat 0 (Changed.level j i))).
Proof.
 unfold exposed. pose proof (retrieved j i) as P.
 repeat match type of P with
 | Forall _ []=>clear P
 | Forall _ _=>apply Forall_cons_iff in P as [? P]
 end.
 unfold get in *. etransitivity.
 - unfold call. eapply beta_app; [eapply beta_app; [eapply beta_app;[reflexivity|eassumption]|eassumption]|eassumption].
 - destruct i as [rank|].
   + etransitivity; [exact (choice false _ _)|apply eta_quotes].
   + etransitivity; [exact (choice true _ _)|apply eta_quotes].
Qed.
Definition execute j i := app (app program (Run.quote (data j i))) (provide (data j i)).
Lemma program_beta j i : execute j i =ᵝ output (exposed (provide (data j i))).
Proof.
 unfold execute,program. etransitivity.
 - eapply beta_app; [apply beta_contract|reflexivity].
 - etransitivity; [apply beta_contract|]. reflexivity.
Qed.
Theorem output_exact j i : execute j i =ᵝ
 Run.quote (raw (Pair (encode_term (Changed.normal j i)) (encode_term (Changed.normal_type j i)))).
Proof.
 etransitivity; [apply program_beta|].
 transitivity (output (Fields.encode (encode_term (@𝓤 nat 0 (Changed.level j i))))).
 - unfold output,binary,Run.combine; repeat first [apply physical_exposure|reflexivity|apply beta_app].
 - reflexivity.
Qed.
Print Assumptions variant_typed.
Print Assumptions program_typed.
Print Assumptions physical_exposure.
Print Assumptions output_exact.
