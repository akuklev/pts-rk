From Equations Require Import Equations.
From ManuscriptElaborationCost Require Export Weight.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import CheckedEquations TaggedSyntax.
From ManuscriptSourceDecoration Require Import SourceEquations Coherence TaggedEquality.

Lemma cost_cast {I} (F:I->Type) (score:forall i,F i->nat) i j (d:F i) (p:i=j) :
 score j (eq_rect i F d j p)=score i d.
Proof. destruct p;reflexivity. Qed.

Ltac at_measure C E :=
 let T := type of E in let T' := eval cbv beta in T in lazymatch T' with
 | ?lhs = ?rhs => let G := context C[lhs] in change G; rewrite (E:T') end.
Ltac strip_cast :=
 multimatch goal with
 | |- context C [cost (@eq_rect ?I ?i ?F ?d ?j ?p)] =>
    let H := constr:(@cost_cast I F (fun x (v:F x)=>cost v) i j d p) in at_measure C H
 | |- context C [count (@eq_rect ?I ?i ?F ?d ?j ?p)] =>
    let H := constr:(@cost_cast I F (fun x (v:F x)=>count v) i j d p) in at_measure C H
 | |- context [@eq_rect_r _ _ _ _ _ _] => unfold eq_rect_r
 end.

Lemma refl_cost n (t:Term nat n) : cost (identical t)=S (term t). Proof. reflexivity. Qed.
Lemma sym_cost n s t (e:@equation n s t) : cost (reverse e)=S (cost e). Proof. reflexivity. Qed.
Lemma trans_cost n s t u (e:@equation n s t) (f:equation t u) :
 cost (compose e f)=S (cost e+cost f). Proof. reflexivity. Qed.
Lemma beta_cost n (A:Term nat n) s u : cost (contract A s u)=2+term A+term s+term u.
Proof. reflexivity. Qed.
Lemma refl_count n (t:Term nat n) : count (identical t)=1. Proof. reflexivity. Qed.
Lemma sym_count n s t (e:@equation n s t) : count (reverse e)=count e. Proof. reflexivity. Qed.
Lemma trans_count n s t u (e:@equation n s t) (f:equation t u) :
 count (compose e f)=count e+count f. Proof. reflexivity. Qed.
Lemma beta_count n (A:Term nat n) s u : count (contract A s u)=1. Proof. reflexivity. Qed.
Definition op_weight n s t u E := proj1 (operator_cost n s t u E).
Definition op_leaves n s t u E := proj2 (operator_cost n s t u E).
Definition arg_weight n s t u E := proj1 (operand_cost n s t u E).
Definition arg_leaves n s t u E := proj2 (operand_cost n s t u E).
Definition lam_weight n A s t E := proj1 (lambda_cost n A s t E).
Definition lam_leaves n A s t E := proj2 (lambda_cost n A s t E).
Definition ren_weight m n f s t E := proj1 (rename_cost m n f s t E).
Definition ren_leaves m n f s t E := proj2 (rename_cost m n f s t E).
Ltac measure := repeat first [strip_cast | multimatch goal with
 | |- context C [cost (identical ?t)] => let H:=constr:(refl_cost _ t) in at_measure C H
 | |- context C [count (identical ?t)] => let H:=constr:(refl_count _ t) in at_measure C H
 | |- context C [cost (reverse ?e)] => let H:=constr:(sym_cost _ _ _ e) in at_measure C H
 | |- context C [count (reverse ?e)] => let H:=constr:(sym_count _ _ _ e) in at_measure C H
 | |- context C [cost (compose ?e ?f)] => let H:=constr:(trans_cost _ _ _ _ e f) in at_measure C H
 | |- context C [count (compose ?e ?f)] => let H:=constr:(trans_count _ _ _ _ e f) in at_measure C H
 | |- context C [cost (contract ?A ?t ?u)] => let H:=constr:(beta_cost _ A t u) in at_measure C H
 | |- context C [count (contract ?A ?t ?u)] => let H:=constr:(beta_count _ A t u) in at_measure C H
 | |- context C [cost (operator ?u ?e)] => let H:=constr:(op_weight _ _ _ u e) in at_measure C H
 | |- context C [count (operator ?u ?e)] => let H:=constr:(op_leaves _ _ _ u e) in at_measure C H
 | |- context C [cost (operand ?u ?e)] => let H:=constr:(arg_weight _ _ _ u e) in at_measure C H
 | |- context C [count (operand ?u ?e)] => let H:=constr:(arg_leaves _ _ _ u e) in at_measure C H
 | |- context C [cost (lambda_body ?A ?e)] => let H:=constr:(lam_weight _ A _ _ e) in at_measure C H
 | |- context C [count (lambda_body ?A ?e)] => let H:=constr:(lam_leaves _ A _ _ e) in at_measure C H
 | |- context C [cost (renamed ?f ?e)] => let H:=constr:(ren_weight _ _ f _ _ e) in at_measure C H
 | |- context C [count (renamed ?f ?e)] => let H:=constr:(ren_leaves _ _ f _ _ e) in at_measure C H
 end].
Ltac terms := unfold shift,abs,index,dummy,pi_mark,sort_mark in *;
 cbn [term Nat.add] in *; repeat rewrite term_ren in *;cbn [term] in *.

Lemma open_abs_price n (u : Term nat (S n)) :
 cost (open_abs n u) = 8 + 2 * term u.
Proof. unfold open_abs; measure; terms; lia. Qed.
Print Assumptions open_abs_price.

Lemma pi_price n a b (A C:Term nat n) (B D:Term nat (S n)) (L:equation A C)(R:equation B D) :
 cost (pi_fields _ a b _ _ _ _ L R) <=
 (cost L+cost R+1)*(32+a+b+term C+term B).
Proof. unfold pi_fields. measure. pose proof (count_cost _ _ _ L);pose proof (count_cost _ _ _ R).
 terms. nia. Qed.

Lemma move_price n G s t A B p q L R X Y l r CL CR H :
 cost (move_equation n G s t A B p q L R X Y l r CL CR H)=cost H.
Proof. unfold move_equation;repeat strip_cast;reflexivity. Qed.
Lemma shifted_price n A B (e:@same n A B) : cost (shifted _ _ _ e)=cost e.
Proof. unfold shifted;repeat strip_cast;apply ren_weight. Qed.
Lemma instantiated_price n A B (u:Term nat n) (e:same A B) :
 cost (instantiated n A B u e)<=cost e*(1+term (erase (untagged u))).
Proof.
 unfold instantiated;repeat strip_cast. apply substitute_cost;[lia|].
 intro i; change (term (fin_match (erase (untagged u)) (@var nat n) i)<=1+term (erase (untagged u))).
 dependent elimination i as [fzero|fsucc j];cbn [fin_match term];lia.
Qed.

Lemma project4_price n (u v w x y:Term nat n) : cost (project4 _ u v w x y) <=
 200 + 10*(term u+term v+term w+term x+term y).
Proof. unfold project4,tuple_open. measure. unfold shift,selector,abs,dummy,field4.
 cbn [term];rewrite !term_ren;cbn [term];lia. Qed.
Lemma abs_price n (s t:Term nat (S n)) E : cost (abs_injective n s t E) <=
 3+3*cost E+cost (open_abs n s)+cost (open_abs n t).
Proof.
 unfold abs_injective. measure.
 change (S (S (cost (open_abs n s)) + S (cost E + count E * 2 + cost (open_abs n t))) <=
         3+3*cost E+cost (open_abs n s)+cost (open_abs n t)).
 pose proof (count_cost _ _ _ E);lia.
Qed.
Lemma codomain_price n a b c d A C B D E :
 cost (snd (product_fields n a b c d A C B D E)) <=
 3000 + 100*cost E + 100*(a+b+c+d+term (erase A)+term (erase C)+term (erase B)+term (erase D)) +
 cost (open_abs n (erase B)) + cost (open_abs n (erase D)).
Proof.
 cbn [product_fields product_fields_using snd].
 eapply Nat.le_trans;[apply abs_price|]. measure.
 pose proof (project4_price n (𝓤 pi_mark) (𝓤 (index a)) (𝓤 (index b)) (erase A) (abs (erase B))).
 pose proof (project4_price n (𝓤 pi_mark) (𝓤 (index c)) (𝓤 (index d)) (erase C) (abs (erase D))).
 pose proof (count_cost _ _ _ E).
 unfold selector,field4,abs,dummy,index,pi_mark in *; cbn [term] in *; lia.
Qed.
Print Assumptions codomain_price.
