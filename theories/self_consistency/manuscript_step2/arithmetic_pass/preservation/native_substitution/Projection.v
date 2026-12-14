(** Price both signed field equations selected from the actual product conversion.
    The dependent codomain equation is between bare bodies one binder deeper. *)
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice.

Lemma domain_path n (u v w x y:Term nat n):cost(project3 _ u v w x y)<=
 200+10*(term u+term v+term w+term x+term y).
Proof.
 unfold project3,tuple_open. measure. unfold shift,selector,abs,dummy,field3.
 cbn [term];rewrite !term_ren. cbn [term replace rename transpose fin_match eq_rect].
 repeat first [progress unfold shift | progress cbn [term replace rename transpose fin_match eq_rect]
 | rewrite term_ren | rewrite replace_rename | rewrite replace_var]. lia.
Qed.

Definition allowance n a b c d (A C:expr n)(B D:expr(S n)) (E:conv (product a b A B)(product c d C D)) :=
 3100+102*(cost E+span(product a b A B)+span(product c d C D)).

Theorem both n a b c d (A C:expr n)(B D:expr(S n)) E :
 let fields:=product_fields n a b c d A C B D E in
 let price:=allowance n a b c d A C B D E in
 cost(snd(fst fields))<=price /\ cost(snd fields)<=price.
Proof.
 pose proof(erasure_span _ A);pose proof(erasure_span _ C);pose proof(erasure_span _ B);pose proof(erasure_span _ D).
 cbv zeta;unfold allowance;cbn [span];split.
 - cbn [product_fields product_fields_using snd fst];measure.
   pose proof(domain_path n (𝓤 pi_mark)(𝓤(index a))(𝓤(index b))(erase A)(abs(erase B))).
   pose proof(domain_path n (𝓤 pi_mark)(𝓤(index c))(𝓤(index d))(erase C)(abs(erase D))).
   pose proof(count_cost _ _ _ E);unfold selector,field3,abs,dummy,index,pi_mark in *;cbn [term] in *;lia.
 - pose proof(codomain_price n a b c d A C B D E)as h;rewrite !open_abs_price in h;lia.
Qed.
Print Assumptions both.
