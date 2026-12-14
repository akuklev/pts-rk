(** Compile the actual token masses and witness costs of a native check to
    the independent CostProgram clauses. Storage is a symbolic EA term. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNumeralDeductions ArithmeticArgumentPruning.
From PTSrk.FiniteObservations Require Import ObservationChecker FiniteObservations.
From ManuscriptObservationCost Require Import CostProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Record derivation (q:query):Type:=certificate { reserve:term;
 run:forall G U K,derives G (CostProgram.model U K)->derives G (Le reserve U)->derives G (ask K U q) }.
Arguments reserve {q} _.
Arguments run {q} _ {G U K} _ _.
Definition certified q:=inhabited (derivation q).
Local Abbreviation lft:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation rgt:=ArithmeticDigitBounds.extend_left.
Definition sum:=fold_right Add Zero.
Lemma at_sum xs:forall i G,derives G (Le (nth i xs Zero) (sum xs)).
Proof. induction xs as [|h xs ih];intros [|i] G;cbn [sum fold_right nth];first[apply zero|apply lft|eapply transitive;[apply ih|apply rgt]]. Qed.
Fixpoint forest qs:Type:=match qs with []=>unit|q::qs=>(derivation q*forest qs)%type end.
Fixpoint storage qs:forest qs->term:=match qs return forest qs->term with
 |[]=>fun _=>Zero|q::qs=>fun cs=>Add (reserve (fst cs)) (storage qs (snd cs)) end.
Lemma replay G U K qs (cs:forest qs) (M:derives G (CostProgram.model U K)) (B:derives G (Le (storage qs cs) U)):facts G U K qs.
Proof. induction qs as [|q qs ih];[exact tt|]. split;[apply (run (fst cs));[exact M|eapply transitive;[apply lft|exact B]]|
 apply (ih (snd cs));eapply transitive;[apply rgt|exact B]]. Qed.
Definition node i ls (cs:forest (children i (fun j=>nth j ls Zero))):derivation (output i (fun j=>nth j ls Zero)).
Proof. pose (v:=fun j=>nth j ls Zero). pose (q:=output i v).
 refine (certificate q (Add (request q) (Add (sum ls) (storage _ cs))) _).
 intros G U K M B;apply install;[exact M|intro j;eapply transitive;[apply at_sum|eapply transitive;[apply lft|eapply transitive;[apply rgt|exact B]]]|
 apply (replay _ _ _ _ cs M);eapply transitive;[apply rgt|eapply transitive;[apply rgt|exact B]]|
 eapply transitive;[apply lft|exact B]].
Defined.
Lemma cast op xs ys (E:forall G,ArithmeticFactTransport.fields G xs ys) (c:certified (op,xs)):certified (op,ys).
Proof. destruct c as [c];constructor;refine (certificate _ (reserve c) _);intros G U K m b;
 exact (ArithmeticFactTransport.transport G K (Succ U) op xs ys (E G) (run c m b)). Qed.
Definition tq t:=literal (encode_token t).
Definition dq qs:=literal (encode_domain qs).
Definition mass_list qs:=list_sum (map mass qs).
Definition tm t:=fm true (tq t) (numeral (mass t)).
Definition dm qs:=fm false (dq qs) (numeral (mass_list qs)).
Definition tw t d k:=wt true (tq t) (literal d) (numeral (mass t)) (numeral k).
Definition dw qs d k:=wt false (dq qs) (literal d) (numeral (mass_list qs)) (numeral k).
Lemma mass_of_arrow G qs t:derives G (Eq (mass_arrow (numeral (mass_list qs)) (numeral (mass t))) (numeral (mass (FiniteObservations.arrow qs t)))).
Proof. apply successor,ArithmeticNumeralDeductions.add. Qed.
Local Ltac fields:=repeat split;first [apply eq_reflexivity|apply mass_of_arrow|apply ArithmeticNumeralDeductions.add|exact tt].
Lemma domain_mass qs (tokens:Forall (fun t=>certified (tm t)) qs):certified (dm qs).
Proof. induction tokens as [|t qs tok ts ih].
 - constructor;exact (node empty [] tt).
 - destruct tok as [tok],ih as [tl]. eapply (cast Context);[|constructor;exact (node cons [tq t;dq qs;numeral (mass t);numeral (mass_list qs)] (tok,(tl,tt)))]. intro G;fields.
Qed.
Lemma token_mass t:certified (tm t).
Proof. induction t using token_induction.
 - constructor;exact (node ground [] tt).
 - destruct (domain_mass _ H) as [xs],IHt as [tail]. eapply (cast Scope);[|constructor;exact
     (node arrow [dq l;tq t;numeral (mass_list l);numeral (mass t)] (xs,(tail,tt)))]. intro G;fields.
Qed.
Lemma all_domain qs:certified (dm qs).
Proof. apply domain_mass,Forall_forall;auto using token_mass. Qed.
Lemma domains_back c:
 (forall t,read_token c=Some t->encode_token t=c) /\ (forall qs,read_domain c=Some qs->encode_domain qs=c).
Proof. induction c as [tag|x [xt xd] y [yt yd]].
 - destruct tag;split;intros r h;try discriminate;inversion h;reflexivity.
 - split;intros r h.
   + cbn [read_token] in h;destruct (read_domain x) as [qs|] eqn:X;try discriminate;destruct (read_token y) as [q|] eqn:Y;inversion h;subst.
     change (Pair (encode_domain qs) (encode_token q)=Pair x y);rewrite (xd _ eq_refl),(yt _ eq_refl);reflexivity.
   + cbn [read_domain] in h;destruct (read_token x) as [q|] eqn:X;try discriminate;destruct (read_domain y) as [qs|] eqn:Y;inversion h;subst.
     change (Pair (encode_token q) (encode_domain qs)=Pair x y);rewrite (xt _ eq_refl),(yd _ eq_refl);reflexivity.
Qed.
Lemma args_weight read (each:forall q d k,read q d=Some k->certified (tw q d k)):
 forall qs ds k,check_args read qs ds=Some k->certified (dw qs ds k).
Proof. induction qs as [|q qs ih];intros [tag|d ds] k h;cbn [check_args] in h;try discriminate.
 - destruct tag;try discriminate;inversion h;constructor;exact (node no_args [] tt).
 - destruct (read q d) as [a|] eqn:A;try discriminate;destruct (check_args read qs ds) as [b|] eqn:B;inversion h;subst.
   destruct (each _ _ _ A) as [one],(ih _ _ B) as [rest].
   eapply (cast Children);[|constructor;exact (node more_args [tq q;dq qs;literal d;literal ds;numeral (mass q);numeral (mass_list qs);numeral a;numeral b] (one,(rest,tt)))]. intro G;fields.
Qed.
Theorem weight a n (t:Term nat n):forall E q d k,check a t E q d=Some k->certified (tw q d k).
Proof. induction t as [n r|n A ia b ib|n i|n A ia b ib|n f ih u iu];intros E q d k chk;cbn [check] in chk.
 - destruct q,d;try discriminate;destruct t;try discriminate;destruct (Nat.eqb r a);inversion chk;constructor;exact (node sort_leaf [] tt).
 - discriminate.
 - destruct d as [tag|];try discriminate;destruct tag;try discriminate;destruct (E i q);inversion chk;subst.
   destruct (token_mass q) as [token]. constructor;exact (node var_leaf [tq q;numeral (mass q)] (token,tt)).
 - destruct q as [|xs q],d as [tag|[tag|] db];try discriminate;destruct tag;try discriminate.
   destruct (check a b (fin_match (member xs) E) q db) as [h|] eqn:B;inversion chk;subst.
   destruct (ib _ _ _ _ B) as [body],(all_domain xs) as [dom].
   eapply (cast Tree);[|constructor;exact (node lambda [dq xs;tq q;literal db;numeral (mass_list xs);numeral (mass q);numeral h] (dom,(body,tt)))].
   intro G;repeat split;first [apply eq_reflexivity|apply mass_of_arrow|exact tt|
    eapply transitivity;[apply addition_left,mass_of_arrow|exact (ArithmeticNumeralDeductions.add (mass (FiniteObservations.arrow xs q)) h G)]].
 - destruct d as [|dom [|df ds]];try discriminate;destruct (read_domain dom) as [xs|] eqn:X;try discriminate.
   destruct (check a f E (FiniteObservations.arrow xs q) df) as [h|] eqn:F;try discriminate.
   destruct (check_args (check a u E) xs ds) as [j|] eqn:U;inversion chk;subst.
   rewrite <- (proj2 (domains_back dom) xs X).
   destruct (token_mass q) as [token],(args_weight _ (iu E) _ _ _ U) as [bank].
   assert (fn0:certified (wt true (pair_term (dq xs) (tq q)) (literal df) (mass_arrow (numeral (mass_list xs)) (numeral (mass q))) (numeral h))).
   { eapply (cast Tree);[|exact (ih _ _ _ _ F)]. intro G;repeat split;first [apply eq_reflexivity|apply symmetry,mass_of_arrow|exact tt]. }
   destruct fn0 as [fn0]. eapply (cast Tree);[|constructor;exact (node application [tq q;dq xs;literal df;literal ds;numeral (mass q);numeral (mass_list xs);numeral h;numeral j] (token,(fn0,(bank,tt))))].
   intro G;repeat split;first [apply eq_reflexivity|exact tt|
    eapply transitivity;[apply addition_right,ArithmeticNumeralDeductions.add|rewrite <- Nat.add_assoc;apply ArithmeticNumeralDeductions.add]].
Qed.
Print Assumptions weight.
