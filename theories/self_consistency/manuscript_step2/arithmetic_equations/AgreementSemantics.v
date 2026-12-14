(** Standard numerals of the actual bounded least-set formula. A finite
    invariant is packed into the very radix-four table used by member. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticTableDigits ArithmeticBoundedDigits
 ArithmeticInductionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticFiniteIntersection ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticGroundHornSyntax ArithmeticBoundedHornOperator
 ArithmeticHornProofs ArithmeticTraceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticTableDigits.ArithmeticTableDigits
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.

Definition hit T n i := i<n /\ digit T 2 i=1.
Lemma member_value v T i : holds v (member T i) <-> digit (term_value v T) 2 (term_value v i)=1.
Proof. unfold member;apply ArithmeticBoundedDigits.digit_value. Qed.
Lemma fact_value v T n op ts : holds v (ArithmeticCheckerFacts.fact T n op ts) <->
 hit (term_value v T) (term_value v n) (call op (map (term_value v) ts)).
Proof. unfold ArithmeticCheckerFacts.fact,hit;cbn [holds term_value];rewrite member_value,invoke_value;tauto. Qed.
Lemma before_value v n A : holds v (ArithmeticInductionSyntax.before A n) <->
 forall i,i<term_value v n -> holds (extend i v) A.
Proof. unfold ArithmeticInductionSyntax.before,BAll;cbn [holds term_value extend];
 split;intros H i;[intro L;apply H;rewrite shift_term_value;lia|rewrite shift_term_value;intros _ L;apply H;exact L].
Qed.

Lemma finite_mask N (P:nat->Prop) (dec:forall i,i<N->P i \/ ~P i) :
 exists X,X<=2^(2*N) /\ forall i,i<N -> (digit X 2 i=1 <-> P i).
Proof.
 assert (make:forall l (Q:nat->Prop),(forall i,i<l->Q i \/ ~Q i) -> exists xs:list nat,length xs=l /\ Forall (fun x=>x<4) xs /\
           forall i,i<l -> (nth i xs 0=1 <-> Q i)).
 { induction l;intros Q choose.
   - exists [];repeat split;try constructor;lia.
   - destruct (IHl (fun j=>Q (S j)) (fun j L=>choose (S j) ltac:(lia))) as [xs [L [B A]]].
     destruct (choose 0 ltac:(lia)) as [yes|no];[exists (1::xs)|exists (0::xs)];
     split;[cbn;lia|split;[constructor;[lia|exact B]|]|cbn;lia|split;[constructor;[lia|exact B]|]];
     intros [|i] H;cbn [nth];try tauto;try (split;[discriminate|tauto]);apply A;lia. }
 destruct (make N P dec) as [xs [L [B A]]]. exists (pack 4 xs).
 split;[rewrite <-L,Nat.pow_mul_r;apply Nat.lt_le_incl,pack_bound,B|].
 intros i I;rewrite <- (A i I). assert (D:digit (pack 4 xs) 2 i=nth i xs 0).
 { apply digit_relation_exact;destruct (packed_digit 4 xs i ltac:(lia) B ltac:(lia)) as [q [r [k [E [R Q]]]]].
   exists q,r,k;rewrite Nat.pow_mul_r;cbn [Nat.pow];repeat split;try assumption.
   apply Forall_forall with (x:=nth i xs 0) in B;[exact B|apply nth_In;lia]. }
 now rewrite D.
Qed.

Definition entry p T n x := inst (numeral x) (formula_of p (shift_term T) (shift_term n)).
Lemma invariant_with_mask v p T n (P:nat->Prop)
 (dec:forall i,i<term_value v n->P i \/ ~P i)
 (least_table:holds v (least p T n))
 (close:forall X,(forall j,hit X (term_value v n) j->P j) ->
   forall i,i<term_value v n -> holds v (entry p (numeral X) n i) -> P i) :
 forall x,hit (term_value v T) (term_value v n) x->P x.
Proof.
 destruct (finite_mask (term_value v n) P dec) as [X [Cap Mask]].
 assert (C:holds v (closed p (numeral X) n)).
 { apply before_value;intros i I E. apply member_value.
   rewrite shift_term_value,numeral_value;cbn [term_value extend]. apply (Mask i I).
   apply (close X);[intros j [J V];apply (Mask j J),V|exact I|].
   unfold entry;rewrite inst_value,numeral_value;exact E. }
 intros x [B V]. apply (Mask x B).
 unfold least,ArithmeticFiniteSets.realizes in least_table.
 apply before_value with (i:=x) in least_table;[|exact B].
 destruct least_table as [to_meet _].
 assert (Y:holds (extend x v) (member (shift_term T) (Var 0))).
 { apply member_value;rewrite shift_term_value;exact V. }
 specialize (to_meet Y).
 assert (Z:holds v (inst (numeral x) (ArithmeticFiniteIntersection.meet (candidate p n) n))).
 { rewrite inst_value,numeral_value;exact to_meet. }
 rewrite ArithmeticFiniteIntersection.meet_inst in Z.
 specialize (Z X). cbn [holds term_value extend] in Z.
 rewrite shift_term_value in Z. specialize (Z Cap).
 assert (Y':holds (extend X v) (candidate p n)).
 { rewrite <- (numeral_value X v),<-inst_value,candidate_inst;exact C. }
 specialize (Z Y'). apply member_value in Z;rewrite shift_term_value,numeral_value in Z;exact Z.
Qed.

(** Negative elimination needs only finitely many decisions. Each can be
    introduced under double negation in constructive logic. *)
Lemma finite_decisions N (P:nat->Prop) : ~~(forall i,i<N -> P i \/ ~P i).
Proof.
 induction N as [|N IH];intro deny.
 - apply deny;intros;lia.
 - apply IH;intros smaller. assert (extend_dec:P N \/ ~P N -> False).
   { intros choice;apply deny;intros i I;destruct (Nat.eq_dec i N) as [->|ne];[exact choice|apply smaller;lia]. }
   apply extend_dec;right;intro yes;apply extend_dec;now left.
Qed.
Lemma finite_conjunction A (P:A->Prop) xs :
 Forall (fun x=>~~P x) xs -> ~~Forall P xs.
Proof. intro H;induction H;intro deny;[apply deny;constructor|].
 apply H;intro first;apply IHForall;intro rest;apply deny;now constructor.
Qed.
Lemma invariant_nn v p T n (P:nat->Prop) (M:holds v (least p T n))
 (close:forall X,(forall j,hit X (term_value v n) j->P j) ->
   forall i,i<term_value v n -> holds v (entry p (numeral X) n i) -> P i) :
 forall x,hit (term_value v T) (term_value v n) x->~~P x.
Proof. intros x B deny;apply (finite_decisions (term_value v n) P);intro dec.
 apply deny,(invariant_with_mask _ _ _ _ _ dec M close x B).
Qed.

Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Lemma block_witness k : forall V A v,holds v (ArithmeticBoundedQuantifierBlocks.exists_block k V A) ->
 exists w,(forall i,w(k+i)=v i) /\ holds w A.
Proof.
 induction k;intros V A v H.
 - exists v;auto.
 - destruct H as [x [_ H]]. destruct (IHk _ _ _ H) as [w [tail W]].
   exists w;split;[intro i;replace (S k+i) with (k+S i) by lia;apply tail|exact W].
Qed.
Lemma raised_value k w v (tail:forall i,w(k+i)=v i) t : term_value w (up k t)=term_value v t.
Proof. unfold up;rewrite rename_term_value;apply term_ext,tail. Qed.
Lemma values_sem v T n xs : holds v (values (predicate T n) xs) ->
 Forall (fun t=>hit (term_value v T) (term_value v n) (term_value v t)) xs.
Proof.
 induction xs;[constructor|]. cbn [values map formulas];rewrite predicate_inst.
 intros [P Q];constructor;[destruct P as [B M];split;[exact B|apply member_value,M]|apply IHxs,Q].
Qed.

From PTSrk.SelfConsistency Require Import ArithmeticCheckerMeaning ArithmeticCheckerRules ArithmeticCheckerSoundness.
Lemma original_program_witness P V X n t v :
 holds v (ArithmeticGroundHornSyntax.program_at P V X n t) ->
 exists c w,In c P /\ term_value w (head c)=term_value v t /\
 Forall (satisfies w) (guards c) /\
 Forall (fun a=>hit (term_value v X) (term_value v n) (term_value w a)) (premises c).
Proof.
 induction P as [|c cs IH];[intro E;contradiction|].
 rewrite ArithmeticGroundHornSyntax.program_cons;intros [E|E].
 - rewrite ArithmeticGroundHornSyntax.clause_exact in E.
   destruct (block_witness _ _ _ _ E) as [w [tail [Q [Tests Args]]]].
   exists c,w;split;[left;reflexivity|]. cbn [holds] in Q;rewrite (raised_value _ _ _ tail) in Q.
   split;[exact Q|]. split.
   + unfold tests in Tests;apply conjunction_exact in Tests;rewrite Forall_map in Tests;exact Tests.
   + apply values_sem in Args;rewrite !(raised_value _ _ _ tail) in Args;exact Args.
 - destruct (IH E) as [r [w [I W]]];exists r,w;split;[now right|exact W].
Qed.

Theorem original_correct_nn v V R m :
 holds v (ArithmeticCheckerFacts.model V R m) ->
 forall x,hit (term_value v R) (term_value v m) x -> ~~ArithmeticCheckerMeaning.correct x.
Proof.
 intro M;apply (invariant_nn v _ _ _ ArithmeticCheckerMeaning.correct M).
 intros X prior i _ E.
 change (holds v (ArithmeticGroundHornSyntax.program_at ArithmeticCheckerRules.program V (numeral X) m (numeral i))) in E.
 destruct (original_program_witness _ _ _ _ _ _ E) as [c [w [I [Q [Tests Args]]]]].
 rewrite !numeral_value in Q,Args;rewrite <-Q.
 pose proof ArithmeticCheckerSoundness.program_valid as Valid.
 apply Forall_forall with (x:=c) in Valid;[|exact I].
 apply (Valid w Tests);eapply Forall_impl;[|exact Args];auto.
Qed.

Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Lemma relative_witness P V R m X n t v :
 holds v (program_at P V R m X n t) ->
 exists r w,In r P /\ term_value w (head (body r))=term_value v t /\
 Forall (fun a=>hit (term_value v X) (term_value v n) (term_value w a)) (recursive r) /\
 Forall (fun a=>hit (term_value v R) (term_value v m) (term_value w a)) (external r).
Proof.
 induction P as [|r rs IH];[intro E;contradiction|].
 intro Cases;change (holds v (rule_at r V R m X n t) \/ holds v (program_at rs V R m X n t)) in Cases.
 destruct Cases as [E|E].
 - rewrite rule_exact in E. destruct (block_witness _ _ _ _ E) as [w [tail [Q [_ [C Sx]]]]].
   exists r,w;split;[now left|]. cbn [holds] in Q;rewrite (raised_value _ _ _ tail) in Q.
   split;[exact Q|]. apply values_sem in C;apply values_sem in Sx;rewrite !(raised_value _ _ _ tail) in C,Sx;auto.
 - destruct (IH E) as [r' [w [I W]]];exists r',w;split;[now right|exact W].
Qed.
Print Assumptions original_correct_nn.
