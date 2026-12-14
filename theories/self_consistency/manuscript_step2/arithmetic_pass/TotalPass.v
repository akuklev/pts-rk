(** Object-EA totality on a scoped subject and label tree with numerical room.
    Every intermediate original checker model is constructed by EA. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks
 ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticDomainDeductions ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Layers Packets PassStep PassExistenceStep
 PassInduction PassFunding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition background p:=And (table(width p)(service p)(raw p)(history p))
 (And (old(service p)(raw p)) (And (old(seed p)(source p)) (And (Le(degree p)(seed p))
 (And (Le(seed p)(ceiling p)) (And (Le(height p)(ceiling p)) (schedule p)))))).
Definition stage p i a y n s h:=And(background p)(And(row p i)(input p (Succ i) a y n s h)).
Lemma bg_ren p f:rename_formula f(background p)=background(act(rn f)p).
Proof. unfold background,old;cbn [rename_formula];rewrite table_ren,!model_rename,schedule_ren;reflexivity. Qed.
Lemma stage_ren p i a y n s h f:rename_formula f(stage p i a y n s h)=
 stage(act(rn f)p)(rn f i)(rn f a)(rn f y)(rn f n)(rn f s)(rn f h).
Proof. unfold stage;cbn [rename_formula];rewrite bg_ren,row_ren,input_ren;reflexivity. Qed.

(** Projection only along a right-associated conjunction of premises. *)
Local Ltac pick h:=first [exact h | exact (and_left _ _ _ h) |
 let r:=constr:(and_right _ _ _ h) in pick r].
Definition carriers p b t g z a y j:=nth j [width p;history p;service p;raw p;b;t;g;z;a;y] Zero.
Lemma funded_step G p i a y n s h b t g z
 (R:derives G(stage p i a y n s h))(P:derives G(rates p i a b g))
 (B:derives G(Le b(ceiling p)))(T:derives G(old b t))(C:derives G(Le t(cap(Succ b))))
 (Z:derives G(old g z)):derives G(output p a y n s h).
Proof.
 pose (bg:=and_left _ _ _ R);pose (ih:=and_left _ _ _ (and_right _ _ _ R));pose (ix:=and_right _ _ _ (and_right _ _ _ R)).
 pose(q:=carriers p b t g z a y).
 assert (D:layer G q).
 { constructor;cbn [q carriers nth];first [exact T|exact Z|pick bg|pick P|pick ix]. }
 assert (top:derives G(Le(Succ i)(height p)))by pick ix.
 assert (sm:derives G(Le(Succ s)(Succ i)))by pick ix.
 assert (old_digit:derives G(digit(ledger p)(bits p)i b))by pick P.
 assert (cb:derives G(Le(cap(Succ b))(ceiling p)))by pick P.
 assert (sb:derives G(Le(seed p)(ceiling p)))by pick bg.
 eapply (PassExistenceStep.step G q (seed p)(source p)n (degree p)s h D);
 [pick bg|pick P|pick bg|pick ix|pick ix|].
 intros J f m k x v X Y smaller.
 apply (read_row J (act(rn f)p)(rn f i)(rn f b)(rn f t)k x v).
 - pose proof(m _ ih)as I;rewrite row_ren in I;exact I.
 - exact(m _ B).
 - exact(m _ (transitive _ _ _ _ C cb)).
 - exact(m _ sb).
 - apply and_intro;[exact(m _ (ArithmeticCallBounds.forget_successor _ _ _ top))|].
   apply and_intro;[exact(transitive _ _ _ _ smaller (m _ (ArithmeticDiscreteOrder.reflects _ _ _ sm)))|].
   apply and_intro;[pose proof(m _ old_digit)as E;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in E;exact E|].
   apply and_intro;[pose proof(m _ T)as E;unfold old in E;rewrite model_rename in E;exact E|apply and_intro;assumption].
Qed.
Lemma buy_models G p i a y n s h b g (R:derives G(stage p i a y n s h))
 (P:derives G(rates p i a b g))(B:derives G(Le b(ceiling p))):derives G(output p a y n s h).
Proof.
 eapply (open_original G b);intros J f m t T C;rewrite output_ren.
 pose proof(m _ R)as R1;rewrite stage_ren in R1. pose proof(m _ P)as P1;rewrite rates_ren in P1.
 eapply (open_original J (rn f g));intros K j m2 z Z _;rewrite output_ren.
 pose proof(m2 _ R1)as R2;rewrite stage_ren in R2. pose proof(m2 _ P1)as P2;rewrite rates_ren in P2.
 pose proof(m2 _ T)as T2;unfold old in T2;rewrite model_rename in T2.
 eapply funded_step;[exact R2|exact P2|exact(m2 _ (m _ B))|exact T2|exact(m2 _ C)|exact Z].
Qed.
Lemma advance G p i (BG:derives G(background p))(IH:derives G(row p i)):derives G(row p (Succ i)).
Proof.
 apply introduce;intros J f m a y n s h A X.
 pose proof(m _ BG)as bg;rewrite bg_ren in bg. pose proof(m _ IH)as ih;rewrite row_ren in ih.
 pose (q:=act(rn f)p);pose(k:=rn f i).
 assert (R:derives J(stage q k a y n s h))by(apply and_intro;[exact bg|apply and_intro;assumption]).
 assert(L:derives J(Le(Succ k)(height q)))by pick X.
 assert(I:derives J(Le k(ceiling q)))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ L)|pick bg]).
 assert(F:derives J(funds q k a))by(eapply withdraw;[pick bg|exact I|exact A|exact L|pick X]).
 eapply (open_funds _ _ _ _ _ F);intros K j m2 b g B P;rewrite output_ren.
 pose proof(m2 _ R)as R2;rewrite stage_ren in R2;eapply buy_models;[exact R2|exact P|exact B].
Qed.
Theorem all_rows G p (BG:derives G(background p)):derives G(All(property p)).
Proof.
 apply ArithmeticOrderDeductions.induct;[apply bounded_row|rewrite at_term|].
 - apply introduce;intros J f m a y n s h A X;apply false_elim.
   assert(E:derives J(Le(Succ s)Zero))by pick X.
   exact(imp_elim _ _ _ (arithmetic J _ (successor_nonzero s)) (forward _ _ _ (arithmetic J _ (order_zero (Succ s))) E)).
 - apply all_intro,imp_intro;rewrite at_successor;apply advance;[|apply here].
   pose proof(renaming _ _ S BG)as M;rewrite bg_ren in M;apply under;exact M.
Qed.
Theorem pass_exists G p i a y n s h (BG:derives G(background p))
 (A:derives G(Le a(ceiling p)))(Y:derives G(Le y(ceiling p)))(X:derives G(input p i a y n s h)):
 derives G(output p a y n s h).
Proof. pose proof(all_elim _ _ i (all_rows _ _ BG))as Q;rewrite at_term in Q;
 eapply read_row;[exact Q|exact A|exact Y|pick BG|exact X]. Qed.
Definition parameters:=setup (Var 10)(Var 9)(Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0).
Definition sentence:=ArithmeticQuantifierBlocks.alls 11 (Imp(background parameters)(All(property parameters))).
Theorem uniform:derives [] sentence.
Proof. do 11 apply all_intro;apply imp_intro,all_rows,here. Qed.
Print Assumptions uniform.
