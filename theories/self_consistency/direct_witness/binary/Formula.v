(** The finite table predicate before arithmetic intermediates are introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTableDigits ArithmeticClauseFormula
 ArithmeticProgramTrace ArithmeticTraceSyntax.
From DirectWitness Require Import Observation.
From DirectBinary Require Import Language Clauses Bound.
Import ListNotations.
Module S := ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Module D := ArithmeticTableDigits.ArithmeticTableDigits.
Module F := ArithmeticClauseFormula.ArithmeticClauseFormula.
Module P := ArithmeticProgramTrace.ArithmeticProgramTrace.
Inductive formula := eqn (s t:expr) | leq (s t:expr) | absurd
 | both (a b:formula) | either (a b:formula) | all (i:nat) (a:formula) | ex (a:formula).
Fixpoint read f := match f with
 | eqn s t=>S.TEq (expand s)(expand t) | leq s t=>S.TLe (expand s)(expand t)
 | absurd=>S.TFalse | both a b=>S.TAnd (read a)(read b) | either a b=>S.TOr (read a)(read b)
 | all i a=>S.TAll i (read a) | ex a=>S.TEx (read a) end.
Fixpoint up n t := match t with
 | Var i=>Var(n+i) | numeral i=>numeral i | Succ a=>Succ(up n a)
 | Add a b=>Add (up n a)(up n b) | Mul a b=>Mul(up n a)(up n b)
 | Exp a=>Exp(up n a) | pair_term a b=>pair_term(up n a)(up n b) end.
Lemma numeral_ren f i : E.rename_term f (T.numeral i)=T.numeral i.
Proof. induction i; cbn; congruence. Qed.
Lemma up_ok n t : expand(up n t)=F.up n (expand t).
Proof. induction t; cbn [expand up F.up E.rename_term T.pair_term]; rewrite ?IHt,?IHt1,?IHt2;
 try reflexivity. symmetry; apply numeral_ren. Qed.
Fixpoint bound t := match t with
 | Var i=>S i | numeral _=>0 | Succ a | Exp a=>bound a
 | Add a b | Mul a b | pair_term a b=>Nat.max (bound a)(bound b) end.
Lemma nb i : F.term_bound (T.numeral i)=0.
Proof. induction i; assumption || reflexivity. Qed.
Lemma bound_ok t : F.term_bound(expand t)=bound t.
Proof. induction t; cbn [expand T.pair_term F.term_bound bound]; rewrite ?nb,?IHt1,?IHt2; auto; lia. Qed.
Definition arity c := Nat.max (bound (head c))
 (Nat.max (fold_right Nat.max 0 (map bound (premises c)))
 (fold_right Nat.max 0 (map (fun g=>match g with Equal a b|LessEq a b=>Nat.max(bound a)(bound b)end) (guards c)))).
Lemma arity_ok c : F.local_count (unpack c)=arity c.
Proof. unfold F.local_count,unpack,arity; cbn. rewrite !map_map,bound_ok.
 f_equal; f_equal; f_equal; apply map_ext; intros; [apply bound_ok|destruct a; cbn; now rewrite !bound_ok]. Qed.
Definition digit t b i x :=
 let h:=Exp(Mul(up 3 b)(up 3 i)) in let base:=Exp(up 3 b) in
 ex(ex(ex(both(eqn(up 3 t)(Add(Mul h (Var 2))(Var 1)))
 (both(leq(Succ(Var 1))h)(both(eqn(Var 2)(Add(Mul base(Var 0))(up 3 x)))
 (leq(Succ(up 3 x))base)))))).
Lemma digit_ok t b i x : read(digit t b i x)=D.digit_formula(expand t)(expand b)(expand i)(expand x).
Proof. unfold digit,D.digit_formula; cbn [read expand]; now rewrite !up_ok. Qed.
Definition earlier t b i x := ex(both(leq(Succ(Var 0))(up 1 i))(digit(up 1 t)(up 1 b)(Var 0)(up 1 x))).
Lemma earlier_ok t b i x : read(earlier t b i x)=F.earlier(expand t)(expand b)(expand i)(expand x).
Proof. unfold earlier,F.earlier; cbn [read expand]; now rewrite digit_ok,!up_ok. Qed.
Definition guardf g := match g with Equal a b=>eqn a b | LessEq a b=>leq a b end.
Definition conjf := fold_right both (eqn Zero Zero).
Lemma conj_ok xs : read(conjf xs)=F.conjunction(map read xs).
Proof. induction xs; cbn; congruence. Qed.
Fixpoint existsn n a := match n with 0=>a|S k=>existsn k (ex a) end.
Lemma exists_ok n : forall a,read(existsn n a)=F.exists_n n(read a).
Proof. induction n; intros; [reflexivity|apply IHn]. Qed.
Definition clausef c t b i :=
 let n:=arity c in let t:=up n t in let b:=up n b in let i:=up n i in
 existsn n (both(digit t b i(head c))
 (both(conjf(map guardf (guards c)))(conjf(map (earlier t b i)(premises c))))).
Lemma clause_ok c t b i : read(clausef c t b i)=F.clause_formula(unpack c)(expand t)(expand b)(expand i).
Proof. unfold clausef,F.clause_formula,F.clause_body; rewrite arity_ok,exists_ok.
 cbn [read unpack H.head H.premises H.guards]. rewrite digit_ok,!conj_ok,!map_map,!up_ok.
 f_equal; f_equal; f_equal; f_equal; apply map_ext; intros a;
 [destruct a; reflexivity|rewrite earlier_ok,!up_ok; reflexivity]. Qed.
Fixpoint programf cs t b i := match cs with []=>absurd | c::rs=>either (clausef c t b i)(programf rs t b i) end.
Lemma program_ok cs t b i : read(programf cs t b i)=F.program_formula(map unpack cs)(expand t)(expand b)(expand i).
Proof. induction cs; cbn [programf F.program_formula map read]; [reflexivity|now rewrite clause_ok,IHcs]. Qed.
Definition query op := ex(ex(ex(both(all 0 (either(eqn(Var 0)(Var 1))(programf program(Var 3)(Var 2)(Var 0))))
 (earlier(Var 2)(Var 1)(Var 0)(up 3 (invoke op [Var 0])))))).
Lemma query_ok op : read(query op)=P.trace ArithmeticCheckerRules.ArithmeticCheckerRules.program (Op.invoke op [E.Var 0]).
Proof. unfold query,P.trace; cbn [read]; rewrite program_ok,Clauses.original,earlier_ok,up_ok; reflexivity. Qed.
Theorem ground op p w : Observation.accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke op [E.Var 0])) p w=true <-> S.realized w (E.extend p(fun _=>0)) (read(query op)).
Proof. unfold Observation.accepts; rewrite query_ok,Observation.exact_eval. apply (Bound.pointwise _ 0 S (Observation.environment p w)); reflexivity. Qed.
Print Assumptions query_ok.
Print Assumptions ground.
