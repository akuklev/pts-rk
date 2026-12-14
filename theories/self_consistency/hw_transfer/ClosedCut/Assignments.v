(** Lookup at each finite de Bruijn position uses actual R existential
    projections. The value, the tail and every projected word may be symbolic. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws Carrier Stabilizer Pair.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation mem := Carrier.member.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Theorem injective L {n} G (x s y t:term n) (X:derives G(mem L x))(S0:derives G(mem L s))
 (Y:derives G(mem L y))(T:derives G(mem L t)) :
 derives G(implication(equal(Pair.cons x s)(Pair.cons y t))(conjunction(equal x y)(equal s t))).
Proof. exact(Laws.apply_rule L G x s y t Laws.inject (Carrier.underlying L _ _ X)
 (Carrier.underlying L _ _ S0)(Carrier.underlying L _ _ Y)(Carrier.underlying L _ _ T)). Qed.
Lemma proj_sub {n m} first (f:Fin n->term m) z x :
 fsubst f(Pair.projection first z x)=Pair.projection first(tsubst f z)(tsubst f x).
Proof. destruct first;unfold Pair.projection,Pair.graph,Pair.cons;cbn [fsubst tsubst lift_sub fin_match];
 now rewrite !lift_tm. Qed.
Lemma proj_ren {n m} first (f:Fin n->Fin m) z x :
 frename f(Pair.projection first z x)=Pair.projection first(trename f z)(trename f x).
Proof. destruct first;unfold Pair.projection,Pair.graph,Pair.cons;cbn [frename trename weak fin_match];
 now rewrite !Cut.lift_rename. Qed.
Fixpoint lookup {n} (i:nat) (word value:term n) : formula n := match i with
 | 0=>Pair.projection true word value
 | S j=>existential(conjunction(Pair.projection false(lift word)(variable fzero))
                     (lookup j (variable fzero)(lift value))) end.
Lemma lookup_sub i : forall n m (f:Fin n->term m) z x,
 fsubst f(lookup i z x)=lookup i(tsubst f z)(tsubst f x).
Proof. induction i;intros;cbn [lookup fsubst];[apply proj_sub|now rewrite proj_sub,IHi,!lift_tm]. Qed.
Lemma lookup_ren i : forall n m (f:Fin n->Fin m) z x,
 frename f(lookup i z x)=lookup i(trename f z)(trename f x).
Proof. induction i;intros;cbn [lookup frename];[apply proj_ren|now rewrite proj_ren,IHi,!Cut.lift_rename]. Qed.
Theorem head L {n} G (x s u:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (X:derives G(mem L x))(S0:derives G(mem L s)) :
 derives G(iff(lookup 0(Pair.cons x s)u)(equal u x)).
Proof. exact(Pair.read L true G x s u cl X S0). Qed.
Lemma subst_word {n} i (value w:term n) :
 instantiate(lookup i(variable fzero)(lift value))w=lookup i w value.
Proof. unfold instantiate;now rewrite lookup_sub,instance_shift_term. Qed.
Theorem older L {n} G i (x s u:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (X:derives G(mem L x))(S0:derives G(mem L s)) :
 derives G(iff(lookup (S i)(Pair.cons x s)u)(lookup i s u)).
Proof.
 apply conjunction_intro;apply implication_intro.
 - eapply existential_elim;[exact(here_rule _ (lookup(S i)(Pair.cons x s)u))|].
   rewrite lookup_ren.
   match goal with |-derives (?A::?J) _ => pose proof(here_rule J A)as row end.
   match goal with |-derives ?J _=>assert(inc:Moves.include G J fsucc)
       by (intros F H;right;right;now apply in_map) end.
   pose proof(implication_elim _ _ _ _ (lhs(Pair.read L false _ (lift x)(lift s)(variable fzero)
    (Stabilizer.closed_move L G _ _ fsucc inc cl)
    (Stabilizer.move _ G _ _ _ fsucc inc X)
    (Stabilizer.move _ G _ _ _ fsucc inc S0))) (lhs row))as e.
   rewrite <-(subst_word i (lift u)(lift s));eapply equality_replace;[exact e|rewrite subst_word;exact(rhs row)].
 - apply(existential_intro _ _ _ s);unfold instantiate;cbn [fsubst].
   rewrite proj_sub,lookup_sub,!instance_shift_term.
   apply conjunction_intro;[apply under;exact(Pair.project false G _ x s (Pair.written L _ _ _ X S0))|apply here_rule].
Qed.
Print Assumptions injective.
Print Assumptions older.
