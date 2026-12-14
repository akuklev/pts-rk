(** Remove syntactically recognized instances before evaluating the real
    arithmetic matrix. An unchecked or altered row takes the ordinary path. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From DirectWindow Require Import Window Replay Sequent Rule Ports Ground Ladder Observer Public.
From DirectDiagramTests Require GroundFragment.
From DirectDiagramGoals Require Import FiniteSequent PrefixSlice.
Import E ListNotations.
Local Abbreviation before := ArithmeticInductionSyntax.ArithmeticInductionSyntax.before.
Definition same_row (a b:sequent):{a=b}+{a<>b}.
Proof. decide equality;[apply same_formula|apply list_eq_dec,same_formula]. Defined.
Definition matches (ps xs:list sequent)(out expected:sequent) :=
 if list_eq_dec same_row ps xs then if same_row out expected then true else false else false.
Lemma exact_match ps xs out expected : matches ps xs out expected=true -> ps=xs /\ out=expected.
Proof. unfold matches;destruct(list_eq_dec same_row ps xs), (same_row out expected);intuition discriminate. Qed.

Definition screen (ps:list sequent)(out:sequent) :=
 let G := fst out in
 match ps with
 | [(_,Imp a b);_] => matches ps [(G,Imp a b);(G,a)] out (G,b)
 | [(_,All(Imp(Le _(Var(S k)))(Imp _ P)))] =>
   match snd out with
   | Imp(Le t _) _ => matches ps [(G,before P (Var k))] out (G,inst t(guard k P))
   | _ => false end
 | _ => false end.
Lemma sound r ps out : screen ps out=true -> read r zero_env(clause ps out)=true.
Proof.
 destruct out as [G f].
 unfold screen;cbn [fst snd];repeat match goal with
 | |- context[match ?x with _ => _ end] => destruct x eqn:? end;
 try discriminate;intro yes;apply exact_match in yes as [ps_eq out_eq];
 rewrite ps_eq,out_eq;first [apply modus|apply bounded_instance].
Qed.

Definition keep table (w:wire) :=
 negb(screen(map(label table)(fst w))(label table(snd w))).
Definition residual table ws := filter (keep table) ws.
Lemma ledger_cons r table w ws :
 read r zero_env(ledger table(w::ws)) =
 (read r zero_env(spec table w) && read r zero_env(ledger table ws))%bool.
Proof. reflexivity. Qed.
Theorem same_verdict r table ws :
 read r zero_env(ledger table ws)=read r zero_env(ledger table(residual table ws)).
Proof.
 induction ws as [|w rest ih];[reflexivity|].
 unfold residual in *;cbn [filter];rewrite ledger_cons;destruct(keep table w)eqn:h.
 - now rewrite ledger_cons,ih.
 - rewrite ih.
 unfold keep in h;apply negb_false_iff in h;unfold spec;rewrite(sound _ _ _ h);reflexivity.
Qed.
Theorem unchanged_observer table ws f p w :
 verify(ledger table ws)f p w(GroundFragment.levels(ledger table ws)f p w)=
 read(radius(Nat.max p w))zero_env(ledger table(residual table ws)).
Proof.
 rewrite GroundFragment.only_ledger;unfold GroundFragment.levels.
 rewrite GroundFragment.constant_range by lia;apply same_verdict.
Qed.
Print Assumptions same_verdict.
Print Assumptions unchanged_observer.

Lemma same_inputs ps out : matches ps ps out out=true.
Proof. unfold matches;destruct(list_eq_dec same_row ps ps), (same_row out out);congruence. Qed.
Theorem eliminates G k t P : residual(names G k t P)wires=[].
Proof.
 assert (no1:keep(names G k t P)([1;5],0)=false) by (apply negb_false_iff;apply same_inputs).
 assert (no2:keep(names G k t P)([2;4],1)=false) by (apply negb_false_iff;apply same_inputs).
 assert (no3:keep(names G k t P)([3],2)=false) by (apply negb_false_iff;apply same_inputs).
 unfold residual,wires;cbn [filter];now rewrite no1,no2,no3.
Qed.
Definition altered : list sequent := [([],Bot);([],Imp (Eq Zero Zero)(Eq Zero Zero));([],Eq Zero Zero)].
Example altered_fails r :
 residual altered [([1;2],0)]=[([1;2],0)] /\ read r zero_env(ledger altered [([1;2],0)])=false.
Proof. split;reflexivity. Qed.
Print Assumptions eliminates.
Print Assumptions altered_fails.
