(** Two intervening binders move an open argument's free variable inside its
    own lambda from de Bruijn 1 to 3. The old selected leaf proof is CVar,
    and the newly returned proof has a CAbstraction root. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
From ObserverSubstitution Require Import WitnessGraft.
Import ListNotations.
Definition operand:Term nat 1:=lam (𝓤 0) (var (fsucc fzero)).
Definition expected:Term nat 3:=lam (𝓤 0) (var (fsucc (fsucc (fsucc fzero)))).
Definition leaf:Term nat 4:=var (fsucc (fsucc fzero)).
Definition interface:=arrow [] ground.
Definition argument_proof:=Pair (Atom CAbstraction) (Atom CVar).
Definition argument_bank:=Pair argument_proof (Atom GEmpty).
Definition source_environment:testenv 1:=fun _=>member [ground].
Example open_operand_under_two :
 cut_codes (n:=1) [[];[]] leaf operand [interface] argument_bank interface (Atom CVar)=
 Some (encode_term expected,argument_proof) /\
 check_args (check 0 operand source_environment) [interface] argument_bank=Some 3 /\
 check 0 leaf (frames [[];[]] (fin_match (member [interface]) source_environment)) interface (Atom CVar)=Some 2 /\
 check 0 expected (frames [[];[]] source_environment) interface argument_proof=Some 3.
Proof. repeat split;reflexivity. Qed.
Print Assumptions open_operand_under_two.
