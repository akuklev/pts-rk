(** Construct the finite bank once, install its lookup policy and graft the inverse at the original beta site. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticPairSquaring
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup.
From ObserverExpansion Require Import BetaInduction BankBinder.
From ObserverExpansion Require TypedInverse Bank BankSyntax BankBounds Rows Redex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation I t:=(iterate 500 t).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation square:=ArithmeticPairSquaring.square.
Definition pool_size B:=I (BankSyntax.limit B).
Definition width V B:=pair_term (ceiling (Tables Zero Zero V Zero Zero Zero (pool_size B))) (I (I (pool_size B))).
Lemma pool_ren B f:rn f (pool_size B)=pool_size (rn f B).
Proof. unfold pool_size;rewrite iterate_rename;reflexivity. Qed.
Lemma width_ren V B f:rn f (width V B)=width (rn f V) (rn f B).
Proof. unfold width;rewrite ArithmeticCallSyntax.pair_rename,!iterate_rename,pool_ren;reflexivity. Qed.
Lemma fits_pool G B x (h:derives G (Le x B)):derives G (Le x (pool_size B)).
Proof. eapply transitive;[exact (BankBounds.raw_fit _ _ _ h)|apply increasing]. Qed.
Lemma resources G W R V H T K B (raw:derives G (model W R (Succ W))) (old:derives G (ObservationProgram.model V R (Succ W) H))
 (md:derives G (ObservationProgram.model T R (Succ W) K)) (wfit:derives G (Le W B)) (vfit:derives G (Le V B)) (space:derives G (Le (width V B) T)):
 derives G (ready (Tables W R V H T K (pool_size B))).
Proof. apply and_intro;[unfold models;repeat apply and_intro;first [exact raw|exact old|exact md|
 apply fits_pool;assumption|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact space]]|].
 assert (f:Rows.fits G (BankSyntax.limit B) [V]) by (split;[exact (BankBounds.raw_fit _ _ _ vfit)|exact tt]).
 Rows.charge G (BankSyntax.limit B) [V] f (Mul (Var 0) (Var 0)).
Qed.
Lemma room G V B T (space:derives G (Le (width V B) T)):derives G (Le (I (I (pool_size B))) T).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact space]. Qed.
Lemma graft G P B a E A b u y q d xs ds db
 (M:derives G (models P)) (big:derives G (Le (I (I (pool_size B))) (new_bound P)))
 (vfit:derives G (Le (old_bound P) B)) (wfit:derives G (Le (raw_bound P) B)) (ann:derives G (Le A B))
 (O:derives G (old P Tree [a;E;y;q;d])) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (xb:derives G (Le xs (BankSyntax.limit B))) (lb:derives G (Le ds (BankSyntax.limit B)))
 (sb:derives G (Le db (square d))) (dom:derives G (new P Context [xs])) (args:derives G (new P Children [a;E;u;xs;ds]))
 (body:derives G (new P Tree [a;cell E xs;b;q;db])):derives G (Redex.expanded (new_bound P) (new_table P) a E A b u q).
Proof.
 assert (dbound:derives G (Le db (pool_size B))).
 { eapply transitive;[exact sb|]. assert (f:Rows.fits G (BankSyntax.limit B) [d]).
   { split;[apply BankBounds.raw_fit;eapply transitive;[exact (old_field _ _ _ _ 4 O)|exact vfit]|exact tt]. }
   Rows.charge G (BankSyntax.limit B) [d] f (Mul (Var 0) (Var 0)). }
 pose (ts:=[a;E;A;b;u;q;xs;db;ds]).
 assert (f:Rows.fits G (pool_size B) ts).
 { cbn [ts Rows.fits];repeat split;first [exact tt|exact dbound|eapply transitive;[first [exact xb|exact lb]|apply increasing]|
   apply fits_pool;first [exact ann|eapply transitive;[first [exact (old_field _ _ _ _ 0 O)|exact (old_field _ _ _ _ 1 O)|exact (old_field _ _ _ _ 3 O)]|exact vfit]|
   eapply transitive;[first [exact (raw_field _ _ _ _ 1 C)|exact (raw_field _ _ _ _ 2 C)]|exact wfit]]]. }
 eapply (Redex.graft _ _ (raw_table P) (Succ (raw_bound P)) _ (I (pool_size B)));[component M|exact big| |exact dom|exact args|exact body].
 cbn [Rows.fits];repeat split;first [exact tt|
  eapply transitive;[first [exact (Rows.field_at _ _ _ 0 f)|exact (Rows.field_at _ _ _ 1 f)|exact (Rows.field_at _ _ _ 2 f)|exact (Rows.field_at _ _ _ 3 f)|
  exact (Rows.field_at _ _ _ 4 f)|exact (Rows.field_at _ _ _ 5 f)|exact (Rows.field_at _ _ _ 6 f)|exact (Rows.field_at _ _ _ 7 f)|exact (Rows.field_at _ _ _ 8 f)]|apply increasing]|
  Rows.charge G (pool_size B) ts f (binary TLam (Var 2) (Var 3))|Rows.charge G (pool_size B) ts f (unary CAbstraction (Var 7))].
Qed.
Ltac lift_fact mv h:=let v:=fresh in pose proof (mv _ h) as v;unfold old,new,rawf,observes in v;
 rewrite ?ready_ren,?models_ren,?model_rename,?ArgumentSelection.model_rename,?Redex.expanded_ren,?BankSyntax.cover_ren,?fact_rename in v;
 cbn [rename_formula rename_term map] in v;rewrite ?ArithmeticBinaryConstructors.binary_rename,?iterate_rename,?pool_ren,?width_ren in v;exact v.
Lemma installed G P B a E A b u y q d xs ds (M:derives G (ready P))
 (big:derives G (Le (I (I (pool_size B))) (new_bound P))) (poolfit:derives G (Le (pool_size B) (pool P)))
 (vfit:derives G (Le (old_bound P) B)) (wfit:derives G (Le (raw_bound P) B)) (ann:derives G (Le A B))
 (O:derives G (old P Tree [a;E;y;q;d])) (C:derives G (rawf P Substitute [Zero;u;b;y])) (Q:derives G (new P Scope [q]))
 (xb:derives G (Le xs (BankSyntax.limit B))) (lb:derives G (Le ds (BankSyntax.limit B)))
 (dom:derives G (new P Context [xs])) (args:derives G (new P Children [a;E;u;xs;ds]))
 (cover:derives G (BankSyntax.cover (parameters P B a E u) (Succ B) xs)):
 derives G (Redex.expanded (new_bound P) (new_table P) a E A b u q).
Proof.
 pose proof (and_left _ _ _ M) as m.
 assert (alg:derives G (aligned P Zero a E (cell E xs) u)).
 { apply and_intro;[apply seed|apply and_intro;[apply ShiftLookup.base,m|eapply BankBinder.initial;[exact m|exact vfit|exact cover]]].
   assert (f:Rows.fits G (BankSyntax.limit B) [E;xs]).
   { split;[apply BankBounds.raw_fit;eapply transitive;[exact (old_field _ _ _ _ 1 O)|exact vfit]|split;[exact xb|exact tt]]. }
   eapply transitive;[Rows.charge G (BankSyntax.limit B) [E;xs] f (cell (Var 0) (Var 1))|exact poolfit]. }
 pose (body:=TypedInverse.collect _ _ true _ _ _ _ _ _ _ _ _ M O C alg Q).
 eapply use_rebuilt;[exact body|];intros J f db mv small checked;rewrite Redex.expanded_ren.
 eapply (graft J (map_terms (rn f) P) (rn f B));[lift_fact mv m|lift_fact mv big|lift_fact mv vfit|lift_fact mv wfit|lift_fact mv ann|
 lift_fact mv O|lift_fact mv C|lift_fact mv xb|lift_fact mv lb|exact small|lift_fact mv dom|lift_fact mv args|].
 rewrite ArithmeticBinaryConstructors.binary_rename in checked;exact checked.
Qed.
Theorem from_contractum G W R V H T K B a E A b u y q d
 (raw:derives G (model W R (Succ W))) (incoming:derives G (ObservationProgram.model V R (Succ W) H))
 (md:derives G (ObservationProgram.model T R (Succ W) K))
 (wfit:derives G (Le W B)) (vfit:derives G (Le V B)) (ann:derives G (Le A B)) (space:derives G (Le (width V B) T))
 (C:derives G (fact R (Succ W) Substitute [Zero;u;b;y])) (O:derives G (observes V H a E y q d)) (Q:derives G (fact K (Succ T) Scope [q])):
 derives G (Redex.expanded T K a E A b u q).
Proof.
 pose (P:=Tables W R V H T K (pool_size B)). pose (z:=parameters P B a E u).
 pose proof (resources _ _ _ _ _ _ _ _ raw incoming md wfit vfit space) as M.
 pose proof (room _ _ _ _ space) as big.
 assert (setup:derives G (BankSyntax.valid z)).
 { apply and_intro;[exact md|apply and_intro;[eapply transitive;[apply increasing|eapply transitive;[apply increasing|exact big]]|]].
   repeat apply and_intro;first [eapply transitive;[first [exact (Rows.within _ _ _ _ _ 0 O)|exact (Rows.within _ _ _ _ _ 1 O)]|exact vfit]|
    eapply transitive;[exact (Rows.within _ _ _ _ _ 1 C)|exact wfit]]. }
 pose proof (Bank.construct _ _ setup) as bank;unfold BankSyntax.bank in bank.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bank].
 unfold ArithmeticQuantifierBlocks.raise;rewrite Redex.expanded_ren.
 match goal with |-derives (?mat::?ctx) _=>pose (mv:=enter G 2 (BankSyntax.limit B) mat);pose proof (here ctx mat) as point end.
 pose (f:=fun i:nat=>2+i). pose (P':=map_terms (rn f) P).
 pose (p1:=and_right _ _ _ point). pose (p2:=and_right _ _ _ p1). pose (p3:=and_right _ _ _ p2).
 eapply (installed _ P' (rn f B) _ _ _ _ _ _ _ _ (Var 1) (Var 0));
 [lift_fact mv M|lift_fact mv big|apply reflexive|lift_fact mv vfit|lift_fact mv wfit|lift_fact mv ann|lift_fact mv O|lift_fact mv C|lift_fact mv Q|
 apply (BankBounds.fits_limit _ _ (Succ (rn f B)));[apply reflexive|exact (and_left _ _ _ point)]|
 apply (BankBounds.fits_limit _ _ (Succ (rn f B)));[apply reflexive|exact (and_left _ _ _ p1)]|
 exact (and_left _ _ _ p2)|exact (and_left _ _ _ p3)|exact (and_right _ _ _ p3)].
Qed.
Print Assumptions from_contractum.
