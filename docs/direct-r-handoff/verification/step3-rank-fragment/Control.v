From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories ProofCode.
From ModelChoice Require Virtual.
From ClosedCut Require Stopped.
From RankPrefix Require Bank Bounded Escape.
From RankFragment Require Reading Reference Binder Fragment Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Module T:=Hw.Theories.
Definition nested:=Bounded.every(Bounded.level(Bounded.slot 3))
 (Bounded.denies(Bounded.member(Bounded.slot 0)(Bounded.level(Bounded.slot 2)))).
Definition independent:=Bounded.same(Bounded.slot 4)(Bounded.level(Bounded.slot 1)).
Definition common:=Fragment.menu[nested;independent].
Example both:derives [] (conjunction
 (Endpoint.mixed common(Endpoint.close 3(T.separation_formula(H.Var 2)(Bounded.formula_of nested))))
 (Endpoint.mixed common(T.separation_formula(T.vh(H.Var 1))(Bounded.formula_of independent)))).
Proof. apply conjunction_intro;[apply (Endpoint.from_family _ nested (Bounded.slot 2) 3);now left|
 apply (Endpoint.from_family _ independent (Bounded.level(Bounded.slot 1)) 0);now right;left]. Qed.
Example actual_code:T.check_proof T.TH(Endpoint.lines 3(H.Var 2)(Bounded.formula_of nested))
 (Endpoint.close 3(T.separation_formula(H.Var 2)(Bounded.formula_of nested)))=true /\
 ProofCode.check_code_for T.THFinite (Endpoint.close 3(T.separation_formula(H.Var 2)(Bounded.formula_of nested)))
 (ProofCode.encode_packet_code(ProofCode.Packet T.THFinite
 (Endpoint.close 3(T.separation_formula(H.Var 2)(Bounded.formula_of nested)))
 (Endpoint.lines 3(H.Var 2)(Bounded.formula_of nested))))=true.
Proof. split;[exact(proj1(Endpoint.accepted T.TH 3(Bounded.slot 2)nested(or_introl eq_refl)))|
 exact(proj2(Endpoint.accepted T.THFinite 3(Bounded.slot 2)nested(or_intror eq_refl)))]. Qed.
Example apply_at {n} G (v:nat->Reading.name n) (x:Reading.name n)
 (cl:derives G(Virtual.closed Stopped.law))(args:Reference.valid G common v)(nx:Reference.holds G common x):
 derives G(Reading.at_name common(HierarchyTest.Language.push x v)
 (T.separation_formula(H.Var 2)(Bounded.formula_of nested))).
Proof. apply Binder.specialize;[exact nx|]. apply (Endpoint.gen _ _ (fun n G v cl args=>
 Fragment.separation G [nested;independent] nested (Bounded.slot 2) v (or_introl eq_refl) cl args));assumption. Qed.
Example excluded:T.delta0b T.TH Escape.predicate=false.
Proof. reflexivity. Qed.
Print Assumptions both.
Print Assumptions actual_code.
Print Assumptions apply_at.
Print Assumptions excluded.

From RankFragment Require Choice World Publication Replay.
From Hw Require Hilbert.
Definition unrestricted := H.All (H.Ex (T.mem (H.Var 2) (H.Var 0))).
Example unbounded_pair : T.delta0b T.TH unrestricted = false /\
  derives [] (Publication.translated [Escape.predicate; unrestricted]
    (H.All (H.All (T.separation_formula (H.Var 1) unrestricted)))).
Proof. split; [reflexivity|].
  apply (Publication.separation _ unrestricted (H.Var 1) 2);
    [now right;left|reflexivity|reflexivity]. Qed.
Example real_lines :
  Replay.inventory (Endpoint.lines 2 (H.Var 1) unrestricted) = [unrestricted] /\
  World.law [unrestricted] (H.All (H.All (T.separation_formula (H.Var 1) unrestricted))).
Proof. split; [reflexivity|].
  apply (Replay.checked (Endpoint.lines 2 (H.Var 1) unrestricted)).
  apply Endpoint.checked_gen,Hilbert.check_ax,Publication.source; [now left|reflexivity|reflexivity].
Qed.
Print Assumptions unbounded_pair.
Print Assumptions real_lines.
