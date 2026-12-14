(** Any witnessed descent below an admitted rank exposes its greatest
    lower complete level. That level is itself admitted on the same menu. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From RankCut Require Import Kernel Geometry Hierarchy.
From RankCut Require Arithmetic Names.
From RankSep Require Domain Logic Edges.
From RankPrefix Require Bank.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs u:=(conjunction_left _ _ _ _ u).
Local Abbreviation rhs u:=(conjunction_right _ _ _ _ u).
Definition record:=ex 14(meet(named 14 14)(atom Floor 14 3 14 3)).
Lemma choose:seq [named 2 3;less 1 3]record.
Proof.
 open_record 2 3 1. apply(giveEx _ 14 13);[reflexivity|].
 apply pair.
 - intros n e;exact(Names.full _ (e 12)(e 13)(here_rule _ _)).
 - intros n e;match goal with |-derives(map _ ?H)_=>pose(v:=mem H (witness 9 2 3 12 13) ltac:(cbn;tauto) n e)end.
   exact(rhs(rhs(rhs(rhs v)))).
Qed.
Definition strict i j:=Logic.bin Logic.Lt(Uniform.Language.V i)(Uniform.Language.V j).
Definition previous i h:=Logic.meet(strict i h)(Logic.all 22(Logic.imp(strict 22 h)
 (Logic.imp(Logic.bin Logic.Band(Uniform.Language.V 22)(Uniform.Language.V 22))
 (Logic.bin Logic.Le(Uniform.Language.V 22)(Uniform.Language.V i))))).
Definition available:=Logic.ex 12(Logic.meet(Domain.named true 12 12)(previous 12 1)).
Local Abbreviation C:=(Bank.condition Bank.palette).
Definition old_result:=Logic.ex 12(Logic.meet(Logic.bin Logic.Old(Uniform.Language.V 12)(Uniform.Language.V 12))(previous 12 1)).
Lemma expose:Logic.seq C[Domain.member 4 5 0 1;Domain.named true 0 1]available.
Proof.
 apply(Logic.have C _ old_result).
 { intros n e;pose(nm:=Logic.mem C [Domain.member 4 5 0 1;Domain.named true 0 1] (Domain.named true 0 1)(or_intror(or_introl eq_refl)) n e).
   rewrite Bank.read_name in nm by discriminate.
   pose(v:=fun i=>match i with 2=>e 0|3=>e 1|_=>e 5 end).
   pose(pr:=introA [] _ _ (introA _ _ _ choose) n v).
   apply(implication_elim _ _ _ _ (implication_elim _ _ _ _
     (weakening _ _ pr _ ltac:(intros z []))(lhs(here_rule _ _)))).
   exact(Domain.original _ true _ _ (Bank.original _ _ _ _ nm)). }
 eapply (Logic.open_at _ _ 12 (Logic.meet(Logic.bin Logic.Old(Uniform.Language.V 12)(Uniform.Language.V 12))(previous 12 1)));[reflexivity|apply Logic.mem;now left|].
 apply Logic.give;intros n e;apply conjunction_intro;[|exact(rhs(here_rule _ _))].
 rewrite Bank.read_name by discriminate.
 match goal with |-derives(map _ ?H)_=>pose(v:=Logic.mem C H (Domain.named true 0 1)ltac:(cbn;tauto)n e);
 pose(row:=here_rule (map(Logic.read C e)(tl H))(Logic.read C e(hd Logic.bot H)))end.
 rewrite Bank.read_name in v by discriminate;pose(le:=lhs(lhs(rhs row))).
 pose(co:=lhs(lhs row));pose(report:=Domain.transfer _ true _ _ _ _ (Bank.original _ _ _ _ v) co le le).
 exact(conjunction_intro _ _ _ _ (lhs report)(Bank.inherit _ _ _ _ (rhs v) le)).
Qed.
Print Assumptions expose.
