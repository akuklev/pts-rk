(** Direct register interface at the cut observer. The two ordinary replay
    fees pay the raw scratch width used for all consecutive offsets. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFullCutSyntax Require Bank Active Advance.
From ManuscriptShiftSchema Require Models.
From ManuscriptShiftNodes Require Space.
From ManuscriptFundedSource Require Fees.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw e i j:=(model(e i)(e j)(Succ(e i))).
Local Abbreviation row e:=(fact(e 2)(Succ(e 1))).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition tables(e:env):=And(Models.models e)(And(raw e 25 26)(Le(Space.width(e 1)(e 5))(e 25))).
Definition raised G (e:env) k root u v:Type:=
 (derives G(Bank.lift(e 25)(e 26)u v)*derives G(Active.raised(e 23)(e 24)(Succ k)root v)*
  le G v(Space.fields(e 1)(e 5)))%type.
Lemma replay_price G e (fees:derives G(Fees.conditions e)):le G(Workspace.price(e 1))(e 5).
Proof.
 pose(lo:=and_left _ _ _ fees). pose(hi:=and_left _ _ _(and_right _ _ _ fees)).
 exact(transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(e 1))
 (transitive _ _ _ _ lo(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 1024 G(e 7))hi))).
Qed.

Theorem binder G e dk n k root marks active Z
 (tables0:derives G(tables e))(fees:derives G(Fees.conditions e))
 (old:derives G(raw e 1 2))(replay:derives G(raw e 5 6))
 (tree:derives G(row e Tree[e 9;tj(e 12)(e 13)(e 16)(e 14)]))
 (base:derives G(row e Natural[e 12;n]))(level:derives G(row e Natural[dk;Succ(Add n k)]))
 (tag:derives G(SubjectTags.row(Storage.ceiling(e 1))(e 21)(e 9)root marks))
 (offset:derives G(Active.raised(e 23)(e 24)k root active))
 (use:forall J f,mv G J f->forall v,raised J(act f e)(rn f k)(rn f root)(rn f active)v->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(md:=and_left _ _ _ tables0).
 pose(out:=and_left _ _ _(and_right _ _ _ tables0)).
 pose(fee:=and_right _ _ _(and_right _ _ _ tables0)).
 pose(qu:=transitive _ _ _ _(Space.raw_room G(e 1)(e 5))(Models.room G e md)).
 pose(packet:=Advance.from_donor G(e 1)(e 2)(e 21)(e 5)(e 6)(e 23)(e 24)(e 25)(e 26)
 (e 9)(e 12)(e 13)(e 16)(e 14)n root marks dk k active old(Models.original _ _ md)
 replay(Models.graph _ _ md)out(replay_price _ _ fees)qu fee tree base tag level offset).
 eapply(Advance.read _ _ _ _ _ _ _ _ _ _ packet).
 intros J f m v price shift done;exact(use J f m v (shift,done,
  transitive _ _ _ _ price(Space.numeric J(rn f(e 1))(rn f(e 5))))).
Qed.
Print Assumptions binder.
