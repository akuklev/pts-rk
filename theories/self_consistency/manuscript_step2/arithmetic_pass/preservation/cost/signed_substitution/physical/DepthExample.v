(** A real signed reflexivity row at depth v+1 in the processed receiver.
    Its literal address excludes every source of width at most v. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticScopeConstructors.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPhysicalSigned Require PassPrice.
From ManuscriptSignedSubstitution Require Window.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition term0:=sort(nc 0). Definition key:=unary ERefl term0.
Definition equation v O H:=fact H(Succ O)Tree[Succ v;key;term0;term0].
Theorem receiver G v R H O K (raw:derives G(model(Room.raw v)R(Succ(Room.raw v))))
 (six:derives G(TypingProgram.model(Room.six v)R(Succ(Room.raw v))H))(small:derives G(Le O v)):
 derives G(And(equation v(Room.six v)H)(Not(equation v O K))).
Proof.
 pose(b:=it 64 v).
 assert(n:derives G(Le(Succ v)b))by exact(transitive _ _ _ _(ArithmeticExponentLaws.lower G v)(ArithmeticTermTowerBounds.height_monotone 1 64 ltac:(lia) G v)).
 assert(t:derives G(Le term0 b))by exact(Window.expression G term0(fun _=>v)v 64(fun _=>reflexive _ _)ltac:(vm_compute;lia)).
 assert(r:derives G(Le(Workspace.price b)(Room.raw v)))by exact(ArithmeticTermTowerBounds.height_monotone 320 1280 ltac:(lia) G v).
 pose(num:=ChurchScope.digit G b(Room.raw v)R raw r 0 ltac:(lia)).
 pose(sc:=ChurchScope.numeral_sort G b(Room.raw v)R raw r(Succ v)(nc 0)Zero n t num).
 pose(a:=fun i=>nth i[Succ v;term0]Zero).
 assert(reg:Workspace.small G a b)by(intros [|[|j]];first[exact n|exact t|destruct j;apply zero]).
 apply and_intro.
 - exact(fst(EquationStorage.store G(Room.six v)R(Succ(Room.raw v))H b EquationProgram.refl a six reg
 (ArithmeticTermTowerBounds.height_monotone 320 1536 ltac:(lia) G v)(eq_reflexivity _ _)(and_intro _ _ _ sc(eq_reflexivity _ _)))).
 - apply(PassPrice.no_small_source G v O K Tree[Succ v;key;term0;term0]0 small);apply successor_right,reflexive.
Qed.
Print Assumptions receiver.
