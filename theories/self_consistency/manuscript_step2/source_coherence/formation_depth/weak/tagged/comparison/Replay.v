(** Keep the caller's literal shifted subject and classifier throughout
    measured original weakening.  For a formation, the classifier shift
    is written internally at the very same universe code. *)
From Stdlib Require Import List.
From SourceInduction Require OriginalPackets.
From ManuscriptStandaloneWeak Require Input Prepare Site Scopes Lookup Receipt.
From ManuscriptFundedBoard Require Board.
From ManuscriptLookupPublish Require Cost.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation sort := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Definition result W V a s T := Receipt.result
 (Board.Q(Cost.donor W V)(Site.height a))(Board.V(Cost.donor W V)(Site.height a))
 (tj(a 3)(ext(a 1)(a 4))s T)(Site.height a).
Lemma moved W V a s T f:rename_formula f(result W V a s T)=result(rn f W)(rn f V)(act f a)(rn f s)(rn f T).
Proof. unfold result;rewrite Receipt.moved,Board.q_ren,Board.v_ren.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem typed G W R V H a s T (src:derives G(raw W R))(dim:derives G(Depth.model V H))
 (old:Input.source G W R V H a)(subject:derives G(row W R Shift[Zero;a 9;s]))
 (classifier:derives G(row W R Shift[Zero;a 10;T])):derives G(result W V a s T).
Proof.
 eapply(OriginalPackets.at_model G(Workspace.price W));intros J f P m bound dst;rewrite moved.
 pose proof(m _ src)as raw';rewrite model_rename in raw'.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose proof(m _ subject)as left;pose proof(m _ classifier)as right;rewrite fact_rename in left,right.
 pose(D:=Input.move _ _ _ _ _ _ _ _ m old).
 pose(sc:=Scopes.from_tree _ _ _ _ _ _ _ _ _ _ raw' dst(Input.chosen D)(Input.number D)).
 pose(grow:=ArithmeticTermTowerBounds.increasing 256 J(rn f W)).
 exact(Prepare.from_shifts J _ P _ _ (Input.outputs (act f a)(rn f s)(rn f T))dst dim'
   (Input.with_rows _ _ _ _ _ _ _ _ _ _ D raw' dst grow(and_left _ _ _ sc)(and_right _ _ _ sc)
     (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow raw' dst left)
     (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow raw' dst right))).
Qed.

Theorem formation G W R V H a X g Y (b:=Lookup.at_sort a X g)
 (src:derives G(raw W R))(dim:derives G(Depth.model V H))(old:Input.source G W R V H b)
 (shift:derives G(row W R Shift[Zero;X;Y])):derives G(result W V a Y(sort g)).
Proof.
 eapply(OriginalPackets.at_model G(Workspace.price W));intros J f P m bound dst;rewrite moved.
 pose proof(m _ src)as raw';rewrite model_rename in raw'.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose proof(m _ shift)as raised;rewrite fact_rename in raised.
 pose(D:=Input.move _ _ _ _ _ _ _ _ m old).
 pose(sc:=Scopes.from_tree _ _ _ _ _ _ _ _ _ _ raw' dst(Input.chosen D)(Input.number D)).
 rewrite ArithmeticArgumentPruning.unary_rename.
 exact(Lookup.install J _ _ _ _ P (act f b)(rn f Y)(rn f g) eq_refl D raw' dim' dst(and_left _ _ _ sc)raised).
Qed.
Print Assumptions typed.
Print Assumptions formation.
