(** Replay any of the six contextual parents after substitution. Both
    rewritten certificate fields are paid against the literal input key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallBounds
  ArithmeticScopeViews ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptPassSignedCut Require Import ParentView PaidStep.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Definition kind p := match p with EquationProgram.pi=>PiNode|EquationProgram.lambda=>LamNode|EquationProgram.app=>AppNode end.
Definition instruction p (side:bool) := if side then EquationProgram.left p else EquationProgram.right p.
Definition key p (side:bool) e c := if side then binary (EquationProgram.left_tag p) e c else binary (EquationProgram.right_tag p) c e.
Definition regs (side:bool) n d x y c i := nth i (if side then [n;d;x;y;c] else [n;c;d;x;y]) Zero.
Lemma key_ren p side d c f : rn f (key p side d c) = key p side (rn f d) (rn f c).
Proof. destruct side;apply binary_rename. Qed.
Lemma sel_bounds G q side a c b (h:derives G (Le (node_at q side a c) b)) :
  (derives G (Le a b) * derives G (Le c b))%type.
Proof.
  destruct side;split;eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact h|
    apply ArithmeticCallBounds.forget_successor,second_bound|exact h|
    apply ArithmeticCallBounds.forget_successor,second_bound|exact h|apply ArithmeticCallBounds.forget_successor,first_bound|exact h].
Qed.
Lemma fixed_scope G q side W R n a c (m:derives G (model W R (Succ W))) (s:derives G (sc W R n (node_at q side a c))) :
  derives G (sc W R (index_at q (negb side) n) c).
Proof. destruct side;[exact (and_right _ _ _ (ArithmeticScopeViews.node_children _ q _ _ _ _ _ m s))|
  exact (and_left _ _ _ (ArithmeticScopeViews.node_children _ q _ _ _ _ _ m s))]. Qed.
Lemma base_le G b top : derives G (Le b (cap b top)).
Proof. exact (AgreementApplicationBudget.bound _ _ _ _ (AgreementApplicationBudget.base_fund G b top b (reflexive _ _))). Qed.

Theorem store G p side V H W R b top n e c d x y fixed
  (six:derives G (TypingProgram.model V R (Succ W) H)) (raw:derives G (model W R (Succ W)))
  (ceiling:derives G (Le e top)) (room:derives G (Le (Workspace.price (cap b top)) V))
  (depth:derives G (Le n b)) (left:derives G (Le (node_at (kind p) side x fixed) b))
  (right:derives G (Le (node_at (kind p) side y fixed) b))
  (scoped:derives G (sc W R n (node_at (kind p) side x fixed)))
  (fee:derives G (funds b e d))
  (child:derives G (fact H (Succ V) Context [index_at (kind p) side n;d;x;y])) :
  derives G (ticket Context V H b (key p side e c) n (node_at (kind p) side x fixed) (node_at (kind p) side y fixed)).
Proof.
  destruct (sel_bounds _ _ _ _ _ _ left) as [small_x small_fixed].
  destruct (sel_bounds _ _ _ _ _ _ right) as [small_y _].
  pose (paid_fixed:=AgreementApplicationBudget.base_fund _ b c fixed small_fixed).
  pose (scope:=fixed_scope _ _ _ _ _ _ _ _ raw scoped).
  pose (child_fits:=AgreementApplicationBudget.bound _ _ _ _ (AgreementApplicationBudget.widen _ _ _ _ _ ceiling fee)).
  assert (small:Workspace.small G (regs side n d x y fixed) (cap b top)).
  { destruct side;intros [|[|[|[|[|i]]]]];cbn [regs nth];
    first [exact child_fits|exact (transitive _ _ _ _ depth (base_le G b top))|
      exact (transitive _ _ _ _ small_x (base_le G b top))|exact (transitive _ _ _ _ small_y (base_le G b top))|
      exact (transitive _ _ _ _ small_fixed (base_le G b top))|destruct i;apply zero]. }
  assert (ent:derives G (funds b (key p side e c) (key p side d fixed))).
  { destruct side;apply AgreementApplicationBudget.binary_grow;assumption. }
  apply (PaidStep.put _ _ _ _ _ _ _ _ _ _ ent).
  pose (install:=EquationStorage.store G V R (Succ W) H (cap b top) (instruction p side) (regs side n d x y fixed) six small room).
  destruct p,side;exact (fst (install (and_intro _ _ _ child (eq_reflexivity _ _)) (and_intro _ _ _ scope (eq_reflexivity _ _)))).
Qed.
Print Assumptions store.

Lemma endpoints G op V H b key n x y x' y' (px:derives G (Eq x x')) (py:derives G (Eq y y'))
  (proof:derives G (ticket op V H b key n x y)) : derives G (ticket op V H b key n x' y').
Proof.
  eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ proof);intros J f d mv paid row.
  rewrite ticket_ren;apply (PaidStep.put _ _ _ _ _ _ _ _ _ _ paid).
  eapply ArithmeticFactTransport.transport;[|exact row].
  exact (eq_reflexivity _ _,(eq_reflexivity _ _,(mv _ px,(mv _ py,tt)))).
Qed.

Lemma at_wires G p side V H W R b top n e c x y X Y fixed
 (six:derives G (TypingProgram.model V R (Succ W) H)) (raw:derives G (model W R (Succ W)))
 (ceiling:derives G (Le e top)) (room:derives G (Le (Workspace.price (cap b top)) V))
 (depth:derives G (Le n b)) (xb:derives G (Le X b)) (yb:derives G (Le Y b))
 (scoped:derives G (sc W R n X))
 (lhs:derives G (Eq X (node_at (kind p) side x fixed))) (rhs:derives G (Eq Y (node_at (kind p) side y fixed)))
 (child:derives G (ticket Context V H b e (index_at (kind p) side n) x y)) :
 derives G (ticket Context V H b (key p side e c) n X Y).
Proof.
  pose (left:=left_equality _ _ _ _ lhs xb). pose (right:=left_equality _ _ _ _ rhs yb).
  assert (s:derives G (sc W R n (node_at (kind p) side x fixed))).
  { eapply ArithmeticFactTransport.transport;[|exact scoped];exact (eq_reflexivity _ _,(lhs,tt)). }
  apply (endpoints _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ lhs) (symmetry _ _ _ rhs)).
  eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ child);intros J f d mv fee row.
  rewrite ticket_ren,key_ren,!node_ren.
  pose proof (mv _ six) as six';rewrite model_ren in six'.
  pose proof (mv _ raw) as raw';rewrite model_rename in raw'.
  pose proof (mv _ s) as sx;rewrite fact_rename in sx;cbn [map rename_term] in sx;rewrite node_ren in sx.
  pose proof (mv _ room) as paid;cbn [rename_formula] in paid;unfold Workspace.price in paid;
    rewrite ArithmeticTermTowerBounds.iterate_rename,cap_ren in paid.
  pose proof (mv _ left) as xl;pose proof (mv _ right) as yr;cbn [rename_formula] in xl,yr;rewrite node_ren in xl,yr.
  rewrite index_ren in row.
  exact (store J p side _ _ _ _ _ _ _ _ _ d _ _ _ six' raw' (mv _ ceiling) paid (mv _ depth) xl yr sx fee row).
Qed.

From ManuscriptErasureSubstitute Require RawWrites.
Theorem route G p side C T V H W R b top n e c k u s t X Y
 (src:derives G (model C T (Succ C))) (six:derives G (TypingProgram.model V R (Succ W) H))
 (dst:derives G (model W R (Succ W))) (room:derives G (Le (Workspace.price (cap b top)) V))
 (ceiling:derives G (Le e top)) (depth:derives G (Le n b)) (xb:derives G (Le X b)) (yb:derives G (Le Y b))
 (scoped:derives G (sc W R n X))
 (left:derives G (RawWrites.sub C T k u (node_at (kind p) side s c) X))
 (right:derives G (RawWrites.sub C T k u (node_at (kind p) side t c) Y))
 (rec:forall J f x y l, moves G J f ->
   derives J (ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.link (kind p)
     (rn f T) (Succ (rn f C)) (rn f u) l) ->
   derives J (RawWrites.sub (rn f C) (rn f T) (index_at (kind p) side (rn f k)) (choose side (rn f u) l) (rn f s) x) ->
   derives J (RawWrites.sub (rn f C) (rn f T) (index_at (kind p) side (rn f k)) (choose side (rn f u) l) (rn f t) y) ->
   derives J (ticket Context (rn f V) (rn f H) (rn f b) (rn f e) (index_at (kind p) side (rn f n)) x y)) :
 derives G (ticket Context V H b (key p side e c) n X Y).
Proof.
  eapply (ParentView.both G (kind p) side C T k u s t c X Y _ src left right);intros J f x y h l mv a d.
  rewrite ticket_ren,key_ren.
  pose proof (mv _ six) as six';rewrite model_ren in six'.
  pose proof (mv _ dst) as raw';rewrite model_rename in raw'.
  pose proof (mv _ scoped) as sx;rewrite fact_rename in sx.
  pose proof (mv _ room) as paid;cbn [rename_formula] in paid;unfold Workspace.price in paid;
    rewrite ArithmeticTermTowerBounds.iterate_rename,cap_ren in paid.
  exact (at_wires J p side _ _ _ _ _ _ _ _ _ _ _ _ _ _ six' raw' (mv _ ceiling) paid
    (mv _ depth) (mv _ xb) (mv _ yb) sx (root a) (root d) (rec J f x y l mv (raised a) (moving a) (moving d))).
Qed.
Print Assumptions route.
