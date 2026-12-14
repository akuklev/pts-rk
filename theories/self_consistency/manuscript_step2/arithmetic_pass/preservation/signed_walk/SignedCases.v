(** The four signed cases. Transitivity computes its actual midpoint at the
    current offset using the same service as both recursive calls. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticSubstitutionFunctionality ArithmeticBinaryConstructors.
From ManuscriptPassSignedWalk Require Import Frame History Composition OffsetOperand.
From ManuscriptPassSignedCut Require PaidStep SignedJoins ContextParent EndpointScopes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup
 ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term.
Definition source_bound_at G e (m:derives G (services e)) : derives G (Le (e 1) (e 0)).
Proof. unfold services in m;repeat match goal with m:derives _ (And _ _) |- _ =>apply and_right in m end;exact m. Qed.
Definition depth_bound G e signed n c s t (m:derives G (services e)) (row:derives G (input e signed n c s t)):
 derives G (Le n (e 0)).
Proof. exact (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (Workspace.field _ _ _ _ _ 0 row))
  (source_bound_at _ _ m)). Qed.
Definition key_bound G e signed n c s t (m:derives G (services e)) (row:derives G (input e signed n c s t)):
 derives G (Le c (e 9)).
Proof. exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 row) (Composition.top _ _ m)). Qed.
Definition result_bound G e k u s x (m:derives G (services e)) (row:derives G (output (params e) k u s x)):
 derives G (Le x (e 0)).
Proof. exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 row) (Frame.bound _ _ m)). Qed.
Theorem refl G e n k d u t x y (m:derives G (services e)) (v:derives G (input e true n (unary ERefl t) t t))
 (state:derives G (live e n k d u)) (sub:derives G (substitutions e k u t t x y)):
 derives G (answer e true n (unary ERefl t) x y).
Proof.
 pose (a:=and_left _ _ _ sub). pose (c:=and_right _ _ _ sub).
 pose (s:=and_left _ _ _ (Frame.original_scopes _ _ _ _ _ _ _ m v)).
 pose (scope:=Frame.output_scope _ _ _ _ _ _ _ _ m state s a).
 pose (eq:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _
   (target_model _ _ (and_left _ _ _ m)) a c).
 eapply ContextParent.endpoints;[apply eq_reflexivity|exact eq|].
 exact (SignedJoins.reflexive_row _ _ _ _ _ _ _ _ _ _ (Composition.receiver _ _ m) (Composition.room _ _ m)
   (depth_bound _ _ _ _ _ _ _ m v) (result_bound _ _ _ _ _ _ m a) scope).
Qed.
Theorem unary G e rev root key n k d u s t x y (m:derives G (services e)) (h:derives G (history e root))
 (lt:derives G (Le (Succ key) root)) (v:derives G (input e rev n key s t))
 (state:derives G (live e n k d u)) (sub:derives G (substitutions e k u s t x y)):
 derives G (answer e true n (unary (SignedJoins.wrap_tag rev) key) (Composition.swap rev x y) (Composition.swap rev y x)).
Proof.
 pose (a:=and_left _ _ _ sub). pose (b:=and_right _ _ _ sub).
 exact (Composition.unary _ _ _ _ _ _ _ m (depth_bound _ _ _ _ _ _ _ m v) (result_bound _ _ _ _ _ _ m a)
   (result_bound _ _ _ _ _ _ m b) (key_bound _ _ _ _ _ _ _ m v)
   (History.prior G e root m h rev key n k d u s t x y lt v state sub)).
Qed.
Theorem trans G e root p q n k d u s t m0 x y (m:derives G (services e)) (hist:derives G (history e root))
 (lp:derives G (Le (Succ p) root)) (lq:derives G (Le (Succ q) root))
 (left:derives G (input e true n p s m0)) (right:derives G (input e true n q m0 t))
 (state:derives G (live e n k d u)) (sub:derives G (substitutions e k u s t x y)):
 derives G (answer e true n (binary ETrans p q) x y).
Proof.
 pose (mid:=and_right _ _ _ (Frame.original_scopes _ _ _ _ _ _ _ m left)).
 eapply (OffsetOperand.at_offset G (params e) n k d u m0 _ (and_left _ _ _ m) (and_left _ _ _ state)
   (and_right _ _ _ state) mid). intros J f z mv bound_z result_z.
 rewrite answer_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ m) as fixed;rewrite services_ren in fixed.
 pose proof (mv _ hist) as before;unfold history in before;rewrite BoundedWalk.past_ren in before.
 pose proof (mv _ sub) as edges;rewrite subs_ren in edges.
 pose proof (mv _ state) as live';rewrite live_ren in live'.
 pose proof (mv _ left) as l;pose proof (mv _ right) as r;unfold input in l,r;rewrite fact_rename in l,r.
 pose (e':=RoundLogic.mapped (rn f) e).
 pose (ih:=History.prior _ _ _ fixed before).
 pose (lx:=and_left _ _ _ edges). pose (ry:=and_right _ _ _ edges).
 pose (lcut:=ih true (rn f p) _ _ (rn f d) _ _ _ (rn f x) z (mv _ lp) l live' (and_intro _ _ _ lx result_z)).
 pose (rcut:=ih true (rn f q) _ _ (rn f d) _ _ _ z (rn f y) (mv _ lq) r live' (and_intro _ _ _ result_z ry)).
 exact (Composition.trans J e' _ _ _ _ _ _ fixed (mv _ (depth_bound _ _ _ _ _ _ _ m left))
   (result_bound _ e' _ _ _ _ fixed lx) (transitive _ _ _ _ bound_z (Frame.bound _ e' fixed))
   (result_bound _ e' _ _ _ _ fixed ry) (mv _ (key_bound _ _ _ _ _ _ _ m left))
   (mv _ (key_bound _ _ _ _ _ _ _ m right)) lcut rcut).
Qed.
Print Assumptions trans.
