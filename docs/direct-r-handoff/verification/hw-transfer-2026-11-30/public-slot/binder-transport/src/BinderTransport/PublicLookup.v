From Stdlib Require Import Arith.PeanoNat Lia.
From SubstitutionBinders Require Import Ops.
From ContextRelabel Require Rules Paid Hit Geometry.
From LocalLookup Require LogWidth RuleWidth.
From SubUpper Require Levels.
From PTSrk.SelfConsistency Require Import ArithmeticLookupConstructors ArithmeticScopeConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Section Slot.
Context (G:list formula) (b i h R:term).
Let W:=LogWidth.wide b (Succ i).
Let z:=Geometry.radius (RuleWidth.budget b i) h.
Local Abbreviation rr op xs:=(fact R (Succ W) op xs).
Local Abbreviation fits t:=(derives G (Levels.fits z t)).
Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Context (floor:derives G (Le (numeral 5) b)) (height:derives G (Le h (RuleWidth.budget b i)))
        (modelW:derives G (model W R (Succ W))).
Local Ltac fund_raw :=
  eapply (Paid.raw_call G b i h); [apply Hit.floor,floor|exact height|
     cbn [ArithmeticScopeConstructors.leaf_tag]; Paid.registers|cbn;lia].
(* The two output classifiers are the actual shifts, even when they change. *)
Theorem root D A B X Y (d:fits D) (a:fits A) (b':fits B) (x:fits X) (y:fits Y)
    (context_code:derives G (rr Code [D])) (old_shift:derives G (rr Shift [Zero;A;X]))
    (new_shift:derives G (rr Shift [Zero;B;Y])):
    derives G (And (rr Lookup [ctx D A;Zero;X]) (rr Lookup [ctx D B;Zero;Y])).
Proof.
  pose proof (Hit.floor G b i h floor).
  apply and_intro; eapply ArithmeticLookupConstructors.zero;
      [exact modelW|exact context_code|exact old_shift|fund_raw|
       exact modelW|exact context_code|exact new_shift|fund_raw].
Qed.
Theorem next L D B j X Y X' Y'
    (l:fits L) (d:fits D) (decl:fits B) (idx:fits j) (x:fits X') (y:fits Y')
    (code:derives G (rr Code [B]))
    (prev:derives G (And (rr Lookup [L;j;X]) (rr Lookup [D;j;Y])))
    (old_shift:derives G (rr Shift [Zero;X;X'])) (new_shift:derives G (rr Shift [Zero;Y;Y'])):
    derives G (And (rr Lookup [ctx L B;Succ j;X']) (rr Lookup [ctx D B;Succ j;Y'])).
Proof.
  pose proof (Hit.floor G b i h floor).
  apply and_intro; eapply ArithmeticLookupConstructors.successor;
    [exact modelW|exact code|exact (and_left _ _ _ prev)|exact old_shift|fund_raw|
     exact modelW|exact code|exact (and_right _ _ _ prev)|exact new_shift|fund_raw].
Qed.

(* wf and the signed comparison come from the destination checker. The
   variable typing, its scope, the reverse comparison and conversion are built here. *)
Theorem repair M d D n j v X Y g gv
    (pt:derives G (Projected.model W R M))
    (bd:fits d) (bD:fits D) (bn:fits n) (bj:fits j) (bv:fits v)
    (bX:fits X) (bY:fits Y) (bg:fits g) (bgv:fits gv)
    (depth:derives G (rr Natural [d;n])) (context_row:derives G (rr Context [n;D]))
    (index_row:derives G (rr Natural [j;v])) (lt:derives G (Le (Succ v) n))
    (lookup:derives G (rr Lookup [D;v;Y]))
    (scopeX:derives G (rr Scope [n;X])) (scopeY:derives G (rr Scope [n;Y]))
    (grade:derives G (rr Natural [g;gv]))
    (wf:derives G (Projected.member M (Succ W) (cj d D)))
    (forward:derives G (Projected.member M (Succ W) (ej d D X Y (U g)))):
    derives G (Projected.member M (Succ W) (tj d D (unary TVar j) X)).
Proof.
  pose proof (Hit.floor G b i h floor).
  assert (sv:derives G (rr Scope [n;unary TVar j])).
  { eapply (ArithmeticScopeConstructors.leaf G true);
    [exact modelW|exact index_row|exact lt|fund_raw]. }
  assert (su:derives G (rr Scope [n;U g])).
  { eapply (ArithmeticScopeConstructors.leaf G false);
    [exact modelW|exact grade|apply eq_reflexivity|fund_raw]. }
  pose (actual:=Rules.variable G b i h R M d D n Zero j v Y modelW pt height
        ltac:(Paid.registers) depth context_row index_row lookup lt wf).
  pose (reverse:=Rules.symmetry G b i h R M d D n Zero X Y (U g) modelW pt height
        ltac:(Paid.registers) depth context_row scopeX scopeY su forward).
  exact (Rules.conversion G b i h R M d D n Zero (unary TVar j) Y X g gv modelW pt height
        ltac:(Paid.registers) depth context_row sv scopeY scopeX grade actual reverse).
Qed.
End Slot.
Print Assumptions root.
Print Assumptions next.
Print Assumptions repair.
