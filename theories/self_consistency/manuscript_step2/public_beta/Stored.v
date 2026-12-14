From SubstitutionBinders Require Import Ops.
From RetainedCut Require Seed.
From TreePilot Require Complete.
From LocalLookup Require PassCallee PairedEdge AppGuards StoredRows CallerEdge LogWidth PublicWidth.
From PublicBeta Require FourRows Adjacent.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation width v i := (LogWidth.wide (PublicWidth.base v) i).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation stored := CallerEdge.stored.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation extctx := (binary GExtend).
Local Abbreviation U := (unary TSort).

Lemma budget G Q v (paid : derives G (Le Q (it 207 v))) :
 derives G (Le (Seed.pad Q) (it 221 v)).
Proof.
 eapply transitive; [apply Seed.ceiling|].
 change (derives G (Le (it 14 Q) (it (14+207) v))).
 rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone. exact paid.
Qed.

Local Ltac moved move hyp :=
 let h := fresh in pose proof (move _ hyp) as h;
 rewrite ?model_rename, ?Complete.projected_ren, ?AppGuards.packet_ren,
   ?fact_rename, ?StoredRows.stored_ren, ?Complete.member_ren in h;
 cbn [map rename_formula rename_term] in h;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename, ?ArithmeticTypedSourceApplicationRules.ej_rename,
   ?ArithmeticBinaryConstructors.binary_rename, ?ArithmeticArgumentPruning.unary_rename,
   ?PassCallee.time_ren, ?ArithmeticTermTowerBounds.iterate_rename in h;
 exact h.

(** Four original input proofs may each have their own raw and projected
    table. Only their common upper bound on the storage price is required. *)
Theorem contract G v i Q R S M d D n ds A B f u t x C Y ac av bc bv H P
 (V := width v i) (W := width v (Succ i)) (red := ap (lam A t) x)
 (paid : derives G (Le Q (it 207 v)))
 (domain : derives G (stored Q (tj d D A (U ac))))
 (family : derives G (stored Q (tj ds (extctx D A) B (U bc))))
 (body : derives G (stored Q (tj ds (extctx D A) t B)))
 (arg : derives G (stored Q (tj d D x A)))
 (src : derives G (model V R (Succ V))) (dest : derives G (model W S (Succ W)))
 (tab : derives G (Projected.model W S M))
 (app : derives G (AppGuards.packet V R d D f u C n A B))
 (dsr : derives G (fact R (Succ V) Natural [ds;Succ n]))
 (ag : derives G (fact R (Succ V) Natural [ac;av])) (bg : derives G (fact R (Succ V) Natural [bc;bv]))
 (size : derives G (Le red V)) (scope : derives G (fact S (Succ W) Scope [n;red]))
 (end_scope : derives G (fact S (Succ W) Scope [n;Y]))
 (phys : derives G (model H P (Succ H))) (fired : derives G (fact P (Succ H) Substitute [Zero;x;t;Y]))
 (oldarg : derives G (mem M W (tj d D u A))) (cmp : derives G (mem M W (ej d D u x A))) :
 derives G (And (mem M W (tj d D Y C)) (mem M W (ej d D red Y C))).
Proof.
 unfold V,W,red in *.
 eapply (PairedEdge.tables G (Seed.pad Q)). intros J g K N move sm pm.
 rewrite Seed.pad_ren in sm,pm.
 cbn [rename_formula]. rewrite !Complete.member_ren, ArithmeticTypedSourceTreeViews.tj_rename,
   ArithmeticTypedSourceApplicationRules.ej_rename, !ArithmeticBinaryConstructors.binary_rename.
 cbn [rename_term]. rewrite PassCallee.time_ren.
 eapply (Adjacent.public J (rn g v) (rn g i) (Seed.pad (rn g Q)) K N (rn g R) (rn g S)
   (rn g M) (rn g d) (rn g D) (rn g n) (rn g ds) (rn g A) (rn g B) (rn g f) (rn g u)
   (rn g t) (rn g x) (rn g C) (rn g Y) (rn g ac) (rn g av) (rn g bc) (rn g bv) (rn g H) (rn g P)).
 - exact sm.
 - exact pm.
 - apply budget. moved move paid.
 - eapply (FourRows.recover J (rn g Q) K N (width (rn g v) (rn g i)) (rn g R)
      (width (rn g v) (Succ (rn g i))) (rn g S) (rn g d) (rn g D) (rn g n) (rn g ds)
      (rn g A) (rn g B) (rn g f) (rn g u) (rn g t) (rn g x) (rn g C)
      (rn g ac) (rn g av) (rn g bc) (rn g bv) sm pm);
     first [moved move src | moved move dest | moved move app | moved move dsr |
       moved move ag | moved move bg | moved move scope | moved move domain |
       moved move family | moved move body | moved move arg].
 - moved move src.
 - moved move dest.
 - moved move tab.
 - moved move app.
 - moved move size.
 - moved move scope.
 - moved move end_scope.
 - moved move phys.
 - moved move fired.
 - moved move oldarg.
 - moved move cmp.
Qed.
Print Assumptions contract.
