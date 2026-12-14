(** Consume the funded source application in the original contracting slot.
    The body and the family can be open and dependent. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require PassCallee PassNodes PassAppChildren PassSingle AppGuards
 CallerEdge StoredRows LogWidth PublicWidth.
From PublicBeta Require Site.
From BetaSupply Require Operand.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation width v i := (LogWidth.wide (PublicWidth.base v) i).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation stored := CallerEdge.stored.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation ap := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam).
Local Abbreviation U := (unary TSort).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Section Contracting.
Context (G : list formula) (v : term) (q : nat -> term)
 (i K L c R P S M n d D X Y T a r C ds B f u t b ac av bc bv h : term) (js : list term).
Let A := U (nc 0).
Let V := width v i.
Let W := width v (Succ i).
Let Q := it 207 v.
Context (site : PassCallee.site G v q i n d D X Y T a S M)
 (origin : PassNodes.origin G V R P d D X C T r js)
 (shape : derives G (Eq X (ap f u)))
 (app : derives G (AppGuards.packet V R d D f u C n A B))
 (sn : derives G (fact R (Succ V) Natural [ds;Succ n]))
 (ga : derives G (fact R (Succ V) Natural [ac;av]))
 (gb : derives G (fact R (Succ V) Natural [bc;bv]))
 (prod : derives G (mem P V (tj d D (pi A B) (U h))))
 (fn0 : derives G (mem P V (tj d D f (pi A B))))
 (arg0 : derives G (mem P V (tj d D u A)))
 (fo : derives G (obs (share v q) n f (lam A t)))
 (xo : derives G (obs (share v q) n u (U b)))
 (fired : derives G (ArithmeticParallelPassViewSyntax.contracted (share v q) t (U b) Y))
 (smaller : PassAppChildren.smaller G v q i S M X)
 (source_model : derives G (model K L (Succ K))) (source_cost : derives G (Le K (it 165 v)))
 (parent : derives G (fact L (Succ K) Tree [c;tj d D (ap f u) T]))
 (domain : derives G (stored Q (tj d D A (U ac))))
 (family : derives G (stored Q (tj ds (ctx D A) B (U bc))))
 (body : derives G (stored Q (tj ds (ctx D A) t B))).

Theorem sort_operand : derives G (PassSingle.result true M W d D X Y T).
Proof.
 pose (sm := PassNodes.earlier _ _ _ _ _ _ _ _ _ _ _ origin).
 pose proof site as local_site. destruct local_site as [ready pass original formed dm pt dn cx ends diff].
 pose (old_app := Operand.physical_tree _ _ _ _ _ source_model parent).
 assert (arg : derives G (stored Q (tj d D (U b) A))).
 { eapply StoredRows.enlarge; [|exact (Operand.adjacent_budget G K v source_cost)].
   eapply (Operand.from_application _ _ _ _ _ _ _ _ _ _ _ _ old_app sm);
     [slot 0 app|slot 1 app|slot 5 app|
      exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ ready)|exact xo]. }
 exact (Site.at_site G v q i Q S M R P n d D X Y T a r C ds A B f u t (U b) ac av bc bv h js
   site origin shape app sn ga gb prod fn0 arg0 fo xo fired smaller (reflexive G Q) domain family body arg).
Qed.
End Contracting.
Print Assumptions sort_operand.
