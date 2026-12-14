(** A single original parent tree funds all four inputs to the public cut.
    The source operator and operand can both be returning applications. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require PassCallee PassNodes PassAppChildren PassSingle PassOne AppGuards
 CallerEdge StoredRows LogWidth PublicWidth.
From PublicBeta Require Site.
From BetaSupply Require Forest Operand.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTermTowerBounds
 ArithmeticNumericConstructors ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation width v i := (LogWidth.wide (PublicWidth.base v) i).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation ap := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam).
Local Abbreviation U := (unary TSort).
Local Abbreviation z := (U (nc 0)).
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.

Section ReturningSorts.
Context (G : list formula) (v : term) (q : nat -> term)
 (i K L c R P S M n d D X Y T a r C ds f u b k h : term) (js : list term).
Let V := width v i.
Let W := width v (Succ i).
Context (site : PassCallee.site G v q i n d D X Y T a S M)
 (origin : PassNodes.origin G V R P d D X C T r js)
 (shape : derives G (Eq X (ap f u)))
 (app : derives G (AppGuards.packet V R d D f u C n z z))
 (sn : derives G (fact R (Succ V) Natural [ds;Succ n]))
 (prod : derives G (mem P V (tj d D (pi z z) (U h))))
 (fn0 : derives G (mem P V (tj d D f (pi z z))))
 (arg0 : derives G (mem P V (tj d D u z)))
 (fo : derives G (obs (share v q) n f (lam z (U b))))
 (xo : derives G (obs (share v q) n u (U k)))
 (fired : derives G (ArithmeticParallelPassViewSyntax.contracted (share v q) (U b) (U k) Y))
 (smaller : PassAppChildren.smaller G v q i S M X)
 (source_model : derives G (model K L (Succ K))) (funds : derives G (Le K (it 164 v)))
 (parent : derives G (fact L (Succ K) Tree [c;tj d D (ap f u) T])).

Theorem from_original : derives G (PassSingle.result true M W d D X Y T).
Proof.
 pose (sm := PassNodes.earlier _ _ _ _ _ _ _ _ _ _ _ origin).
 pose proof site as local_site. destruct local_site as [ready pass original formed dm pt dn cx ends diff].
 pose (stored := Operand.physical_tree _ _ _ _ _ source_model parent).
 pose (frame := ArithmeticTypedSourceParallelContractum.shared_model _ _ _ ready).
 pose (rows := Forest.from_parent G K V R d D ds n f u T b k (share v q) stored sm
    ltac:(slot 0 app) sn ltac:(slot 1 app) ltac:(slot 4 app) ltac:(slot 5 app) frame fo xo).
 pose (family_body := and_right _ _ _ rows).
 pose (body_arg := and_right _ _ _ family_body).
 assert (zero_grade : derives G (fact R (Succ V) Natural [nc 0;Zero])).
 { eapply ArithmeticNumericConstructors.zero; [exact sm|].
   eapply transitive; [|apply PassOne.first].
   eapply transitive; [|apply (ArithmeticTermTowerBounds.height_monotone (ArithmeticTermTowerBounds.height (invoke Natural [Zero;Zero])) 531);vm_compute;lia].
   exact (ArithmeticTermTowerBounds.expression_bound (invoke Natural [Zero;Zero]) G (fun _=>Zero) v (fun _=>zero G v)). }
 exact (Site.at_site G v q i (Forest.price K) S M R P n d D X Y T a r C ds z z f u (U b) (U k)
   (nc 0) Zero (nc 0) Zero h js site origin shape app sn zero_grade zero_grade prod fn0 arg0 fo xo fired smaller
   (Forest.affordable _ _ _ funds) (and_left _ _ _ rows) (and_left _ _ _ family_body)
   (and_left _ _ _ body_arg) (and_right _ _ _ body_arg)).
Qed.
End ReturningSorts.
Print Assumptions from_original.
