(** A contracting application at an actual changed public site. All projected
    outputs and all strict child calls use the same next checker. *)
From SubstitutionBinders Require Import Ops.
From ParallelDigit Require Funds Spine.
From CutTransform Require VarCut.
From LocalLookup Require PassNodes PassCallee PassAppChildren PassStrictChild
 PassIntermediate PassApplicationRows PassAppJoin PassSingle PassOne ProjectionRows
 StoredRows CallerEdge AppGuards LogWidth PublicWidth.
From PublicBeta Require Stored.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticScopeViews
 ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticModelCarrier
 ArithmeticDiscreteOrder ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation width v i := (LogWidth.wide (PublicWidth.base v) i).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation saved := CallerEdge.stored.
Local Abbreviation ap := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam).
Local Abbreviation U := (unary TSort).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Section Application.
Context (G : list formula) (v : term) (q : nat -> term)
 (i Q S M R P n d D X Y T a r C ds A B f u t x ac av bc bv h : term) (js : list term).
Let V := width v i.
Let W := width v (Succ i).
Let F := lam A t.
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
 (fo : derives G (obs (share v q) n f F)) (xo : derives G (obs (share v q) n u x))
 (fired : derives G (ArithmeticParallelPassViewSyntax.contracted (share v q) t x Y))
 (smaller : PassAppChildren.smaller G v q i S M X)
 (paid : derives G (Le Q (ArithmeticTermTowerBounds.iterate 207 v)))
 (domain : derives G (saved Q (tj d D A (U ac))))
 (family : derives G (saved Q (tj ds (ctx D A) B (U bc))))
 (body : derives G (saved Q (tj ds (ctx D A) t B)))
 (arg : derives G (saved Q (tj d D x A))).

Theorem principal : derives G (PassSingle.result true M W d D X Y C).
Proof.
 pose proof site as original_site.
 destruct site as [ready pass original formed dm pt dn cx ends diff].
 pose (sm := PassNodes.earlier _ _ _ _ _ _ _ _ _ _ _ origin).
 pose (sp := PassNodes.earlier_projection _ _ _ _ _ _ _ _ _ _ _ origin).
 pose (inc := PassOne.later G (PublicWidth.base v) i).
 pose (copy := fun op xs => ArithmeticModelCarrier.original_fact G V W R S op xs inc sm dm).
 pose (lifted := fun j => ProjectionRows.transport G V R P W S M j sm sp dm pt inc).
 pose (sc := PassIntermediate.scoped _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready sm dm dn app fo xo).
 pose (outs := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode W S n F x dm (snd sc)).
 pose (depth0 := and_left _ _ _ app). pose (context0 := and_left _ _ _ (and_right _ _ _ app)).
 pose (tail := and_right _ _ _ (and_right _ _ _ app)).
 pose (sA := and_left _ _ _ tail). pose (sB := and_left _ _ _ (and_right _ _ _ tail)).
 pose (sF := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tail))).
 pose (sU := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))).
 pose (fl := PublicWidth.clock_floor G v).
 assert (np : derives G (Le n V)) by exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [d;n] 1 depth0)).
 assert (aa : derives G (Le A V)) by exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Scope [n;A] 1 sA)).
 assert (bb : derives G (Le B V)) by exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Scope [Succ n;B] 1 sB)).
 assert (spi : derives G (fact S (Succ W) Scope [n;pi A B])).
 { eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode);
   [exact dm|exact (copy _ _ sA)|exact (copy _ _ sB)|]. unfold W; Funds.rawprice. }
 assert (fc : derives G (Le (Succ f) X)) by
   (eapply right_equality; [apply symmetry;exact shape|apply ArithmeticBinaryConstructors.first_bound]).
 assert (uc : derives G (Le (Succ u) X)) by
   (eapply right_equality; [apply symmetry;exact shape|apply ArithmeticBinaryConstructors.second_bound]).
 assert (fit : derives G (Le Q V)).
 { eapply transitive; [exact paid|]. eapply transitive; [|apply PassOne.first].
   unfold PublicWidth.base. apply ArithmeticTermTowerBounds.height_monotone. lia. }
 pose (dom := StoredRows.retrieve _ _ _ _ _ _ domain sm sp fit).
 pose (fn := PassStrictChild.child G v q i R P S M X d D n f F (pi A B) h
   ready fo fc sm sp dm pt depth0 context0 (and_intro _ _ _ (copy _ _ sF) (and_left _ _ _ outs))
   spi fn0 prod (smaller (Not (Eq f F)::G) (fun z hh => under G _ z hh) n d D f F (pi A B) h)).
 pose (operand := PassStrictChild.child G v q i R P S M X d D n u x A ac
   ready xo uc sm sp dm pt depth0 context0 (and_intro _ _ _ (copy _ _ sU) (and_right _ _ _ outs))
   (copy _ _ sA) arg0 dom (smaller (Not (Eq u x)::G) (fun z hh => under G _ z hh) n d D u x A ac)).
 pose (ux := and_right _ _ _ operand).
 pose (congr := PassApplicationRows.signed G (PublicWidth.base v) i R S M d D n A B f u F x C
   fl sm dm pt app (fst sc) (snd sc) (and_right _ _ _ fn) ux).
 assert (head : derives G (mem M W (ej d D X (ap F x) C))).
 { eapply VarCut.transport; [|exact congr].
   apply ArithmeticTypedSourceApplicationRules.ej_equal; first [apply eq_reflexivity|apply symmetry;exact shape]. }
 pose (physical_table := and_left _ _ _ (ArithmeticTypedSourceParallelContractum.shared_model G v q ready)).
 pose (cut := Stored.contract G v i Q R S M d D n ds A B f u t x C Y ac av bc bv
   ((share v q) 2) ((share v q) 1) paid domain family body arg sm dm pt app sn ga gb
   (fst sc) (snd sc) (and_right _ _ _ ends) physical_table fired (lifted _ arg0) ux).
 apply and_intro; [exact (and_left _ _ _ cut)|].
 exact (PassAppJoin.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   original_site sm app fo xo head (and_right _ _ _ cut)).
Qed.

Theorem at_site : derives G (PassSingle.result true M W d D X Y T).
Proof.
 pose (pre := PassCallee.prepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site
   (PassNodes.earlier _ _ _ _ _ _ _ _ _ _ _ origin)
   (PassNodes.earlier_projection _ _ _ _ _ _ _ _ _ _ _ origin)).
 pose (trail := PassNodes.path _ _ _ _ _ _ _ _ _ _ _ origin).
 apply and_intro.
 - exact (Spine.walk false _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre trail (and_left _ _ _ principal)).
 - exact (Spine.walk true _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre trail (and_right _ _ _ principal)).
Qed.
End Application.
Print Assumptions principal.
Print Assumptions at_site.
