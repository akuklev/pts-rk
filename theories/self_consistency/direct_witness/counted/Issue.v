(** Introduce a marked rule at the original PTS judgment. The guard is
    computed on its two fields before it is handed to the continuation. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectBinder Require Import Shape.
From DirectCounted Require Import Gate Trace.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition keys := [15;14;0;1;2;3].
Definition open6 e : Term nat 6 := match assemble e keys with Some t=>t|None=>𝓤 0 end.
Definition field i := open6(v i).
Definition ctx paired : Ctx nat 6 := Run.context 4 &
 Shape.G(if paired:bool then var(fsucc fzero) else lift_closed Run.empty) &
 Shape.G(var(fsucc(fsucc(fsucc(fsucc fzero))))).
Definition build paired ok := open6(nlams(Trace.guards paired ok++
 [(17,Trace.premise(Trace.sub paired))]++Trace.cases)
 (napps(v(Trace.tag paired ok))(map v(Trace.names paired)++map v[14;15;16]++
 [napps(v 17)Trace.arguments]))).
Definition checking {n} (b gb val gv:Term nat n) :=
 app(app(app(app(lift_closed Gate.term)b)gb)val)gv.
Definition stated paired ok := Arrow
 (Gate.sign ok(checking(Run.interpret field(Trace.bound paired))(field 14)(field 3)(field 15)))
 (Arrow(Trace.at_(Run.interpret field(Trace.sub paired)))(Trace.at_(Run.interpret field(Trace.out paired ok)))).
Lemma opened paired ok : Typed(ctx paired)(build paired ok)(stated paired ok).
Proof. destruct paired,ok. all: eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition bd paired b := if paired:bool then b else tip.
Definition xs (p b env v:tree) := [p;b;env;v].
Definition packing paired p b env v (i:Fin 6) := nth(Run.number i)
 [Shape.provide v;Shape.provide(bd paired b);Run.quote p;Run.quote b;Run.quote env;Run.quote v]Run.empty.
Lemma instance paired ok p b env v :
 Typed ε (replace(packing paired p b env v)(build paired ok))
 (Arrow(Gate.sign ok(Gate.use(bd paired b)v))
 (Arrow(Trace.at_(Run.quote(fill(Trace.sub paired)(xs p b env v))))
 (Trace.at_(Run.quote(fill(Trace.out paired ok)(xs p b env v)))))).
Proof.
 pose proof(typing_replace _ _ _ (opened paired ok) 0 ε(packing paired p b env v)) as T.
 specialize(T ltac:(intro i;destruct paired;repeat depelim i;first[apply Run.quote_typed|apply Shape.provided])).
 destruct paired,ok;unfold stated,Trace.sub,Trace.out,Trace.input,Trace.bound,Graph.instr,Graph.goal,Gate.sign,checking,Trace.at_ in T;
 cbn [Run.interpret] in T;unfold Run.combine in T;
 repeat(rewrite replace_arrow in T||rewrite replace_application in T||rewrite replace_lift_closed in T);
 exact T.
Qed.
Definition counted paired p b env v (child:Trace.certified(fill(Trace.sub paired)(xs p b env v))) :
 Trace.certified(fill(Trace.out paired (Gate.decision(bd paired b)v))(xs p b env v)).
Proof. destruct child as [q Q].
 pose proof(instance paired (Gate.decision (bd paired b)v) p b env v) as T.
 pose proof(arrow_application _ _ _ _ _ T(Gate.supplies _ _)) as F.
 eexists;exact(arrow_application _ _ _ _ _ F Q).
Defined.
Print Assumptions opened.
Print Assumptions counted.
