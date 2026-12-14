(** A positive annotated proof for the complete specialized checker,
    founded on the program and the actual right spine of each loop. *)
From Stdlib Require Import Lists.List.
From DirectWitness Require Import Graph Machine Observation.
From DirectBinary Require Import Formula Evaluate Language.
From DirectCounted Require Import Gate Plan Trace Issue.
Import ListNotations.
Definition row s x y := fork(Plan.code s)(fork x y).
Definition evidence s x := Trace.certified(row s x(run(Plan.expand s)x)).
Local Ltac children := repeat split;assumption.
Fixpoint evaluate s : forall x,evidence s x.
Proof.
 destruct s as [a|k l r|t];intro x;unfold evidence.
 - destruct a.
   + apply(Trace.put Graph.identity [x] eq_refl);children.
   + apply(Trace.put Graph.constant [x] eq_refl);children.
   + destruct x;[apply(Trace.put Graph.head0 [] eq_refl)|apply(Trace.put Graph.head2 [x1;x2]eq_refl)];children.
   + destruct x;[apply(Trace.put Graph.tail0 [] eq_refl)|apply(Trace.put Graph.tail2 [x1;x2]eq_refl)];children.
 - destruct k.
   + apply(Trace.put Graph.both [Plan.code l;Plan.code r;x;run(expand l)x;run(expand r)x]eq_refl).
     pose proof(evaluate l x);pose proof(evaluate r x);children.
   + apply(Trace.put Graph.compose [Plan.code l;Plan.code r;x;run(expand l)x;run(expand r)(run(expand l)x)]eq_refl).
     pose proof(evaluate l x);pose proof(evaluate r (run(expand l)x));children.
   + destruct x as [|fuel env].
     * apply(Trace.put Graph.loop_nil [Plan.code l;Plan.code r;run(expand l)tip]eq_refl).
       pose proof(evaluate l tip);children.
     * induction fuel as [|a _ b IH].
       -- apply(Trace.put Graph.loop_zero [Plan.code l;Plan.code r;env;run(expand l)env]eq_refl).
          pose proof(evaluate l env);children.
       -- set(acc:=run(Loop(expand l)(expand r))(fork b env)).
          apply(Trace.put Graph.loop_succ [Plan.code l;Plan.code r;b;env;a;acc;run(expand r)(fork b(fork acc env))]eq_refl).
          pose proof(evaluate r(fork b(fork acc env)));children.
 - cbn [expand];rewrite Gate.counted. destruct x as [|b env].
   + exact(Issue.counted false (Plan.code t) tip tip (run(expand t)tip)(evaluate t tip)).
   + exact(Issue.counted true (Plan.code t) b env (run(expand t)(fork b env))(evaluate t(fork b env))).
Defined.
Definition compiled p x : Trace.certified(row(Plan.compile p)x(run p x)).
Proof. pose proof(evaluate (Plan.compile p)x) as H;unfold evidence in H;rewrite roundtrip in H;exact H. Defined.
Definition output q p w := row(Plan.compile(Evaluate.compiler(query q)))(Machine.input p w)(num 1).
Definition accepted q p w (H:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke q [E.Var 0])) p w=true) : Trace.certified(output q p w).
Proof. pose proof(compiled(Evaluate.compiler(query q))(Machine.input p w)) as T.
 rewrite Evaluate.published,H in T;exact T. Defined.
Print Assumptions compiled.
Print Assumptions accepted.
