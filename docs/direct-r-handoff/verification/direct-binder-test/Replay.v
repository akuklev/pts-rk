From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From DirectWitness Require Import Run.
From DirectBinder Require Import Boundary Changed Expressions Evaluate Traverse SyntaxFold Substitute Reuse Endpoint Worker Cursor Second.

From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel.
Import ListNotations.
Fixpoint tokens {n} (t:Term nat n) (acc:list nat) : list nat := match t with
 | 𝓤 r => 0::r::acc | var i => 1::Run.number i::acc
 | app f x => 2::tokens f (tokens x acc)
 | lam A b => 3::tokens A (tokens b acc) | Π A B => 4::tokens A (tokens B acc) end.
Definition sample_expr := redex (redex bound bound) (redex (universe 8) bound).
Definition j := 3.
Definition nested := Reuse.previous j sample_expr.
Definition old_type := Reuse.previous_type j sample_expr.
Definition fresh := Changed.normal j (Some 8).
Definition second := lam (Reuse.D j sample_expr) (lam (Reuse.op_type j sample_expr)
 (app (var fzero) (Reuse.fresh j sample_expr))).
Definition second_type := Π (Reuse.D j sample_expr) (Π (Reuse.op_type j sample_expr)
 (app (Reuse.old j sample_expr) (var (fsucc fzero)))).
Definition gen := generate (@Expressions.term 0 sample_expr).
Definition sample (i:nat) := match i with
 | 0=>(nested,old_type)
 | 1=>(fresh,old_type)
 | 2=>(fresh,Changed.normal_type j None)
 | 3=>(second,second_type)
 | 4=>(Boundary.motive,CommonCodes.Arrow Run.cell (𝓤 1))
 | 5=>(Boundary.motive,CommonCodes.Arrow Run.cell (𝓤 4))
 | 6=>(Evaluate.evaluator,Evaluate.evaluator_type)
 | 7=>(Traverse.walk,Traverse.walk_type)
 | 8=>(Endpoint.program,Endpoint.program_type)
 | 9=>(Evaluate.eval gen (ground j),Run.cell)
 | 10=>(ground 8,Run.cell)
 | 11=>(read_value gen (Changed.body j),Run.cell)
 | 12=>(SyntaxFold.literal fresh,Run.cell)
 | 13=>(read_value gen (Changed.family j),Run.cell)
 | 14=>(SyntaxFold.literal (Changed.normal_type j (Some 8)),Run.cell)
 | 15=>(Worker.program,Cursor.reader_type)
 | 16=>(source_call j sample_expr (Second.next j sample_expr),Run.cell)
 | 17=>(Run.combine (SyntaxFold.literal (app (var fzero) (Reuse.fresh j sample_expr)))
     (SyntaxFold.literal (app (Reuse.old j sample_expr) (var (fsucc fzero)))),Run.cell)
 | _ => (match Second.stage (Expressions.tree j sample_expr) Second.maker with
         | Some t=>t | None=>𝓤 42 end,Run.cell)
 end.
Definition stream i := let '(subject,T):=sample i in tokens subject (tokens T []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
