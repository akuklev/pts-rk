# Original lambda-equality packet

The scheduler can use `LambdaPacket.original_lambda_equality k room` at source tag 13 for every `room : 814 <= k`. The builder reads the three ordered child packets selected by the original proof-tree induction. Its rule-specific inputs consist of the literal lambda-equality clause and those children. [Builder](../../../../theories/self_consistency/manuscript_step2/binder_construction/lambda_equality/LambdaPacket.v) · [Consumer typecheck](SchedulerInterface.v)

```coq
forall k : nat, 814 <= k ->
  Assembler.builder k OriginalPackets.original
    ArithmeticCheckerRules.rule_lambda_equality Certificate.shape13
```

The three source premises are Γ ⊢ A = N : U_a, Γ,A ⊢ t = u : B, and Γ,A ⊢ B : U_b. The two signed children supply the left and right typings of their endpoints. The packet retains the input proof code for the original equality and adds bounded original trees for the following three judgments in one original checker.

| Field | Output judgment |
|---|---|
| Left typing | Γ ⊢ λ A t : Π A B |
| Right typing | Γ ⊢ λ N u : Π A B |
| Classifier formation | Γ ⊢ Π A B : U_m, with m representing max(a+1,b) |

`LambdaChildren.harvest` uses `LambdaSite.from_packets` to obtain Γ,N ⊢ B : U_b and Γ,N ⊢ u : B. Original lambda formation types the right endpoint at Π N B. Domain symmetry supplies Γ ⊢ N = A : U_a. Reflexivity of the transported family supplies Γ,N ⊢ B = B : U_b. Original product equality on those two premises compares Π N B to Π A B in the direction required by ordinary conversion. [Child selection](../../../../theories/self_consistency/manuscript_step2/binder_construction/lambda_equality/LambdaChildren.v) · [Seven original rule instances](../../../../theories/self_consistency/manuscript_step2/binder_construction/lambda_equality/LambdaClauses.v)

The grade calculation uses the original numeral and maximum relations. It takes 500 levels from the common child carrier Q. Two 14-level pads suffice for all seven rule rows, so they fit at 528. The changed-binder induction pays 761 levels from the same Q. At that width the original Horn projection derives both endpoints and the classifier. Physical expansion and table storage take 53 more levels by `Storage.cost_table`. The resulting sufficient block size is 814. [Grade and clause bounds](../../../../theories/self_consistency/manuscript_step2/binder_construction/lambda_equality/LambdaRank.v) · [Packet cost](../../../../theories/self_consistency/manuscript_step2/binder_construction/lambda_equality/LambdaPacket.v)

## Replay

Run from the repository root with the pinned local switch. The first two inputs identify the accepted binder suite and its integration receipt. The third is a snapshot of the scheduler, including its compiled `BetaRule` and `Certificate`. The final argument is an existing parent directory for a new build.

```sh
python3 verification/step2-parallel-continuation/binder-construction/lambda-equality/verify.py \
  _build/binder-construction.sN11Hqgx/accept-8nx_e39c \
  _build/binder-construction.sN11Hqgx/interface-28odhyq9 \
  _build/lambda-equality.LQqv8bA4/scheduler \
  _build/lambda-equality.LQqv8bA4
```

## Acceptance

Rocq 9.2 rebuilt the four binder-side modules and the direct scheduler probe in `accept-c330x3c6/binder`. All six assumption reports closed. The kernel checked those five roots and three additional scheduler libraries. The other 3,230 loaded objects matched the prior integration receipt by hash, covering all 3,238. Both kernel assumption summaries matched a new recursive check of the pristine `PTSrk.Ranks` objects from upstream revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. [Receipt](receipt.json) · [Commands, scheduler sources and logs](evidence.tar.gz) · [Archive hash](archive.json)

To consume the verified object, add `-Q _build/lambda-equality.LQqv8bA4/accept-c330x3c6/binder BinderLambda` alongside the pinned original libraries and import `BinderLambda.LambdaPacket`. The proof uses the scheduler’s `BetaRule.materialize` to recover physical trees. The separate probe checks against `Certificate.shape13` at the scheduler snapshot recorded in the receipt. Cicero owns integration into the live certificate.
