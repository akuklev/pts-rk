# Observation cost at the written witness

Import `ManuscriptObservationCost.Envelope`. For an accepted original private row with fields `[a; E; t; q; d]`, the checker uses the very same `q` and `d`. It measures tokens and trees in the `true` mode, domains and lists of children in the `false` mode. A single finite cost table handles all four opcodes. [Checker clauses](../../../theories/self_consistency/manuscript_step2/observation_cost/CostProgram.v)

| Given | Object-EA conclusion | Endpoint |
| --- | --- | --- |
| Private token or domain formation at `q` | Some `p ≤ V+1` has a cost formation row at `q`. | `Formation.original_mass` |
| A private observation and a cost mass row at its result | Some bounded `k` prices the same written witness `d` at that mass. | `ObservationTotal.original_handler` |
| A private observation and private formation of its result | Bounded witnesses `p,k` supply both cost rows. | `ObservationTotal.original_weight` |
| Any cost row at `q,d,p,k` | `p ≤ q+1`, `p ≤ k ≤ (p+d+1)(d+1)`, and numerical code bounds for both `q` and `d`. | `CostBounds.weight_bounds` |
| Any such cost row and `a,E,t ≤ z` | Both complete root call codes fit `Envelope.call_width z k`. | `Envelope.output_calls` |

With `B(p) = 2^(16(p+1))`, the token bound is `q+16 ≤ 2^B(p)`. The domain bound is `q+16 ≤ 2^(2(B(p)+1))`. The witness bounds replace `q,p` with `d,k` for the corresponding opcode. The extra pair layer pays for a last domain cons that has the full mass of its head. [Numerical definitions](../../../theories/self_consistency/manuscript_step2/observation_cost/Budget.v)

For a private width `V`, `Payment.width V` reserves one four-field call with all registers bounded by `2(V+1)²`. This is a fixed polynomial in `V`. `Envelope.allocate` constructs the table under the usual single finite-set capacity at that width. Its model capacity never occurs in the definitions of mass, weight, or either numerical-code bound. [Table allocation and output call bounds](../../../theories/self_consistency/manuscript_step2/observation_cost/Envelope.v)

Formation of the incoming result is an explicit premise. The original private lambda rule can accept a witness at an unformed output token when its body ignores the bound variable. The separate expansion proof exhibits such a closed row. Parent-side reallocation still has to provide the rows for the transformed private observation, bound its external fields and fund the four model witnesses across the conversion chain. [Original-row induction](../../../theories/self_consistency/manuscript_step2/observation_cost/ObservationTotal.v) · [Raw-row example](../../../theories/self_consistency/manuscript_step2/observer_expansion/RawBoundary.v)

The native cross-probe instantiates Boyle’s quotation at the actual `ObservationChecker.check` and `check_args` results. A successful computation supplies a certificate for the written code, the numeral of the native mass and the numeral of its returned cost. This agrees with the original native application charge, including addition associativity. [Typed probe](Probe.v) · [Native quotation](../../../theories/self_consistency/manuscript_step2/observer_expansion/MeasuredQuote.v)

## Verification

The separate pinned run compiles a fresh source closure with the Dune cache disabled. It checks all twelve named assumption reports and recursively checks the candidate and pristine roots. The archive contains the staged sources, per-stage commands, times, exits, hashes and raw kernel output. The upstream root is `PTSrk.Ranks` from `723cf2ec`. [macOS receipt](mac-receipt.json) · [macOS evidence](mac-evidence.tar.gz) · [Exact staged inputs](sources.tar.gz)

Both the macOS and Linux runs obtained twelve closed reports and recursively checked 386 candidate libraries. Each matched the 150-library pristine context byte for byte. The Linux replay checked the same staged source hashes. [Linux receipt](linux-receipt.json) · [Linux evidence](linux-evidence.tar.gz)

From the repository root, use a fresh output path.

```sh
python3 verification/step2-parallel-continuation/observation-cost/replay.py /tmp/pts-observation-cost-fresh
```

For an independent Linux replay, unpack `sources.tar.gz` into an empty directory on the pinned worker, activate its Rocq environment and run `python3 worker.py` there. The worker verifies the SHA-256 manifest before building.
