# Typed preservation for a complete degree pass

Given the scheduled models, round funding, an incoming paired typing and label row, and the actual pass row, `ManuscriptOuterComplete.Walk.run` selects four witnesses. They give a shared typing and label certificate at the two pass outputs with the original classifier and grade, two subject erasures and a signed equation from the old erasure to the new one. The typing key and the signed key each fit the original incoming certificate's allowance. The theorem covers zero and positive contraction counts. [Joint conclusion](walk/Answer.v) · [Bounded induction](walk/Driver.v) · [All six rules](walk/complete/Walk.v)

| Public declaration | Result |
| --- | --- |
| `ManuscriptOuterPass.Endpoint.preserve` | `Actions.preserve_positive` for the actual pass on the prior round's entry |
| `ManuscriptOuterPass.Endpoint.service` | `HitTyping.service (RoundBudget.funding Var)`, including the two processed children and their parent at the old dependent classifier |
| `ManuscriptOuterPass.Endpoint.lower` | `Actions.lower_peak` by the checked descent deduction |
| `ManuscriptOuterPass.Endpoint.from_elaboration` | From `TraceEndpoint.elaborates`, an empty-context EA deduction of the literal checker consistency sentence |

[Public declarations](completion/Endpoint.v) · [Prior-round reconstruction](service/Round.v) · [Typing at a firing site](service/Descent.v)

At a retained application the processed operand may change the result of substitution into the operator's family. The retained writer obtains the new cut, uses the signed classifier equation from new to old, and converts the rebuilt application at the caller's original grade. The subject proof follows the forward equations on the two children. Both selected witnesses can immediately serve as the operand of a firing parent in the same scheduled tables. [Family substitution](family/Family.v) · [Typing at the caller](retained/Endpoint.v) · [Forward subject equation](subject/Endpoint.v) · [Parent reuse](nested/Nested.v)

The count-zero case constructs the actual erased subject, writes its reflexivity proof and reuses the incoming typing certificate. For a positive count, the induction descends at strict physical typing-child keys. In particular it uses both children of an application before reading the link flag. [Zero case](identity/Zero.v) · [Application dispatch](walk/complete/Application.v) · [Abstraction](nodes/Lambda.v)
