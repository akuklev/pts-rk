# Signed constructors for downstream Rocq theories

Add `ManuscriptSourceSix` to the downstream theory's Dune dependencies. The exact three-import probe and its closed assumption reports are preserved here. [Probe.v](Probe.v) · [Normal build](normal-build.json) · [Probe receipt](normal-probe.json)

```coq
From ManuscriptSourceSix Require SignedRows BinderSigned ChurchCongruence.
Check SignedRows.beta.
Check BinderSigned.lambda_body.
Check ChurchCongruence.product_fields.
```

The registered core builds SignedRows, SignedFamily, SignedSteps, SignedApplication, BinderRows, BinderSigned, Receiver and ChurchCongruence. SignedRows reads the six-rule rows directly. ChurchCongruence uses Receiver for binary application. The original proof scheduler enters at PhysicalConversion in the separate elaboration clients. The normal Dune dependency inventory of the three public roots contains 2,012 project modules and all eight core modules.

The macOS receipt covers the normal project build in its receiving Dune directory. Its archive includes the two relevant Dune stanzas, the eight sources, the command, timestamps and exit code. The separately launched probe checks the actual objects from that build. The source-only Linux package contains the project dependencies reached by those same targets, their original .v files, reduced Dune stanzas preserving their logical names, and the pinned pristine upstream sources. [Linux source package](linux-sources.tar.gz)

The Linux source-only replay passed with the pinned toolchain. All six assumption reports closed. Recursive kernel checking covered all 2,012 project modules among 2,213 libraries and matched the 150-library pristine context. The evidence archive includes the commands, exit codes and complete logs. [Linux receipt](linux-receipt.json) · [Linux logs](linux-evidence.tar.gz)

All 30 physical elaboration clients passed a fresh macOS replay against the registered core and projection dependencies. The nine named probes closed. The recursive check covered 2,539 libraries and matched the pristine context. [Elaboration client receipt](port/receipt.json)
