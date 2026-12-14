import {readFileSync} from "node:fs";
import {join} from "node:path";
import {sha256, theoryParameters, tutorial} from "./tutorial.mjs";

const units = ["compiler", "signature", "mmb", "nonbinding-signature", "nonbinding-mmb",
  "nonbinding", "binding-signature", "binding-mmb", "binding"];
export const runtime = [...units.map(unit => unit + ".wasm"), "compiler.jar",
  "checker.wasm", "checker-bounded.wasm", "checker-bounded.wat"];
export const sources = [...units.flatMap(unit => [unit + ".lkt", unit + ".wat"]),
  "Jvm.kt", "build.sh", "compile.mjs", "check-certificate.mjs", "verification.mjs",
  "checker-worker.mjs", "let-check.mjs", "nat.mjs", "tests/target.mjs",
  "fixtures/projections.mm0", "fixtures/projections.mmb",
  "release/archive.py", "release/build.mjs", "release/BUNDLE.md", "release/compile-tutorial.mjs",
  "release/manifest.mjs", "release/tutorial.mjs", "release/verify.mjs"];
export const files = ["README.md", "normsubst-typechecker/typechecker.wat",
  ...runtime.map(file => "build/" + file), ...sources.map(file => "mm0-compiler/" + file),
  ...["id.mm0", "id.mm1", "id.mmb", "subject.bin", "classifier.bin", "certificate.bin", "LICENSE.txt"]
    .map(file => "tutorial/" + file)].sort();

export const declaration = {
  format: 1,
  version: "0.3.0",
  mm0Revision: tutorial.revision,
  mm0Specification: tutorial.specFile,
  mm1Proof: tutorial.proofFile,
  theorem: tutorial.theorem,
  publicOrdinal: tutorial.publicOrdinal,
  profile: tutorial.profile,
  theoryParameters,
  theoremParameters: ["A"],
  encoding: "PTSrk annotated prefix, subject followed by classifier",
};
export const bundleName = "ptsrk-mm0-compiler-" + declaration.version;

export const fixedHashes = {
  "normsubst-typechecker/typechecker.wat": "c931328d4bb8abb497db6e12a47c314b189b70d077a868b577b3fad9d1f22571",
  "build/checker.wasm": "e946e45444b179d392e1a7e7375fc2090ec898e684a694bc3b382bc4733e504d",
  "build/checker-bounded.wat": "eb99ecf0dc142590b21c23e1a69ad552f96a4033218aa19f2ae5d643883b730d",
  "build/checker-bounded.wasm": "bf1b60eee3891de6917c46dcc5e4bf6d7294638ca5b80a50f1a8e55a90283103",
  "tutorial/id.mm0": tutorial.spec,
  "tutorial/id.mm1": tutorial.proofPrefix,
  "tutorial/id.mmb": tutorial.binary,
  "tutorial/certificate.bin": tutorial.certificate,
};

export const fileRecord = bytes => ({bytes: bytes.length, sha256: sha256(bytes)});
export function inventory(root) {
  return Object.fromEntries(files.map(path => [path, fileRecord(readFileSync(join(root, path)))]));
}
