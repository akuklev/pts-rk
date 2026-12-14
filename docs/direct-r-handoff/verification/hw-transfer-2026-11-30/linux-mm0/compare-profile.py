"""Compare the standalone ZIP to the reconstructed whole-bundle verification profile."""
import hashlib
import json
import lzma
from pathlib import Path
import sys
import zipfile
import zlib


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def file_pin(path, expected):
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    require(digest == expected, str(path))
    return dict(name=path.name, bytes=path.stat().st_size, sha256=digest)


def main(whole, standalone):
    result = dict(
        whole=file_pin(whole, "3962fead6c47193d6292131027a06364cb5873e4b3d9f79d43a097cc19891ef0"),
        standalone=file_pin(standalone, "471e0966fe7d83127f82c2fd15543a35d1a2bd863439c3a38757e33a475cd3e0"),
    )
    with zipfile.ZipFile(whole) as source, zipfile.ZipFile(standalone) as candidate:
        manifest = source.read("MANIFEST.json")
        result["whole_manifest_sha256"] = sha(manifest)
        indices = json.loads(manifest)["indices"]

        def rows(index):
            pin = indices[index]
            with source.open(pin["member"]) as stream:
                digest = hashlib.sha256()
                count = 0
                for line in stream:
                    digest.update(line)
                    count += 1
                    yield json.loads(line)
            require(count == pin["rows"] and digest.hexdigest() == pin["sha256"], index)

        chunks = {row["sha256"]: row for row in rows("chunks")}
        profile = {}
        receipt = json.loads(candidate.read("expectations/verifier/build-receipt.json"))
        vendor_pins = {
            "roots/vendor-mm0/mm0-c/" + name: pins["upstream_sha256"]
            for name, pins in receipt["source_files"].items()
        }
        matched_vendor = set()
        total = 0
        decode = {"raw": bytes, "xz": lzma.decompress, "zlib": zlib.decompress}
        for row in rows("files"):
            if row["path"] in vendor_pins:
                require(row["sha256"] == vendor_pins[row["path"]], row["path"])
                matched_vendor.add(row["path"])
            if "verification" not in row["profiles"]:
                continue
            prefix = "verification/"
            require(row["path"].startswith(prefix), row["path"])
            name = row["path"][len(prefix):]
            require(name not in profile, name)
            digest = hashlib.sha256()
            size = 0
            with candidate.open(name) as stream:
                for key in row["chunks"]:
                    chunk = chunks[key]
                    encoded = source.read(chunk["member"])
                    require(sha(encoded) == chunk["encoded_sha256"], key)
                    data = decode[chunk["codec"]](encoded)
                    require(sha(data) == key and len(data) == chunk["bytes"], key)
                    require(stream.read(len(data)) == data, name)
                    digest.update(data)
                    size += len(data)
                require(stream.read(1) == b"", name)
            require(digest.hexdigest() == row["sha256"] and size == row["bytes"], name)
            profile[name] = {"bytes": size, "sha256": digest.hexdigest()}
            total += size
        require(sorted(profile) == sorted(candidate.namelist()), "File sets differ")
        require(matched_vendor == set(vendor_pins), "Upstream vendor file set differs")
        result.update(files=len(profile), logical_bytes=total,
                      matching_upstream_vendor_index_pins=len(matched_vendor),
                      whole_file_index_sha256=indices["files"]["sha256"],
                      whole_handover_sha256=sha(source.read("HANDOVER_TO_CODEX.md")),
                      key_members={n: profile[n] for n in (
                          "BUNDLE_MANIFEST.json", "certificate/final.mmb", "contracts/final.fixed.mm0",
                          "verify_portable_bundle_v2.py", "verification_common_v2.py",
                          "controls/control-recipes.json", "expectations/expectations.json",
                          "expectations/verifier/build-receipt.json", "provenance/final-independent-audit.json")},
                      status="EXACT_PROFILE_BYTES_AND_PATHS")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
