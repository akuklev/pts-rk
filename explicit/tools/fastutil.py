"""Resolve the pinned JVM dependency and include it in the standalone kernel JAR."""
import hashlib
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from zipfile import ZipFile

VERSION = "8.5.14"
ARTIFACT = Path(f"it/unimi/dsi/fastutil-core/{VERSION}/fastutil-core-{VERSION}.jar")
DIGEST = "8fb6fe5989a32a74df3158fd8d6b91a4dfc44348772a8654c47dcadd1090a4d8"


def verified(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit(f"Wrong SHA-256 for fastutil-core {VERSION}: {path}")
    return path.resolve()


def resolve(cache):
    if "FASTUTIL_JAR" in os.environ:
        return verified(Path(os.environ["FASTUTIL_JAR"]))
    local = Path.home() / ".m2/repository" / ARTIFACT
    target = cache / ARTIFACT.name
    for path in (local, target):
        if path.is_file():
            return verified(path)

    cache.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=cache) as stage:
        path = Path(stage) / ARTIFACT.name
        url = f"https://repo.maven.apache.org/maven2/{ARTIFACT.as_posix()}"
        with urlopen(url, timeout=60) as src:
            path.write_bytes(src.read())
        verified(path).replace(target)
    return target.resolve()


def bundle(dependency, output):
    with ZipFile(verified(dependency)) as lib, ZipFile(output, "a") as app:
        for info in lib.infolist():
            if info.filename.endswith(".class"):
                app.writestr(info, lib.read(info))
        license_dir = Path(__file__).parent / "licenses/fastutil-core"
        for notice in ("LICENSE", "NOTICE"):
            app.write(license_dir / notice, f"META-INF/licenses/fastutil-core/{notice}")


if __name__ == "__main__":
    if sys.argv[1] == "resolve":
        print(resolve(Path(sys.argv[2])))
    elif sys.argv[1] == "bundle":
        bundle(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        raise SystemExit("Expected resolve CACHE or bundle DEPENDENCY OUTPUT")
