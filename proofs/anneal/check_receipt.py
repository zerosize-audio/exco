#!/usr/bin/env python3
# Enforces strict untainted Anneal Receipt v3 verification gate
import hashlib, json, pathlib, sys

path = sys.argv[1]
with open(path, "r", encoding="utf-8") as f:
    r = json.load(f)

status = r.get("status", "")
taint = r.get("taint_reasons", ["missing_field"])
assumptions = r.get("assumptions", [])
deferred = r.get("deferred", [])

problems = []
if status not in ("selected_unit_verified", "crate_verified"):
    problems.append(f"unexpected status: {status!r}")
if taint:
    problems.append(f"non-empty taint_reasons: {taint}")
# Anneal 0.2.0-alpha.19 defers these two items in every receipt: they are limits of the
# toolchain release (it does not yet report its full review surface or tie source to the
# deployed binary), not gaps in the selected unit's proof. Anything else deferred fails.
TOOLCHAIN_DEFERRED = {
    "complete review-surface reporting",
    "source-to-deployed-binary correspondence",
}
unexpected = [d for d in deferred if d not in TOOLCHAIN_DEFERRED]
if unexpected:
    problems.append(f"unverified deferred items: {unexpected}")

# The proof is about these exact files.
root = pathlib.Path(__file__).resolve().parents[2]
for source in r.get("sources", [{"relative_path": "no source", "sha256": ""}]):
    file = root / source["relative_path"]
    digest = hashlib.sha256(file.read_bytes()).hexdigest() if file.exists() else "missing"
    if digest != source["sha256"]:
        problems.append(f"{source['relative_path']} is not the file that was verified")

if problems:
    for p in problems:
        print("ANNEAL GATE FAIL:", p, file=sys.stderr)
    sys.exit(1)

for d in deferred:
    print("ANNEAL CAVEAT (toolchain-deferred):", d)
print(f"ANNEAL GATE PASS: status={status}, spec_sha256={r.get('specification_manifest_sha256', 'n/a')[:16]}")
