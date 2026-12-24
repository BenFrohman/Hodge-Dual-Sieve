#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
#
# Truth Gate for Hodge-Dual-Sieve. Checks that
#  * every theorem/proposition the paper states with a Lean name has a lock entry, and every
#    lock entry is stated in the paper;
#  * each paper_claim in HodgeDualSieve/Semantics.lean is an independent transcription (it does
#    not mention formal_claim, the development's structures, predicates, classifier or instance
#    systems, and its text differs from the formal claim) carrying the paper path, sha256 and a
#    quote that occurs verbatim in the paper;
#  * each intended_correspondence is two-directional (constructor) and not Iff.rfl / rfl;
#  * each public *_locked theorem is (intended_correspondence_<id>).mp of the Lean theorem;
#  * every hash in truth-gate.lock.json matches, including the paper's sha256 and the toolchain;
#  * no sorry/admit/native_decide/axiom; lake build passes; only standard axioms are used.
# Exit 0 = pass, 1 = reject.
set -uo pipefail
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=truth-gate.lock.json; SEM=HodgeDualSieve/Semantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics

stage "static checks (independence, no rfl correspondence, provenance, completeness, hashes)"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import glob, hashlib, json, re, sys
lock = json.load(open(sys.argv[1], encoding="utf-8")); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^(?:\S|open |/--+)|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
for bad in [r"formal_claim", r"ResidualSystem", r"CoarseGraining", r"CertificateFiltration", r"\bclassify\b",
            r"IsVerified", r"IsFalsified", r"IsResidual", r"Compatible", r"Instances", r"toySystem",
            r"coarseSystem", r"toyFiltration", r"toyCoarseGraining", r"toyProject", r"intended_correspondence",
            r"_locked", r"\bsorry\b"]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
npaper = len(re.findall(r"^def paper_claim_", code, re.M))
if npaper != len(lock["entries"]): die("paper-claim-count-%d-vs-entries-%d" % (npaper, len(lock["entries"])))
if sha(region) != lock["transcriptionRegionSha256"]: die("hash-transcription-region")
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
if ("@sha256: " + paper["sha256"]) not in sem: die("paper-sha-not-in-semantics")
if open("lean-toolchain", encoding="utf-8").read().strip() != lock["toolchain"]: die("toolchain-mismatch")
flat = lambda s: re.sub(r"\s+", " ", s)
src = {p: open(p, encoding="utf-8").read() for p in glob.glob("HodgeDualSieve/*.lean") + glob.glob("*.lean")}
ids = set()
for e in lock["entries"]:
    i, full = e["id"], e["leanTheorem"]
    pub = e["publicTheorem"].split(".")[-1]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    short = full.split(".")[-1]
    rx = r"^theorem\s+%s\b" % re.escape(short)
    if not any(re.search(rx, s, re.M) for p, s in src.items() if not p.endswith("Semantics.lean")):
        die("lean-theorem-not-in-source-" + full)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", pub)
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s\s*↔\s*paper_claim_%s\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id|\bIff\.refl\b", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"theorem %s\s*:\s*paper_claim_%s\s*:=\s*\(intended_correspondence_%s\)\.mp\b" % (pub, i, i), tl):
        die("public-theorem-not-via-mp-" + i)
    if not re.search(r"@?%s\b" % re.escape(full), tl.split(".mp", 1)[1]): die("public-theorem-not-from-lean-theorem-" + i)
    if re.search(r"formal_claim", pc): die("alias-paper-claim-mentions-formal-" + i)
    if re.search(r"\bpaper_claim_%s\b" % i, fc): die("formal-claim-mentions-paper-claim-" + i)
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-Semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
    if "\\label{%s}" % e["paperLabel"] not in tex: die("paper-label-missing-" + i)
stated = {s.replace("\\_", "_") for s in re.findall(r"\\begin\{(?:theorem|corollary|proposition|lemma)\}\[\\lean\{([^}]*)\}\]", tex)}
locked = {e["leanTheorem"] for e in lock["entries"]}
if not stated: die("paper-statement-list-not-found")
missing = sorted(stated - locked)
if missing: die("paper-states-lean-theorem-but-no-lock-entry: " + ", ".join(missing))
extra = sorted(locked - stated)
if extra: die("lock-entry-not-stated-in-paper: " + ", ".join(extra))
print("static checks: PASS (%d entries; %d Lean-named statements in the paper, all locked)" % (len(lock["entries"]), len(stated)))
print("paper sha256: " + paper["sha256"])
print("lock status: " + lock["lock"]["status"])
PY

stage "scan: sorry / admit / native_decide / axiom in every tracked .lean file (comment-aware)"
python3 scripts/check_no_sorry.py || reject forbidden-token

stage "lake build"
if grep -q '"name": *"mathlib"' lake-manifest.json; then lake exe cache get || reject mathlib-cache-failed; fi
lake build 2>&1 | tee /tmp/hds_truthgate_build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || reject lake-build-failed
if grep -Eq "declaration uses 'sorry'|error:|warning:" /tmp/hds_truthgate_build.log; then reject lake-build-reported-error-warning-or-sorry; fi

stage "axiom audit of every declaration of the library (collectAxioms)"
lake env lean scripts/AxiomAudit.lean > /tmp/hds_truthgate_axioms.txt 2>&1 || { cat /tmp/hds_truthgate_axioms.txt; reject axiom-audit-failed; }
grep -E "AXIOM AUDIT (MODULE|SUMMARY|PASS)" /tmp/hds_truthgate_axioms.txt

stage "#print axioms of every locked theorem and correspondence"
lake env lean scripts/TruthGateAudit.lean > /tmp/hds_truthgate_print.txt 2>&1 || { cat /tmp/hds_truthgate_print.txt; reject print-axioms-failed; }
python3 - /tmp/hds_truthgate_print.txt "$LOCK" <<'PY' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
names = {e["publicTheorem"] for e in lock["entries"]}
names |= {"HodgeDualSieve.Semantics.intended_correspondence_" + e["id"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"#print axioms: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for l in lines: print("  " + l)
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY
echo "TRUTH GATE PASS at $(git rev-parse HEAD 2>/dev/null) toolchain $(cat lean-toolchain)"
