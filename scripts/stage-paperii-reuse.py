#!/usr/bin/env python3
"""Stage exact, read-only Paper II source closure for one independent proof track.
Verify source revision and blob IDs; apply explicitly recorded local API-only patches.
Preserve original namespaces and theorem meaning.
Only Lean source in the selected closure is copied, never manuscript files.
"""
import json, pathlib, re, subprocess, sys, hashlib
P = pathlib.Path
manifest = json.loads(P("docs/paperii-reuse-manifest.json").read_text())
upstream = P(sys.argv[1])
group = sys.argv[2]
track = manifest["groups"][group]
def git(*args):
    return subprocess.check_output(["git", "-C", str(upstream), *args])
def checked_text(*args):
    return git(*args).decode().strip()
assert checked_text("rev-parse", "HEAD") == manifest["commit"]
assert checked_text("rev-parse", "HEAD^{tree}") == manifest["tree"]
assert P("lean-toolchain").read_text().strip() == manifest["target_lean"]
assert checked_text("show", "HEAD:lean-toolchain") == manifest["lean"]
assert next(x["rev"] for x in json.loads(P("lake-manifest.json").read_text())["packages"] if x["name"]=="mathlib") == manifest["target_mathlib"]
source_manifest = json.loads(git("show", "HEAD:lake-manifest.json"))
assert next(x["rev"] for x in source_manifest["packages"] if x["name"]=="mathlib") == manifest["mathlib"]
roots = ["PaperIIClean." + x for x in track["roots"]]
stack = list(roots)
seen = {}
while stack:
    mod = stack.pop()
    if mod in seen:
        continue
    assert re.fullmatch(r"PaperIIClean(?:\.[A-Za-z0-9_]+)+", mod), mod
    path = P(mod.replace(".", "/") + ".lean")
    blob = git("show", "HEAD:" + path.as_posix())
    oid = checked_text("rev-parse", "HEAD:" + path.as_posix())
    assert hashlib.sha1(b"blob " + str(len(blob)).encode() + b"\0" + blob).hexdigest() == oid
    text = blob.decode()
    seen[mod] = (path, blob, oid)
    for line in text.splitlines():
        m = re.match(r"\s*(?:public )?import\s+(.+)", line)
        if m:
            for dependency in m[1].split("--",1)[0].split():
                if dependency.startswith("PaperIIClean."):
                    stack.append(dependency)
                elif not dependency.startswith(("Mathlib", "Lean", "Init")):
                    raise RuntimeError("Unexpected imported module: " + dependency)
assert len(seen) == track["closure"], (group, len(seen), track["closure"])
for path, blob, _ in seen.values():
    assert not path.exists(), "Refusing overwrite: " + str(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(blob)
# Local v4.36 compatibility edits AFTER exact source verification.
# The original blob hashes above remain the provenance record.
compat_edits = [
    ("PaperIIClean/CompletedCuspParity.lean", "  Sheaf.Hom.mk\n    { app := fun U => by", "  CategoryTheory.ObjectProperty.FullSubcategory.homMk\n    { app := fun U => by"),
    ("PaperIIClean/CompletedCuspParity.lean", "  apply e.commRingCatIsoToRingEquiv.injective\n  change e.hom (scalarSectionAt (Xc) (structuralCoefficient sC c) U01) =", "  have hinj : Function.Injective (fun x : Γ(Xc,U01) => e.hom x) := by\n    intro x y hxy\n    simpa only [Iso.hom_inv_id_apply] using congrArg (fun z => e.inv z) hxy\n  apply hinj\n  change e.hom (scalarSectionAt (Xc) (structuralCoefficient sC c) U01) ="),
    ("PaperIIClean/CompletionDegreeBound.lean",
     "      ({algebraMap F (w.adicCompletion F)\n        (IsCyclotomicExtension.zeta (p.1^(a+1)) ℚ F)} :",
     "      ({(algebraMap F (w.adicCompletion F)\n        (IsCyclotomicExtension.zeta (p.1^(a+1)) ℚ F))} :"),
    ("PaperIIClean/LocalCyclotomicCompletion.lean",
     "  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm",
     "  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]\n  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm"),
    ("PaperIIClean/CuspValuedCompletion.lean",
     "theorem completion_nat_order (n : ℕ) (hn : n ≠ 0) :\n    Module25.vnorm w p (n : E) = (padicValNat p n : ℚ) := by\n  obtain ⟨m,hm⟩ := (padicValNat_dvd_iff_le (p := p) (n := padicValNat p n) hn).2 le_rfl\n  have hc : ¬ p ∣ m := by\n    rintro ⟨t,ht⟩\n    apply pow_succ_padicValNat_not_dvd (p := p) hn\n    refine ⟨t,?_⟩\n    calc\n      n = p ^ padicValNat p n * m := hm\n      _ = p ^ (padicValNat p n + 1) * t := by\n        rw [ht, pow_succ]\n        ring\n  have hm0 : m ≠ 0 := by\n    intro h\n    rw [h] at hc\n    exact hc (dvd_zero p)\n  have hcast : (n : E) = (p : E)^(padicValNat p n)*(m : E) := by\n    have hc' := congrArg (fun k : ℕ => (k : E)) hm\n    simpa only [Nat.cast_mul, Nat.cast_pow] using hc'\n  change Module23.normalizedOrder (w (p : E)) (w (n : E)) = _\n  rw [hcast,Module24.normalized_mul w p _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)) (Nat.cast_ne_zero.mpr hm0)]\n  have hpow := Module27.prime_power_order w p (padicValNat p n) (completion_prime_log L p v)\n  unfold Module25.vnorm at hpow\n  rw [hpow,Module24.normalized_unit w p (completion_coprime_nat L p v m hc),add_zero]\n",
     "theorem completion_nat_order (n : ℕ) (hn : n ≠ 0) :\n    Module25.vnorm w p (n : E) = (multiplicity p n : ℚ) := by\n  obtain ⟨m,hm⟩ := (multiplicity_dvd_iff_le (p := p) (n := multiplicity p n) hn).2 le_rfl\n  have hc : ¬ p ∣ m := by\n    rintro ⟨t,ht⟩\n    apply pow_succ_multiplicity_not_dvd (p := p) hn\n    refine ⟨t,?_⟩\n    calc\n      n = p ^ multiplicity p n * m := hm\n      _ = p ^ (multiplicity p n + 1) * t := by\n        rw [ht, pow_succ]\n        ring\n  have hm0 : m ≠ 0 := by\n    intro h\n    rw [h] at hc\n    exact hc (dvd_zero p)\n  have hcast : (n : E) = (p : E)^(multiplicity p n)*(m : E) := by\n    have hc' := congrArg (fun k : ℕ => (k : E)) hm\n    simpa only [Nat.cast_mul, Nat.cast_pow] using hc'\n  change Module23.normalizedOrder (w (p : E)) (w (n : E)) = _\n  rw [hcast,Module24.normalized_mul w p _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)) (Nat.cast_ne_zero.mpr hm0)]\n  have hpow := Module27.prime_power_order w p (multiplicity p n) (completion_prime_log L p v)\n  unfold Module25.vnorm at hpow\n  rw [hpow,Module24.normalized_unit w p (completion_coprime_nat L p v m hc),add_zero]\n"),
    ("PaperIIClean/ActualEulerScheme.lean",
     "  Polynomial.natDegree_X_pow_sub_C\n",
     "  Polynomial.natDegree_X_pow_sub_C _\n"),
    ("PaperIIClean/PadicLattice24.lean",
     "    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]",
     "    rw [PadicInt.mem_subring_iff, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]"),
    ("PaperIIClean/AlgebraicClosureClusters.lean",
     "  Valuation.map (scaleValues c) (scaleValues_strictMono c hc).monotone w",
     "  Valuation.map { toMonoidWithZeroHom := scaleValues c, monotone' := (scaleValues_strictMono c hc).monotone } w"),
]
compatibility = {}
for name, old, new in compat_edits:
    path = P(name)
    if not path.exists():
        continue
    original = path.read_text()
    assert original.count(old) == 1, ("Unexpected exact source", name)
    revised = original.replace(old, new)
    path.write_text(revised)
    entry = compatibility.setdefault(name, {"original_sha256": hashlib.sha256(original.encode()).hexdigest(), "edits": []})
    entry["patched_sha256"] = hashlib.sha256(revised.encode()).hexdigest()
    entry["edits"].append({"old": old, "new": new})
# Preserve explicit patch evidence alongside the exact source closure.
P("paperii-compatibility-evidence.json").write_text(json.dumps(compatibility, indent=2) + "\n")

# Preserve the upstream library's original autoImplicit option.
with P("lakefile.toml").open("a") as f:
    f.write('\n[[lean_lib]]\nname = "PaperIIClean"\nleanOptions = { autoImplicit = false }\n')
target_modules = roots + ([track["bridge"]] if "bridge" in track else [])
# Root audits suffice to inspect the full transitive axioms of every
# selected reusable theorem. Do not count compilation-log declarations.
audit_names = set()
for mod in roots:
    text = seen[mod][1].decode()
    audit_names.update(re.findall(r"^#print axioms\s+(\S+)", text, re.M))
if "bridge" in track:
    audit_file = P(track["bridge"].replace(".", "/") + ".lean")
    audit_names.update(re.findall(r"^#print axioms\s+(\S+)", audit_file.read_text(), re.M))
assert audit_names and all("." in name for name in audit_names), sorted(audit_names)
P("PaperIIReuseAudit.lean").write_text("\n".join("import "+m for m in target_modules) + "\n" +
    "\n".join("#print axioms "+n for n in sorted(audit_names)) + "\n")
P("paperii-reuse-evidence.json").write_text(json.dumps({
    "group": group, "source_commit": manifest["commit"], "source_tree": manifest["tree"],
    "roots": target_modules, "source_files": {str(path): oid for path, _, oid in seen.values()},
    "audit_names": sorted(audit_names)}, indent=2) + "\n")
P("paperii-reuse-targets.txt").write_text("\n".join("+"+m for m in target_modules)+"\n")
print(group, len(seen), "source-verified dependency files;", len(compatibility), "locally patched files;", len(audit_names), "audit declarations")
