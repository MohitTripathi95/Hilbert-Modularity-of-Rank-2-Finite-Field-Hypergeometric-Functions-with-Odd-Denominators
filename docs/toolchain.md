# Toolchain baseline

Lean: `leanprover/lean4:v4.34.0`.
Mathlib: `v4.34.0`, commit `5ed2965256430c3649e86755f9576b54eca72435`.

The lockfile reproduces the nine dependency revisions from the author's supplied prime-denominator Lean archive, with only the root package name changed to `paperIII`. The older v4.19.0 baseline is superseded. All existing proof declarations must be recompiled and audited on the new baseline before certification. This migration does not import or certify any proof from the archive.
