# Certification: lem:automorphic-duality

Register ID 11. Original LaTeX, 1 November 2026, lines 379–403; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Source inspected directly; unpublished source not republished.

Proof commit 89dceef0ce2e0d945cd13481b35e037d13b83db5; CI run 47623712829. All 38 isolated component jobs, integrated build (146002459889), and independent replay (146003462712) succeeded. Each complete build: 8973 jobs, 250 distinct audited declarations. Lean/Mathlib v4.34.0, pinned manifest. The transitive axioms of every declaration below in both complete runs are exactly propext, Classical.choice, Quot.sound.

- `PaperIII.FinalDuality.canonical_dual_isomorphism`
- `PaperIII.FinalDuality.contract_tmul`
- `PaperIII.FinalDuality.contract_independent`
- `PaperIII.FinalDuality.contract_equivariant`
- `PaperIII.Manuscript11.duality_cohomological_twist`

## Correspondence audit

The source assumes a two-dimensional characteristic-zero Galois representation. A basis indexed by Fin 2 exists for precisely this rank, and the verified theorem works over any field and any group (so specializes to the source, without a new assumption). The determinant line is the actual exterior square, not an unrelated one-dimensional vector space. Its inverse is the actual linear dual with contragredient action. contract is a linear equivalence; on pure tensors it is the functional w ↦ f(v ∧ w). contract_tmul, contract_independent and contract_equivariant identify this canonical map, prove independence of all basis choices, and verify the action of every group element. canonical_dual_isomorphism supplies its inverse, the source isomorphism r^vee ≅ r tensor (det r)^(-1). Manuscript11.duality_cohomological_twist proves the exact action after substituting det r(g) = ψ(g) ε(g)^(-1), giving the inverse character ψ^(-1) ε. This records the cyclotomic factor as required; it does not assert an automorphic existence theorem or prove the determinant convention, which is the hypothesis of this lemma. No topology is needed for the algebraic equivalence, and a linear isomorphism of finite-dimensional coefficient spaces gives the usual continuous equivalence in the Galois setting.

Certification is limited to this manuscript lemma. No surrounding theorem or literature input is certified by this entry.
