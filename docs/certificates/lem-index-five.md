# Revised Lemma 8.3 — lem:index-five

Private revised manuscript lines 2699–2702, SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

## Direct correspondence

In PaperIII.Revised83.index_five_absolute the units of the two by two matrix ring over ZMod 5 are GL₂(F₅). The hypothesis is H.index = 5. The subgroup commutator H is taken inside H and its elements act via inclusion and entrywise scalar extension. For any field K equipped with a map from F₅ the theorem gives U = ⊥ or U = ⊤ for every invariant K-subspace of K². Taking K to be the algebraic closure gives absolute irreducibility.

The proof computes the ambient order 480 and hence |H| = 96. A nonzero proper invariant subspace would have dimension one. The checked derived_no_line result rules this out, using the bound on commuting conjugates of a nonscalar matrix. No classification hypothesis is supplied by the caller.

## Verification

Proof commit `6af679796b4bf0cf6bf26d5b950ce6843fb9d28d`, module `PaperIII/IndexFiveConclusion.lean`. Both jobs in run 51864923899 checked all 5 declarations in `PaperIII/Audit_IndexFiveConclusion.lean` with only propext, Classical.choice and Quot.sound.

- [IndexFiveConclusion / replay 2](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51864923899/job/160348296295)
- [IndexFiveConclusion / replay 1](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51864923899/job/160348296566)
