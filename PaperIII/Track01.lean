import PaperIII.RevisedProof83
import PaperIII.RevisedTwistContinuity
import PaperIII.RevisedSemisimpleRestriction
import Mathlib

-- Descent and finite groups | 2.10, 6.11, 8.3
-- Split 2.10 into semisimplification, continuity and the cyclotomic application. Prove 6.11 by solving the two trace equations. For 8.3 bound the stabilizer of the unordered eigenline pair.

-- Lemma 6.11: recover both diagonal entries over the trace subfield.
theorem PaperIII.TenTracks.trace_pair_mem {K : Type*} [Field K] (k : Subfield K)
    {a b x y : K} (ha : a ∈ k) (hb : b ∈ k) (hne : a ≠ b)
    (h : x + y ∈ k) (ht : a*x + b*y ∈ k) : x ∈ k ∧ y ∈ k := by
  have hx : x = ((a*x + b*y) - b*(x+y)) / (a-b) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    ring
  have hmem : x ∈ k := by
    rw [hx]
    exact (show ((a*x + b*y) - b*(x+y)) / (a-b) ∈ k from
      k.div_mem (k.sub_mem ht (k.mul_mem hb h)) (k.sub_mem ha hb))
  exact ⟨hmem, by simpa using k.sub_mem h hmem⟩

-- Replay the twist-continuity dependency after the matrix-associativity repair.

-- Replay scalar-extension descent of the eigenpair normalizer bound.

-- Replay scalar-extension transport with explicit beta-reduced matrix-map goals.
