import PaperIII.AbsoluteGaloisQuotients
import Mathlib.FieldTheory.Galois.Profinite
/-! Actual compactness of the absolute Galois group and finite
composita of its finite normal subfields. These discharge the
topological part of simultaneous arithmetic Frobenius lifting. -/
namespace PaperIII.AbsoluteFrobeniusCompactness
open AbsoluteGaloisQuotients
noncomputable section
variable (K : Type*) [Field K] [CharZero K]

def asFiniteGalois (j : FiniteNormal K) :
    FiniteGaloisIntermediateField K (AlgebraicClosure K) :=
  ⟨j.val⟩

theorem finite_common_extension (s : Finset (FiniteNormal K)) :
    ∃ m : FiniteNormal K, ∀ j ∈ s, j.val ≤ m.val := by
  let m := s.sup (asFiniteGalois K)
  refine ⟨⟨m.toIntermediateField, inferInstance, inferInstance⟩, ?_⟩
  intro j hj
  exact Finset.le_sup (f := asFiniteGalois K) hj

theorem restriction_preimage_closed (j : FiniteNormal K)
    (C : Set (extension K j ≃ₐ[K] extension K j)) :
    IsClosed ((restriction K j) ⁻¹' C) := by
  letI := AlgEquiv.fintype K (extension K j)
  letI : T2Space (extension K j ≃ₐ[K] extension K j) := krullTopology_t2
  have hc : IsClosed C := (Set.toFinite C).isClosed
  exact hc.preimage (InfiniteGalois.restrictNormalHom_continuous j.val)

/-- Compactness of the actual absolute Galois group lifts simultaneous
finite quotient conditions once finite satisfiability has been proved. -/
theorem simultaneous_lift
    (C : ∀ j : FiniteNormal K, Set (extension K j ≃ₐ[K] extension K j))
    (hfin : ∀ s : Finset (FiniteNormal K), ∃ f : AbsGal K,
      ∀ j ∈ s, restriction K j f ∈ C j) :
    ∃ f : AbsGal K, ∀ j, restriction K j f ∈ C j := by
  let T : FiniteNormal K → Set (AbsGal K) :=
    fun j => (restriction K j) ⁻¹' C j
  have hc : ∀ j, IsClosed (T j) := fun j => restriction_preimage_closed K j (C j)
  have hf : ∀ s : Finset (FiniteNormal K), (⋂ j ∈ s, T j).Nonempty := by
    intro s
    obtain ⟨f,hf⟩ := hfin s
    exact ⟨f, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => hf j hj⟩
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨f, fun j => Set.mem_iInter.mp hf j⟩

end
end PaperIII.AbsoluteFrobeniusCompactness
