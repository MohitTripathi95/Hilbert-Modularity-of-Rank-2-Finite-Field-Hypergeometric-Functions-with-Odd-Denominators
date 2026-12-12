import PaperIII.EulerPrimitiveFrobenius

/-! Character-weighted trace on the genuine cohomological projector.
The twisted geometric Lefschetz formula and GPRV normalization must
still be supplied on the smooth proper model. -/
namespace PaperIII.EulerWeightedTrace
open ArchivePrimitiveProjectors EulerPrimitiveFrobenius
noncomputable section
variable {L G V : Type*} [Field L] [CommGroup G] [Fintype G]
  [AddCommGroup V] [Module L V] [FiniteDimensional L V]

theorem weighted_trace (χ : G →* Lˣ) (ρ : Representation L G V)
    (F : V →ₗ[L] V) :
    LinearMap.trace L (characterProjector χ ρ).range
        (projectedOperator (characterProjector χ ρ) F) =
      (Fintype.card G : L)⁻¹ *
        ∑ g : G, (χ g : L)⁻¹ * LinearMap.trace L V (F.comp (ρ g)) := by
  rw [projectedOperator_trace]
  have he : F.comp (characterProjector χ ρ) =
      ((Fintype.card G : L)⁻¹) •
        ∑ g : G, ((χ g : L)⁻¹) • F.comp (ρ g) := by
    ext v
    simp only [characterProjector, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
  rw [he, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

end
end PaperIII.EulerWeightedTrace
