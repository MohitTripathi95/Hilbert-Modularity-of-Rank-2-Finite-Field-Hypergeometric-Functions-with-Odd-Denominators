import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.Basic
/-! The actual finite Galois quotients of the absolute Galois group,
with surjectivity and the Krull neighborhood basis. -/
namespace PaperIII.AbsoluteGaloisQuotients
open NumberField
open scoped Topology
noncomputable section

variable (K : Type*) [Field K]

abbrev AbsGal := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def FiniteNormal := {E : IntermediateField K (AlgebraicClosure K) //
  FiniteDimensional K E ∧ Normal K E}

abbrev extension (j : FiniteNormal K) := j.val

instance (j : FiniteNormal K) : FiniteDimensional K (extension K j) := j.property.1
instance (j : FiniteNormal K) : Normal K (extension K j) := j.property.2
instance [CharZero K] (j : FiniteNormal K) : IsGalois K (extension K j) := ⟨⟩
instance [NumberField K] (j : FiniteNormal K) : NumberField (extension K j) :=
  NumberField.of_module_finite K (extension K j)

def restriction (j : FiniteNormal K) : AbsGal K →* (extension K j ≃ₐ[K] extension K j) :=
  AlgEquiv.restrictNormalHom (extension K j)

theorem restriction_surjective (j : FiniteNormal K) :
    Function.Surjective (restriction K j) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)

theorem restriction_neighborhood_basis
    (x : AbsGal K) (U : Set (AbsGal K)) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ j : FiniteNormal K, ∀ y, restriction K j y = restriction K j x → y ∈ U := by
  let V : Set (AbsGal K) := (fun z : AbsGal K => x*z) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : AbsGal K) ∈ V := by simpa [V] using hx
  obtain ⟨E,hfin,hnorm,hE⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) V).mp (hV.mem_nhds h1)
  let j : FiniteNormal K := ⟨E,hfin,hnorm⟩
  refine ⟨j,?_⟩
  intro y hy
  have hk : x⁻¹*y ∈ (restriction K j).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
  have hker : (restriction K j).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  rw [hker] at hk
  have hh := hE hk
  change x*(x⁻¹*y) ∈ U at hh
  simpa [← mul_assoc] using hh

end
end PaperIII.AbsoluteGaloisQuotients
