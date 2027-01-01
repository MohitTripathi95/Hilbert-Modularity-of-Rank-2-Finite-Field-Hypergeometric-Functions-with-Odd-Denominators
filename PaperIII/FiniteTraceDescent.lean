import PaperIII.CoefficientDescent
import PaperIII.ResidualComparison
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
/-! Lemma 46: finite trace field, determinant descent, actual
finite-field norm correction, and reconstruction of a representation
over the base from a Galois-fixed matrix realization.
The semilinear fixed-basis existence and the initial intertwiner
remain explicit pending obligations, not postulated axioms. -/
namespace PaperIII.FiniteTraceDescent
open Matrix
noncomputable section
variable {k L G : Type*} [Field k] [Field L] [Algebra k L] [Group G]

theorem trace_field_determinant
    (r : G →* Matrix (Fin 2) (Fin 2) L) (h2 : (2:k) ≠ 0)
    (ht : ∀ g, ∃ t : k, algebraMap k L t = (r g).trace) :
    ∀ g, ∃ d : k, algebraMap k L d = (r g).det := by
  intro g
  obtain ⟨t,htg⟩ := ht g
  obtain ⟨u,hug⟩ := ht (g*g)
  have h2' : (2:L) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap k L).injective
    change algebraMap k L (2 : k) = algebraMap k L 0
    rw [map_ofNat,map_zero]
    exact h
  refine ⟨(t^2-u)/2,?_⟩
  rw [map_div₀,map_sub,map_pow,htg,hug,map_ofNat,map_mul]
  apply (div_eq_iff h2').2
  rw [mul_comm]
  exact (matrix_two_trace_det (r g)).symm

theorem galois_fixed_trace_det
    (r : G →* Matrix (Fin 2) (Fin 2) L) (h2 : (2:k) ≠ 0)
    (ht : ∀ g, ∃ t : k, algebraMap k L t = (r g).trace)
    (sigma : L ≃ₐ[k] L) (g : G) :
    sigma ((r g).trace) = (r g).trace ∧
      sigma ((r g).det) = (r g).det := by
  obtain ⟨t,htg⟩ := ht g
  obtain ⟨d,hdg⟩ := trace_field_determinant r h2 ht g
  constructor
  · rw [← htg,sigma.commutes]
  · rw [← hdg,sigma.commutes]

theorem finite_norm_correction [Finite L] (a : kˣ) :
    ∃ b : Lˣ, (Units.map (Algebra.norm k (S := L))) b = a⁻¹ := by
  exact FiniteField.unitsMap_norm_surjective k L (a⁻¹)

theorem fixed_entry_descends [Finite L] [IsGalois k L] [FiniteDimensional k L]
    (x : L) (hx : ∀ sigma : L ≃ₐ[k] L, sigma x = x) :
    ∃ y : k, algebraMap k L y = x :=
  (IsGalois.mem_range_algebraMap_iff_fixed x).2 hx

/-- Construct the actual base-field monoid homomorphism, not merely
a pointwise choice of lifts; multiplicativity follows by injectivity. -/
theorem representation_from_fixed_entries
    (r : G →* Matrix (Fin 2) (Fin 2) L)
    (h : ∀ g i j, ∃ a : k, algebraMap k L a = r g i j) :
    ∃ s : G →* Matrix (Fin 2) (Fin 2) k, ∀ g, (s g).map (algebraMap k L) = r g := by
  classical
  let m : G → Matrix (Fin 2) (Fin 2) k :=
    fun g i j => Classical.choose (h g i j)
  have hm (g : G) : (m g).map (algebraMap k L) = r g := by
    ext i j
    exact Classical.choose_spec (h g i j)
  refine ⟨{ toFun := m
            map_one' := ?_
            map_mul' := ?_ },hm⟩
  · apply CoefficientDescent.map_matrix_injective (algebraMap k L)
    change (m 1).map (algebraMap k L) = (1 : Matrix (Fin 2) (Fin 2) k).map (algebraMap k L)
    rw [hm,map_one,Matrix.map_one] <;> first | rfl | exact map_zero _ | exact map_one _
  · intro g h'
    apply CoefficientDescent.map_matrix_injective (algebraMap k L)
    change (m (g*h')).map (algebraMap k L) = (m g * m h').map (algebraMap k L)
    rw [hm,Matrix.map_mul,hm,hm,map_mul]

end
end PaperIII.FiniteTraceDescent
