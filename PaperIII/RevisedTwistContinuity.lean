import PaperIII.ArithmeticContinuityAndTwists
import Mathlib

/-! Candidate for revised Lemma 2.10: the scalar character forced by a
nonzero actual matrix intertwiner is continuous, in arbitrary finite
dimension. This is the coordinate form of the continuity argument.
The abstract representation-to-matrix and quotient-topology bridges
are separate; no manuscript certificate is asserted. -/
namespace PaperIII.RevisedElementaryDescent

theorem continuous_character_of_matrix_twist
    {G k n : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Fintype n] [DecidableEq n]
    (r s : G →* Matrix n n k) (E : Matrix n n k) (hE : E ≠ 0)
    (η : G →* kˣ)
    (hr : Continuous r) (hs : Continuous s)
    (h : ∀ g : G, r g * E = (η g : k) • (E * s g)) :
    Continuous (fun g => (η g : k)) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra! hn
    apply hE
    ext a b
    simpa using hn a b
  have hm : Continuous (fun g : G => r g * E * s g⁻¹) :=
    (hr.mul continuous_const).mul (hs.comp continuous_inv)
  have hc : Continuous (fun g : G => (r g * E * s g⁻¹) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hm)
  have hfun : (fun g : G => (η g : k)) =
      fun g => (r g * E * s g⁻¹) i j / E i j := by
    funext g
    have hsone : s g * s g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have hh : r g * E * s g⁻¹ = (η g : k) • E := by
      calc
        r g * E * s g⁻¹ = ((η g : k) • (E * s g)) * s g⁻¹ :=
          congrArg (fun A : Matrix n n k => A * s g⁻¹) (h g)
        _ = (η g : k) • ((E * s g) * s g⁻¹) := by rw [smul_mul_assoc]
        _ = (η g : k) • (E * (s g * s g⁻¹)) := by rw [Matrix.mul_assoc E (s g) (s g⁻¹)]
        _ = (η g : k) • E := by rw [hsone, mul_one]
    have he := congrArg (fun A : Matrix n n k => A i j) hh
    apply (eq_div_iff hij).2
    simpa only [Matrix.smul_apply, smul_eq_mul] using he.symm
  rw [hfun]
  simp only [div_eq_mul_inv]
  exact continuous_mul.comp (hc.prodMk
    (continuous_const : Continuous (fun _ : G => (E i j)⁻¹)))

end PaperIII.RevisedElementaryDescent
