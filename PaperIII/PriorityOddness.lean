import PaperIII.LemmaOddness

/-! Source lemma 38, lem:oddness-edge, lines 1982–2028.
Use actual integral matrix representations and a ring homomorphism to
the residual field. The determinant-preservation hypothesis models the
semisimplified lattice comparison; its derivation from actual stable
lattices and the quadratic edge descent must still be supplied. -/
namespace PaperIII.PriorityOddness
open Matrix
variable {R k G : Type*} [CommRing R] [IsDomain R] [Field k] [Group G]

theorem determinant_involution (A : Matrix (Fin 2) (Fin 2) R)
    (h : A*A = 1) : A.det*A.det = 1 := by
  have hh := congrArg Matrix.det h
  simpa only [Matrix.det_mul, Matrix.det_one] using hh

theorem involution_scalar_character (chi : G →* kˣ) (c : G)
    (hc : c*c = 1) : (chi c : k)*(chi c : k) = 1 := by
  have h := congrArg (fun u : kˣ => (u : k)) (show chi c * chi c = 1 by
    rw [← map_mul,hc,map_one])
  simpa only [Units.val_mul,Units.val_one] using h

theorem oddness_transfer_integral
    (red : R →+* k) (rs rt : G →* Matrix (Fin 2) (Fin 2) R)
    (chi : G →* kˣ) (C : Set G) (h2 : (2:k) ≠ 0)
    (hc : ∀ c ∈ C, c*c = 1)
    (ht : ∀ c ∈ C, (rt c).det = -1)
    (hss : ∀ c ∈ C,
      ((rs c).map red).det = (chi c : k)^2 * ((rt c).map red).det) :
    ∀ c ∈ C, (rs c).det = -1 := by
  intro c hC
  have hs : rs c * rs c = 1 := by rw [← map_mul,hc c hC,map_one]
  have hchi := involution_scalar_character chi c (hc c hC)
  have hcon := hss c hC
  have hmap (A : Matrix (Fin 2) (Fin 2) R) : (A.map red).det = red A.det := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
  rw [hmap, hmap, ht c hC, map_neg,map_one,pow_two,hchi,one_mul] at hcon
  exact LemmaOddness.odd_sign_lifts red _ (determinant_involution _ hs) h2 hcon

/-- A stable one-dimensional constituent gives upper triangular matrices;
passing to the direct sum of the two graded constituents preserves the
determinant. This is the rank-two reducible case of semisimplification. -/
theorem upper_triangular_semisimplification_det (A : Matrix (Fin 2) (Fin 2) k)
    (h : A 1 0 = 0) :
    A.det = (diagonal ![A 0 0,A 1 1]).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [h]

theorem determinant_conjugate_eq (A P : Matrix (Fin 2) (Fin 2) k)
    (hP : IsUnit P.det) : (P * A * P⁻¹).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    _ = A.det*(P⁻¹.det*P.det) := by ring
    _ = _ := by
      have h : P⁻¹.det * P.det = 1 := by
        have he := congrArg Matrix.det (Matrix.nonsing_inv_mul P hP)
        simpa only [Matrix.det_mul, Matrix.det_one] using he
      rw [h,mul_one]

end PaperIII.PriorityOddness
