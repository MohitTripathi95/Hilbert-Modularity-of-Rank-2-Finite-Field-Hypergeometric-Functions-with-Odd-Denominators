import PaperIII.PriorityOddness
/-! Lemma 38: derive the determinant congruence from explicit matrices
of two semisimplifications (irreducible/conjugate or triangular graded).
This is a faithful determinant step; the actual stable lattice and
composition-series realization must be connected before certification. -/
namespace PaperIII.NearTermOddness
open Matrix
variable {k : Type*} [Field k]
def SameDetViaGraded (A B : Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) k, IsUnit P.det ∧
    (B = P*A*P⁻¹ ∨
      ((P*A*P⁻¹) 1 0 = 0 ∧
        B = diagonal ![(P*A*P⁻¹) 0 0,(P*A*P⁻¹) 1 1]))
theorem graded_preserves_det (A B : Matrix (Fin 2) (Fin 2) k)
    (h : SameDetViaGraded A B) : A.det = B.det := by
  obtain ⟨P,hP,h⟩ := h
  rcases h with rfl | ⟨htri,rfl⟩
  · exact (PriorityOddness.determinant_conjugate_eq A P hP).symm
  · rw [← PriorityOddness.upper_triangular_semisimplification_det _ htri]
    exact (PriorityOddness.determinant_conjugate_eq A P hP).symm

theorem semisimple_comparison_det (A B As Bs P : Matrix (Fin 2) (Fin 2) k)
    (hs : SameDetViaGraded A As) (ht : SameDetViaGraded B Bs)
    (hP : IsUnit P.det) (z : k) (hz : z*z = 1)
    (hc : As = P*(z • Bs)*P⁻¹) : A.det = B.det := by
  rw [graded_preserves_det A As hs,graded_preserves_det B Bs ht,hc,
    PriorityOddness.determinant_conjugate_eq _ P hP,
    LemmaOddness.determinant_scalar_twist z Bs hz]

theorem oddness_from_graded_comparison {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    (red : R →+* k) (rs rt : G →* Matrix (Fin 2) (Fin 2) R)
    (chi : G →* kˣ) (C : Set G) (h2 : (2:k) ≠ 0)
    (hc : ∀ c ∈ C, c*c = 1) (ht : ∀ c ∈ C, (rt c).det = -1)
    (hcomp : ∀ c ∈ C, ∃ As Bs P : Matrix (Fin 2) (Fin 2) k,
      SameDetViaGraded ((rs c).map red) As ∧ SameDetViaGraded ((rt c).map red) Bs ∧
        IsUnit P.det ∧ As = P*((chi c : k) • Bs)*P⁻¹) :
    ∀ c ∈ C, (rs c).det = -1 := by
  apply PriorityOddness.oddness_transfer_integral red rs rt chi C h2 hc ht
  intro c hcC
  obtain ⟨As,Bs,P,hs,ht',hP,he⟩ := hcomp c hcC
  have hz := PriorityOddness.involution_scalar_character chi c (hc c hcC)
  rw [pow_two,hz,one_mul]
  exact semisimple_comparison_det _ _ As Bs P hs ht' hP _ hz he
end PaperIII.NearTermOddness
