import PaperIII.RankTwoSemisimplification
import PaperIII.Manuscript38
/-! Lemma 38: apply the actual subrepresentation/quotient determinant
identity to the reductions of the stable integral matrix lattices. -/
namespace PaperIII.FinalOddness
open Matrix RankTwoSemisimplification
noncomputable section
variable {k G : Type*} [Field k] [Group G]

def matrixRep (r : G →* Matrix (Fin 2) (Fin 2) k) :
    Representation k G (Fin 2 → k) where
  toFun g := (r g).toLin'
  map_one' := by rw [map_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul,Matrix.toLin'_mul]; rfl

theorem matrixRep_det (r : G →* Matrix (Fin 2) (Fin 2) k) (g : G) :
    (matrixRep r g).det = (r g).det := by
  change ((r g).toLin').det = (r g).det
  rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']

theorem actual_semisimplification_det
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    (h : IsSemisimplification (matrixRep r) (matrixRep s)) (g : G) :
    (r g).det = (s g).det := by
  rw [← matrixRep_det r,← matrixRep_det s]
  exact semisimplification_det (matrixRep r) (matrixRep s) h g

theorem oddness_transfer_residual_determinants {R L : Type*}
    [CommRing R] [IsDomain R] [Field L]
    (inc : R →+* L) (hinc : Function.Injective inc) (red : R →+* k)
    (rs rt : G →* Matrix (Fin 2) (Fin 2) R)
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) L)
    (Ps Pt : Matrix (Fin 2) (Fin 2) L) (hPs : IsUnit Ps.det) (hPt : IsUnit Pt.det)
    (hrs : ∀ g, rho g = Ps*(rs g).map inc*Ps⁻¹)
    (hrt : ∀ g, sigma g = Pt*(rt g).map inc*Pt⁻¹)
    (chi : G →* kˣ) (C : Set G) (h2 : (2:k) ≠ 0)
    (hc : ∀ c ∈ C, c*c = 1) (ht : ∀ c ∈ C, (sigma c).det = -1)
    (hres : ∀ c ∈ C, ((rs c).map red).det =
      (chi c : k)^2 * ((rt c).map red).det) :
    ∀ c ∈ C, (rho c).det = -1 := by
  have hmap (A : Matrix (Fin 2) (Fin 2) R) : (A.map inc).det = inc A.det := by
    simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
  have ht' : ∀ c ∈ C, (rt c).det = -1 := by
    intro c hC
    have hh := ht c hC
    rw [hrt,PriorityOddness.determinant_conjugate_eq _ _ hPt,hmap] at hh
    exact hinc (by simpa only [map_neg,map_one] using hh)
  have hs := PriorityOddness.oddness_transfer_integral red rs rt chi C h2 hc ht' hres
  intro c hC
  rw [hrs,PriorityOddness.determinant_conjugate_eq _ _ hPs,hmap,hs c hC,map_neg,map_one]

theorem oddness_along_actual_semisimplifications {R L : Type*}
    [CommRing R] [IsDomain R] [Field L]
    (inc : R →+* L) (hinc : Function.Injective inc) (red : R →+* k)
    (rs rt : G →* Matrix (Fin 2) (Fin 2) R)
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) L)
    (Ps Pt : Matrix (Fin 2) (Fin 2) L) (hPs : IsUnit Ps.det) (hPt : IsUnit Pt.det)
    (hrs : ∀ g, rho g = Ps*(rs g).map inc*Ps⁻¹)
    (hrt : ∀ g, sigma g = Pt*(rt g).map inc*Pt⁻¹)
    (ss st : G →* Matrix (Fin 2) (Fin 2) k)
    (hss : IsSemisimplification (matrixRep (Manuscript38.reductionRepresentation red rs)) (matrixRep ss))
    (hst : IsSemisimplification (matrixRep (Manuscript38.reductionRepresentation red rt)) (matrixRep st))
    (chi : G →* kˣ) (P : Matrix (Fin 2) (Fin 2) k) (hP : IsUnit P.det)
    (hiso : ∀ g, ss g = P*((chi g : k) • st g)*P⁻¹)
    (C : Set G) (h2 : (2:k) ≠ 0) (hc : ∀ c ∈ C, c*c = 1)
    (ht : ∀ c ∈ C, (sigma c).det = -1) :
    ∀ c ∈ C, (rho c).det = -1 := by
  apply oddness_transfer_residual_determinants inc hinc red rs rt rho sigma Ps Pt
    hPs hPt hrs hrt chi C h2 hc ht
  intro c _
  have hs := actual_semisimplification_det _ _ hss c
  have ht' := actual_semisimplification_det _ _ hst c
  change ((rs c).map red).det = (ss c).det at hs
  change ((rt c).map red).det = (st c).det at ht'
  rw [hs,ht',hiso,PriorityOddness.determinant_conjugate_eq _ _ hP]
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul,pow_two]
  ring

end
end PaperIII.FinalOddness
