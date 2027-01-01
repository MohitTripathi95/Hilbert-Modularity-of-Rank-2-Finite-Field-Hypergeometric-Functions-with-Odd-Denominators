import PaperIII.NearTermOddness

/-! Manuscript lemma 38: one common basis for each stable lattice and
one common basis for each residual composition series, rather than
a different matrix decomposition at every element. The witness
encodes the rank-two simple case or the two one-dimensional graded
constituents of a reducible representation. -/
namespace PaperIII.Manuscript38
open Matrix
noncomputable section
variable {k G : Type*} [Field k] [Group G]

def GradedRealization (rho ss : G →* Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) k, IsUnit P.det ∧
    ((∀ g, ss g = P*rho g*P⁻¹) ∨
      (∀ g, (P*rho g*P⁻¹) 1 0 = 0 ∧
        ss g = diagonal ![(P*rho g*P⁻¹) 0 0,(P*rho g*P⁻¹) 1 1]))

theorem graded_realization_det (rho ss : G →* Matrix (Fin 2) (Fin 2) k)
    (h : GradedRealization rho ss) (g : G) : (rho g).det = (ss g).det := by
  apply NearTermOddness.graded_preserves_det
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P,hP,h.imp (fun h => h g) (fun h => h g)⟩

def reductionRepresentation {R : Type*} [CommRing R] (red : R →+* k)
    (rho : G →* Matrix (Fin 2) (Fin 2) R) : G →* Matrix (Fin 2) (Fin 2) k where
  toFun g := (rho g).map red
  map_one' := by simp [map_one]
  map_mul' g h := by
    rw [map_mul]
    exact Matrix.map_mul

theorem oddness_edge {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (inc : R →+* L) (hinc : Function.Injective inc) (red : R →+* k)
    (rs rt : G →* Matrix (Fin 2) (Fin 2) R)
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) L)
    (Ps Pt : Matrix (Fin 2) (Fin 2) L) (hPs : IsUnit Ps.det) (hPt : IsUnit Pt.det)
    (hrs : ∀ g, rho g = Ps*(rs g).map inc*Ps⁻¹)
    (hrt : ∀ g, sigma g = Pt*(rt g).map inc*Pt⁻¹)
    (ss st : G →* Matrix (Fin 2) (Fin 2) k)
    (hss : GradedRealization (reductionRepresentation red rs) ss)
    (hst : GradedRealization (reductionRepresentation red rt) st)
    (chi : G →* kˣ) (P : Matrix (Fin 2) (Fin 2) k) (hP : IsUnit P.det)
    (hiso : ∀ g, ss g = P*((chi g : k) • st g)*P⁻¹)
    (C : Set G) (h2 : (2:k) ≠ 0)
    (hc : ∀ c ∈ C, c*c = 1)
    (ht : ∀ c ∈ C, (sigma c).det = -1) :
    ∀ c ∈ C, (rho c).det = -1 := by
  have hmap (A : Matrix (Fin 2) (Fin 2) R) : (A.map inc).det = inc A.det := by
    simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
  have ht' : ∀ c ∈ C, (rt c).det = -1 := by
    intro c hC
    have hh := ht c hC
    rw [hrt,PriorityOddness.determinant_conjugate_eq _ _ hPt,hmap] at hh
    exact hinc (by simpa only [map_neg,map_one] using hh)
  have hcomp : ∀ c ∈ C, ∃ As Bs P' : Matrix (Fin 2) (Fin 2) k,
      NearTermOddness.SameDetViaGraded ((rs c).map red) As ∧
      NearTermOddness.SameDetViaGraded ((rt c).map red) Bs ∧
      IsUnit P'.det ∧ As = P'*((chi c : k) • Bs)*P'⁻¹ := by
    intro c _
    have hs : NearTermOddness.SameDetViaGraded ((rs c).map red) (ss c) := by
      obtain ⟨Q,hQ,h⟩ := hss
      exact ⟨Q,hQ,h.imp (fun h => h c) (fun h => h c)⟩
    have ht'' : NearTermOddness.SameDetViaGraded ((rt c).map red) (st c) := by
      obtain ⟨Q,hQ,h⟩ := hst
      exact ⟨Q,hQ,h.imp (fun h => h c) (fun h => h c)⟩
    exact ⟨ss c,st c,P,hs,ht'',hP,hiso c⟩
  have hs := NearTermOddness.oddness_from_graded_comparison red rs rt chi C h2 hc ht' hcomp
  intro c hC
  rw [hrs,PriorityOddness.determinant_conjugate_eq _ _ hPs,hmap,hs c hC,map_neg,map_one]

end
end PaperIII.Manuscript38
