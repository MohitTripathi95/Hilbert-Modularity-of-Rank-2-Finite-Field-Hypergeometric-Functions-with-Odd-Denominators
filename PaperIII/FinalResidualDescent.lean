import PaperIII.FinalOddness
import PaperIII.Manuscript34
/-! Lemma 34: chosen cyclotomic root, actual quadratic Galois quotient,
irreducible common semisimplification, and oddness of lifts. -/
namespace PaperIII.FinalResidualDescent
open RankTwoSemisimplification
noncomputable section

theorem cyclotomic_prime_adjoin (N ell : ℕ) [NeZero N] [NeZero ell]
    (hell : 2 < ell) (hd : ell ∣ N) :
    letI : Algebra (ManuscriptFields.real N) (ManuscriptFields.full N) :=
      ManuscriptFields.realAlgebra N
    ∃ w : ManuscriptFields.full N, (w : ManuscriptFields.Qbar) = ManuscriptFields.zeta ell ∧
      IsPrimitiveRoot w ell ∧
      Module.finrank (ManuscriptFields.real N) (ManuscriptFields.full N) = 2 ∧
      IntermediateField.adjoin (ManuscriptFields.real N) ({w} : Set (ManuscriptFields.full N)) = ⊤ := by
  letI : Algebra (ManuscriptFields.real N) (ManuscriptFields.full N) :=
    ManuscriptFields.realAlgebra N
  let w : ManuscriptFields.full N := ⟨ManuscriptFields.zeta ell,
    ManuscriptFields.primitive_divisor_mem ell N hd⟩
  have hw : IsPrimitiveRoot w ell :=
    (ManuscriptFields.zeta_primitive ell).of_map_of_injective
      (f := (ManuscriptFields.full N).val) (ManuscriptFields.full N).val.injective
  obtain ⟨hdeg,hadj⟩ := ManuscriptFields.adjoin_primitive_eq_full N ell hell hd w hw
  exact ⟨w,rfl,hw,hdeg,hadj⟩

variable {k G Q V W : Type*} [Field k] [IsAlgClosed k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
  [AddCommGroup W] [Module k W]

/-- The quotient argument of FinalDescent without its characteristic
zero restriction. The proof uses only the scalar sign character. -/
theorem residual_quotient_descent
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (rho sigma : Representation k G V)
    [Representation.IsIrreducible (show Representation k q.ker V from rho.comp q.ker.subtype)]
    (e : V ≃ₗ[k] V) (he : ∀ h : q.ker, ∀ v, e (sigma h.val v) = rho h.val (e v)) :
    ∃ chi : G →* kˣ, (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, rho g (e v) = (chi g : k) • e (sigma g v) := by
  classical
  obtain ⟨s,hs,hu⟩ := FinalDescent.two_elements hQ
  obtain ⟨g₀,hg₀⟩ := hq s
  let delta : G →* kˣ := (FinalDescent.signCharacter hQ).comp q
  have hd (h : q.ker) : delta h = 1 := by
    change (if q h = 1 then 1 else -1) = 1
    have hh : q (h : G) = 1 := h.property
    rw [if_pos hh]
  have hsq (g : G) : g*g ∈ q.ker := by
    change q (g*g) = 1
    rw [map_mul]
    have hh : (q g) ^ Nat.card Q = 1 := pow_card_eq_one'
    rwa [hQ,pow_two] at hh
  have hdelta : delta g₀ = -1 := by
    change (if q g₀ = 1 then 1 else -1) = -1
    rw [hg₀,if_neg hs]
  have hcoset (g : G) : g ∈ q.ker ∨ g₀⁻¹*g ∈ q.ker := by
    rcases hu (q g) with h | h
    · exact Or.inl h
    · right
      change q (g₀⁻¹*g) = 1
      rw [map_mul,map_inv,hg₀,h,inv_mul_cancel]
  exact Manuscript34.residual_quadratic_descent rho sigma q.ker e he delta hd hsq g₀ hdelta hcoset

theorem residual_descent_from_semisimplified_restrictions
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (rho sigma : Representation k G V)
    (tau : Representation k q.ker W) [Representation.IsIrreducible tau]
    (hr : IsSemisimplification (rho.comp q.ker.subtype) tau)
    (hs : IsSemisimplification (sigma.comp q.ker.subtype) tau) :
    ∃ (chi : G →* kˣ) (e : V ≃ₗ[k] V),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, rho g (e v) = (chi g : k) • e (sigma g v) := by
  obtain ⟨hir,er,her⟩ := irreducible_semisimplification_lifts _ tau hr
  obtain ⟨_,es,hes⟩ := irreducible_semisimplification_lifts _ tau hs
  letI : Representation.IsIrreducible (rho.comp q.ker.subtype) := hir
  let e := es.trans er.symm
  have he (h : q.ker) (v : V) : e (sigma h.val v) = rho h.val (e v) := by
    apply er.injective
    change er (er.symm (es (sigma h.val v))) = er (rho h.val (er.symm (es v)))
    rw [er.apply_symm_apply]
    have hr' := her h (er.symm (es v))
    change er (rho h.val (er.symm (es v))) =
      tau h (er (er.symm (es v))) at hr'
    rw [er.apply_symm_apply] at hr'
    exact (hes h v).trans hr'.symm
  obtain ⟨chi,hchi,ha⟩ := residual_quotient_descent q hq hQ rho sigma e he
  exact ⟨chi,e,hchi,ha⟩

theorem residual_galois_semisimplified
    {A B Omega : Type*} [Field A] [Field B] [Field Omega]
    [Algebra A B] [Algebra A Omega] [Algebra B Omega] [IsScalarTower A B Omega]
    [FiniteDimensional A B] [IsGalois A B] [IsGalois A Omega]
    (hdeg : Module.finrank A B = 2)
    (rho sigma : Representation k (Omega ≃ₐ[A] Omega) V)
    (tau : Representation k (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker W)
    [Representation.IsIrreducible tau]
    (hr : IsSemisimplification (rho.comp (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker.subtype) tau)
    (hs : IsSemisimplification (sigma.comp (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker.subtype) tau) :
    ∃ (chi : (Omega ≃ₐ[A] Omega) →* kˣ) (e : V ≃ₗ[k] V),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k)
        (show Nat.card (B ≃ₐ[A] B) = 2 from
          (IsGalois.card_aut_eq_finrank A B).trans hdeg)).comp
            (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))) ∧
      ∀ g v, rho g (e v) = (chi g : k) • e (sigma g v) :=
  residual_descent_from_semisimplified_restrictions
    (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))
    (AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := B) Omega)
    ((IsGalois.card_aut_eq_finrank A B).trans hdeg) rho sigma tau hr hs

/-- The residual descent conclusion transfers oddness to integral
lifts: no trace comparison on the CM subgroup alone is used. -/
theorem oddness_after_descent {R L G' : Type*} [CommRing R] [IsDomain R]
    [Field L] [Group G']
    (inc : R →+* L) (hinc : Function.Injective inc) (red : R →+* k)
    (rs rt : G' →* Matrix (Fin 2) (Fin 2) R)
    (rho sigma : G' →* Matrix (Fin 2) (Fin 2) L)
    (Ps Pt : Matrix (Fin 2) (Fin 2) L) (hPs : IsUnit Ps.det) (hPt : IsUnit Pt.det)
    (hrs : ∀ g, rho g = Ps*(rs g).map inc*Ps⁻¹)
    (hrt : ∀ g, sigma g = Pt*(rt g).map inc*Pt⁻¹)
    (chi : G' →* kˣ) (P : Matrix (Fin 2) (Fin 2) k) (hP : IsUnit P.det)
    (hiso : ∀ g, (rs g).map red = P*((chi g : k) • (rt g).map red)*P⁻¹)
    (C : Set G') (h2 : (2:k) ≠ 0) (hc : ∀ c ∈ C, c*c = 1)
    (ht : ∀ c ∈ C, (sigma c).det = -1) :
    ∀ c ∈ C, (rho c).det = -1 := by
  apply FinalOddness.oddness_transfer_residual_determinants inc hinc red rs rt rho sigma
    Ps Pt hPs hPt hrs hrt chi C h2 hc ht
  intro c _
  rw [hiso,PriorityOddness.determinant_conjugate_eq _ _ hP]
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul,pow_two]
  ring

end
end PaperIII.FinalResidualDescent
