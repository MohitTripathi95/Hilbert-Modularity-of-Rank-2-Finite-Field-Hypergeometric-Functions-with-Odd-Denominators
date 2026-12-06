import PaperIII.FinalDescent
/-! Actual Galois restriction and the finite-quotient lifting step of
specialization. Hilbert irreducibility and geometric constants remain open. -/
namespace PaperIII.TrackFFiniteCover
noncomputable section
variable {G Q : Type*} [Group G] [Group Q]

theorem subgroup_full_image_cosets (q : G →* Q) (H : Subgroup G)
    (hs : Function.Surjective (q.comp H.subtype)) :
    ∀ g : G, ∃ h : H, ∃ k : q.ker, g = h.val * k.val := by
  intro g
  obtain ⟨h,hh⟩ := hs (q g)
  change q h.val = q g at hh
  have hk : h.val⁻¹ * g ∈ q.ker := by
    change q (h.val⁻¹ * g) = 1
    rw [map_mul,map_inv,hh,inv_mul_cancel]
  refine ⟨h,⟨h.val⁻¹*g,hk⟩,?_⟩
  change g = h.val * (h.val⁻¹ * g)
  group

theorem finite_galois_cover_restriction
    {A B Omega : Type*} [Field A] [Field B] [Field Omega]
    [Algebra A B] [Algebra A Omega] [Algebra B Omega] [IsScalarTower A B Omega]
    [FiniteDimensional A B] [IsGalois A B] [IsGalois A Omega] :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)) :=
  AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := B) Omega

end
end PaperIII.TrackFFiniteCover
