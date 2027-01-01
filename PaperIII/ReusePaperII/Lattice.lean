import PaperIIClean.LocalFieldLattice24
import PaperIII.ArchiveCoefficientLattices
import PaperIII.AbsoluteGaloisQuotients
import PaperIII.Manuscript20LatticeCompletion

/-! Reuse the exact local-field compact orbit proof. The only bridge
here restricts a field-linear representation to its actual valuation
ring and takes the actual absolute Galois group as the acting group. -/
namespace PaperIII.ReusePaperII.Lattice
open ValuativeRel PaperIIClean.Manuscript.StableLattice
open scoped ValuativeRel
noncomputable section

theorem actual_galois_stable_lattice
    {F E : Type*} [Field F] [NumberField F] [Field E]
    [ValuativeRel E] [UniformSpace E] [IsUniformAddGroup E]
    [IsNonarchimedeanLocalField E]
    (rho : Representation E (AbsoluteGaloisQuotients.AbsGal F) (Fin 2 → E))
    (S : Finset (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g : AbsoluteGaloisQuotients.AbsGal F => rho g x))
    (hs : Submodule.span E (S : Set (Fin 2 → E)) = ⊤) :
    ∃ M : Submodule (𝒪[E]) (Fin 2 → E), M.FG ∧
      Submodule.span E (M : Set (Fin 2 → E)) = ⊤ ∧
      (∀ g x, x ∈ M → rho g x ∈ M) := by
  let r := ArchiveCoefficientLattices.restrictRep (R := 𝒪[E]) rho
  have h := actual_local_field_stable_lattice E 2 r S hc hs
  exact ⟨orbitSpan r (S : Set (Fin 2 → E)), h.1, h.2.1, h.2.2⟩


/-- Apply the existing Paper II compact-orbit construction to any compact
acting group, including the geometric fundamental group of Lemma 20.
Use Mathlib's DVR lattice basis theorem rather than prove freeness again. -/
theorem local_field_rank_two_lattice
    {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Field E] [ValuativeRel E] [UniformSpace E] [IsUniformAddGroup E]
    [IsNonarchimedeanLocalField E]
    (rho : Representation E G (Fin 2 → E))
    (S : Finset (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g : G => rho g x))
    (hs : Submodule.span E (S : Set (Fin 2 → E)) = ⊤) :
    ∃ M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := 𝒪[E]) rho),
      Submodule.IsSpanningLattice E M.toSubmodule ∧
      Nonempty (Module.Basis (Fin 2) (𝒪[E]) M.toSubmodule) := by
  let r := ArchiveCoefficientLattices.restrictRep (R := 𝒪[E]) rho
  have h := actual_local_field_stable_lattice E 2 r S hc hs
  let M : Subrepresentation r :=
    { toSubmodule := orbitSpan r (S : Set (Fin 2 → E))
      apply_mem_toSubmodule := by
        intro g x hx
        exact h.2.2 g x hx }
  have hM : Submodule.IsSpanningLattice E M.toSubmodule := ⟨h.1,h.2.1⟩
  letI := hM
  exact ⟨M,hM,⟨Manuscript20LatticeCompletion.integralBasis M.toSubmodule⟩⟩

end
end PaperIII.ReusePaperII.Lattice
#print axioms PaperIII.ReusePaperII.Lattice.actual_galois_stable_lattice

#print axioms PaperIII.ReusePaperII.Lattice.local_field_rank_two_lattice
