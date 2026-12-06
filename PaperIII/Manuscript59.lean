import PaperIII.NearTermLargeImage
import PaperIII.LemmaMonodromy
/-! Manuscript lemma 59, lines 2908–2928. The abstract restriction
homomorphism to an abelian group models G_F -> Gal(L/F). Its kernel
is used as the subgroup, not an assumed commutator inclusion.
The actual standard SL2 -> GL2 embedding is used. -/
namespace PaperIII.Manuscript59
open Matrix
open scoped MatrixGroups commutatorElement
noncomputable section
variable {k : Type*} [Field k]

theorem elementary_pair_irreducible {E : Type*} [Field E]
    (W : Submodule E (Fin 2 → E))
    (hU : ∀ v ∈ W, (LemmaMonodromy.U0 : Matrix (Fin 2) (Fin 2) E) *ᵥ v ∈ W)
    (hL : ∀ v ∈ W, (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) E) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra! hh
    apply h
    apply le_antisymm ?_ bot_le
    intro v hv
    rw [hh v hv]
    exact Submodule.zero_mem _
  obtain ⟨v,hv,hvne⟩ := hex
  let e₀ : Fin 2 → E := ![1,0]
  let e₁ : Fin 2 → E := ![0,1]
  have he₀ : e₀ ∈ W := by
    by_cases hz : v 1 = 0
    · have hn : v 0 ≠ 0 := by
        intro h0
        apply hvne
        ext i
        fin_cases i <;> simp [h0,hz]
      have hh := W.smul_mem (v 0)⁻¹ hv
      convert hh using 1
      ext i
      fin_cases i <;> simp [e₀,hz,hn]
    · have hh := W.smul_mem (v 1)⁻¹ (W.sub_mem (hU v hv) hv)
      convert hh using 1
      ext i
      fin_cases i <;> simp [e₀,LemmaMonodromy.U0,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz,Pi.sub_apply,vecHead,vecTail,add_comm]
  have he₁ : e₁ ∈ W := by
    have hh := W.sub_mem (hL e₀ he₀) he₀
    convert hh using 1
    ext i
    fin_cases i <;> simp [e₀,e₁,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.sub_apply,vecHead,vecTail]
  apply le_antisymm le_top
  intro x _
  have hh := W.add_mem (W.smul_mem (x 0) he₀) (W.smul_mem (x 1) he₁)
  convert hh using 1
  ext i
  fin_cases i <;> simp [e₀,e₁]

theorem large_image_abelian [Fintype k] {G Q : Type*} [Group G] [CommGroup Q]
    (q : G →* Q) (rho : G →* Matrix.GeneralLinearGroup (Fin 2) k)
    (hk : 3 < Fintype.card k)
    (hlarge : (Matrix.SpecialLinearGroup.toGL :
      SL(2,k) →* Matrix.GeneralLinearGroup (Fin 2) k).range ≤ rho.range) :
    (Matrix.SpecialLinearGroup.toGL :
      SL(2,k) →* Matrix.GeneralLinearGroup (Fin 2) k).range ≤ q.ker.map rho ∧
    ∀ (E : Type*) [Field E] (f : k →+* E) (W : Submodule E (Fin 2 → E)),
      (∀ g : q.ker, ∀ v ∈ W,
        ((rho g : Matrix (Fin 2) (Fin 2) k).map f) *ᵥ v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  have hker : commutator G ≤ q.ker := by
    rw [commutator_def,Subgroup.commutator_le]
    intro a _ b _
    change q ⁅a,b⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  let i : SL(2,k) →* Matrix.GeneralLinearGroup (Fin 2) k := Matrix.SpecialLinearGroup.toGL
  have hsub : i.range ≤ q.ker.map rho :=
    NearTermLargeImage.sl2_survives_abelian_restriction hk i rho q.ker hker hlarge
  refine ⟨hsub,?_⟩
  intro E _ f W hW
  let U : SL(2,k) := ⟨!![1,1;0,1], by simp [Matrix.det_fin_two_of]⟩
  let L : SL(2,k) := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two_of]⟩
  have hu : i U ∈ q.ker.map rho := hsub ⟨U,rfl⟩
  have hl : i L ∈ q.ker.map rho := hsub ⟨L,rfl⟩
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨a,ha,he'⟩ := hl
  apply elementary_pair_irreducible W
  · intro v hv
    have hh := hW ⟨g,hg⟩ v hv
    change ((rho g : Matrix (Fin 2) (Fin 2) k).map f) *ᵥ v ∈ W at hh
    rw [he] at hh
    have hm : ((i U : Matrix (Fin 2) (Fin 2) k).map f) =
        (LemmaMonodromy.U0 : Matrix (Fin 2) (Fin 2) E) := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [i,U,Matrix.SpecialLinearGroup.toGL,LemmaMonodromy.U0]
    rwa [hm] at hh
  · intro v hv
    have hh := hW ⟨a,ha⟩ v hv
    change ((rho a : Matrix (Fin 2) (Fin 2) k).map f) *ᵥ v ∈ W at hh
    rw [he'] at hh
    have hm : ((i L : Matrix (Fin 2) (Fin 2) k).map f) =
        (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) E) := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [i,L,Matrix.SpecialLinearGroup.toGL]
    rwa [hm] at hh
end
end PaperIII.Manuscript59
