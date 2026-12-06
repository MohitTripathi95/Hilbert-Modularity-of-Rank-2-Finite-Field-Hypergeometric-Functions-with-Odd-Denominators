import PaperIII.NearTermFields
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Manuscript lemmas 34 and 35: actual subfields of one algebraic
closure. Adapted from AxiomProver NumberTheory/Cyclotomic.lean and
RealCyclotomicQuadratic.lean, with general positive conductor rather
than a prime conductor. No admission from those files is imported. -/
namespace PaperIII.ManuscriptFields
open Polynomial IntermediateField
noncomputable section
abbrev Qbar := AlgebraicClosure ℚ
theorem existsRoot (N : ℕ) [NeZero N] : ∃ z : Qbar, IsPrimitiveRoot z N := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (cyclotomic N Qbar)
    (degree_cyclotomic_pos N Qbar (NeZero.pos N)).ne.symm
  exact ⟨z,isRoot_cyclotomic_iff.mp hz⟩

def zeta (N : ℕ) [NeZero N] : Qbar := (existsRoot N).choose
theorem zeta_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (zeta N) N := (existsRoot N).choose_spec
def full (N : ℕ) [NeZero N] : IntermediateField ℚ Qbar := NearTermFields.fullField (zeta N)
def real (N : ℕ) [NeZero N] : IntermediateField ℚ Qbar := NearTermFields.realField (zeta N)

instance cyclotomic (N : ℕ) [NeZero N] : IsCyclotomicExtension {N} ℚ (full N) :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    (n := N) (K := ℚ) (L := Qbar) (full N) (zeta_primitive N)).mpr rfl
instance full_finite (N : ℕ) [NeZero N] : FiniteDimensional ℚ (full N) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (zeta N))
instance real_finite (N : ℕ) [NeZero N] : FiniteDimensional ℚ (real N) :=
  IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := ℚ) (zeta N + (zeta N)⁻¹))

theorem real_le_full (N : ℕ) [NeZero N] : real N ≤ full N :=
  NearTermFields.real_le_full (zeta N)
def root (N : ℕ) [NeZero N] : full N :=
  ⟨zeta N,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
theorem root_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (root N) N :=
  (zeta_primitive N).of_map_of_injective (f := (full N).val) (full N).val.injective

def rootEquiv (N : ℕ) [NeZero N] (w : full N) (hw : IsPrimitiveRoot w N) :
    full N ≃ₐ[ℚ] full N :=
  ((root_primitive N).powerBasis ℚ).equivOfMinpoly (hw.powerBasis ℚ) (by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    exact ((root_primitive N).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm.trans
      (hw.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))))

def conjugation (N : ℕ) [NeZero N] : full N ≃ₐ[ℚ] full N :=
  rootEquiv N (root N)⁻¹ (root_primitive N).inv
@[simp] theorem conjugation_root (N : ℕ) [NeZero N] :
    conjugation N (root N) = (root N)⁻¹ := by
  have h : minpoly ℚ ((root_primitive N).powerBasis ℚ).gen =
      minpoly ℚ (((root_primitive N).inv).powerBasis ℚ).gen := by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    exact ((root_primitive N).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm.trans
      ((root_primitive N).inv.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)))
  simpa only [conjugation,rootEquiv,IsPrimitiveRoot.powerBasis_gen] using
    PowerBasis.equivOfMinpoly_gen ((root_primitive N).powerBasis ℚ)
      (((root_primitive N).inv).powerBasis ℚ) h

theorem conjugation_inclusion (N : ℕ) [NeZero N] (x : real N) :
    conjugation N (IntermediateField.inclusion (real_le_full N) x) =
      IntermediateField.inclusion (real_le_full N) x := by
  let i := IntermediateField.inclusion (real_le_full N)
  have h : (conjugation N).toAlgHom.comp i = i := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro y rfl
    change conjugation N (root N + (root N)⁻¹) = root N + (root N)⁻¹
    rw [map_add,map_inv₀,conjugation_root,inv_inv,add_comm]
  exact AlgHom.congr_fun h x

theorem add_conjugation_mem (N : ℕ) [NeZero N] (x : full N) :
    ((x + conjugation N x : full N) : Qbar) ∈ real N := by
  let b := (root_primitive N).powerBasis ℚ
  change (full N).val (x + conjugation N x) ∈ real N
  rw [← b.basis.sum_repr x]
  simp only [map_sum,map_add,Algebra.smul_def,map_mul,b,PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.powerBasis_gen,map_pow,conjugation_root,AlgEquiv.commutes,map_inv₀]
  change (∑ i, (b.basis.repr x i : Qbar) * (zeta N) ^ (i : ℕ)) +
    (∑ i, (b.basis.repr x i : Qbar) * (zeta N)⁻¹ ^ (i : ℕ)) ∈ real N
  rw [← Finset.sum_add_distrib]
  apply (real N).sum_mem
  intro i _
  rw [← mul_add]
  exact (real N).mul_mem ((real N).algebraMap_mem _)
    (NearTermFields.trace_power_mem (zeta N) ((zeta_primitive N).ne_zero (NeZero.ne N)) i)

theorem conjugation_fixed_iff (N : ℕ) [NeZero N] (x : full N) :
    conjugation N x = x ↔ (x : Qbar) ∈ real N := by
  constructor
  · intro hx
    have h := add_conjugation_mem N x
    rw [hx] at h
    have h2 : (2 : Qbar) ∈ real N := (real N).natCast_mem 2
    have hd := (real N).div_mem h h2
    change ((x : Qbar) + (x : Qbar)) / 2 ∈ real N at hd
    convert hd using 1; ring
  · intro hx
    exact conjugation_inclusion N ⟨x,hx⟩

theorem conjugation_involutive (N : ℕ) [NeZero N] (x : full N) :
    conjugation N (conjugation N x) = x := by
  have h : (conjugation N).toAlgHom.comp (conjugation N).toAlgHom =
      AlgHom.id ℚ (full N) := by
    apply ((root_primitive N).powerBasis ℚ).algHom_ext
    change conjugation N (conjugation N (root N)) = root N
    rw [conjugation_root,map_inv₀,conjugation_root,inv_inv]
  exact AlgHom.congr_fun h x

@[instance_reducible] def realAlgebra (N : ℕ) [NeZero N] : Algebra (real N) (full N) :=
  (IntermediateField.inclusion (real_le_full N)).toRingHom.toAlgebra
attribute [local instance] realAlgebra

def quadraticMap (N : ℕ) [NeZero N] : (real N × real N) →ₗ[real N] full N where
  toFun x := algebraMap _ _ x.1 + algebraMap _ _ x.2 * root N
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' c x := by
    change algebraMap _ _ (c*x.1)+algebraMap _ _ (c*x.2)*root N =
      algebraMap _ _ c*(algebraMap _ _ x.1+algebraMap _ _ x.2*root N)
    simp only [map_mul]; ring

theorem quadraticMap_bijective (N : ℕ) [NeZero N] (hN : 2 < N) :
    Function.Bijective (quadraticMap N) := by
  have hne : root N - (root N)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (NearTermFields.primitive_not_fixed_by_inversion hN (root_primitive N))
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change algebraMap _ _ x.1+algebraMap _ _ x.2*root N = 0 at hx
    have hc := congrArg (conjugation N) hx
    change conjugation N (IntermediateField.inclusion (real_le_full N) x.1+
      IntermediateField.inclusion (real_le_full N) x.2*root N) = _ at hc
    rw [map_add,map_mul,conjugation_inclusion,conjugation_inclusion,conjugation_root,map_zero] at hc
    have hz : algebraMap (real N) (full N) x.2 = 0 := by
      apply (mul_eq_zero.mp (show algebraMap _ _ x.2*(root N-(root N)⁻¹)=0 by
        linear_combination hx-hc)).resolve_right hne
    have hx2 : x.2 = 0 := (algebraMap (real N) (full N)).injective (hz.trans (map_zero _).symm)
    have hx1 : x.1 = 0 := (algebraMap (real N) (full N)).injective (by
      simpa only [hx2,map_zero,zero_mul,add_zero] using hx)
    exact Prod.ext hx1 hx2
  · intro x
    let c : full N := (x-conjugation N x)/(root N-(root N)⁻¹)
    have hc : conjugation N c = c := by
      dsimp [c]
      rw [map_div₀,map_sub,conjugation_involutive,map_sub,conjugation_root,map_inv₀,
        conjugation_root,inv_inv]
      rw [show conjugation N x-x = -(x-conjugation N x) by ring,
        show (root N)⁻¹-root N = -(root N-(root N)⁻¹) by ring,neg_div_neg_eq]
    have hd : conjugation N (x-c*root N)=x-c*root N := by
      rw [map_sub,map_mul,hc,conjugation_root]
      have hmul : c*(root N-(root N)⁻¹)=x-conjugation N x := div_mul_cancel₀ _ hne
      linear_combination hmul
    let a : real N := ⟨(x-c*root N : full N),(conjugation_fixed_iff N _).mp hd⟩
    let b : real N := ⟨(c:Qbar),(conjugation_fixed_iff N c).mp hc⟩
    refine ⟨(a,b),?_⟩
    change (x-c*root N)+c*root N=x
    ring

theorem quadratic_degree (N : ℕ) [NeZero N] (hN : 2 < N) :
    Module.finrank (real N) (full N) = 2 := by
  let e := LinearEquiv.ofBijective (quadraticMap N) (quadraticMap_bijective N hN)
  simpa only [Fintype.card_fin] using
    Module.finrank_eq_card_basis ((Module.Basis.finTwoProd (real N)).map e)

theorem conjugation_primitive (N d : ℕ) [NeZero N]
    (w : full N) (hw : IsPrimitiveRoot w d) (hd : d ∣ N) :
    conjugation N w = w⁻¹ := by
  have hp : w^N = 1 := by
    obtain ⟨a,rfl⟩ := hd
    rw [pow_mul,hw.pow_eq_one,one_pow]
  obtain ⟨m,_,hm⟩ := (root_primitive N).eq_pow_of_pow_eq_one hp
  rw [← hm,map_pow,conjugation_root,inv_pow]

theorem adjoin_primitive_eq_full (N d : ℕ) [NeZero N]
    (hd2 : 2 < d) (hd : d ∣ N) (w : full N) (hw : IsPrimitiveRoot w d) :
    Module.finrank (real N) (full N) = 2 ∧
      IntermediateField.adjoin (real N) ({w} : Set (full N)) = ⊤ := by
  have hN : 2 < N := lt_of_lt_of_le hd2 (Nat.le_of_dvd (NeZero.pos N) hd)
  have hdeg := quadratic_degree N hN
  refine ⟨hdeg,?_⟩
  letI := IntermediateField.isSimpleOrder_of_finrank_prime (real N) (full N)
    (by rw [hdeg]; decide)
  rcases eq_bot_or_eq_top (IntermediateField.adjoin (real N) ({w} : Set (full N))) with h | h
  · exfalso
    have hwmem : w ∈ (⊥ : IntermediateField (real N) (full N)) := h ▸
      IntermediateField.subset_adjoin (real N) _ (Set.mem_singleton w)
    obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hwmem
    have hc : conjugation N w = w := by
      rw [← hx]
      exact conjugation_inclusion N x
    exact NearTermFields.primitive_not_fixed_by_inversion hd2 hw
      (hc.symm.trans (conjugation_primitive N d w hw hd))
  · exact h

theorem real_divisor_inclusion (M N : ℕ) [NeZero M] [NeZero N] (hd : M ∣ N) :
    real M ≤ real N :=
  NearTermFields.real_field_of_divisor (zeta_primitive N) (zeta_primitive M) hd

theorem primitive_divisor_mem (M N : ℕ) [NeZero M] [NeZero N] (hd : M ∣ N) :
    zeta M ∈ full N := by
  have hp : (zeta M)^N = 1 := by
    obtain ⟨a,rfl⟩ := hd
    rw [pow_mul,(zeta_primitive M).pow_eq_one,one_pow]
  obtain ⟨m,_,hm⟩ := (zeta_primitive N).eq_pow_of_pow_eq_one hp
  rw [← hm]
  have hz : zeta N ∈ full N := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  simpa only [zpow_natCast] using (full N).pow_mem hz (m : ℤ)

theorem cyclotomic_abelian (N : ℕ) [NeZero N] : IsAbelianGalois ℚ (full N) := by
  let e := IsCyclotomicExtension.autEquivPow (full N)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  exact { toIsGalois := IsCyclotomicExtension.isGalois {N} ℚ (full N)
          is_comm.comm := fun a b => e.injective (by simp only [map_mul,mul_comm]) }

end
end PaperIII.ManuscriptFields
