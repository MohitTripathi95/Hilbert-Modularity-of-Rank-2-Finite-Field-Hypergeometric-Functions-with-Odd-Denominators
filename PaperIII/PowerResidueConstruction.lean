import PaperIII.CyclotomicCharacters

/-! Distinguished positive power-residue character, adapted from the
author's supplied AxiomProver archive, NumberTheory/PowerResidue.lean.
The actual coefficient reduction is explicit. These constructions do
not use that archive's admitted literature theorems. -/
namespace PaperIII
noncomputable section

def rootReductionHom {R S : Type*} [CommRing R] [CommRing S]
    (N : ℕ) [NeZero N] (f : R →+* S) :
    rootsOfUnity N R →* rootsOfUnity N S where
  toFun z := rootsOfUnity.mkOfPowEq (f (z : Rˣ)) (by
    rw [← map_pow, (mem_rootsOfUnity' N (z : Rˣ)).mp z.property, map_one])
  map_one' := by apply rootsOfUnity.coe_injective; exact map_one f
  map_mul' x y := by apply rootsOfUnity.coe_injective; exact map_mul f ((x : Rˣ) : R) ((y : Rˣ) : R)

@[simp] theorem rootReductionHom_val {R S : Type*} [CommRing R] [CommRing S]
    (N : ℕ) [NeZero N] (f : R →+* S) (z : rootsOfUnity N R) :
    ((rootReductionHom N f z : Sˣ) : S) = f (z : Rˣ) := rfl

theorem rootReductionHom_bijective {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (N : ℕ) [NeZero N] (f : R →+* S)
    {z : R} (hz : IsPrimitiveRoot z N) (hfz : IsPrimitiveRoot (f z) N) :
    Function.Bijective (rootReductionHom N f) := by
  classical
  have hs : Function.Surjective (rootReductionHom N f) := by
    intro w
    obtain ⟨i, _, hi⟩ := hfz.eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' N (w : Sˣ)).mp w.property)
    refine ⟨hz.toRootsOfUnity ^ i, ?_⟩
    apply rootsOfUnity.coe_injective
    simpa only [rootReductionHom_val, rootsOfUnity.coe_pow,
      hz.val_toRootsOfUnity_coe, map_pow] using hi
  let := Fintype.ofFinite (rootsOfUnity N R)
  let := Fintype.ofFinite (rootsOfUnity N S)
  have hc : Fintype.card (rootsOfUnity N R) = Fintype.card (rootsOfUnity N S) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hz.card_rootsOfUnity, hfz.card_rootsOfUnity]
  exact ⟨hs.injective_of_finite (Fintype.equivOfCardEq hc), hs⟩

def actualRootReductionEquiv {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (N : ℕ) [NeZero N] (f : R →+* S)
    {z : R} (hz : IsPrimitiveRoot z N) (hfz : IsPrimitiveRoot (f z) N) :
    rootsOfUnity N R ≃* rootsOfUnity N S :=
  MulEquiv.ofBijective (rootReductionHom N f) (rootReductionHom_bijective N f hz hfz)

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

/-- The residue-field power map x ↦ x^((q-1)/N) on units. -/
def actualResiduePower (N : ℕ) [NeZero N] (hN : N ∣ Fintype.card F - 1) :
    Fˣ →* rootsOfUnity N F where
  toFun x := ⟨x ^ ((Fintype.card F - 1) / N), by
    classical
    rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hN, ← Fintype.card_units]
    exact pow_card_eq_one⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x y _)

/-- Lift the residue-field power uniquely via the cyclotomic root isomorphism. -/
def actualPowerResidue (N : ℕ) [NeZero N] (hN : N ∣ Fintype.card F - 1)
    (f : R →+* F) {z : R} (hz : IsPrimitiveRoot z N)
    (hfz : IsPrimitiveRoot (f z) N) : Fˣ →* rootsOfUnity N R :=
  (actualRootReductionEquiv N f hz hfz).symm.toMonoidHom.comp (actualResiduePower N hN)

theorem actualPowerResidue_spec (N : ℕ) [NeZero N]
    (hN : N ∣ Fintype.card F - 1) (f : R →+* F)
    {z : R} (hz : IsPrimitiveRoot z N) (hfz : IsPrimitiveRoot (f z) N) (x : Fˣ) :
    rootReductionHom N f (actualPowerResidue N hN f hz hfz x) = actualResiduePower N hN x :=
  (actualRootReductionEquiv N f hz hfz).apply_symm_apply _

def actualPowerResidueMulChar (N : ℕ) [NeZero N] (hN : N ∣ Fintype.card F - 1)
    (f : R →+* F) {z : R} (hz : IsPrimitiveRoot z N)
    (hfz : IsPrimitiveRoot (f z) N) : MulChar F R :=
  MulChar.ofUnitHom ((rootsOfUnity N R).subtype.comp (actualPowerResidue N hN f hz hfz))

theorem actualPowerResidueMulChar_reduction (N : ℕ) [NeZero N]
    (hN : N ∣ Fintype.card F - 1) (f : R →+* F)
    {z : R} (hz : IsPrimitiveRoot z N) (hfz : IsPrimitiveRoot (f z) N) (x : Fˣ) :
    f (actualPowerResidueMulChar N hN f hz hfz x) =
      (x : F) ^ ((Fintype.card F - 1) / N) := by
  have h := congrArg (fun v : rootsOfUnity N F => ((v : Fˣ) : F))
    (actualPowerResidue_spec N hN f hz hfz x)
  rw [actualPowerResidueMulChar, MulChar.ofUnitHom_coe]
  change f (((actualPowerResidue N hN f hz hfz x : Rˣ) : R)) =
    (x : F) ^ ((Fintype.card F - 1) / N)
  change f (((actualPowerResidue N hN f hz hfz x : Rˣ) : R)) =
    ↑(x ^ ((Fintype.card F - 1) / N)) at h
  simpa only [Units.val_pow_eq_pow_val] using h

theorem actualPowerResidueMulChar_pow (N : ℕ) [NeZero N]
    (hN : N ∣ Fintype.card F - 1) (f : R →+* F)
    {z : R} (hz : IsPrimitiveRoot z N) (hfz : IsPrimitiveRoot (f z) N) :
    (actualPowerResidueMulChar N hN f hz hfz)^N = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, actualPowerResidueMulChar,
    MulChar.ofUnitHom_coe]
  exact (mem_rootsOfUnity' N (actualPowerResidue N hN f hz hfz x : Rˣ)).mp
    (actualPowerResidue N hN f hz hfz x).property

end
end PaperIII
