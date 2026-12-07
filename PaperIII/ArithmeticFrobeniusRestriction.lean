import PaperIII.AbsoluteGaloisQuotients
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
/-! Arithmetic Frobenius restriction through actual finite normal
number-field towers, without postulating Frobenius compatibility. -/
namespace PaperIII.ArithmeticFrobeniusRestriction
open NumberField
noncomputable section
variable {K E L : Type*} [Field K] [Field E] [Field L]
  [NumberField K] [NumberField E] [NumberField L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
  [IsGalois K E] [IsGalois K L]

theorem ringOfIntegers_restriction_commutes (σ : L ≃ₐ[K] L) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) ((σ.restrictNormal E) • x) =
      σ • (algebraMap (𝓞 E) (𝓞 L) x) := by
  apply NumberField.RingOfIntegers.coe_injective
  change algebraMap E L (σ.restrictNormal E (x:E)) =
    σ (algebraMap E L (x:E))
  exact σ.restrictNormal_commutes E (x:E)

/-- The defining congruence descends to the contracted prime. No
unramifiedness is needed to restrict a Frobenius lift. -/
theorem isArithFrobAt_restrict (P : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ P) :
    IsArithFrobAt (𝓞 K) (σ.restrictNormal E) (P.under (𝓞 E)) := by
  intro x
  change (σ.restrictNormal E) • x -
    x ^ Nat.card (𝓞 K ⧸ (P.under (𝓞 E)).under (𝓞 K)) ∈ P.under (𝓞 E)
  rw [Ideal.mem_under, map_sub, map_pow, ringOfIntegers_restriction_commutes]
  rw [Ideal.under_under]
  exact hσ (algebraMap (𝓞 E) (𝓞 L) x)

end
end PaperIII.ArithmeticFrobeniusRestriction
