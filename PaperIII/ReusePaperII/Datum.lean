import PaperIIClean.GPRVGeometricIrreducibility
import PaperIII.ActualAdmissibleNormalization

/-! Reuse the exact Paper II proof of the valuation obstruction.
Only the genuinely new odd composite conductor case and the change
from the shifted GPRV representative to the manuscript's unshifted
representative are proved here. -/
namespace PaperIII.ReusePaperII.Datum
open Polynomial PaperIIClean.Manuscript.GPRVApplicability
noncomputable section

def unshiftedRadicand (K : Type*) [Field K] (z : K) (N m : ℕ) : RatFunc K :=
  RatFunc.X^m * (1-RatFunc.X)^(N-m) * (1-RatFunc.C z*RatFunc.X)^m

/-- Removing the extra N-th power from the shifted datum preserves
the non-p-th-power obstruction for every prime p dividing N. -/
theorem unshifted_nonpower (K : Type*) [Field K] (z : K)
    (N m p : ℕ) (hp : p.Prime) (hpn : p ∣ N) (hm : m.Coprime N)
    (g : RatFunc K) : g^p ≠ unshiftedRadicand K z N m := by
  intro hg
  have hmp : m.Coprime p := hm.coprime_dvd_right hpn
  obtain ⟨a, ha⟩ := hpn
  apply gprvEuler_nonpower K z p N m hp hmp
    (g * (1-RatFunc.C z*RatFunc.X)^a)
  rw [mul_pow, hg, ← pow_mul, Nat.mul_comm a p, ← ha]
  unfold unshiftedRadicand gprvEulerRadicand
  rw [pow_add]
  ring

/-- Actual symmetric Euler binomial for every odd conductor, not
merely an odd prime power. No geometric descent theorem is assumed. -/
theorem symmetric_euler_irreducible (K : Type*) [Field K] (z : K)
    (N m : ℕ) (hN : Odd N) (hm : m.Coprime N) :
    Irreducible ((X : Polynomial (RatFunc K))^N -
      C (unshiftedRadicand K z N m)) :=
  X_pow_sub_C_irreducible_of_odd hN
    (fun p hp hpn g => unshifted_nonpower K z N m p hp hpn hm g)

end
end PaperIII.ReusePaperII.Datum
#print axioms PaperIII.ReusePaperII.Datum.unshiftedRadicand
#print axioms PaperIII.ReusePaperII.Datum.unshifted_nonpower
#print axioms PaperIII.ReusePaperII.Datum.symmetric_euler_irreducible
