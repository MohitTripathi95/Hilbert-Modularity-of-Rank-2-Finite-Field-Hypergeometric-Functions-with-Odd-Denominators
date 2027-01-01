import PaperIII.LemmaTwists
import PaperIII.FinalDuality
/-! Actual scalar twists of matrix representations and their determinant
and trace. Class field theory and automorphic twisting are separate gates. -/
namespace PaperIII.TrackCTwists
open Matrix
noncomputable section
variable {K G : Type*} [Field K] [Group G]

def twist (chi : G →* Kˣ) (r : G →* Matrix (Fin 2) (Fin 2) K) :
    G →* Matrix (Fin 2) (Fin 2) K where
  toFun g := (chi g : K) • r g
  map_one' := by simp
  map_mul' g h := by
    ext i j
    simp only [map_mul, Units.val_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem twist_det (chi : G →* Kˣ) (r : G →* Matrix (Fin 2) (Fin 2) K) (g : G) :
    (twist chi r g).det = (chi g : K)^2 * (r g).det := by
  change ((chi g : K) • r g).det = _
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
  ring

theorem twist_trace (chi : G →* Kˣ) (r : G →* Matrix (Fin 2) (Fin 2) K) (g : G) :
    (twist chi r g).trace = (chi g : K) * (r g).trace := by
  change ((chi g : K) • r g).trace = _
  simp only [Matrix.trace_fin_two, Matrix.smul_apply, smul_eq_mul]
  ring

theorem twist_trivial_on_subgroup (chi : G →* Kˣ)
    (r : G →* Matrix (Fin 2) (Fin 2) K) (H : Subgroup G)
    (h : ∀ g : H, chi g.val = 1) : (twist chi r).comp H.subtype = r.comp H.subtype := by
  apply MonoidHom.ext
  intro g
  change (chi g.val : K) • r g.val = r g.val
  rw [h g]
  simp

end
end PaperIII.TrackCTwists
