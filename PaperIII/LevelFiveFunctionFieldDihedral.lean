import PaperIII.LevelFiveActualFixedField
import PaperIII.LevelFiveRealOperator

/-! The actual deck and involution maps on the exponent-one Euler
function field. The dihedral identity here concerns field maps,
as a prerequisite to promoting their correspondence to the proper
curves and Jacobians. -/
namespace PaperIII.LevelFiveFunctionFieldDihedral
open Polynomial IntermediateField LevelFiveEulerFunctionField LevelFiveActualFixedField
noncomputable section
variable {K : Type*} [Field K] (t : K)
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem euler_hom_ext (f g : EulerField t →ₐ[K] EulerField t)
    (hx : f (xCoord t) = g (xCoord t)) (hy : f (normalizedY t) = g (normalizedY t)) :
    f = g := by
  let H : IntermediateField K (EulerField t) :=
    { carrier := {a | f a = g a}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by intro a b ha hb; change f a = g a at ha; change f b = g b at hb; simp [ha,hb]
      mul_mem' := by intro a b ha hb; change f a = g a at ha; change f b = g b at hb; simp [ha,hb]
      inv_mem' := by intro a ha; change f a = g a at ha; simp [ha]
      algebraMap_mem' := fun a => (f.commutes a).trans (g.commutes a).symm }
  have hle : IntermediateField.adjoin K ({xCoord t,normalizedY t} : Set (EulerField t)) ≤ H := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases ha with rfl | ha
    · exact hx
    · rw [Set.mem_singleton_iff] at ha
      subst a
      exact hy
  rw [normalized_generates] at hle
  apply AlgHom.ext
  intro a
  exact (hle (by trivial) : a ∈ H)

theorem deck_root_equation (z : K) (hz : z^5 = 1) :
    (equation t).eval₂ (IsScalarTower.toAlgHom K (RatFunc K) (EulerField t)).toRingHom
      (algebraMap K (EulerField t) z * rawY t) = 0 := by
  have he : equation t =
      X^5-C (algebraMap K[X] (RatFunc K) (ArchiveEulerScheme.branchPolynomial 5 t)) := by
    simp [equation, ArchiveEulerScheme.eulerPolynomial]
  have h_eval := congrArg
    (fun p : (RatFunc K)[X] => p.eval₂
      (IsScalarTower.toAlgHom K (RatFunc K) (EulerField t)).toRingHom
      (algebraMap K (EulerField t) z * rawY t)) he
  rw [h_eval,Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C,mul_pow,← map_pow,hz,map_one,one_mul]
  apply sub_eq_zero.mpr
  change rawY t^5 = baseHom t (ArchiveEulerScheme.branchPolynomial 5 t)
  simpa [ArchiveEulerScheme.branchPolynomial,xCoord,mul_assoc] using raw_equation t

def deckHom (z : K) (hz : z^5 = 1) : EulerField t →ₐ[K] EulerField t :=
  AdjoinRoot.liftAlgHom (equation t) (IsScalarTower.toAlgHom K (RatFunc K) (EulerField t))
    (algebraMap K (EulerField t) z * rawY t) (deck_root_equation t z hz)

theorem deck_x (z : K) (hz : z^5 = 1) : deckHom t z hz (xCoord t) = xCoord t := by
  unfold deckHom xCoord
  change AdjoinRoot.liftAlgHom (equation t) (IsScalarTower.toAlgHom K (RatFunc K) (EulerField t))
    (algebraMap K (EulerField t) z * rawY t) (deck_root_equation t z hz)
      (AdjoinRoot.of (equation t) (algebraMap K[X] (RatFunc K) X)) = _
  rw [AdjoinRoot.liftAlgHom_of]
  rfl

theorem deck_raw (z : K) (hz : z^5 = 1) :
    deckHom t z hz (rawY t) = algebraMap K (EulerField t) z * rawY t := by
  unfold deckHom rawY
  apply AdjoinRoot.liftAlgHom_root

theorem deck_y (z : K) (hz : z^5 = 1) :
    deckHom t z hz (normalizedY t) = algebraMap K (EulerField t) z * normalizedY t := by
  unfold normalizedY
  rw [map_div₀,deck_raw,map_sub,map_one,deck_x,mul_div_assoc]

theorem deck_one : deckHom t 1 (by simp) = AlgHom.id K (EulerField t) := by
  apply euler_hom_ext t
  · rw [deck_x,AlgHom.id_apply]
  · rw [deck_y,map_one,one_mul,AlgHom.id_apply]

theorem deck_mul (z w : K) (hz : z^5 = 1) (hw : w^5 = 1) :
    (deckHom t z hz).comp (deckHom t w hw) =
      deckHom t (z*w) (by rw [mul_pow,hz,hw,one_mul]) := by
  apply euler_hom_ext t
  · simp only [AlgHom.comp_apply,deck_x]
  · simp only [AlgHom.comp_apply,deck_y,map_mul,AlgHom.commutes]
    ring

theorem deck_inv_root (z : K) (hz : z^5 = 1) : z⁻¹^5 = 1 := by
  rw [inv_pow,hz,inv_one]

theorem deck_left_inverse (z : K) (hz : z^5 = 1) :
    (deckHom t z⁻¹ (deck_inv_root z hz)).comp (deckHom t z hz) =
      AlgHom.id K (EulerField t) := by
  have hn : z ≠ 0 := by intro h; rw [h,zero_pow (by decide : (5:ℕ) ≠ 0)] at hz; exact zero_ne_one hz
  apply euler_hom_ext t
  · simp only [AlgHom.comp_apply,deck_x,AlgHom.id_apply]
  · simp only [AlgHom.comp_apply,deck_y,map_mul,AlgHom.commutes,AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

theorem deck_right_inverse (z : K) (hz : z^5 = 1) :
    (deckHom t z hz).comp (deckHom t z⁻¹ (deck_inv_root z hz)) =
      AlgHom.id K (EulerField t) := by
  have h := deck_left_inverse t z⁻¹ (deck_inv_root z hz)
  simpa only [inv_inv] using h

def deckAutomorphism (z : K) (hz : z^5 = 1) : EulerField t ≃ₐ[K] EulerField t :=
  AlgEquiv.ofAlgHom (deckHom t z hz) (deckHom t z⁻¹ (deck_inv_root z hz))
    (deck_right_inverse t z hz) (deck_left_inverse t z hz)

theorem inversion_deck (ht : t ≠ 0) (z : K) (hz : z^5 = 1) :
    (inversionHom t ht).comp (deckHom t z hz) =
      (deckHom t z⁻¹ (deck_inv_root z hz)).comp (inversionHom t ht) := by
  apply euler_hom_ext t
  · simp only [AlgHom.comp_apply, deck_x, inversion_x,map_inv₀,map_mul,AlgHom.commutes]
  · simp only [AlgHom.comp_apply,deck_y,inversion_y,map_inv₀,map_mul,AlgHom.commutes,
      mul_inv,inv_inv]

theorem symmetric_deck_preserves_invariants (ht : t ≠ 0) (z : K) (hz : z^5 = 1)
    (a : EulerField t) (ha : inversionHom t ht a = a) :
    inversionHom t ht (deckHom t z hz a + deckHom t z⁻¹ (deck_inv_root z hz) a) =
      deckHom t z hz a + deckHom t z⁻¹ (deck_inv_root z hz) a := by
  have h := AlgHom.congr_fun (inversion_deck t ht z hz) a
  have h' := AlgHom.congr_fun (inversion_deck t ht z⁻¹ (deck_inv_root z hz)) a
  simp only [AlgHom.comp_apply, ha] at h h'
  rw [map_add,h,h']
  simp only [inv_inv]
  exact add_comm _ _

end
end PaperIII.LevelFiveFunctionFieldDihedral
