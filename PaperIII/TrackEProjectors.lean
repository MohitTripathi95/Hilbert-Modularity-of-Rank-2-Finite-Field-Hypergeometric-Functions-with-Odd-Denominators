import Mathlib
/-! Actual averaging projector on a finite deck-group representation,
in characteristic prime to its order. This is linear algebra for the
Euler lisse family and specialization. The geometric family, lisse
sheaf, integral structure and smooth proper base change remain open. -/
namespace PaperIII.TrackEProjectors
noncomputable section
variable {k D V : Type*} [Field k] [Group D] [Fintype D]
  [AddCommGroup V] [Module k V]

def average (r : Representation k D V) (v : V) : V :=
  (Fintype.card D : k)⁻¹ • (∑ g : D, r g v)

theorem orbit_sum_fixed (r : Representation k D V) (v : V) (h : D) :
    r h (∑ g : D, r g v) = ∑ g : D, r g v := by
  classical
  rw [map_sum]
  calc
    _ = ∑ g : D, r (h*g) v := by
      apply Finset.sum_congr rfl
      intro g _
      rw [map_mul,Module.End.mul_apply]
    _ = _ := Fintype.sum_bijective (fun g : D => h*g)
      (Group.mulLeft_bijective h) _ _ (fun g => rfl)

theorem average_fixed (r : Representation k D V) (v : V) (h : D) :
    r h (average r v) = average r v := by
  unfold average
  rw [map_smul,orbit_sum_fixed]

theorem average_of_fixed (r : Representation k D V)
    (hc : (Fintype.card D : k) ≠ 0) (v : V)
    (hv : ∀ g, r g v = v) : average r v = v := by
  classical
  unfold average
  simp only [hv,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem average_idempotent (r : Representation k D V)
    (hc : (Fintype.card D : k) ≠ 0) (v : V) :
    average r (average r v) = average r v :=
  average_of_fixed r hc _ (average_fixed r v)

theorem equivariant_average {W : Type*} [AddCommGroup W] [Module k W]
    (r : Representation k D V) (s : Representation k D W) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (r g v) = s g (f v)) (v : V) :
    f (average r v) = average s (f v) := by
  classical
  unfold average
  rw [map_smul,map_sum]
  simp only [hf]

end
end PaperIII.TrackEProjectors
