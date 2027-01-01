import Mathlib

namespace PaperIII.Revised62
open IsLocalRing
noncomputable section
variable {R S X Y : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

def residueAction (pi : R) (hp : maximalIdeal R = Ideal.span {pi})
    (hx : ∀ x : X, algebraMap R S pi • x = 0) :
    ResidueField R →+* AddMonoid.End X :=
  Ideal.Quotient.lift (maximalIdeal R)
    ((Module.toAddMonoidEnd S X).comp (algebraMap R S)) (by
      intro a ha
      rw [hp, Ideal.mem_span_singleton] at ha
      obtain ⟨b,rfl⟩ := ha
      apply AddMonoidHom.ext
      intro x
      change algebraMap R S (pi * b) • x = 0
      rw [map_mul, mul_smul, hx])

def residueModule (pi : R) (hp : maximalIdeal R = Ideal.span {pi})
    (hx : ∀ x : X, algebraMap R S pi • x = 0) : Module (ResidueField R) X :=
  let φ := residueAction pi hp hx
  { smul := fun a x => φ a x
    one_smul := fun x => by change φ 1 x = x; exact congrArg (fun f : AddMonoid.End X => f x) (map_one φ)
    mul_smul := fun a b x => by change φ (a*b) x = φ a (φ b x); exact congrArg (fun f : AddMonoid.End X => f x) (map_mul φ a b)
    smul_zero := fun a => map_zero (φ a)
    smul_add := fun a x y => map_add (φ a) x y
    zero_smul := fun x => by change φ 0 x = 0; exact congrArg (fun f : AddMonoid.End X => f x) (map_zero φ)
    add_smul := fun a b x => by change φ (a+b) x = φ a x + φ b x; exact congrArg (fun f : AddMonoid.End X => f x) (map_add φ a b) }

theorem residue_scalar (pi : R) (hp : maximalIdeal R = Ideal.span {pi})
    (hx : ∀ x : X, algebraMap R S pi • x = 0) (r : R) (x : X) :
    letI := residueModule pi hp hx
    residue R r • x = algebraMap R S r • x := rfl

-- Preserve the entire integral group-ring action, including every group element.
theorem residue_equivalence (pi : R) (hp : maximalIdeal R = Ideal.span {pi})
    (hx : ∀ x : X, algebraMap R S pi • x = 0)
    (hy : ∀ y : Y, algebraMap R S pi • y = 0) (e : X ≃ₗ[S] Y) :
    letI := residueModule pi hp hx
    letI := residueModule pi hp hy
    ∃ d : X ≃ₗ[ResidueField R] Y, (∀ x, d x = e x) ∧
      ∀ (a : S) (x : X), d (a • x) = a • d x := by
  letI := residueModule pi hp hx
  letI := residueModule pi hp hy
  let d : X ≃ₗ[ResidueField R] Y :=
    { e.toAddEquiv with
      map_smul' := by
        intro a x
        obtain ⟨r,rfl⟩ := residue_surjective a
        exact e.map_smul (algebraMap R S r) x }
  exact ⟨d,fun _ => rfl,fun a x => e.map_smul a x⟩

end
end PaperIII.Revised62
