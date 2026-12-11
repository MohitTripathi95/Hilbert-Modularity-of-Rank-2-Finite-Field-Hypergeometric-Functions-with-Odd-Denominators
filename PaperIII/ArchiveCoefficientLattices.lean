import PaperIII.ParallelIntegral
import Mathlib.Algebra.Module.Lattice
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! Track D. Selectively ported from the author's AxiomProver archive
LinearAlgebra/LatticeImage.lean, LinearAlgebra/IntegralBaseChange.lean,
RepresentationTheory/CoefficientLattice.lean and ScalarRestriction.lean.
Actual stable full image lattices and integral base change; no hypothesis
that a rational character idempotent preserves an integral lattice. -/
/-! Retain the exact v4.34 finite-generation and spanning predicate.
The v4.36 independence property is proved over fraction fields. -/
namespace Submodule

class IsSpanningLattice {R : Type*} [CommRing R] (A : outParam Type*)
    [CommRing A] [Algebra R A] {V : Type*} [AddCommMonoid V]
    [Module R V] [Module A V] [IsScalarTower R A V] (M : Submodule R V) : Prop where
  fg : M.FG
  span_eq_top : Submodule.span A (M : Set V) = ⊤

namespace IsSpanningLattice
variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] (M : Submodule R V)

instance toFullLattice [IsSpanningLattice K M] : IsFullLattice K M where
  toIsLattice := IsLattice.of_fg K (IsSpanningLattice.fg (M := M))
  span_eq_top := IsSpanningLattice.span_eq_top

end IsSpanningLattice
end Submodule

namespace PaperIII.ArchiveCoefficientLattices
noncomputable section
open scoped TensorProduct

section Images
variable {R K V W : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module R W] [Module K W] [IsScalarTower R K W]

theorem full_lattice_image (M : Submodule R V) [Submodule.IsSpanningLattice K M]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    Submodule.IsSpanningLattice K (M.map (f.restrictScalars R)) where
  fg := Submodule.IsSpanningLattice.fg.map (f.restrictScalars R)
  span_eq_top := by
    rw [Submodule.map_coe]
    change Submodule.span K (f '' (M : Set V)) = ⊤
    rw [← Submodule.map_span,Submodule.IsSpanningLattice.span_eq_top,Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]

variable {G : Type*} [Monoid G]

def restrictRep (ρ : Representation K G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext v; exact congrArg (fun f : V →ₗ[K] V => f v) ρ.map_one
  map_mul' g h := by ext v; exact congrArg (fun f : V →ₗ[K] V => f v) (ρ.map_mul g h)

def restrictIntertwiner {ρ : Representation K G V} {τ : Representation K G W}
    (f : ρ.IntertwiningMap τ) :
    (restrictRep (R := R) ρ).IntertwiningMap (restrictRep (R := R) τ) where
  toLinearMap := f.toLinearMap.restrictScalars R
  isIntertwining' g := by
    ext v
    exact congrArg (fun l : V →ₗ[K] W => l v) (f.isIntertwining' g)

def mapStable {ρ : Representation R G V} {τ : Representation R G W}
    (f : ρ.IntertwiningMap τ) (S : Subrepresentation ρ) : Subrepresentation τ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro w ⟨v,hv,rfl⟩
    exact ⟨ρ g v,S.apply_mem_toSubmodule g hv,
      congrArg (fun l : V →ₗ[R] W => l v) (f.isIntertwining' g)⟩

theorem stable_image_full_lattice {ρ : Representation K G V} {τ : Representation K G W}
    (f : ρ.IntertwiningMap τ) (hf : Function.Surjective f)
    (S : Subrepresentation (restrictRep (R := R) ρ))
    [Submodule.IsSpanningLattice K S.toSubmodule] :
    Submodule.IsSpanningLattice K (mapStable (restrictIntertwiner f) S).toSubmodule :=
  full_lattice_image S.toSubmodule f.toLinearMap hf

end Images

section Tensor
variable (R₀ R L M : Type*) [CommRing R₀] [CommRing R] [CommRing L]
  [Algebra R₀ R] [Algebra R₀ L] [Algebra R L] [IsScalarTower R₀ R L]
  [AddCommMonoid M] [Module R₀ M]

def integralBaseChangeMap : R ⊗[R₀] M →ₗ[R] L ⊗[R₀] M :=
  (_root_.TensorProduct.mk R₀ L M 1).liftBaseChange R

@[simp] theorem integralBaseChangeMap_tmul (r : R) (m : M) :
    integralBaseChangeMap R₀ R L M (r ⊗ₜ[R₀] m) = algebraMap R L r ⊗ₜ[R₀] m := by
  simp [integralBaseChangeMap,_root_.TensorProduct.smul_tmul',Algebra.smul_def]

def integralBaseChangeLattice : Submodule R (L ⊗[R₀] M) :=
  LinearMap.range (integralBaseChangeMap R₀ R L M)

theorem integral_base_change_full_lattice [Module.Finite R₀ M] :
    Submodule.IsSpanningLattice L (integralBaseChangeLattice R₀ R L M) where
  fg := Submodule.fg_range _
  span_eq_top := by
    apply top_unique
    intro t ht
    clear ht
    induction t using _root_.TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul a m =>
      have hm : (1 : L) ⊗ₜ[R₀] m ∈ integralBaseChangeLattice R₀ R L M :=
        ⟨(1 : R) ⊗ₜ[R₀] m,by simp⟩
      have hm' : (1 : L) ⊗ₜ[R₀] m ∈
          Submodule.span L (integralBaseChangeLattice R₀ R L M : Set (L ⊗[R₀] M)) :=
        Submodule.subset_span hm
      have hsm := Submodule.smul_mem
        (Submodule.span L (integralBaseChangeLattice R₀ R L M : Set (L ⊗[R₀] M))) a hm'
      simpa only [_root_.TensorProduct.smul_tmul',smul_eq_mul,mul_one] using hsm

end Tensor
end
end PaperIII.ArchiveCoefficientLattices
