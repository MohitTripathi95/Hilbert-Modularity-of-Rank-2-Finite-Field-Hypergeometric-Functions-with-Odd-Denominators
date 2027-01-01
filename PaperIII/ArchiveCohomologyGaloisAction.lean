/- Assembled by AxiomProver. Selective port of Geometry/Etale/Cohomology/Automorphisms.lean, Galois.lean and DeckAction.lean. Existing geometric base-change actions imported, not redeveloped. -/
import PaperIII.ArchiveSchemeCohomologyFunctoriality
import PaperIII.ArchiveGeometricBaseChangeAction
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme
universe u
variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

def ellAdicCohomologyAutRepresentation (n : ℕ) :
    Representation ℤ_[ℓ] (Aut X)ᵐᵒᵖ (X.EllAdicCohomology ℓ n) where
  toFun g := (ellAdicCohomologyLinearEquiv g.unop.asIso ℓ n).toLinearMap
  map_one' := by
    ext x
    exact ellAdicCohomologyEquiv_refl X ℓ n x
  map_mul' g h := by
    ext x
    exact ellAdicCohomologyEquiv_trans ℓ g.unop.asIso h.unop.asIso n x

theorem ellAdicCohomologyAutRepresentation_apply (n : ℕ) (g : (Aut X)ᵐᵒᵖ)
    (x : X.EllAdicCohomology ℓ n) :
    ellAdicCohomologyAutRepresentation X ℓ n g x =
      ellAdicCohomologyEquiv g.unop.asIso ℓ n x := rfl

/-- Coefficient tensor extension, using the archive ScalarExtension proof
directly on the integral action to avoid another global API declaration. -/
def rationalEllAdicCohomologyAutRepresentation (n : ℕ) :
    Representation ℚ_[ℓ] (Aut X)ᵐᵒᵖ (X.RationalEllAdicCohomology ℓ n) where
  toFun g := (ellAdicCohomologyAutRepresentation X ℓ n g).baseChange ℚ_[ℓ]
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

@[simp] theorem rationalEllAdicCohomologyAutRepresentation_tmul (n : ℕ)
    (g : (Aut X)ᵐᵒᵖ) (a : ℚ_[ℓ]) (x : X.EllAdicCohomology ℓ n) :
    rationalEllAdicCohomologyAutRepresentation X ℓ n g (a ⊗ₜ[ℤ_[ℓ]] x) =
      a ⊗ₜ[ℤ_[ℓ]] ellAdicCohomologyEquiv g.unop.asIso ℓ n x := rfl

section Galois
open GroupScheme
variable (K : Type u) [Field K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of K))

def ellAdicCohomologyGaloisRepresentation (n : ℕ) :
    Representation ℤ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      ((pullback (fieldPoint K (AlgebraicClosure K)).hom p).EllAdicCohomology ℓ n) :=
  (ellAdicCohomologyAutRepresentation _ ℓ n).comp
    (fieldBaseChangeGaloisAut K (AlgebraicClosure K) p)

theorem ellAdicCohomologyGaloisRepresentation_apply (n : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : (pullback (fieldPoint K (AlgebraicClosure K)).hom p).EllAdicCohomology ℓ n) :
    ellAdicCohomologyGaloisRepresentation ℓ K p n σ x =
      ellAdicCohomologyEquiv (fieldBaseChangeGaloisAut K (AlgebraicClosure K) p σ).unop.asIso ℓ n x := rfl

def rationalEllAdicCohomologyGaloisRepresentation (n : ℕ) :
    Representation ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      ((pullback (fieldPoint K (AlgebraicClosure K)).hom p).RationalEllAdicCohomology ℓ n) :=
  (rationalEllAdicCohomologyAutRepresentation _ ℓ n).comp
    (fieldBaseChangeGaloisAut K (AlgebraicClosure K) p)

@[simp] theorem rationalEllAdicCohomologyGaloisRepresentation_tmul (n : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : ℚ_[ℓ])
    (x : (pullback (fieldPoint K (AlgebraicClosure K)).hom p).EllAdicCohomology ℓ n) :
    rationalEllAdicCohomologyGaloisRepresentation ℓ K p n σ (a ⊗ₜ[ℤ_[ℓ]] x) =
      a ⊗ₜ[ℤ_[ℓ]] ellAdicCohomologyGaloisRepresentation ℓ K p n σ x := rfl
end Galois

section Deck
open GroupScheme
variable (K E : Type u) [Field K] [Field E] [Algebra K E]
  {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of K))

theorem ellAdicCohomologyEquiv_baseChangedIso_comm_galois
    (f : Y ≅ Y) (hf : f.hom ≫ p = p) (σ : E ≃ₐ[K] E)
    (n : ℕ)
    (x : (pullback (fieldPoint K E).hom p).EllAdicCohomology ℓ n) :
    ellAdicCohomologyEquiv (baseChangedIso p (fieldPoint K E).hom f hf) ℓ n
        (ellAdicCohomologyEquiv
          (fieldBaseChangeGaloisAut K E p σ).unop.asIso ℓ n x) =
      ellAdicCohomologyEquiv
        (fieldBaseChangeGaloisAut K E p σ).unop.asIso ℓ n
        (ellAdicCohomologyEquiv (baseChangedIso p (fieldPoint K E).hom f hf) ℓ n x) := by
  let d := baseChangedIso p (fieldPoint K E).hom f hf
  let g := (fieldBaseChangeGaloisAut K E p σ).unop.asIso
  have h : d ≪≫ g = g ≪≫ d := by
    apply Iso.ext
    exact baseChangedIso_comm_fieldBaseChangeGaloisAut K E p f hf σ
  calc
    ellAdicCohomologyEquiv d ℓ n (ellAdicCohomologyEquiv g ℓ n x) =
        ellAdicCohomologyEquiv (d ≪≫ g) ℓ n x :=
          (ellAdicCohomologyEquiv_trans ℓ d g n x).symm
    _ = ellAdicCohomologyEquiv (g ≪≫ d) ℓ n x := by rw [h]
    _ = ellAdicCohomologyEquiv g ℓ n (ellAdicCohomologyEquiv d ℓ n x) :=
      ellAdicCohomologyEquiv_trans ℓ g d n x
end Deck
end AlgebraicGeometry.Scheme
