import PaperIII.LevelFiveStructuralMap
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual Proj of the standard graded binary polynomial ring.
Construct its structural morphism, standard affine opens, and ratios.
The comparison with the previously glued line is a subsequent obligation. -/
namespace PaperIII.LevelFiveProjStandardCharts
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev BinaryRing := MvPolynomial (Fin 2) K
abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 2) K

def projectiveLine : Scheme.{u} := Proj (grade K)

theorem coordinate_homogeneous (i : Fin 2) :
    MvPolynomial.X i ∈ grade K 1 :=
  MvPolynomial.isHomogeneous_X K i

def constantHom : K →+* grade K 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
  map_zero' := by apply Subtype.ext; simp
  map_one' := by apply Subtype.ext; simp
  map_add' a b := by
    apply Subtype.ext
    change (MvPolynomial.C (a+b) : BinaryRing K) = MvPolynomial.C a + MvPolynomial.C b
    exact (MvPolynomial.C : K →+* BinaryRing K).map_add a b
  map_mul' a b := by
    apply Subtype.ext
    change (MvPolynomial.C (a*b) : BinaryRing K) = MvPolynomial.C a * MvPolynomial.C b
    exact (MvPolynomial.C : K →+* BinaryRing K).map_mul a b

theorem constantHom_bijective : Function.Bijective (constantHom K) := by
  constructor
  · intro a b h
    have h' : (MvPolynomial.C a : BinaryRing K) = MvPolynomial.C b :=
      congrArg Subtype.val h
    exact MvPolynomial.C_injective (Fin 2) K h'
  · intro a
    have h : (a : BinaryRing K) ∈ (1 : Submodule K (BinaryRing K)) := by
      simpa only [MvPolynomial.homogeneousSubmodule_zero] using a.property
    rw [Submodule.mem_one] at h
    obtain ⟨c,hc⟩ := h
    refine ⟨c, ?_⟩
    apply Subtype.ext
    change (MvPolynomial.C c : BinaryRing K) = (a : BinaryRing K)
    exact hc

def constantEquiv : K ≃+* grade K 0 :=
  RingEquiv.ofBijective (constantHom K) (constantHom_bijective K)

abbrev AwayChart (i : Fin 2) :=
  HomogeneousLocalization.Away (grade K) (MvPolynomial.X i)

def standardChart (i : Fin 2) :
    Spec (CommRingCat.of (AwayChart K i)) ⟶ projectiveLine K :=
  Proj.awayι (grade K) _ (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ))

instance standard_chart_open (i : Fin 2) : IsOpenImmersion (standardChart K i) := by
  unfold standardChart
  infer_instance

theorem standard_chart_range (i : Fin 2) :
    (standardChart K i).opensRange = Proj.basicOpen (grade K) (MvPolynomial.X i) := by
  letI : IsOpenImmersion (standardChart K i) := standard_chart_open K i
  exact Proj.opensRange_awayι (grade K) _ (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ))

def coordinateRatio (i j : Fin 2) : AwayChart K i :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X j,coordinate_homogeneous K j⟩,
      ⟨MvPolynomial.X i,coordinate_homogeneous K i⟩,
      Submonoid.mem_powers _⟩

def projStructure : projectiveLine K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (grade K) ≫ Spec.map (CommRingCat.ofHom (constantEquiv K).toRingHom)

theorem proj_structure_proper : IsProper (projStructure K) := by
  letI : IsScalarTower K (grade K 0) (BinaryRing K) := by
    constructor
    intro a b c
    change (a • (b : BinaryRing K)) * c = a • ((b : BinaryRing K) * c)
    exact smul_mul_assoc a (b : BinaryRing K) c
  letI : Algebra.FiniteType (grade K 0) (BinaryRing K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (grade K 0) (BinaryRing K)
  letI : IsIso (CommRingCat.ofHom (constantEquiv K).toRingHom) := by
    change IsIso (constantEquiv K).toCommRingCatIso.hom
    infer_instance
  unfold projStructure
  infer_instance

theorem projective_chart_cover :
    (⨆ i : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X i)) = ⊤ := by
  letI : IsScalarTower K (grade K 0) (BinaryRing K) := by
    constructor
    intro a b c
    change (a • (b : BinaryRing K)) * c = a • ((b : BinaryRing K) * c)
    exact smul_mul_assoc a (b : BinaryRing K) c
  apply Proj.iSup_basicOpen_eq_top' (grade K)
  · intro i
    exact ⟨1,coordinate_homogeneous K i⟩
  · let S := Algebra.adjoin (grade K 0) (Set.range (MvPolynomial.X : Fin 2 → BinaryRing K))
    have h : Algebra.adjoin K (Set.range (MvPolynomial.X : Fin 2 → BinaryRing K)) ≤
        S.restrictScalars K := by
      apply Algebra.adjoin_le
      exact Algebra.subset_adjoin
    rw [MvPolynomial.adjoin_range_X] at h
    apply top_unique
    intro p hp
    exact h (show p ∈ (⊤ : Subalgebra K (BinaryRing K)) from trivial)

end
end PaperIII.LevelFiveProjStandardCharts
