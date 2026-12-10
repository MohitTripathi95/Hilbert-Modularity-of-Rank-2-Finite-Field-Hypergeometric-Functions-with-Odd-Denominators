import PaperIII.StableLatticeAssembly
import PaperIII.Manuscript20And22Comparison
import Mathlib.Algebra.Ring.ULift

/-! The original integral matrix representation is recovered exactly
from its universe lift. Reduction and restriction of the lifted
representation recover the original residual matrices, before
semisimplification. This is the coefficient-ring part of the stalk
comparison, not the small-etale fibre/monodromy equivalence. -/
namespace PaperIII.CoefficientUniverseReduction
noncomputable section
universe u v
variable {R k G H : Type u} [CommRing R] [Field k] [Group G] [Group H]

def liftRing : R →+* ULift.{v} R := ULift.ringEquiv.symm.toRingHom

def downRing : ULift.{v} R →+* R := ULift.ringEquiv.toRingHom

def liftIntegral (r : G →* Matrix (Fin 2) (Fin 2) R) :
    G →* Matrix (Fin 2) (Fin 2) (ULift.{v} R) :=
  StableLatticeAssembly.integralScalarExtension liftRing r

theorem integral_round_trip (r : G →* Matrix (Fin 2) (Fin 2) R) :
    StableLatticeAssembly.integralScalarExtension downRing (liftIntegral.{u,v} r) = r := by
  ext g i j
  rfl

def liftedReduction (red : R →+* k) : ULift.{v} R →+* k :=
  red.comp downRing

theorem reduction_round_trip (red : R →+* k)
    (r : G →* Matrix (Fin 2) (Fin 2) R) :
    Manuscript38.reductionRepresentation (liftedReduction.{u,v} red) (liftIntegral.{u,v} r) =
      Manuscript38.reductionRepresentation red r := by
  ext g i j
  rfl

theorem specialization_round_trip (red : R →+* k)
    (r : G →* Matrix (Fin 2) (Fin 2) R) (s : H →* G) :
    Manuscript38.reductionRepresentation (liftedReduction.{u,v} red)
      ((liftIntegral.{u,v} r).comp s) =
        (Manuscript38.reductionRepresentation red r).comp s := by
  ext g i j
  rfl

end
end PaperIII.CoefficientUniverseReduction
