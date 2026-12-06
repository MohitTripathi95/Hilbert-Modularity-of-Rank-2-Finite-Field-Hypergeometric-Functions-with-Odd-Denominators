import PaperIII.FinalResidualDescent
import PaperIII.FrobeniusComparison
/-! Lemma 37: independent descent integration and explicit integral
lift of the order-two ambiguity. Proposition 19's actual arithmetic
comparison of effective Euler-motive Frobenius traces remains a gate;
we do not assume that the sign character is trivial. -/
namespace PaperIII.EdgeBookkeeping
open RankTwoSemisimplification
noncomputable section
variable {G Q k V W : Type*} [Group G] [Group Q] [Field k]

def integerSignCharacter (hQ : Nat.card Q = 2) : Q →* ℤˣ := by
  classical
  refine { toFun := fun x => if x = 1 then 1 else -1
           map_one' := by simp
           map_mul' := ?_ }
  intro x y
  obtain ⟨s,hs,hu⟩ := FinalDescent.two_elements hQ
  have hss : s*s = 1 := by
    have hh : s ^ Nat.card Q = 1 := pow_card_eq_one'
    rw [hQ,pow_two] at hh
    exact hh
  rcases hu x with rfl | rfl <;> rcases hu y with rfl | rfl <;> simp [hs,hss]

theorem integer_sign_reduces (hQ : Nat.card Q = 2) (x : Q) :
    Units.map (Int.castRingHom k) (integerSignCharacter hQ x) =
      FinalDescent.signCharacter (K := k) hQ x := by
  classical
  by_cases hx : x = 1 <;>
    simp [integerSignCharacter,FinalDescent.signCharacter,hx]

theorem quadratic_character_lift (q : G →* Q) (hQ : Nat.card Q = 2)
    (chi : G →* kˣ)
    (hchi : chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) :
    ∃ eta : G →* ℤˣ, (∀ g, eta g * eta g = 1) ∧
      (∀ g, Units.map (Int.castRingHom k) (eta g) = chi g) := by
  rcases hchi with rfl | rfl
  · exact ⟨1,by simp,by simp⟩
  · refine ⟨(integerSignCharacter hQ).comp q,?_,?_⟩
    · intro g
      classical
      by_cases hg : q g = 1 <;> simp [integerSignCharacter,hg]
    · intro g
      exact integer_sign_reduces hQ (q g)

variable [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] [AddCommGroup W] [Module k W]

theorem edge_descent_and_integral_lift
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (rho sigma : Representation k G V)
    (tau : Representation k q.ker W) [Representation.IsIrreducible tau]
    (hr : IsSemisimplification (rho.comp q.ker.subtype) tau)
    (hs : IsSemisimplification (sigma.comp q.ker.subtype) tau) :
    ∃ (chi : G →* kˣ) (eta : G →* ℤˣ) (e : V ≃ₗ[k] V),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      (∀ g, eta g * eta g = 1) ∧
      (∀ g, Units.map (Int.castRingHom k) (eta g) = chi g) ∧
      (∀ g v, rho g (e v) = (chi g : k) • e (sigma g v)) := by
  obtain ⟨chi,e,hchi,he⟩ :=
    FinalResidualDescent.residual_descent_from_semisimplified_restrictions q hq hQ rho sigma tau hr hs
  obtain ⟨eta,heta,hred⟩ := quadratic_character_lift q hQ chi hchi
  exact ⟨chi,eta,e,hchi,heta,hred,he⟩

end
end PaperIII.EdgeBookkeeping
