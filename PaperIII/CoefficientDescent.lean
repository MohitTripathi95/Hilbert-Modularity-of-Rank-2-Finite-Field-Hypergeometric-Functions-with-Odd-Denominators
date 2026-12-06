import PaperIII.FinalDescent
/-! Manuscript lemma 33: coefficient descent. Choose a basis for the
first restricted representation and transport it through the given
restricted isomorphism to the second. In these bases their restrictions
agree as matrices. Absolute irreducibility is irreducibility after
extension to the algebraic closure of the original coefficient field.
The only possible scalar characters have values ±1 in the original
field, so injectivity of the coefficient map descends the equality. -/
namespace PaperIII.CoefficientDescent
open Matrix
noncomputable section
variable {K L G Q : Type*} [Field K] [Field L] [Group G] [Group Q]

def extendMatrices (i : K →+* L)
    (r : G →* Matrix (Fin 2) (Fin 2) K) :
    Representation L G (Fin 2 → L) where
  toFun g := ((r g).map i).toLin'
  map_one' := by
    rw [map_one, Matrix.map_one, Matrix.toLin'_one] <;>
      first | rfl | exact map_zero i | exact map_one i
  map_mul' g h := by
    rw [map_mul,Matrix.map_mul,Matrix.toLin'_mul]
    rfl

theorem map_matrix_injective (i : K →+* L) :
    Function.Injective (fun A : Matrix (Fin 2) (Fin 2) K => A.map i) := by
  intro A B h
  ext a b
  exact i.injective (congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M a b) h)

theorem sign_map (i : K →+* L) (hQ : Nat.card Q = 2) (x : Q) :
    i (FinalDescent.signCharacter (K := K) hQ x : K) =
      (FinalDescent.signCharacter (K := L) hQ x : L) := by
  classical
  by_cases hx : x = 1
  · simp [FinalDescent.signCharacter,hx]
  · simp [FinalDescent.signCharacter,hx]

theorem quadratic_descent_over_field [CharZero K]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (r s : G →* Matrix (Fin 2) (Fin 2) K)
    (he : ∀ h : q.ker, r h.val = s h.val)
    [Representation.IsIrreducible
      (show Representation (AlgebraicClosure K) q.ker (Fin 2 → AlgebraicClosure K) from
        (extendMatrices (algebraMap K (AlgebraicClosure K)) r).comp q.ker.subtype)] :
    ∃ chi : G →* Kˣ, (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := K) hQ).comp q) ∧
      ∀ g, r g = (chi g : K) • s g := by
  let E := AlgebraicClosure K
  let i : K →+* E := algebraMap K E
  let R := extendMatrices i r
  let S := extendMatrices i s
  have hr (h : q.ker) (v : Fin 2 → E) :
      (LinearEquiv.refl E (Fin 2 → E)) (S h.val v) =
        R h.val ((LinearEquiv.refl E (Fin 2 → E)) v) := by
    change ((s h.val).map i).toLin' v = ((r h.val).map i).toLin' v
    rw [he h]
  obtain ⟨chi,hchi,ha⟩ := FinalDescent.quadratic_quotient_descent q hq hQ R S
    (LinearEquiv.refl E (Fin 2 → E)) hr
  have hmat (g : G) :
      (r g).map i = (chi g : E) • (s g).map i := by
    apply Matrix.toLin'.injective
    rw [map_smul]
    apply LinearMap.ext
    intro v
    exact ha g v
  rcases hchi with h | h
  · refine ⟨1,Or.inl rfl,?_⟩
    intro g
    apply map_matrix_injective i
    simpa [h] using hmat g
  · let delta : G →* Kˣ := (FinalDescent.signCharacter (K := K) hQ).comp q
    refine ⟨delta,Or.inr rfl,?_⟩
    intro g
    apply map_matrix_injective i
    have hs : i (delta g : K) = (chi g : E) := by
      rw [h]
      exact sign_map i hQ (q g)
    ext a b
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) E => M a b) (hmat g)
    simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,hs] using hm

theorem quadratic_galois_over_field [CharZero K]
    {A B Omega : Type*} [Field A] [Field B] [Field Omega]
    [Algebra A B] [Algebra A Omega] [Algebra B Omega] [IsScalarTower A B Omega]
    [FiniteDimensional A B] [IsGalois A B] [IsGalois A Omega]
    (hdeg : Module.finrank A B = 2)
    (r s : (Omega ≃ₐ[A] Omega) →* Matrix (Fin 2) (Fin 2) K)
    (he : ∀ h : (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker,
      r h.val = s h.val)
    [Representation.IsIrreducible
      (show Representation (AlgebraicClosure K)
        (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker
        (Fin 2 → AlgebraicClosure K) from
        (extendMatrices (algebraMap K (AlgebraicClosure K)) r).comp
          (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker.subtype)] :
    ∃ chi : (Omega ≃ₐ[A] Omega) →* Kˣ,
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := K)
        (show Nat.card (B ≃ₐ[A] B) = 2 from
          (IsGalois.card_aut_eq_finrank A B).trans hdeg)).comp
            (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))) ∧
      ∀ g, r g = (chi g : K) • s g :=
  quadratic_descent_over_field (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))
    (AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := B) Omega)
    ((IsGalois.card_aut_eq_finrank A B).trans hdeg) r s he

end
end PaperIII.CoefficientDescent
