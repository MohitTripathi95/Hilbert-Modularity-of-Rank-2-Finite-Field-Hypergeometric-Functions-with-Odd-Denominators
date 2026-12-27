import PaperIII.LatticeAdic
import PaperIII.SectionStalkTower
import PaperIII.Manuscript15LocalRigidity
import PaperIII.LatticeConclusion
import PaperIII.LatticeMatching
import PaperIII.RevisedProof62
import PaperIII.RevisedStableLatticeBases

-- Lattices and specialization | 6.1, 6.2, 6.3, 6.4, 6.7, 6.8, 6.10
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

-- Replay actual factor multiplicities after explicit inverse-index transport.
-- Recheck adic_graded_comparison with the group-ring type exposed to instance search.

-- Replay actual interval additivity via concatenation of composition series.

-- Recheck quotient weights after simultaneous transport of the two endpoints.


namespace PaperIII.Revised62
open AdjacentLatticeQuotients
section
variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

-- Iterate the actual factor-product comparison along a finite stable
-- lattice chain. Existence of these series in the arithmetic application
-- is a separate obligation, not a premise of a manuscript certificate.
theorem lattice_chain_graded_equiv
    (f : M →ₗ[S] M) (hf : Function.Injective f)
    (C : ℕ → Submodule S M)
    (s gap : ℕ → CompositionSeries (Submodule S M))
    (hshead : ∀ i, (s i).head = (C i).map f)
    (hslast : ∀ i, (s i).last = C i)
    (hghead : ∀ i, (gap i).head = C (i+1))
    (hglast : ∀ i, (gap i).last = C i)
    (n : ℕ) :
    Nonempty ((∀ i : Fin (s 0).length, compositionFactor (s 0) i) ≃ₗ[S]
      (∀ i : Fin (s n).length, compositionFactor (s n) i)) := by
  induction n with
  | zero => exact ⟨LinearEquiv.refl S _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨d⟩ := lattice_graded_equiv f hf (s (n+1)) (s n) (gap n)
      (by rw [hshead, hghead]) (by rw [hslast, hghead])
      (by rw [hshead, hglast]) (by rw [hslast, hglast])
    exact ⟨e.trans d.symm⟩

end
end PaperIII.Revised62

namespace PaperIII.SectionStalkTower
open CategoryTheory AlgebraicGeometry EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]

variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)


-- At level zero every section lifts to the inverse limit of a
-- surjective tower. No equivariant choice of lifts is assumed.
theorem first_stalk_surjective
    (hs : ∀ n, Function.Surjective (stalkTransition U K Ω ξ R S r n)) :
    Function.Surjective (limitProjection U K Ω ξ R S r 0) := by
  classical
  intro x
  let a : ∀ n, Fiber U K Ω ξ R S n :=
    Nat.rec (motive := fun n => Fiber U K Ω ξ R S n) x
      (fun n y => Classical.choose (hs n y))
  have ha : ∀ n, stalkTransition U K Ω ξ R S r n (a (n+1)) = a n :=
    fun n => Classical.choose_spec (hs n (a n))
  exact ⟨⟨a,ha⟩,rfl⟩

-- The quotient by the first projection kernel is canonical and equivariant.
-- Identifying the kernel with the maximal-ideal multiple is a separate step.
theorem first_stalk_quotient
    (hs : ∀ n, Function.Surjective (stalkTransition U K Ω ξ R S r n)) :
    let p := limitProjection U K Ω ξ R S r 0
    ∃ e : (↥(stalkLimit U K Ω ξ R S r) ⧸ p.ker) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, e (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, e (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (e (Submodule.Quotient.mk x)) := by
  let p := limitProjection U K Ω ξ R S r 0
  have hp := first_stalk_surjective U K Ω ξ R S r hs
  refine ⟨p.quotKerEquivOfSurjective hp,fun x => ?_,?_⟩
  · rfl
  · intro σ x
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl

end
end PaperIII.SectionStalkTower

namespace PaperIII.Triple61
open ManuscriptFields Manuscript15IntegralTriple LemmaMonodromy

theorem labelled_triple_order (N m : ℕ) [NeZero N] (hN : 3 ≤ N) (hm : m.Coprime N) :
    let f := (ActualCyclotomicLabels.labelledEmbedding N m hm).toRingHom
    let t := root N ^ m + (root N)⁻¹ ^ m
    ArchiveAdmissible.AdmissibleTriple (ArchiveAdmissible.standardTriple (realTrace N m)) ∧
    (U0 : Matrix (Fin 2) (Fin 2) (real N)).map f = U0 ∧
    (U1 (realTrace N 1)).map f = U1 t ∧
    (Uinf (realTrace N 1)).map f = Uinf t ∧
    orderOf ((Uinf (realTrace N 1)).map f) = N := by
  let f := (ActualCyclotomicLabels.labelledEmbedding N m hm).toRingHom
  obtain ⟨h0,h1,hi⟩ := PriorityAdmissible.labelled_triple_comparison
    f (realTrace N 1) (root N ^ m + (root N)⁻¹ ^ m) (real_trace_embedding N m hm)
  refine ⟨real_trace_admissible N m hN hm,h0,h1,hi,?_⟩
  rw [hi]
  exact PriorityAdmissible.exact_infinity_order hN (root_primitive N) hm

end PaperIII.Triple61

-- Replay the definitional arithmetic specialization and generic residue comparison.
-- Use explicit dependent product modules for both residue actions.
namespace PaperIII.SectionStalkTower
open CategoryTheory AlgebraicGeometry EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

-- Lemma 6.3: finite-level division, unique after transition, supplies
-- compatible divisions in the actual inverse stalk limit. The two
-- finite-level division hypotheses must come from the lisse adic system.
theorem first_stalk_kernel_uniformizer
    (π : R)
    (hkill : ∀ x : Fiber U K Ω ξ R S 0, π • x = 0)
    (hdiv : ∀ x : stalkLimit U K Ω ξ R S r,
      limitProjection U K Ω ξ R S r 0 x = 0 →
      ∀ n, ∃ a : Fiber U K Ω ξ R S (n+1), π • a = x.1 (n+1))
    (hunique : ∀ n (a b : Fiber U K Ω ξ R S (n+1)),
      π • a = π • b →
      stalkTransition U K Ω ξ R S r n a = stalkTransition U K Ω ξ R S r n b) :
    (limitProjection U K Ω ξ R S r 0).ker =
      LinearMap.range (π • (LinearMap.id :
        stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r)) := by
  classical
  apply le_antisymm
  · intro x hx
    have hx0 : limitProjection U K Ω ξ R S r 0 x = 0 := hx
    let a (n : ℕ) : Fiber U K Ω ξ R S (n+1) := Classical.choose (hdiv x hx0 n)
    have ha (n : ℕ) : π • a n = x.1 (n+1) :=
      Classical.choose_spec (hdiv x hx0 n)
    have hcompat (n : ℕ) :
        stalkTransition U K Ω ξ R S r n
          (stalkTransition U K Ω ξ R S r (n+1) (a (n+1))) =
        stalkTransition U K Ω ξ R S r n (a n) := by
      apply hunique n
      rw [← map_smul, ha (n+1), x.2 (n+1), ha n]
    let y : stalkLimit U K Ω ξ R S r :=
      ⟨fun n => stalkTransition U K Ω ξ R S r n (a n), hcompat⟩
    refine ⟨y,?_⟩
    change π • y = x
    apply Subtype.ext
    funext n
    change π • stalkTransition U K Ω ξ R S r n (a n) = x.1 n
    rw [← map_smul,ha n,x.2 n]
  · intro x hx
    obtain ⟨y,rfl⟩ := hx
    change limitProjection U K Ω ξ R S r 0 (π • y) = 0
    rw [map_smul]
    exact hkill _

end
end PaperIII.SectionStalkTower


namespace PaperIII.SectionStalkTower
open CategoryTheory AlgebraicGeometry EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

-- The actual stalk tower is compared with quotients of one torsion-free
-- integral module. Derive finite-level division from the quotient kernels,
-- rather than taking adic division and its uniqueness as separate inputs.
-- Constructing these compatible presentations from the lisse sheaf remains open.
theorem first_stalk_kernel_of_quotient_presentations
    {M : Type (u+1)} [AddCommGroup M] [Module R M]
    (π : R) (hinj : Function.Injective (fun m : M => π • m))
    (f : ∀ n, M →ₗ[R] Fiber U K Ω ξ R S n)
    (hsur : ∀ n, Function.Surjective (f n))
    (hc : ∀ n m, stalkTransition U K Ω ξ R S r n (f (n+1) m) = f n m)
    (hk : ∀ n m, f n m = 0 ↔ ∃ y : M, m = π^(n+1) • y) :
    (limitProjection U K Ω ξ R S r 0).ker =
      LinearMap.range (π • (LinearMap.id :
        stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r)) := by
  apply first_stalk_kernel_uniformizer U K Ω ξ R S r π
  · intro x
    obtain ⟨m,rfl⟩ := hsur 0 x
    rw [← map_smul]
    exact (hk 0 (π • m)).2 ⟨m, by simp⟩
  · intro x hx n
    have hzero : ∀ j (m : M), f j m = x.1 j → f 0 m = 0 := by
      intro j
      induction j with
      | zero =>
        intro m hm
        rw [hm]
        exact hx
      | succ j ih =>
        intro m hm
        apply ih m
        rw [← hc j m, hm, x.2 j]
    obtain ⟨m,hm⟩ := hsur (n+1) (x.1 (n+1))
    obtain ⟨y,hy⟩ := (hk 0 m).1 (hzero (n+1) m hm)
    refine ⟨f (n+1) y, ?_⟩
    rw [← map_smul, ← hm]
    congr 1
    simpa using hy.symm
  · intro n a b hab
    obtain ⟨m,hm⟩ := hsur (n+1) (a-b)
    have hz : f (n+1) (π • m) = 0 := by
      rw [map_smul, hm, smul_sub, hab, sub_self]
    obtain ⟨y,hy⟩ := (hk (n+1) (π • m)).1 hz
    have hmy : m = π^(n+1) • y := by
      apply hinj
      change π • m = π • (π^(n+1) • y)
      rw [← mul_smul, ← pow_succ']
      exact hy
    have h0 : f n m = 0 := (hk n m).2 ⟨y,hmy⟩
    have he := hc n m
    rw [hm, map_sub, h0] at he
    exact sub_eq_zero.mp he

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory AlgebraicGeometry EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

-- Lemma 6.3: compare the actual residual stalk with reduction of the
-- inverse limit, including the Galois action. The compatible presentations
-- still have to be constructed from the given lisse adic sheaf.
theorem first_stalk_uniformizer_quotient
    {M : Type (u+1)} [AddCommGroup M] [Module R M]
    (π : R) (hinj : Function.Injective (fun m : M => π • m))
    (f : ∀ n, M →ₗ[R] Fiber U K Ω ξ R S n)
    (hsur : ∀ n, Function.Surjective (f n))
    (hc : ∀ n m, stalkTransition U K Ω ξ R S r n (f (n+1) m) = f n m)
    (hk : ∀ n m, f n m = 0 ↔ ∃ y : M, m = π^(n+1) • y) :
    let p := limitProjection U K Ω ξ R S r 0
    let Q := LinearMap.range (π • (LinearMap.id :
      stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r))
    ∃ e : (↥(stalkLimit U K Ω ξ R S r) ⧸ Q) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, e (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, e (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (e (Submodule.Quotient.mk x)) := by
  have hs : ∀ n, Function.Surjective (stalkTransition U K Ω ξ R S r n) := by
    intro n x
    obtain ⟨m,hm⟩ := hsur n x
    exact ⟨f (n+1) m, (hc n m).trans hm⟩
  have hker := first_stalk_kernel_of_quotient_presentations U K Ω ξ R S r π hinj f hsur hc hk
  dsimp only
  rw [← hker]
  exact first_stalk_quotient U K Ω ξ R S r hs

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory AlgebraicGeometry EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

-- Lemma 6.3: the local free presentations need not be chosen compatibly.
-- The transition kernels are the canonical adic kernels. Derive the
-- equivariant residual comparison using only levelwise presentations.
-- Establishing these hypotheses on the given sheaf is still required.
theorem first_stalk_quotient_of_levelwise_presentations
    {M : Type (u+1)} [AddCommGroup M] [Module R M]
    (π : R) (hinj : Function.Injective (fun m : M => π • m))
    (f : ∀ n, M →ₗ[R] Fiber U K Ω ξ R S n)
    (hsur : ∀ n, Function.Surjective (f n))
    (hk : ∀ n m, f n m = 0 ↔ ∃ y : M, m = π^(n+1) • y)
    (hs : ∀ n, Function.Surjective (stalkTransition U K Ω ξ R S r n))
    (hrker : ∀ n (x : Fiber U K Ω ξ R S (n+1)),
      stalkTransition U K Ω ξ R S r n x = 0 ↔
        ∃ y : Fiber U K Ω ξ R S (n+1), x = π^(n+1) • y) :
    let p := limitProjection U K Ω ξ R S r 0
    let Q := LinearMap.range (π • (LinearMap.id :
      stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r))
    ∃ e : (↥(stalkLimit U K Ω ξ R S r) ⧸ Q) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, e (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, e (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (e (Submodule.Quotient.mk x)) := by
  have hker := show (limitProjection U K Ω ξ R S r 0).ker =
      LinearMap.range (π • (LinearMap.id :
        stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r)) from by
    apply first_stalk_kernel_uniformizer U K Ω ξ R S r π
    · intro x
      obtain ⟨m,rfl⟩ := hsur 0 x
      rw [← map_smul]
      exact (hk 0 (π • m)).2 ⟨m, by simp⟩
    · intro x hx n
      have hdiv : ∀ j, ∃ a : Fiber U K Ω ξ R S j, π • a = x.1 j := by
        intro j
        induction j with
        | zero =>
          change x.1 0 = 0 at hx
          exact ⟨0, by simpa using hx.symm⟩
        | succ j ih =>
          obtain ⟨a,ha⟩ := ih
          obtain ⟨b,hb⟩ := hs j a
          have hz : stalkTransition U K Ω ξ R S r j (x.1 (j+1) - π • b) = 0 := by
            rw [map_sub,map_smul,x.2 j,hb,ha,sub_self]
          obtain ⟨c,hc⟩ := (hrker j _).1 hz
          refine ⟨b + π^j • c, ?_⟩
          rw [smul_add, ← mul_smul, ← pow_succ', ← hc]
          abel
      exact hdiv (n+1)
    · intro n a b hab
      obtain ⟨m,hm⟩ := hsur (n+1) (a-b)
      have hz : f (n+1) (π • m) = 0 := by
        rw [map_smul,hm,smul_sub,hab,sub_self]
      obtain ⟨y,hy⟩ := (hk (n+1) (π • m)).1 hz
      have hmy : m = π^(n+1) • y := by
        apply hinj
        change π • m = π • (π^(n+1) • y)
        rw [← mul_smul, ← pow_succ']
        exact hy
      have he : a-b = π^(n+1) • f (n+1) y := by
        rw [← hm,hmy,map_smul]
      have h0 := (hrker n (a-b)).2 ⟨f (n+1) y,he⟩
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
  dsimp only
  rw [← hker]
  exact first_stalk_quotient U K Ω ξ R S r hs

end
end PaperIII.SectionStalkTower

namespace PaperIII.Triple61
open LemmaMonodromy

-- The two local eigenvectors at infinity rule out common fixed vectors.
-- No irreducibility hypothesis or independent trace input is required.
theorem normal_form_of_infinity_eigenbasis {K : Type*} [Field K]
    {N m : ℕ} (hN : 3 ≤ N) (hm : m.Coprime N) {z : K} (hz : IsPrimitiveRoot z N)
    (A B C : Module.End K (Fin 2 → K))
    (hA : (A-1)^2 = 0) (hB : (B-1)^2 = 0) (hBne : B ≠ 1)
    (hprod : A*B*C = 1) (b : Module.Basis (Fin 2) K (Fin 2 → K))
    (h0 : C (b 0) = z^m • b 0) (h1 : C (b 1) = z⁻¹^m • b 1) :
    ∃ e : Module.Basis (Fin 2) K (Fin 2 → K),
      LinearMap.toMatrix e e A = U0 ∧
      LinearMap.toMatrix e e B = U1 (z^m + z⁻¹^m) ∧
      LinearMap.toMatrix e e C = Uinf (z^m + z⁻¹^m) := by
  have ht : LinearMap.trace K (Fin 2 → K) C = z^m + z⁻¹^m := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply, h0, h1]
  have hp : ∀ x, (A*B) (C x) = x := by
    intro x
    change (A*B*C) x = x
    exact congrArg (fun f : Module.End K (Fin 2 → K) => f x) hprod
  have hinj : Function.Injective (A*B) :=
    LinearMap.injective_iff_surjective.mpr (fun x => ⟨C x, hp x⟩)
  refine Manuscript15LocalRigidity.local_triple_normal_form A B C hA hB hBne ?_ hprod _ ht
  intro v ha hb
  have hc : C v = v := hinj ((hp v).trans (by rw [Module.End.mul_apply, hb, ha]))
  have hn : z^m ≠ 1 := by
    intro h
    have he := (hz.pow_of_coprime m hm).eq_orderOf
    rw [h, orderOf_one] at he
    omega
  have hi : z⁻¹^m ≠ 1 := by
    rw [inv_pow]
    intro h
    apply hn
    simpa only [inv_inv, inv_one] using congrArg (fun a : K => a⁻¹) h
  have hv : b.repr v 0 • b 0 + b.repr v 1 • b 1 = v := by
    simpa only [Fin.sum_univ_two] using b.sum_repr v
  have he := congrArg C hv
  rw [map_add, map_smul, map_smul, h0, h1, hc] at he
  have hx : b.repr v 0 * z^m = b.repr v 0 := by
    simpa [Finsupp.single_apply] using congrArg (fun w => b.repr w 0) he
  have hy : b.repr v 1 * z⁻¹^m = b.repr v 1 := by
    simpa [Finsupp.single_apply] using congrArg (fun w => b.repr w 1) he
  have zero_of_mul (x y : K) (h : x*y = x) (hne : y ≠ 1) : x = 0 :=
    (mul_eq_zero.mp (show x*(y-1) = 0 by rw [mul_sub, h, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr hne)
  rw [zero_of_mul _ _ hx hn, zero_of_mul _ _ hy hi, zero_smul, zero_smul, add_zero] at hv
  exact hv.symm

end PaperIII.Triple61

namespace PaperIII.Triple61
open LemmaMonodromy Matrix

-- Levelt companion for X² - tX + 1 and its inverse.
def companion61 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0,-1;1,t]

def inverse61 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![t,1;-1,0]

-- In the order 0,1,∞ the middle loop is A (A⁻¹ B) A⁻¹.
-- The same integral P intertwines all three operators.
theorem levelt_conjugacy {R : Type*} [CommRing R] (t : R) :
    let A := companion61 t
    let B := companion61 (2 : R)
    let D := inverse61 t
    let E := inverse61 (2 : R)
    let P : Matrix (Fin 2) (Fin 2) R := !![1,0;-1,1]
    P.det = 1 ∧ A*D = 1 ∧ D*A = 1 ∧ B*E = 1 ∧ E*B = 1 ∧
    A*(D*B)*D = B*D ∧ E*P = P*U0 ∧
    (B*D)*P = P*U1 t ∧ A*P = P*Uinf t := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Matrix.det_fin_two_of]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [companion61,inverse61,U0,U1,Uinf,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.one_apply] <;> ring

theorem labelled_levelt {N m : ℕ} [NeZero N] (hN : 3 ≤ N) (hm : m.Coprime N) :
    let f := (ActualCyclotomicLabels.labelledEmbedding N m hm).toRingHom
    let t := ManuscriptFields.root N ^ m + (ManuscriptFields.root N)⁻¹ ^ m
    let r := Manuscript15IntegralTriple.realTrace N 1
    let P : Matrix (Fin 2) (Fin 2) (ManuscriptFields.full N) := !![1,0;-1,1]
    P.det = 1 ∧
    inverse61 2 * P = P * (U0 : Matrix (Fin 2) (Fin 2) (ManuscriptFields.real N)).map f ∧
    companion61 2 * inverse61 t * P = P * (U1 r).map f ∧
    companion61 t * P = P * (Uinf r).map f ∧
    orderOf ((Uinf r).map f) = N := by
  dsimp only
  obtain ⟨_,h0,h1,hi,ho⟩ := labelled_triple_order N m hN hm
  obtain ⟨hp,_,_,_,_,_,e0,e1,ei⟩ :=
    levelt_conjugacy (ManuscriptFields.root N ^ m + (ManuscriptFields.root N)⁻¹ ^ m)
  refine ⟨hp,?_,?_,?_,ho⟩
  · rw [h0]; exact e0
  · rw [h1]; exact e1
  · rw [hi]; exact ei

end PaperIII.Triple61

namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
local instance (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
local notation "F" => stalk U Ω R (sectionGeometricPoint U K Ω ξ)
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

/-- Derive the canonical adic transition kernel on the actual geometric
stalk from a sheaf-level cokernel presentation. The presentation and
scalar action must still be identified for the given lisse adic sheaf. -/
theorem transition_kernel_of_sheaf_cokernel
    (π : R) (n : ℕ) (μ : S (n+1) ⟶ S (n+1))
    (i : S n ≅ cokernel μ) (hi : r n ≫ i.hom = cokernel.π μ)
    (hμ : ∀ x : Fiber U K Ω ξ R S (n+1),
      ((F).map μ).hom x = π^(n+1) • x) :
    Function.Surjective (stalkTransition U K Ω ξ R S r n) ∧
    ∀ x : Fiber U K Ω ξ R S (n+1),
      stalkTransition U K Ω ξ R S r n x = 0 ↔
        ∃ y : Fiber U K Ω ξ R S (n+1), x = π^(n+1) • y := by
  let j := (F).mapIso i
  let k := stalkReduction U Ω R (sectionGeometricPoint U K Ω ξ) μ
  let l := ModuleCat.cokernelIsoRangeQuotient ((F).map μ)
  let e := j ≪≫ k ≪≫ l
  have he : (F).map (r n) ≫ e.hom =
      ModuleCat.ofHom (((F).map μ).hom.range.mkQ) := by
    change (F).map (r n) ≫ ((F).map i.hom ≫ (k.hom ≫ l.hom)) = _
    rw [← Category.assoc, ← (F).map_comp, hi, ← Category.assoc]
    change (F).map (cokernel.π μ) ≫ k.hom ≫ l.hom = _
    have hπ : (F).map (cokernel.π μ) ≫ k.hom =
        cokernel.π ((F).map μ) :=
      stalkReduction_quotient U Ω R (sectionGeometricPoint U K Ω ξ) μ
    rw [← Category.assoc, hπ]
    change cokernel.π ((F).map μ) ≫
      (ModuleCat.cokernelIsoRangeQuotient ((F).map μ)).hom = _
    rw [ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  have hq (x : Fiber U K Ω ξ R S (n+1)) :
      e.hom.hom (stalkTransition U K Ω ξ R S r n x) =
        Submodule.Quotient.mk x :=
    congrArg (fun f => f.hom x) he
  have hinj : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).1 inferInstance
  constructor
  · intro y
    obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective (((F).map μ).hom.range)
      (e.hom.hom y)
    exact ⟨x, hinj ((hq x).trans hx)⟩
  · intro x
    have hz : stalkTransition U K Ω ξ R S r n x = 0 ↔
        (Submodule.Quotient.mk x : _ ⧸ ((F).map μ).hom.range) = 0 := by
      constructor
      · intro h
        rw [← hq x,h,map_zero]
      · intro h
        apply hinj
        rw [hq x,h,map_zero]
    rw [hz, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, (hy.symm.trans (hμ y))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(hμ y).trans hy.symm⟩

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
local instance (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
local notation "F" => stalk U Ω R (sectionGeometricPoint U K Ω ξ)
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

/-- For an actual geometric stalk tower with canonical adic cokernels,
derive compatible divisions by induction using the transition kernels,
without assuming a simultaneous presentation by a common free module.
The finite-level annihilator and the sheaf-level adic presentations
still require identification from the given lisse system. -/
theorem first_stalk_quotient_of_adic_cokernels
    (π : R)
    (μ : ∀ n, S (n+1) ⟶ S (n+1))
    (i : ∀ n, S n ≅ cokernel (μ n))
    (hi : ∀ n, r n ≫ (i n).hom = cokernel.π (μ n))
    (hμ : ∀ n (x : Fiber U K Ω ξ R S (n+1)),
      ((F).map (μ n)).hom x = π^(n+1) • x)
    (hkill : ∀ x : Fiber U K Ω ξ R S 0, π • x = 0)
    (hann : ∀ n (x : Fiber U K Ω ξ R S (n+1)), π • x = 0 →
      ∃ y : Fiber U K Ω ξ R S (n+1), x = π^(n+1) • y) :
    let p := limitProjection U K Ω ξ R S r 0
    let Q := LinearMap.range (π • (LinearMap.id :
      stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r))
    ∃ e : (↥(stalkLimit U K Ω ξ R S r) ⧸ Q) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, e (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, e (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (e (Submodule.Quotient.mk x)) := by
  have h (n : ℕ) := transition_kernel_of_sheaf_cokernel U K Ω ξ R S r
    π n (μ n) (i n) (hi n) (hμ n)
  have hker := first_stalk_kernel_uniformizer U K Ω ξ R S r π hkill
    (by
      intro x hx n
      induction n with
      | zero =>
        have hz : stalkTransition U K Ω ξ R S r 0 (x.1 1) = 0 :=
          (x.2 0).trans hx
        obtain ⟨y,hy⟩ := ((h 0).2 _).1 hz
        exact ⟨y, by simpa using hy.symm⟩
      | succ n ih =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := (h (n+1)).1 a
        have hz : stalkTransition U K Ω ξ R S r (n+1)
            (x.1 (n+2) - π • b) = 0 := by
          rw [map_sub, x.2 (n+1), map_smul, hb, ha, sub_self]
        obtain ⟨y,hy⟩ := ((h (n+1)).2 _).1 hz
        refine ⟨b + π^(n+1) • y, ?_⟩
        rw [smul_add, ← mul_smul, ← pow_succ', ← hy]
        abel)
    (by
      intro n a b hab
      have hz : π • (a-b) = 0 := by rw [smul_sub, hab, sub_self]
      obtain ⟨y,hy⟩ := hann n (a-b) hz
      have he := ((h n).2 (a-b)).2 ⟨y,hy⟩
      rw [map_sub] at he
      exact sub_eq_zero.mp he)
  dsimp only
  rw [← hker]
  exact first_stalk_quotient U K Ω ξ R S r (fun n => (h n).1)

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
local notation "F" => stalk U Ω R (sectionGeometricPoint U K Ω ξ)

/-- Scalar multiplication on an actual module-valued sheaf induces the
same scalar multiplication on its geometric stalk. Prove this on the
canonical germs using the defining colimit, not a stalk-level assumption. -/
theorem stalk_map_scalar_of_sectionwise
    (T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (μ : T ⟶ T) (a : R)
    (hμ : ∀ X (z : ↥(((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).obj T).obj X)),
      (((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).map μ).app X).hom z = a • z) :
    ∀ v : ↥((F).obj T), ((F).map μ).hom v = a • v := by
  let Φ := point U Ω (sectionGeometricPoint U K Ω ξ)
  let P := (sheafToPresheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)).obj T
  let g := (sheafToPresheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)).map μ
  change ∀ v : ↥(Φ.presheafFiber.obj P), (Φ.presheafFiber.map g).hom v = a • v
  have he : Φ.presheafFiber.map g =
      ModuleCat.ofHom (a • (LinearMap.id : ↥(Φ.presheafFiber.obj P) →ₗ[R]
        ↥(Φ.presheafFiber.obj P))) := by
    apply Φ.presheafFiber_hom_ext
    intro X x
    rw [Φ.toPresheafFiber_naturality]
    apply ConcreteCategory.hom_ext
    intro z
    change (Φ.toPresheafFiber X x P).hom ((g.app (Opposite.op X)).hom z) =
      a • (Φ.toPresheafFiber X x P).hom z
    have hz : (g.app (Opposite.op X)).hom z = a • z := hμ _ z
    rw [hz, map_smul]
  intro v
  exact congrArg (fun f => f.hom v) he

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
local instance (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

/-- Derive the annihilator and scalar compatibility requirements from
independent torsion-free presentations of each geometric stalk and the
sectionwise scalar formula. No compatibility of the presentation
modules or separately assumed transition kernels is needed. The actual
lisse sheaf must still supply these presentations and canonical cokernels. -/
theorem first_stalk_quotient_of_sectionwise_adic_presentations
    (π : R)
    {M : ℕ → Type (u+1)} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    (hinj : ∀ n, Function.Injective (fun m : M n => π • m))
    (f : ∀ n, M n →ₗ[R] Fiber U K Ω ξ R S n)
    (hsur : ∀ n, Function.Surjective (f n))
    (hk : ∀ n m, f n m = 0 ↔ ∃ y : M n, m = π^(n+1) • y)
    (μ : ∀ n, S (n+1) ⟶ S (n+1))
    (i : ∀ n, S n ≅ cokernel (μ n))
    (hi : ∀ n, r n ≫ (i n).hom = cokernel.π (μ n))
    (hμ : ∀ n X (z : ↥(((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).obj (S (n+1))).obj X)),
      (((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).map (μ n)).app X).hom z = π^(n+1) • z) :
    let p := limitProjection U K Ω ξ R S r 0
    let Q := LinearMap.range (π • (LinearMap.id :
      stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r))
    ∃ e : (↥(stalkLimit U K Ω ξ R S r) ⧸ Q) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, e (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, e (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (e (Submodule.Quotient.mk x)) := by
  apply first_stalk_quotient_of_adic_cokernels U K Ω ξ R S r π μ i hi
  · intro n x
    exact stalk_map_scalar_of_sectionwise U K Ω ξ R (S (n+1)) (μ n)
      (π^(n+1)) (hμ n) x
  · intro x
    obtain ⟨m,rfl⟩ := hsur 0 x
    rw [← map_smul]
    exact (hk 0 (π • m)).2 ⟨m, by simp⟩
  · intro n x hx
    obtain ⟨m,hm⟩ := hsur (n+1) x
    have hz : f (n+1) (π • m) = 0 := by
      rw [map_smul,hm,hx]
    obtain ⟨y,hy⟩ := (hk (n+1) (π • m)).1 hz
    have hmy : m = π^(n+1) • y := by
      apply hinj (n+1)
      change π • m = π • (π^(n+1) • y)
      rw [← mul_smul, ← pow_succ']
      exact hy
    refine ⟨f (n+1) y,?_⟩
    rw [← hm,hmy,map_smul]

end
end PaperIII.SectionStalkTower

namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stalkModuleLimits stalkModuleColimits bigSiteSheafify
local instance (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

/-- Use independent bases over the actual truncated coefficient rings.
Construct the integral free presentations and their exact kernels by
coordinatewise reduction, instead of assuming them as separate inputs.
The geometric lisse system must still supply its stalk bases and
canonical sheaf cokernels; this is not a manuscript certificate. -/
theorem first_stalk_quotient_of_free_truncated_stalks
    (π : R) (hπ : Function.Injective (fun x : R => π * x))
    (d : ℕ → ℕ)
    (e : ∀ n, (Fin (d n) → R ⧸ Ideal.span ({π^(n+1)} : Set R)) ≃ₗ[R]
      Fiber U K Ω ξ R S n)
    (μ : ∀ n, S (n+1) ⟶ S (n+1))
    (i : ∀ n, S n ≅ cokernel (μ n))
    (hi : ∀ n, r n ≫ (i n).hom = cokernel.π (μ n))
    (hμ : ∀ n X (z : ↥(((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).obj (S (n+1))).obj X)),
      (((sheafToPresheaf (Scheme.etaleTopology.over U)
        (ModuleCat.{u+1} R)).map (μ n)).app X).hom z = π^(n+1) • z) :
    let p := limitProjection U K Ω ξ R S r 0
    let Q := LinearMap.range (π • (LinearMap.id :
      stalkLimit U K Ω ξ R S r →ₗ[R] stalkLimit U K Ω ξ R S r))
    ∃ E : (↥(stalkLimit U K Ω ξ R S r) ⧸ Q) ≃ₗ[R] Fiber U K Ω ξ R S 0,
      (∀ x, E (Submodule.Quotient.mk x) = p x) ∧
      ∀ σ x, E (Submodule.Quotient.mk (limitRepresentation U K Ω ξ R S r σ x)) =
        sectionStalkRepresentation U K Ω ξ R (S 0) σ (E (Submodule.Quotient.mk x)) := by
  classical
  let I (n : ℕ) : Ideal R := Ideal.span ({π^(n+1)} : Set R)
  let q (n : ℕ) : (Fin (d n) → R) →ₗ[R] (Fin (d n) → R ⧸ I n) :=
    { toFun := fun x j => (I n).mkQ (x j)
      map_add' := by
        intro x y
        funext j
        exact map_add (I n).mkQ (x j) (y j)
      map_smul' := by
        intro a x
        funext j
        exact map_smul (I n).mkQ a (x j) }
  let f (n : ℕ) : (Fin (d n) → R) →ₗ[R] Fiber U K Ω ξ R S n :=
    (e n).toLinearMap.comp (q n)
  have hs (n : ℕ) : Function.Surjective (q n) := by
    intro z
    have hz : ∀ j, ∃ x : R, (I n).mkQ x = z j := by
      intro j
      exact Submodule.Quotient.mk_surjective (I n) (z j)
    choose x hx using hz
    exact ⟨x, funext hx⟩
  have hf (n : ℕ) : Function.Surjective (f n) :=
    (e n).surjective.comp (hs n)
  have hk (n : ℕ) (x : Fin (d n) → R) :
      f n x = 0 ↔ ∃ y : Fin (d n) → R, x = π^(n+1) • y := by
    have hz : f n x = 0 ↔ q n x = 0 := by
      change e n (q n x) = 0 ↔ q n x = 0
      rw [← (e n).map_zero]
      exact (e n).injective.eq_iff
    rw [hz]
    constructor
    · intro h
      have hm : ∀ j, ∃ a : R, a * π^(n+1) = x j := by
        intro j
        have hj := congrFun h j
        change (Submodule.Quotient.mk (x j) : R ⧸ I n) = 0 at hj
        rw [Submodule.Quotient.mk_eq_zero] at hj
        exact Ideal.mem_span_singleton'.mp hj
      choose y hy using hm
      refine ⟨y, ?_⟩
      funext j
      change x j = π^(n+1) * y j
      rw [mul_comm]
      exact (hy j).symm
    · rintro ⟨y,rfl⟩
      funext j
      change (Submodule.Quotient.mk (π^(n+1) * y j) : R ⧸ I n) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton'.mpr ⟨y j,mul_comm _ _⟩
  apply first_stalk_quotient_of_sectionwise_adic_presentations U K Ω ξ R S r
    π (M := fun n => Fin (d n) → R) (fun n => ?_) f hf hk μ i hi hμ
  intro x y h
  funext j
  apply hπ
  exact congrFun h j

end
end PaperIII.SectionStalkTower
