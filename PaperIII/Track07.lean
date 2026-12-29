import PaperIII.RevisedInertFibreCount
import PaperIII.Track06
import PaperIII.Track05
import PaperIII.EulerOpenPointRealization
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.SetTheory.Cardinal.Finite

-- Trace formulas | 1.1, 5.1
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Inert51
open RevisedInertFibreCount

-- Sum over the norm fibre only after projecting to the deck character.
theorem inert_projected_sum {F L : Type*} [Field F] [Fintype F] [Field L]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hn : (N : F) ≠ 0) (hl : (N : L) ≠ 0)
    (D S : Finset F) (R : F → F) (w : F → L)
    (ha : ∀ x ∈ D, R x ≠ 0) (hs : ∀ x ∈ D, R x ^ (m*d) ∈ S) :
    -((N : L)⁻¹ * ∑ x ∈ D, ∑ z ∈ S, w z * (inertCount N Q (R x ^ m) z : L)) =
      -(∑ x ∈ D, w (R x ^ (m*d))) := by
  rw [Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x hx
  have h : (R x ^ m)^d ∈ S := by rw [← pow_mul]; exact hs x hx
  rw [inert_weighted_fibre N Q d _ hn (pow_ne_zero m (ha x hx)) hQ S h w,
    ← pow_mul, mul_comm (w _), inv_mul_cancel_left₀ hl]

-- A signed trace and its square give different sequences at inert places.
theorem inert_power_step {L : Type*} [Field L] (a b T Q : L)
    (ht : a+b = T) (hd : a*b = Q) (r : ℕ) :
    a^(2*(r+2)) + b^(2*(r+2)) =
      (T^2-2*Q)*(a^(2*(r+1)) + b^(2*(r+1))) -
      Q^2*(a^(2*r) + b^(2*r)) := by
  rw [← ht,← hd, Nat.mul_add 2 r 2, Nat.mul_add 2 r 1]
  simp only [pow_add]
  ring


/-- Actual two-coordinate fixed-point equations on the normalized Euler
chart, in the convention Frobenius = deck(z) after inversion.
The horizontal coordinate lies in the norm fibre; the vertical
coordinate then determines the unique deck value. The geometric
Lefschetz sign and descent comparison are not part of this statement. -/
theorem inert_normalized_fixed_iff {F : Type*} [Field F] [Fintype F]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hN : N ≠ 0)
    (t x Y z : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h₁ : 1-x ≠ 0) (h₂ : 1-t*x ≠ 0)
    (hY : Y^N = (GPRVInversionChart.eulerRatio t x)^m) :
    (x^Q = (t*x)⁻¹ ∧ Y^Q = z*Y⁻¹) ↔
      (x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d)) := by
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h₂) h₁
  have hy : Y ≠ 0 := by
    intro h
    rw [h,zero_pow hN] at hY
    exact (pow_ne_zero m hr) hY.symm
  have hv : Y^(Q+1) = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    rw [hQ,pow_mul,hY,← pow_mul]
  constructor
  · rintro ⟨hxq,hyq⟩
    constructor
    · rw [pow_succ,hxq,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · calc
        z = Y^Q * Y := by rw [hyq,mul_assoc,inv_mul_cancel₀ hy,mul_one]
        _ = _ := by rw [← pow_succ,hv]
  · rintro ⟨hnorm,rfl⟩
    constructor
    · exact norm_fibre_frobenius Q t x ht hnorm
    · apply mul_right_cancel₀ hy
      rw [← pow_succ,hv,mul_assoc,inv_mul_cancel₀ hy,mul_one]


open EulerTwistedFibreCount

/-- Count the simultaneous horizontal and vertical twisted Frobenius
equations on the actual geometric Kummer fibre above a base-field
point of the normalized Euler chart. Vertical roots are taken in the
algebraic closure, not only among the rational points of the fibre. -/
noncomputable def normalizedInertFixedCount {F : Type*} [Field F] [Fintype F]
    (N Q m : ℕ) (t x z : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y : Fibre N ((GPRVInversionChart.eulerRatio t x)^m) =>
    x^Q = (t*x)⁻¹ ∧
      (y : AlgebraicClosure F)^Q =
        algebraMap F (AlgebraicClosure F) z * (y : AlgebraicClosure F)⁻¹)).card

/-- Exact fixed-point count on a geometric vertical fibre of the
branch-free normalized Euler model. No Lefschetz or descent
hypothesis is being asserted here. -/
theorem normalized_inert_geometric_fibre_count {F : Type*} [Field F] [Fintype F]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hn : (N : F) ≠ 0)
    (t x z : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h₁ : 1-x ≠ 0) (h₂ : 1-t*x ≠ 0) :
    normalizedInertFixedCount N Q m t x z =
      @ite ℕ (x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d))
        (Classical.propDecidable _) N 0 := by
  classical
  have hn0 : N ≠ 0 := fun hz => hn (by simp [hz])
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h₂) h₁
  have ha : (GPRVInversionChart.eulerRatio t x)^m ≠ 0 := pow_ne_zero m hr
  have hhor : x^Q = (t*x)⁻¹ ↔ x^(Q+1) = t⁻¹ := by
    constructor
    · intro h
      rw [pow_succ,h,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · exact norm_fibre_frobenius Q t x ht
  have hvert (y : Fibre N ((GPRVInversionChart.eulerRatio t x)^m)) :
      (y : AlgebraicClosure F)^Q =
          algebraMap F (AlgebraicClosure F) z * (y : AlgebraicClosure F)⁻¹ ↔
        z = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    have hy := fibre_nonzero N _ hn0 ha y
    rw [pow_mul (GPRVInversionChart.eulerRatio t x) m d,
      ← inert_fibre_fixed_iff N Q d _ z hQ y]
    constructor
    · intro he
      rw [pow_succ,he,mul_assoc,inv_mul_cancel₀ hy,mul_one]
    · intro he
      apply mul_right_cancel₀ hy
      rw [← pow_succ,he,mul_assoc,inv_mul_cancel₀ hy,mul_one]
  unfold normalizedInertFixedCount
  simp_rw [hhor,hvert]
  by_cases h : x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d)
  · simp [h,fibre_card N _ hn ha]
  · simp [h]


/-- At a genuine prime-power Frobenius, every horizontal norm-fibre
point is fixed by the square of Frobenius, avoids the branch locus,
and has a uniquely determined deck value in the N-th roots of unity.
The count of the horizontal norm fibre and Lefschetz remain separate. -/
theorem inert_norm_fibre_arithmetic {F : Type*} [Field F] [Fintype F]
    (p r N d m : ℕ) [ExpChar F p]
    (hQ : p^r+1 = N*d) (t x : F)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (htQ : t^(p^r) = t)
    (hx : x^(p^r+1) = t⁻¹) :
    x ≠ 0 ∧ 1-x ≠ 0 ∧ 1-t*x ≠ 0 ∧
    x^((p^r)*(p^r)) = x ∧
    ((GPRVInversionChart.eulerRatio t x)^(m*d))^N = 1 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : p^r+1 ≠ 0)] at hx
    exact (inv_ne_zero ht) hx.symm
  have hxQ := norm_fibre_frobenius (p^r) t x ht hx
  have h1 : 1-x ≠ 0 := by
    intro h
    have he : x = 1 := (sub_eq_zero.mp h).symm
    rw [he, one_pow] at hx
    exact ht1 (by simpa using congrArg Inv.inv hx.symm)
  have h2 : 1-t*x ≠ 0 := by
    intro h
    have he : t*x = 1 := (sub_eq_zero.mp h).symm
    have hv : x^(p^r) = 1 := by rw [hxQ, he, inv_one]
    have hp := congrArg (fun a : F => a^(p^r)) he
    change (t*x)^(p^r) = 1^(p^r) at hp
    rw [mul_pow, htQ, hv, mul_one, one_pow] at hp
    exact ht1 hp
  have hsquare : x^((p^r)*(p^r)) = x := by
    rw [pow_mul, hxQ, inv_pow, mul_pow, htQ, hxQ]
    exact congrArg Prod.fst
      (GPRVInversionChart.inversion_twice t x (1 : F) ht hx0)
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx0 h2) h1
  have hR : (GPRVInversionChart.eulerRatio t x)^(p^r) =
      (GPRVInversionChart.eulerRatio t x)⁻¹ := by
    calc
      _ = iterateFrobenius F p r (GPRVInversionChart.eulerRatio t x) :=
        (iterateFrobenius_def p r _).symm
      _ = GPRVInversionChart.eulerRatio t (x^(p^r)) := by
        simp only [GPRVInversionChart.eulerRatio, map_div₀, map_mul,
          map_sub, map_one, iterateFrobenius_def, htQ]
      _ = _ := norm_fibre_ratio_frobenius (p^r) t x ht ht1 htQ hx
  have hnorm : (GPRVInversionChart.eulerRatio t x)^(p^r+1) = 1 := by
    rw [pow_succ, hR, inv_mul_cancel₀ hr]
  refine ⟨hx0, h1, h2, hsquare, ?_⟩
  rw [← pow_mul, show m*d*N = (p^r+1)*m by rw [hQ]; ring,
    pow_mul, hnorm, one_pow]


/-- Horizontal coordinates of the inert fixed-point sum in the chosen finite
field (for the arithmetic specialization this is the quadratic residue
extension). The vertical roots are still geometric. -/
noncomputable def inertHorizontal {F : Type*} [Field F] [Fintype F]
    (Q : ℕ) (t : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun x => x^(Q+1) = t⁻¹)

/-- Actual deck coordinates, with no separate membership hypothesis on the
value selected by the vertical fixed-point equation. -/
noncomputable def inertDeck {F : Type*} [Field F] [Fintype F]
    (N : ℕ) : Finset F := by
  classical
  exact Finset.univ.filter (fun z => z^N = 1)

/-- Project the actual geometric fixed-point count onto a deck weight.
All branch and deck-membership conditions follow from the horizontal
norm equation. This is the full point-count sum over the selected finite
field, not the cohomological Lefschetz or arithmetic descent formula. -/
theorem inert_geometric_projected_sum {F L : Type*}
    [Field F] [Fintype F] [Field L]
    (p r N d m : ℕ) [ExpChar F p]
    (hQ : p^r+1 = N*d) (hn : (N : F) ≠ 0) (hl : (N : L) ≠ 0)
    (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1) (htQ : t^(p^r) = t)
    (w : F → L) :
    -((N : L)⁻¹ * ∑ x ∈ inertHorizontal (p^r) t,
      ∑ z ∈ (inertDeck N : Finset F),
        w z * (normalizedInertFixedCount N (p^r) m t x z : L)) =
      -(∑ x ∈ inertHorizontal (p^r) t,
        w ((GPRVInversionChart.eulerRatio t x)^(m*d))) := by
  classical
  rw [Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x hx
  have hxnorm : x^(p^r+1) = t⁻¹ := by
    simpa [inertHorizontal] using hx
  obtain ⟨hx0,h1,h2,_,hzroot⟩ :=
    inert_norm_fibre_arithmetic p r N d m hQ t x ht ht1 htQ hxnorm
  let v := (GPRVInversionChart.eulerRatio t x)^(m*d)
  have hv : v ∈ (inertDeck N : Finset F) := by
    simpa [inertDeck,v] using hzroot
  have hc (z : F) :
      normalizedInertFixedCount N (p^r) m t x z =
        @ite ℕ (z = v) (Classical.propDecidable _) N 0 := by
    rw [normalized_inert_geometric_fibre_count N (p^r) d m hQ hn t x z ht hx0 h1 h2]
    change (@ite ℕ (x^(p^r+1) = t⁻¹ ∧ z = v) (Classical.propDecidable _) N 0) = _
    simp [hxnorm]
  have hsum :
      (∑ z ∈ (inertDeck N : Finset F),
        w z * (normalizedInertFixedCount N (p^r) m t x z : L)) =
          w v * (N : L) := by
    rw [Finset.sum_eq_single v]
    · rw [hc v,if_pos rfl]
    · intro z _ hne
      rw [hc z,if_neg hne,Nat.cast_zero,mul_zero]
    · intro hnot
      exact (hnot hv).elim
  rw [hsum,mul_comm (w v),inv_mul_cancel_left₀ hl]


open Polynomial in
/-- The horizontal norm fibre over the quadratic finite field has exactly
q+1 points. The Kummer polynomial divides the polynomial of all elements
of the finite field, so all of its distinct geometric roots are rational
over this quadratic field. No assertion about Lefschetz is made. -/
theorem inert_horizontal_card {F : Type*} [Field F] [Fintype F]
    (q : ℕ) (hq : 1 < q) (hcard : Fintype.card F = q*q)
    (t : F) (ht : t ≠ 0) (htq : t^q = t) :
    (inertHorizontal q t).card = q+1 := by
  classical
  let f : F[X] := X^(q+1) - C t⁻¹
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) _
  have hchar : (Fintype.card F : F) = 0 := by
    first | exact Nat.cast_card_eq_zero F | exact FiniteField.cast_card_eq_zero F
  rw [hcard, Nat.cast_mul] at hchar
  have hq0 : (q : F) = 0 := (mul_eq_zero.mp hchar).elim id id
  have hn : ((q+1 : ℕ) : F) ≠ 0 := by simp [Nat.cast_add, hq0]
  have hs : f.Separable := Polynomial.separable_X_pow_sub_C _ hn (inv_ne_zero ht)
  have hpow : (t⁻¹)^(q-1) = 1 := by
    apply mul_right_cancel₀ (inv_ne_zero ht)
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), inv_pow, htq, one_mul]
  have hd : f ∣ (X : F[X])^((q+1)*(q-1)) - 1 := by
    have h := (Commute.all (X^(q+1) : F[X]) (C t⁻¹)).sub_dvd_pow_sub_pow (q-1)
    rw [← pow_mul, ← map_pow, hpow, map_one] at h
    exact h
  have hexp : q*q = (q+1)*(q-1)+1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp [Nat.succ_eq_add_one] <;> ring
  have hdiv : f ∣ (X : F[X])^Fintype.card F - X := by
    obtain ⟨g,hg⟩ := hd
    refine ⟨g*X,?_⟩
    rw [hcard, hexp, pow_succ, ← mul_assoc, ← hg]
    ring
  have hfull : ((X : F[X])^Fintype.card F - X).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X (Fintype.one_lt_card)]
    simp
  have hsplit : f.Splits :=
    hfull.of_dvd (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hdiv
  have hroots : inertHorizontal q t = f.roots.toFinset := by
    ext x
    simp [inertHorizontal, Multiset.mem_toFinset, Polynomial.mem_roots hf0,
      Polynomial.IsRoot, f, sub_eq_zero]
  rw [hroots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    ← hsplit.natDegree_eq_card_roots]
  exact Polynomial.natDegree_X_pow_sub_C _


open Polynomial in
/-- The horizontal norm equation over any extension of the quadratic
residue field has exactly the horizontal coordinates already counted
in that finite field. In particular there are no missing geometric
horizontal coordinates in the projected sum. -/
theorem inert_horizontal_geometric_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (q : ℕ) (hq : 1 < q)
    (hcard : Fintype.card F = q*q) (t : F) (ht : t ≠ 0)
    (htq : t^q = t) (x : E) :
    x^(q+1) = algebraMap F E t⁻¹ ↔
      ∃! u : F, u ∈ inertHorizontal q t ∧ algebraMap F E u = x := by
  classical
  constructor
  · intro hx
    have hpow : (t⁻¹)^(q-1) = 1 := by
      apply mul_right_cancel₀ (inv_ne_zero ht)
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), inv_pow, htq, one_mul]
    have hexp : q*q = (q+1)*(q-1)+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      simp [Nat.succ_eq_add_one] <;> ring
    have hxQ : x^(q*q) = x := by
      rw [hexp, pow_succ, pow_mul, hx, ← map_pow, hpow, map_one, one_mul]
    have hfull : ((X : F[X])^Fintype.card F - X).Splits := by
      rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        Polynomial.natDegree_X_pow_sub_X (Fintype.one_lt_card)]
      simp
    have hroot : (Polynomial.map (algebraMap F E)
        ((X : F[X])^Fintype.card F - X)).IsRoot x := by
      simp [Polynomial.IsRoot, hcard, hxQ]
    obtain ⟨u,hu⟩ := hfull.mem_range_of_isRoot
      (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hroot
    have hnorm : u^(q+1) = t⁻¹ := by
      apply (algebraMap F E).injective
      rw [map_pow, hu]
      exact hx
    refine ⟨u, ⟨by simpa [inertHorizontal] using hnorm, hu⟩, ?_⟩
    intro v hv
    exact (algebraMap F E).injective (hv.2.trans hu.symm)
  · rintro ⟨u, ⟨hu, hux⟩, _⟩
    have hnorm : u^(q+1) = t⁻¹ := by simpa [inertHorizontal] using hu
    rw [← hux, ← map_pow, hnorm]

end PaperIII.Inert51

namespace PaperIII.Inert51
open EulerOpenPointRealization ActualEulerGeneralDeck

/-- Field-valued points of the normalized Euler chart, with the three
branch factors explicitly invertible. The field can be the algebraic
closure of the quadratic residue field, not only a finite field. -/
def NormalizedEulerPointData {K : Type*} [Field K] (N m : ℕ) (t : K) :=
  {xy : K × K // xy.1 ≠ 0 ∧ 1 - xy.1 ≠ 0 ∧ 1 - t * xy.1 ≠ 0 ∧
    xy.2^N = (GPRVInversionChart.eulerRatio t xy.1)^m}

/-- The normalized point coordinates used in the inert norm-fibre count
parametrize the actual localized Euler coordinate-ring points bijectively.
This removes a chart-identification hypothesis; compatibility with the
twisted scheme Frobenius and the Lefschetz comparison are separate. -/
noncomputable def actual_normalized_euler_points {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (t : K) :
    (openRootRing N m t →ₐ[K] K) ≃ NormalizedEulerPointData N m t := by
  refine (pointEquiv N m t).symm.trans ?_
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro p
    have hb : p.1.1 * (1 - p.1.1) * (1 - t * p.1.1) ≠ 0 := by
      simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C] using p.property.2
    have hx : p.1.1 ≠ 0 := by
      intro h
      apply hb
      simp [h]
    have h1 : 1 - p.1.1 ≠ 0 := by
      intro h
      apply hb
      rw [h, mul_zero, zero_mul]
    have h2 : 1 - t * p.1.1 ≠ 0 := by
      intro h
      apply hb
      rw [h, mul_zero]
    have he : p.1.2^N =
        p.1.1^m * (1 - p.1.1)^(N-m) * (1 - t*p.1.1)^m := by
      simpa only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C] using p.property.1
    exact ⟨(p.1.1, p.1.2 / (1 - p.1.1)), hx, h1, h2,
      (GPRVInversionChart.normalized_euler_equation N m hm t
        p.1.1 p.1.2 h1).mp he⟩
  · intro p
    have h1 := p.property.2.1
    have hy : (p.1.2 * (1 - p.1.1)) / (1 - p.1.1) = p.1.2 := by
      field_simp
    have he := (GPRVInversionChart.normalized_euler_equation N m hm t
      p.1.1 (p.1.2 * (1 - p.1.1)) h1).mpr (by
        rw [hy]
        exact p.property.2.2.2)
    refine ⟨(p.1.1, p.1.2 * (1 - p.1.1)), ?_, ?_⟩
    · simpa only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C] using he
    · simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C] using
          mul_ne_zero (mul_ne_zero p.property.1 h1) p.property.2.2.1
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.1.2 / (1 - p.1.1) * (1 - p.1.1) = p.1.2
      have hb : p.1.1 * (1 - p.1.1) * (1 - t * p.1.1) ≠ 0 := by
        simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          Polynomial.eval_C] using p.property.2
      have h1 : 1 - p.1.1 ≠ 0 := by
        intro h
        apply hb
        rw [h, mul_zero, zero_mul]
      exact div_mul_cancel₀ _ h1
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (p.1.2 * (1 - p.1.1)) / (1 - p.1.1) = p.1.2
      have h1 := p.property.2.1
      field_simp

end PaperIII.Inert51

namespace PaperIII.Inert51
open EulerOpenPointRealization ActualEulerGeneralDeck RevisedModularity
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Compare the actual inverted and deck-transformed coordinate-ring point
with its normalized Frobenius equations.  The order of pullbacks is chosen
so that the deck map acts AFTER the inversion on points.  The two equations
are tested over the finite field of coordinates; the subsequent geometric
and Lefschetz trace comparison is not asserted. -/
theorem actual_inert_twisted_coordinate_test {K : Type*} [Field K] [Fintype K]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : K) (ht : t ≠ 0) :
    ∃ f : openRootRing N m t →ₐ[K] openRootRing N m t,
      ∀ (φ : openRootRing N m t →ₐ[K] K) (z : rootsOfUnity N K),
        let x := φ (xCoordinate N m t)
        let y := φ (yCoordinate N m t) / (1-x)
        let x' := φ (f (openDeck N m t z (xCoordinate N m t)))
        let y' := φ (f (openDeck N m t z (yCoordinate N m t))) / (1-x')
        (x^Q = x' ∧ y^Q = y') ↔
          (x^(Q+1) = t⁻¹ ∧ ((z : Kˣ) : K) =
            (GPRVInversionChart.eulerRatio t x)^(m*d)) := by
  obtain ⟨u,v,f,hu,hv,hfx,hfy⟩ :=
    actualEulerInversionRingHom N m hN hm t ht
  refine ⟨f,?_⟩
  intro φ z
  dsimp only
  let x := φ (xCoordinate N m t)
  let Y := φ (yCoordinate N m t)
  let y := Y / (1-x)
  let c : K := ((z : Kˣ) : K)
  let X' := φ (f (openDeck N m t z (xCoordinate N m t)))
  let Y' := φ (f (openDeck N m t z (yCoordinate N m t)))
  change (x^Q = X' ∧ y^Q = Y'/(1-X')) ↔
    (x^(Q+1) = t⁻¹ ∧ c = (GPRVInversionChart.eulerRatio t x)^(m*d))
  have hp := (pointDataOf N m t φ).property
  change Y^N = (Manuscript16Parameters.radicand N m t).eval x ∧
    (ArchiveEulerScheme.branchProduct t).eval x ≠ 0 at hp
  have hb : x*(1-x)*(1-t*x) ≠ 0 := by
    simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C] using hp.2
  have hx : x ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have h1 : 1-x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero,zero_mul]
  have h2 : 1-t*x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero]
  have heq : Y^N = x^m*(1-x)^(N-m)*(1-t*x)^m := by
    simpa only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C] using hp.1
  have hy : y^N = (GPRVInversionChart.eulerRatio t x)^m :=
    (GPRVInversionChart.normalized_euler_equation N m hm t x Y h1).mp heq
  have hU : (t*x)*φ u = 1 := by
    simpa only [map_mul,map_one,AlgHom.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,x] using congrArg φ hu
  have hV : Y*φ v = 1 := by
    simpa only [map_mul,map_one,Y] using congrArg φ hv
  have hY : Y ≠ 0 := by
    intro h
    rw [h,zero_mul] at hV
    exact zero_ne_one hV
  have hu' : φ u = (t*x)⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero ht hx)
    rw [hU,mul_inv_cancel₀ (mul_ne_zero ht hx)]
  have hv' : φ v = Y⁻¹ := by
    apply mul_left_cancel₀ hY
    rw [hV,mul_inv_cancel₀ hY]
  have hu1 : 1-φ u ≠ 0 := by
    intro h
    have h' : φ u = 1 := (sub_eq_zero.mp h).symm
    rw [h',mul_one] at hU
    exact h2 (by rw [hU,sub_self])
  have hDx : openDeck N m t z (xCoordinate N m t) = xCoordinate N m t := by
    rw [xCoordinate,openDeck_base,rootDeck_of]
  have hDy : openDeck N m t z (yCoordinate N m t) =
      algebraMap K (openRootRing N m t) c * yCoordinate N m t := by
    rw [yCoordinate,openDeck_base,rootDeck_root,map_mul]
    rfl
  have hX' : X' = φ u := by
    dsimp only [X']
    rw [hDx,hfx]
  have hY' : Y' = c * (((1-φ u)*(1-x))*φ v) := by
    dsimp only [Y']
    rw [hDy,map_mul,AlgHom.commutes,hfy,map_mul,AlgHom.commutes]
    simp only [map_mul,map_sub,map_one,Algebra.algebraMap_self,RingHom.id_apply,x]
  have hnorm' : Y'/(1-X') = c*y⁻¹ := by
    rw [hX',hY',hv']
    dsimp only [y]
    rw [inv_div]
    field_simp [hu1,hY,h1] <;> ring
  rw [hnorm',hX',hu']
  exact inert_normalized_fixed_iff N Q d m hQ (Nat.ne_of_gt hN)
    t x y c ht hx h1 h2 hy


/-- The actual coordinate-ring fixed-point comparison over an arbitrary
field, in particular an algebraic closure of a quadratic residue field.
The original finite-field declaration is retained. This removes the
finite-coordinate-field restriction without asserting the semilinear
Frobenius or cohomological trace comparison. -/
theorem actual_inert_twisted_geometric_coordinate_test {K : Type*} [Field K]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : K) (ht : t ≠ 0) :
    ∃ f : openRootRing N m t →ₐ[K] openRootRing N m t,
      ∀ (φ : openRootRing N m t →ₐ[K] K) (z : rootsOfUnity N K),
        let x := φ (xCoordinate N m t)
        let y := φ (yCoordinate N m t) / (1-x)
        let x' := φ (f (openDeck N m t z (xCoordinate N m t)))
        let y' := φ (f (openDeck N m t z (yCoordinate N m t))) / (1-x')
        (x^Q = x' ∧ y^Q = y') ↔
          (x^(Q+1) = t⁻¹ ∧ ((z : Kˣ) : K) =
            (GPRVInversionChart.eulerRatio t x)^(m*d)) := by
  obtain ⟨u,v,f,hu,hv,hfx,hfy⟩ :=
    actualEulerInversionRingHom N m hN hm t ht
  refine ⟨f,?_⟩
  intro φ z
  dsimp only
  let x := φ (xCoordinate N m t)
  let Y := φ (yCoordinate N m t)
  let y := Y / (1-x)
  let c : K := ((z : Kˣ) : K)
  let X' := φ (f (openDeck N m t z (xCoordinate N m t)))
  let Y' := φ (f (openDeck N m t z (yCoordinate N m t)))
  change (x^Q = X' ∧ y^Q = Y'/(1-X')) ↔
    (x^(Q+1) = t⁻¹ ∧ c = (GPRVInversionChart.eulerRatio t x)^(m*d))
  have hp := (pointDataOf N m t φ).property
  change Y^N = (Manuscript16Parameters.radicand N m t).eval x ∧
    (ArchiveEulerScheme.branchProduct t).eval x ≠ 0 at hp
  have hb : x*(1-x)*(1-t*x) ≠ 0 := by
    simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C] using hp.2
  have hx : x ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have h1 : 1-x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero,zero_mul]
  have h2 : 1-t*x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero]
  have heq : Y^N = x^m*(1-x)^(N-m)*(1-t*x)^m := by
    simpa only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C] using hp.1
  have hy : y^N = (GPRVInversionChart.eulerRatio t x)^m :=
    (GPRVInversionChart.normalized_euler_equation N m hm t x Y h1).mp heq
  have hU : (t*x)*φ u = 1 := by
    simpa only [map_mul,map_one,AlgHom.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,x] using congrArg φ hu
  have hV : Y*φ v = 1 := by
    simpa only [map_mul,map_one,Y] using congrArg φ hv
  have hY : Y ≠ 0 := by
    intro h
    rw [h,zero_mul] at hV
    exact zero_ne_one hV
  have hu' : φ u = (t*x)⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero ht hx)
    rw [hU,mul_inv_cancel₀ (mul_ne_zero ht hx)]
  have hv' : φ v = Y⁻¹ := by
    apply mul_left_cancel₀ hY
    rw [hV,mul_inv_cancel₀ hY]
  have hu1 : 1-φ u ≠ 0 := by
    intro h
    have h' : φ u = 1 := (sub_eq_zero.mp h).symm
    rw [h',mul_one] at hU
    exact h2 (by rw [hU,sub_self])
  have hDx : openDeck N m t z (xCoordinate N m t) = xCoordinate N m t := by
    rw [xCoordinate,openDeck_base,rootDeck_of]
  have hDy : openDeck N m t z (yCoordinate N m t) =
      algebraMap K (openRootRing N m t) c * yCoordinate N m t := by
    rw [yCoordinate,openDeck_base,rootDeck_root,map_mul]
    rfl
  have hX' : X' = φ u := by
    dsimp only [X']
    rw [hDx,hfx]
  have hY' : Y' = c * (((1-φ u)*(1-x))*φ v) := by
    dsimp only [Y']
    rw [hDy,map_mul,AlgHom.commutes,hfy,map_mul,AlgHom.commutes]
    simp only [map_mul,map_sub,map_one,Algebra.algebraMap_self,RingHom.id_apply,x]
  have hnorm' : Y'/(1-X') = c*y⁻¹ := by
    rw [hX',hY',hv']
    dsimp only [y]
    rw [inv_div]
    field_simp [hu1,hY,h1] <;> ring
  rw [hnorm',hX',hu']
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h2) h1
  have hynz : y ≠ 0 := div_ne_zero hY h1
  have hvpow : y^(Q+1) = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    rw [hQ,pow_mul,hy,← pow_mul]
  constructor
  · rintro ⟨hxq,hyq⟩
    constructor
    · rw [pow_succ,hxq,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · calc
        c = y^Q * y := by rw [hyq,mul_assoc,inv_mul_cancel₀ hynz,mul_one]
        _ = _ := by rw [← pow_succ,hvpow]
  · rintro ⟨hnorm,hc⟩
    constructor
    · rw [pow_succ] at hnorm
      apply mul_right_cancel₀ hx
      rw [hnorm,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · rw [hc]
      apply mul_right_cancel₀ hynz
      rw [← pow_succ,hvpow,mul_assoc,inv_mul_cancel₀ hynz,mul_one]

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open Polynomial EulerOpenPointRealization ActualEulerGeneralDeck
open EulerArithmeticFrobeniusRoot EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The arithmetic Frobenius action on the actual geometric points is
conjugation by the coefficient automorphism, not postcomposition alone.
In normalized coordinates this is the q-power map. This supplies the
point-action comparison needed before applying a twisted trace formula. -/
theorem actual_inert_arithmetic_point_action
    (F : Type*) [Field F] [Fintype F] (N m : ℕ) (t : F)
    (φ : openRootRing N m (algebraMap F (AlgebraicClosure F) t)
      →ₐ[AlgebraicClosure F] AlgebraicClosure F) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    ∃ ψ : openRootRing N m s →ₐ[K] K,
      ψ.toRingHom = σ.toRingHom.comp
        (φ.toRingHom.comp (openCoefficientMap F K N m t σ.symm)) ∧
      ψ (xCoordinate N m s) = (φ (xCoordinate N m s)) ^ Fintype.card F ∧
      ψ (yCoordinate N m s) / (1 - ψ (xCoordinate N m s)) =
        (φ (yCoordinate N m s) / (1 - φ (xCoordinate N m s))) ^
          Fintype.card F := by
  dsimp only
  let K := AlgebraicClosure F
  let s := algebraMap F K t
  let A := openRootRing N m s
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  let C : A →+* A := openCoefficientMap F K N m t σ.symm
  have hCk (k : K) : C (algebraMap K A k) = algebraMap K A (σ.symm k) := by
    change openCoefficientMap F K N m t σ.symm
      (algebraMap (RootRing N m s) A
        (AdjoinRoot.of (eulerPolynomial N m s) (Polynomial.C k))) = _
    rw [openCoefficient_base,rootCoefficient_of,Polynomial.map_C]
    rfl
  let ψ : A →ₐ[K] K :=
    { toRingHom := σ.toRingHom.comp (φ.toRingHom.comp C)
      commutes' := by
        intro k
        change σ (φ (C (algebraMap K A k))) = _
        rw [hCk,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply]
        exact σ.apply_symm_apply k }
  have hCx : C (xCoordinate N m s) = xCoordinate N m s := by
    change openCoefficientMap F K N m t σ.symm (xCoordinate N m s) = _
    rw [xCoordinate,openCoefficient_base,rootCoefficient_of,Polynomial.map_X]
  have hCy : C (yCoordinate N m s) = yCoordinate N m s := by
    change openCoefficientMap F K N m t σ.symm (yCoordinate N m s) = _
    rw [yCoordinate,openCoefficient_base,rootCoefficient_root]
  have hx : ψ (xCoordinate N m s) = σ (φ (xCoordinate N m s)) := by
    change σ (φ (C (xCoordinate N m s))) = _
    rw [hCx]
  have hy : ψ (yCoordinate N m s) = σ (φ (yCoordinate N m s)) := by
    change σ (φ (C (yCoordinate N m s))) = _
    rw [hCy]
  refine ⟨ψ,rfl,?_,?_⟩
  · rw [hx]
    rfl
  · rw [hx,hy]
    calc
      _ = σ (φ (yCoordinate N m s) / (1 - φ (xCoordinate N m s))) := by
        rw [map_div₀,map_sub,map_one]
      _ = _ := by rfl

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open Polynomial EulerOpenPointRealization ActualEulerGeneralDeck
open EulerArithmeticFrobeniusRoot EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Identify equality of actual arithmetic and deck-inversion points, not
merely the two coordinate equations. The trace formula is still separate. -/
theorem actual_inert_arithmetic_twisted_fixed_iff
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    ∃ f : openRootRing N m s →ₐ[K] openRootRing N m s,
      ∀ φ : openRootRing N m s →ₐ[K] K,
        ∃ ψ : openRootRing N m s →ₐ[K] K,
          ψ.toRingHom = σ.toRingHom.comp
            (φ.toRingHom.comp (openCoefficientMap F K N m t σ.symm)) ∧
          ∀ z : rootsOfUnity N K,
            (ψ.toRingHom = φ.toRingHom.comp
                (f.toRingHom.comp (openDeck N m s z))) ↔
            (φ (xCoordinate N m s) ^ (Fintype.card F + 1) = s⁻¹ ∧
              ((z : Kˣ) : K) =
                (GPRVInversionChart.eulerRatio s (φ (xCoordinate N m s)))^(m*d)) := by
  dsimp only
  let K := AlgebraicClosure F
  let s := algebraMap F K t
  have hs : s ≠ 0 := by
    intro h
    apply ht
    exact (algebraMap F K).injective (h.trans (map_zero (algebraMap F K)).symm)
  obtain ⟨f, hf⟩ := actual_inert_twisted_geometric_coordinate_test
    N (Fintype.card F) d m hQ hN hm s hs
  refine ⟨f, ?_⟩
  intro φ
  obtain ⟨ψ, hψ, hx, hy⟩ := actual_inert_arithmetic_point_action F N m t φ
  refine ⟨ψ, hψ, ?_⟩
  intro z
  let A := openRootRing N m s
  let D : A →ₐ[K] A :=
    { toRingHom := openDeck N m s z
      commutes' := by
        intro k
        change openDeck N m s z (algebraMap (RootRing N m s) A
          (AdjoinRoot.of (eulerPolynomial N m s) (Polynomial.C k))) = _
        rw [openDeck_base, rootDeck_of] <;> rfl }
  let ω : A →ₐ[K] K := φ.comp (f.comp D)
  have hcoord :
      (ψ.toRingHom = ω.toRingHom) ↔
      (ψ (xCoordinate N m s) = ω (xCoordinate N m s) ∧
        ψ (yCoordinate N m s) / (1 - ψ (xCoordinate N m s)) =
        ω (yCoordinate N m s) / (1 - ω (xCoordinate N m s))) := by
    constructor
    · intro h
      exact ⟨congrArg (fun a : A →+* K => a (xCoordinate N m s)) h,
        congrArg (fun a : A →+* K => a (yCoordinate N m s) /
          (1 - a (xCoordinate N m s))) h⟩
    · rintro ⟨hx',hy'⟩
      have hb := (pointDataOf N m s ω).property.2
      change (ArchiveEulerScheme.branchProduct s).eval (ω (xCoordinate N m s)) ≠ 0 at hb
      have hb' : ω (xCoordinate N m s) *
          (1 - ω (xCoordinate N m s)) *
          (1 - s * ω (xCoordinate N m s)) ≠ 0 := by
        simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          Polynomial.eval_C] using hb
      have hnonzero : 1 - ω (xCoordinate N m s) ≠ 0 := by
        intro h
        apply hb'
        rw [h,mul_zero,zero_mul]
      rw [hx'] at hy'
      have hraw := congrArg (fun v : K => v * (1 - ω (xCoordinate N m s))) hy'
      rw [div_mul_cancel₀ _ hnonzero, div_mul_cancel₀ _ hnonzero] at hraw
      obtain ⟨p,hp⟩ := open_point_surjective N m s ψ
      obtain ⟨q,hq⟩ := open_point_surjective N m s ω
      have he : p = q := by
        apply Subtype.ext
        apply Prod.ext
        · rw [← hp, ← hq, open_point_x, open_point_x] at hx'
          exact hx'
        · rw [← hp, ← hq, open_point_y, open_point_y] at hraw
          exact hraw
      rw [← hp, ← hq, he]
  change (ψ.toRingHom = ω.toRingHom) ↔ _
  rw [hcoord,hy,hx]
  exact hf φ z

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck
open EulerOpenFrobenius EulerPrimitiveFrobenius EulerCharacterCohomologyAction
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- At an inert residue prime the actual coefficient Frobenius and the
actual Euler inversion each reverse the deck label. Their composite
centralizes the deck group and has the character-projected trace on
actual open-scheme cohomology. Finite dimensionality is explicit;
proper comparison, Lefschetz and arithmetic normalization are separate. -/
theorem inert_open_twisted_character_trace
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L]
    [Algebra ℚ_[ell] L] [Fintype (rootsOfUnity N (AlgebraicClosure F))]
    [FiniteDimensional L (CoefficientH1
      (branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t)) ell L)]
    (χ : rootsOfUnity N (AlgebraicClosure F) →* Lˣ) :
    let K := AlgebraicClosure F
    let X := branchFreeScheme N m (algebraMap F K t)
    let deck := openDeckAut N m (algebraMap F K t)
    let b := openCoefficientAut F K N m t (geometricCoefficient F)
    ∃ a : (Aut X)ᵐᵒᵖ, a*a = 1 ∧
      (∀ z, deck z * a = a * deck z⁻¹) ∧
      (∀ σ : K ≃ₐ[F] K,
        openCoefficientAut F K N m t σ * a =
          a * openCoefficientAut F K N m t σ) ∧
      ∃ c : DeckCentralizer X deck,
        (c : (Aut X)ᵐᵒᵖ) = a*b ∧
        LinearMap.trace L (characterSpace X ell L deck χ)
          (characterRepresentation X ell L deck χ
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c) =
          (Fintype.card (rootsOfUnity N K) : L)⁻¹ *
            ∑ z, (χ z : L)⁻¹ * LinearMap.trace L (CoefficientH1 X ell L)
              ((coefficientAutH1 X ell L c).comp (deckH1 X ell L deck z)) := by
  dsimp only
  let K := AlgebraicClosure F
  let X := branchFreeScheme N m (algebraMap F K t)
  let deck := openDeckAut N m (algebraMap F K t)
  let b := openCoefficientAut F K N m t (geometricCoefficient F)
  obtain ⟨a, hs, ha, hcomm⟩ := Effective21.rational_euler_inversion F K N m t hN hm ht
  have hlabel (z : rootsOfUnity N K) :
      restrictRootsOfUnity (geometricCoefficient F).symm N z = z⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    apply Subtype.ext
    apply Units.ext
    change ((z : Kˣ) : K)^Fintype.card F * ((z : Kˣ) : K) = 1
    have hz : ((z : Kˣ) : K)^N = 1 :=
      (mem_rootsOfUnity' N (z : Kˣ)).mp z.property
    rw [← pow_succ, hQ, pow_mul, hz, one_pow]
  have hb (z : rootsOfUnity N K) : deck z * b = b * deck z⁻¹ := by
    have h := Effective21.geometric_deck_transport F K N m t (geometricCoefficient F) z
    rw [hlabel z] at h
    exact h
  have hc (z : rootsOfUnity N K) : deck z * (a*b) = (a*b) * deck z := by
    calc
      deck z * (a*b) = (deck z*a)*b := (mul_assoc _ _ _).symm
      _ = (a*deck z⁻¹)*b := by rw [ha z]
      _ = a*(deck z⁻¹*b) := mul_assoc _ _ _
      _ = a*(b*deck z) := by rw [hb z⁻¹, inv_inv]
      _ = (a*b)*deck z := (mul_assoc _ _ _).symm
  let c : DeckCentralizer X deck := ⟨a*b, Subgroup.mem_centralizer_iff.mpr (by
    rintro _ ⟨z,rfl⟩
    exact hc z)⟩
  refine ⟨a,hs,ha,hcomm,c,rfl,?_⟩
  exact character_representation_trace X ell L deck χ
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open Polynomial EulerOpenPointRealization ActualEulerGeneralDeck
open EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Count the actual coordinate-ring geometric points in each horizontal
fibre of twisted arithmetic Frobenius. Unlike the earlier normalized
count this counts the subtype of algebra homomorphisms satisfying the
full ring-map fixed-point equation. The branch-free condition is explicit;
the proper-model and Lefschetz comparisons are separate. -/
theorem actual_inert_arithmetic_fixed_fibre_card_of_iff
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N)
    (hn : (N : AlgebraicClosure F) ≠ 0) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    ∀ f : openRootRing N m s →ₐ[K] openRootRing N m s,
      (∀ (φ : openRootRing N m s →ₐ[K] K) (z : rootsOfUnity N K),
        (σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
            φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))) ↔
          (φ (xCoordinate N m s)^(Fintype.card F+1) = s⁻¹ ∧
            ((z : Kˣ) : K) =
              (GPRVInversionChart.eulerRatio s (φ (xCoordinate N m s)))^(m*d))) →
      ∀ (x : K) (z : rootsOfUnity N K),
      x ≠ 0 → 1-x ≠ 0 → 1-s*x ≠ 0 →
      Nat.card {φ : openRootRing N m s →ₐ[K] K //
        φ (xCoordinate N m s) = x ∧
        σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
          φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))} =
      @ite ℕ (x^(Fintype.card F+1) = s⁻¹ ∧
        ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s x)^(m*d))
        (Classical.propDecidable _) N 0 := by
  classical
  dsimp only
  let K := AlgebraicClosure F
  let s := algebraMap F K t
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  intro f hf
  intro x z hx h1 h2
  let A := openRootRing N m s
  let fixed (φ : A →ₐ[K] K) : Prop :=
    σ.toRingHom.comp (φ.toRingHom.comp
      (openCoefficientMap F K N m t σ.symm)) =
        φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))
  let good : Prop := x^(Fintype.card F+1) = s⁻¹ ∧
    ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s x)^(m*d)
  have hfixed (φ : A →ₐ[K] K) (hφ : φ (xCoordinate N m s) = x) :
      fixed φ ↔ good := by
    exact (hf φ z).trans (by rw [hφ])
  change Nat.card {φ : A →ₐ[K] K //
    φ (xCoordinate N m s) = x ∧ fixed φ} =
      @ite ℕ good (Classical.propDecidable good) N 0
  by_cases hg : good
  · rw [if_pos hg]
    let a : K := (Manuscript16Parameters.radicand N m s).eval x
    have ha : a ≠ 0 := by
      change (Manuscript16Parameters.radicand N m s).eval x ≠ 0
      simp only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [Polynomial.eval_C]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m hx)
        (pow_ne_zero (N-m) h1)) (pow_ne_zero m h2)
    let P : K[X] := X^N - C a
    have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
    have hroot (y : K) : y ∈ P.rootSet K ↔ y^N = a := by
      have heval : (aeval y) P = y^N - a := by
        change (aeval y) (X^N - C a : K[X]) = y^N - a
        rw [map_sub, map_pow, aeval_X, aeval_C] <;> rfl
      rw [Polynomial.mem_rootSet_of_ne hP, heval, sub_eq_zero]
    have hb : (ArchiveEulerScheme.branchProduct s).eval x ≠ 0 := by
      simp only [ArchiveEulerScheme.branchProduct,Polynomial.eval_mul,
        Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C]
      rw [Polynomial.eval_C]
      exact mul_ne_zero (mul_ne_zero hx h1) h2
    let point (y : P.rootSet K) : PointData N m s :=
      ⟨(x,(y : K)),(hroot _).mp y.property,hb⟩
    let g (y : P.rootSet K) : {φ : A →ₐ[K] K //
        φ (xCoordinate N m s) = x ∧ fixed φ} :=
      ⟨openPoint N m s (point y), open_point_x N m s (point y),
        (hfixed _ (open_point_x N m s (point y))).mpr hg⟩
    have gi : Function.Injective g := by
      intro u v he
      apply Subtype.ext
      have hv := congrArg (fun w : {φ : A →ₐ[K] K //
        φ (xCoordinate N m s) = x ∧ fixed φ} =>
          w.val (yCoordinate N m s)) he
      change openPoint N m s (point u) (yCoordinate N m s) =
        openPoint N m s (point v) (yCoordinate N m s) at hv
      rw [open_point_y,open_point_y] at hv
      exact hv
    have gs : Function.Surjective g := by
      intro φ
      obtain ⟨p,hp⟩ := open_point_surjective N m s φ.val
      have hpx : p.val.1 = x := by
        rw [← open_point_x N m s p,hp]
        exact φ.property.1
      have hpy : p.val.2 ∈ P.rootSet K := by
        apply (hroot _).mpr
        change p.val.2^N = (Manuscript16Parameters.radicand N m s).eval x
        rw [← hpx]
        exact p.property.1
      refine ⟨⟨p.val.2,hpy⟩,?_⟩
      apply Subtype.ext
      change openPoint N m s (point ⟨p.val.2,hpy⟩) = φ.val
      rw [← hp]
      congr 1
      apply Subtype.ext
      exact Prod.ext hpx.symm rfl
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨gi,gs⟩),Nat.card_eq_fintype_card]
    have hsep : P.Separable := Polynomial.separable_X_pow_sub_C a hn ha
    rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact Polynomial.natDegree_X_pow_sub_C a
  · rw [if_neg hg]
    letI : IsEmpty {φ : A →ₐ[K] K //
        φ (xCoordinate N m s) = x ∧ fixed φ} :=
      ⟨fun φ => hg ((hfixed φ.val φ.property.1).mp φ.property.2)⟩
    simp

/-- Original existential count, recovered using the verified geometric point equivalence. -/
theorem actual_inert_arithmetic_fixed_fibre_card
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N)
    (hn : (N : AlgebraicClosure F) ≠ 0) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    ∃ f : openRootRing N m s →ₐ[K] openRootRing N m s,
      ∀ (x : K) (z : rootsOfUnity N K),
      x ≠ 0 → 1-x ≠ 0 → 1-s*x ≠ 0 →
      Nat.card {φ : openRootRing N m s →ₐ[K] K //
        φ (xCoordinate N m s) = x ∧
        σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
          φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))} =
      @ite ℕ (x^(Fintype.card F+1) = s⁻¹ ∧
        ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s x)^(m*d))
        (Classical.propDecidable _) N 0 := by
  dsimp only
  obtain ⟨f,hf⟩ := actual_inert_arithmetic_twisted_fixed_iff F N d m hQ hN hm t ht
  refine ⟨f, ?_⟩
  apply actual_inert_arithmetic_fixed_fibre_card_of_iff F N d m hQ hN hn hm t ht f
  intro φ z
  obtain ⟨ψ,hψ,he⟩ := hf φ
  rw [← hψ]
  exact he z

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open Polynomial EulerOpenPointRealization ActualEulerGeneralDeck EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Assemble the verified individual geometric fibres into the entire
fixed-point set of the actual twisted arithmetic action. The horizontal
index consists of all geometric roots of the norm polynomial, with no
finite-field rationality assumption on the geometric points. Finiteness
is proved, so an infinite set cannot spuriously contribute Nat.card = 0.
The branch conditions are kept explicit in the summand. -/
theorem actual_inert_arithmetic_fixed_card_of_iff
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N)
    (hn : (N : AlgebraicClosure F) ≠ 0) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    let P : K[X] := X^(Fintype.card F+1) - C s⁻¹
    ∀ f : openRootRing N m s →ₐ[K] openRootRing N m s,
      (∀ (φ : openRootRing N m s →ₐ[K] K) (z : rootsOfUnity N K),
        (σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
            φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))) ↔
          (φ (xCoordinate N m s)^(Fintype.card F+1) = s⁻¹ ∧
            ((z : Kˣ) : K) =
              (GPRVInversionChart.eulerRatio s (φ (xCoordinate N m s)))^(m*d))) →
      ∀ z : rootsOfUnity N K,
      let S := {φ : openRootRing N m s →ₐ[K] K //
        σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
          φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))}
      Finite S ∧ Nat.card S =
        ∑ x : P.rootSet K, @ite ℕ
          ((x : K) ≠ 0 ∧ 1-(x : K) ≠ 0 ∧ 1-s*(x : K) ≠ 0 ∧
            ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s (x : K))^(m*d))
          (Classical.propDecidable _) N 0 := by
  classical
  dsimp only
  let K := AlgebraicClosure F
  let s := algebraMap F K t
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  let P : K[X] := X^(Fintype.card F+1) - C s⁻¹
  let H := P.rootSet K
  let A := openRootRing N m s
  intro f hpoint
  have hf := actual_inert_arithmetic_fixed_fibre_card_of_iff F N d m hQ hN hn hm t ht f hpoint
  intro z
  let fixed (φ : A →ₐ[K] K) : Prop :=
    σ.toRingHom.comp (φ.toRingHom.comp
      (openCoefficientMap F K N m t σ.symm)) =
        φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))
  let S := {φ : A →ₐ[K] K // fixed φ}
  let V (x : K) := {φ : A →ₐ[K] K // φ (xCoordinate N m s) = x ∧ fixed φ}
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) _
  have hroot (x : K) : x ∈ H ↔ x^(Fintype.card F+1) = s⁻¹ := by
    have heval : (aeval x) P = x^(Fintype.card F+1) - s⁻¹ := by
      change (aeval x) (X^(Fintype.card F+1) - C s⁻¹ : K[X]) = _
      rw [map_sub, map_pow, aeval_X, aeval_C] <;> rfl
    change x ∈ P.rootSet K ↔ _
    rw [Polynomial.mem_rootSet_of_ne hP, heval, sub_eq_zero]
  have branch (φ : A →ₐ[K] K) :
      φ (xCoordinate N m s) ≠ 0 ∧ 1-φ (xCoordinate N m s) ≠ 0 ∧
        1-s*φ (xCoordinate N m s) ≠ 0 := by
    have hb := (pointDataOf N m s φ).property.2
    change (ArchiveEulerScheme.branchProduct s).eval (φ (xCoordinate N m s)) ≠ 0 at hb
    have hb' : φ (xCoordinate N m s) * (1-φ (xCoordinate N m s)) *
        (1-s*φ (xCoordinate N m s)) ≠ 0 := by
      simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C] using hb
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').1).2, (mul_ne_zero_iff.mp hb').2⟩
  have vfinite (x : K) : Finite (V x) := by
    let a : K := (Manuscript16Parameters.radicand N m s).eval x
    let Q : K[X] := X^N - C a
    have hQ0 : Q ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
    have hQr (y : K) : y ∈ Q.rootSet K ↔ y^N = a := by
      have heval : (aeval y) Q = y^N - a := by
        change (aeval y) (X^N - C a : K[X]) = _
        rw [map_sub,map_pow,aeval_X,aeval_C] <;> rfl
      rw [Polynomial.mem_rootSet_of_ne hQ0,heval,sub_eq_zero]
    let g (v : V x) : Q.rootSet K := ⟨v.val (yCoordinate N m s), by
      apply (hQr _).mpr
      have hy := (pointDataOf N m s v.val).property.1
      change v.val (yCoordinate N m s)^N =
        (Manuscript16Parameters.radicand N m s).eval (v.val (xCoordinate N m s)) at hy
      rw [v.property.1] at hy
      exact hy⟩
    apply Finite.of_injective g
    intro v w he
    have hy : v.val (yCoordinate N m s) = w.val (yCoordinate N m s) :=
      congrArg (fun y : Q.rootSet K => (y : K)) he
    have hx : v.val (xCoordinate N m s) = w.val (xCoordinate N m s) :=
      v.property.1.trans w.property.1.symm
    apply Subtype.ext
    obtain ⟨a,ha⟩ := open_point_surjective N m s v.val
    obtain ⟨b,hb⟩ := open_point_surjective N m s w.val
    rw [← ha,← hb,open_point_x,open_point_x] at hx
    rw [← ha,← hb,open_point_y,open_point_y] at hy
    have hab : a = b := Subtype.ext (Prod.ext hx hy)
    rw [← ha,← hb,hab]
  have toH (v : S) : v.val (xCoordinate N m s) ∈ H := by
    let x := v.val (xCoordinate N m s)
    obtain ⟨hx,h1,h2⟩ := branch v.val
    have hcard : Nat.card (V x) ≠ 0 :=
      Nat.card_ne_zero.mpr ⟨⟨⟨v.val,rfl,v.property⟩⟩,vfinite x⟩
    have good : x^(Fintype.card F+1) = s⁻¹ ∧
        ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s x)^(m*d) := by
      by_contra bad
      apply hcard
      exact (hf x z hx h1 h2).trans (if_neg bad)
    exact (hroot x).mpr good.1
  let g (v : Σ x : H, V (x : K)) : S := ⟨v.2.val,v.2.property.2⟩
  have gi : Function.Injective g := by
    rintro ⟨x,v⟩ ⟨y,w⟩ h
    have he : v.val = w.val := congrArg (fun a : S => a.val) h
    have hxy : x = y := by
      apply Subtype.ext
      exact v.property.1.symm.trans
        ((congrArg (fun a : A →ₐ[K] K => a (xCoordinate N m s)) he).trans w.property.1)
    subst y
    have hvw : v = w := Subtype.ext he
    subst w
    rfl
  have gs : Function.Surjective g := by
    intro v
    exact ⟨⟨⟨v.val (xCoordinate N m s),toH v⟩,⟨v.val,rfl,v.property⟩⟩,rfl⟩
  letI : ∀ x : H, Finite (V (x : K)) := fun x => vfinite x
  letI : Finite (Σ x : H, V (x : K)) := inferInstance
  change Finite S ∧ Nat.card S = _
  refine ⟨Finite.of_surjective g gs,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨gi,gs⟩),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  have hxnorm := (hroot (x : K)).mp x.property
  by_cases hb : (x : K) ≠ 0 ∧ 1-(x : K) ≠ 0 ∧ 1-s*(x : K) ≠ 0
  · rw [hf (x : K) z hb.1 hb.2.1 hb.2.2]
    by_cases hz : ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s (x : K))^(m*d)
    · rw [if_pos ⟨hxnorm,hz⟩,if_pos ⟨hb.1,hb.2.1,hb.2.2,hz⟩]
    · rw [if_neg (fun h => hz h.2),if_neg (fun h => hz h.2.2.2)]
  · letI : IsEmpty (V (x : K)) := ⟨fun v => hb (by
      have h := branch v.val
      rw [v.property.1] at h
      exact h)⟩
    rw [if_neg (fun h => hb ⟨h.1,h.2.1,h.2.2.1⟩)]
    simp

/-- Original existential count, recovered using the verified geometric point equivalence. -/
theorem actual_inert_arithmetic_fixed_card
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N)
    (hn : (N : AlgebraicClosure F) ≠ 0) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    let P : K[X] := X^(Fintype.card F+1) - C s⁻¹
    ∃ f : openRootRing N m s →ₐ[K] openRootRing N m s,
      ∀ z : rootsOfUnity N K,
      let S := {φ : openRootRing N m s →ₐ[K] K //
        σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
          φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))}
      Finite S ∧ Nat.card S =
        ∑ x : P.rootSet K, @ite ℕ
          ((x : K) ≠ 0 ∧ 1-(x : K) ≠ 0 ∧ 1-s*(x : K) ≠ 0 ∧
            ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s (x : K))^(m*d))
          (Classical.propDecidable _) N 0 := by
  dsimp only
  obtain ⟨f,hf⟩ := actual_inert_arithmetic_twisted_fixed_iff F N d m hQ hN hm t ht
  refine ⟨f, ?_⟩
  apply actual_inert_arithmetic_fixed_card_of_iff F N d m hQ hN hn hm t ht f
  intro φ z
  obtain ⟨ψ,hψ,he⟩ := hf φ
  rw [← hψ]
  exact he z

end
end PaperIII.Inert51

namespace PaperIII.Inert51
open Polynomial EulerOpenPointRealization ActualEulerGeneralDeck RevisedModularity
open EulerArithmeticFrobeniusRoot EulerOpenFrobenius
open AlgebraicGeometry CategoryTheory EulerPrimitiveFrobenius EulerCharacterCohomologyAction
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Point test for a specified inversion with the verified coordinate identities. -/
theorem actual_inert_twisted_geometric_coordinate_test_of_coordinates {K : Type*} [Field K]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : K) (ht : t ≠ 0)
    (u v : openRootRing N m t)
    (f : openRootRing N m t →ₐ[K] openRootRing N m t)
    (hcoord : InversionCoordinateIdentities
      (algebraMap K (openRootRing N m t) t)
      (xCoordinate N m t) (yCoordinate N m t) u v
      (f (xCoordinate N m t)) (f (yCoordinate N m t))) :
      ∀ (φ : openRootRing N m t →ₐ[K] K) (z : rootsOfUnity N K),
        let x := φ (xCoordinate N m t)
        let y := φ (yCoordinate N m t) / (1-x)
        let x' := φ (f (openDeck N m t z (xCoordinate N m t)))
        let y' := φ (f (openDeck N m t z (yCoordinate N m t))) / (1-x')
        (x^Q = x' ∧ y^Q = y') ↔
          (x^(Q+1) = t⁻¹ ∧ ((z : Kˣ) : K) =
            (GPRVInversionChart.eulerRatio t x)^(m*d)) := by
  rcases hcoord with ⟨hu,hv,hfx,hfy⟩
  intro φ z
  dsimp only
  let x := φ (xCoordinate N m t)
  let Y := φ (yCoordinate N m t)
  let y := Y / (1-x)
  let c : K := ((z : Kˣ) : K)
  let X' := φ (f (openDeck N m t z (xCoordinate N m t)))
  let Y' := φ (f (openDeck N m t z (yCoordinate N m t)))
  change (x^Q = X' ∧ y^Q = Y'/(1-X')) ↔
    (x^(Q+1) = t⁻¹ ∧ c = (GPRVInversionChart.eulerRatio t x)^(m*d))
  have hp := (pointDataOf N m t φ).property
  change Y^N = (Manuscript16Parameters.radicand N m t).eval x ∧
    (ArchiveEulerScheme.branchProduct t).eval x ≠ 0 at hp
  have hb : x*(1-x)*(1-t*x) ≠ 0 := by
    simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C] using hp.2
  have hx : x ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have h1 : 1-x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero,zero_mul]
  have h2 : 1-t*x ≠ 0 := by
    intro h
    apply hb
    rw [h,mul_zero]
  have heq : Y^N = x^m*(1-x)^(N-m)*(1-t*x)^m := by
    simpa only [Manuscript16Parameters.radicand, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C] using hp.1
  have hy : y^N = (GPRVInversionChart.eulerRatio t x)^m :=
    (GPRVInversionChart.normalized_euler_equation N m hm t x Y h1).mp heq
  have hU : (t*x)*φ u = 1 := by
    simpa only [map_mul,map_one,AlgHom.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,x] using congrArg φ hu
  have hV : Y*φ v = 1 := by
    simpa only [map_mul,map_one,Y] using congrArg φ hv
  have hY : Y ≠ 0 := by
    intro h
    rw [h,zero_mul] at hV
    exact zero_ne_one hV
  have hu' : φ u = (t*x)⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero ht hx)
    rw [hU,mul_inv_cancel₀ (mul_ne_zero ht hx)]
  have hv' : φ v = Y⁻¹ := by
    apply mul_left_cancel₀ hY
    rw [hV,mul_inv_cancel₀ hY]
  have hu1 : 1-φ u ≠ 0 := by
    intro h
    have h' : φ u = 1 := (sub_eq_zero.mp h).symm
    rw [h',mul_one] at hU
    exact h2 (by rw [hU,sub_self])
  have hDx : openDeck N m t z (xCoordinate N m t) = xCoordinate N m t := by
    rw [xCoordinate,openDeck_base,rootDeck_of]
  have hDy : openDeck N m t z (yCoordinate N m t) =
      algebraMap K (openRootRing N m t) c * yCoordinate N m t := by
    rw [yCoordinate,openDeck_base,rootDeck_root,map_mul]
    rfl
  have hX' : X' = φ u := by
    dsimp only [X']
    rw [hDx,hfx]
  have hY' : Y' = c * (((1-φ u)*(1-x))*φ v) := by
    dsimp only [Y']
    rw [hDy,map_mul,AlgHom.commutes,hfy,map_mul,AlgHom.commutes]
    simp only [map_mul,map_sub,map_one,Algebra.algebraMap_self,RingHom.id_apply,x]
  have hnorm' : Y'/(1-X') = c*y⁻¹ := by
    rw [hX',hY',hv']
    dsimp only [y]
    rw [inv_div]
    field_simp [hu1,hY,h1] <;> ring
  rw [hnorm',hX',hu']
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h2) h1
  have hynz : y ≠ 0 := div_ne_zero hY h1
  have hvpow : y^(Q+1) = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    rw [hQ,pow_mul,hy,← pow_mul]
  constructor
  · rintro ⟨hxq,hyq⟩
    constructor
    · rw [pow_succ,hxq,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · calc
        c = y^Q * y := by rw [hyq,mul_assoc,inv_mul_cancel₀ hynz,mul_one]
        _ = _ := by rw [← pow_succ,hvpow]
  · rintro ⟨hnorm,hc⟩
    constructor
    · rw [pow_succ] at hnorm
      apply mul_right_cancel₀ hx
      rw [hnorm,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · rw [hc]
      apply mul_right_cancel₀ hynz
      rw [← pow_succ,hvpow,mul_assoc,inv_mul_cancel₀ hynz,mul_one]

/-- The semilinear fixed point test for the same specified inversion. -/
theorem actual_inert_arithmetic_twisted_fixed_iff_of_coordinates
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0)
    (u v : openRootRing N m (algebraMap F (AlgebraicClosure F) t))
    (f : openRootRing N m (algebraMap F (AlgebraicClosure F) t) →ₐ[AlgebraicClosure F]
      openRootRing N m (algebraMap F (AlgebraicClosure F) t))
    (hcoord : InversionCoordinateIdentities
      (algebraMap (AlgebraicClosure F) _ (algebraMap F (AlgebraicClosure F) t))
      (xCoordinate N m (algebraMap F (AlgebraicClosure F) t))
      (yCoordinate N m (algebraMap F (AlgebraicClosure F) t)) u v
      (f (xCoordinate N m (algebraMap F (AlgebraicClosure F) t)))
      (f (yCoordinate N m (algebraMap F (AlgebraicClosure F) t)))) :
    let K := AlgebraicClosure F
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
      ∀ φ : openRootRing N m s →ₐ[K] K,
        ∃ ψ : openRootRing N m s →ₐ[K] K,
          ψ.toRingHom = σ.toRingHom.comp
            (φ.toRingHom.comp (openCoefficientMap F K N m t σ.symm)) ∧
          ∀ z : rootsOfUnity N K,
            (ψ.toRingHom = φ.toRingHom.comp
                (f.toRingHom.comp (openDeck N m s z))) ↔
            (φ (xCoordinate N m s) ^ (Fintype.card F + 1) = s⁻¹ ∧
              ((z : Kˣ) : K) =
                (GPRVInversionChart.eulerRatio s (φ (xCoordinate N m s)))^(m*d)) := by
  dsimp only
  let K := AlgebraicClosure F
  let s := algebraMap F K t
  have hs : s ≠ 0 := by
    intro h
    apply ht
    exact (algebraMap F K).injective (h.trans (map_zero (algebraMap F K)).symm)
  have hf := actual_inert_twisted_geometric_coordinate_test_of_coordinates
    N (Fintype.card F) d m hQ hN hm s hs u v f hcoord
  intro φ
  obtain ⟨ψ, hψ, hx, hy⟩ := actual_inert_arithmetic_point_action F N m t φ
  refine ⟨ψ, hψ, ?_⟩
  intro z
  let A := openRootRing N m s
  let D : A →ₐ[K] A :=
    { toRingHom := openDeck N m s z
      commutes' := by
        intro k
        change openDeck N m s z (algebraMap (RootRing N m s) A
          (AdjoinRoot.of (eulerPolynomial N m s) (Polynomial.C k))) = _
        rw [openDeck_base, rootDeck_of] <;> rfl }
  let ω : A →ₐ[K] K := φ.comp (f.comp D)
  have hcoord :
      (ψ.toRingHom = ω.toRingHom) ↔
      (ψ (xCoordinate N m s) = ω (xCoordinate N m s) ∧
        ψ (yCoordinate N m s) / (1 - ψ (xCoordinate N m s)) =
        ω (yCoordinate N m s) / (1 - ω (xCoordinate N m s))) := by
    constructor
    · intro h
      exact ⟨congrArg (fun a : A →+* K => a (xCoordinate N m s)) h,
        congrArg (fun a : A →+* K => a (yCoordinate N m s) /
          (1 - a (xCoordinate N m s))) h⟩
    · rintro ⟨hx',hy'⟩
      have hb := (pointDataOf N m s ω).property.2
      change (ArchiveEulerScheme.branchProduct s).eval (ω (xCoordinate N m s)) ≠ 0 at hb
      have hb' : ω (xCoordinate N m s) *
          (1 - ω (xCoordinate N m s)) *
          (1 - s * ω (xCoordinate N m s)) ≠ 0 := by
        simpa only [ArchiveEulerScheme.branchProduct, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          Polynomial.eval_C] using hb
      have hnonzero : 1 - ω (xCoordinate N m s) ≠ 0 := by
        intro h
        apply hb'
        rw [h,mul_zero,zero_mul]
      rw [hx'] at hy'
      have hraw := congrArg (fun v : K => v * (1 - ω (xCoordinate N m s))) hy'
      rw [div_mul_cancel₀ _ hnonzero, div_mul_cancel₀ _ hnonzero] at hraw
      obtain ⟨p,hp⟩ := open_point_surjective N m s ψ
      obtain ⟨q,hq⟩ := open_point_surjective N m s ω
      have he : p = q := by
        apply Subtype.ext
        apply Prod.ext
        · rw [← hp, ← hq, open_point_x, open_point_x] at hx'
          exact hx'
        · rw [← hp, ← hq, open_point_y, open_point_y] at hraw
          exact hraw
      rw [← hp, ← hq, he]
  change (ψ.toRingHom = ω.toRingHom) ↔ _
  rw [hcoord,hy,hx]
  exact hf φ z

/-- One inversion witness simultaneously determines the actual geometric
point equation and the scheme automorphism used in the character trace.
This is the common-witness bridge, not a Lefschetz formula. -/
theorem inert_shared_geometric_cohomological_action
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L]
    [Algebra ℚ_[ell] L] [Fintype (rootsOfUnity N (AlgebraicClosure F))]
    [FiniteDimensional L (CoefficientH1
      (branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t)) ell L)]
    (χ : rootsOfUnity N (AlgebraicClosure F) →* Lˣ) :
    let K := AlgebraicClosure F
    let X := branchFreeScheme N m (algebraMap F K t)
    let deck := openDeckAut N m (algebraMap F K t)
    let b := openCoefficientAut F K N m t (geometricCoefficient F)
    ∃ f : openRootRing N m (algebraMap F K t) →ₐ[K]
        openRootRing N m (algebraMap F K t),
      ∃ a : (Aut X)ᵐᵒᵖ,
      a.unop.asIso.hom = Spec.map (CommRingCat.ofHom f.toRingHom) ∧
      (∀ (φ : openRootRing N m (algebraMap F K t) →ₐ[K] K)
          (z : rootsOfUnity N K),
        let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
        (σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
            φ.toRingHom.comp (f.toRingHom.comp (openDeck N m (algebraMap F K t) z))) ↔
          (φ (xCoordinate N m (algebraMap F K t)) ^ (Fintype.card F + 1) =
            (algebraMap F K t)⁻¹ ∧
            ((z : Kˣ) : K) =
              (GPRVInversionChart.eulerRatio (algebraMap F K t)
                (φ (xCoordinate N m (algebraMap F K t)) ))^(m*d))) ∧
      a*a = 1 ∧
      (∀ z, deck z * a = a * deck z⁻¹) ∧
      (∀ σ : K ≃ₐ[F] K,
        openCoefficientAut F K N m t σ * a =
          a * openCoefficientAut F K N m t σ) ∧
      ∃ c : DeckCentralizer X deck,
        (c : (Aut X)ᵐᵒᵖ) = a*b ∧
        LinearMap.trace L (characterSpace X ell L deck χ)
          (characterRepresentation X ell L deck χ
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c) =
          (Fintype.card (rootsOfUnity N K) : L)⁻¹ *
            ∑ z, (χ z : L)⁻¹ * LinearMap.trace L (CoefficientH1 X ell L)
              ((coefficientAutH1 X ell L c).comp (deckH1 X ell L deck z)) := by
  dsimp only
  let K := AlgebraicClosure F
  let X := branchFreeScheme N m (algebraMap F K t)
  let deck := openDeckAut N m (algebraMap F K t)
  let b := openCoefficientAut F K N m t (geometricCoefficient F)
  obtain ⟨u,v,f,hcoord,hsq,hdeck,hcommRing⟩ :=
    actualEulerInversionGaloisEquivariant_with_coordinates F K N m hN hm t ht
  have hpoint (φ : openRootRing N m (algebraMap F K t) →ₐ[K] K)
      (z : rootsOfUnity N K) :
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
      (σ.toRingHom.comp (φ.toRingHom.comp
        (openCoefficientMap F K N m t σ.symm)) =
          φ.toRingHom.comp (f.toRingHom.comp (openDeck N m (algebraMap F K t) z))) ↔
        (φ (xCoordinate N m (algebraMap F K t)) ^ (Fintype.card F + 1) =
          (algebraMap F K t)⁻¹ ∧
          ((z : Kˣ) : K) =
            (GPRVInversionChart.eulerRatio (algebraMap F K t)
              (φ (xCoordinate N m (algebraMap F K t))))^(m*d)) := by
    obtain ⟨ψ,hψ,he⟩ := actual_inert_arithmetic_twisted_fixed_iff_of_coordinates
      F N d m hQ hN hm t ht u v f hcoord φ
    dsimp only
    rw [← hψ]
    exact he z
  have hsqRing : f.toRingHom.comp f.toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hsq
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) = 𝟙 _ := by
    rw [spec_comp,hsqRing]
    exact Spec.map_id _
  let a : (Aut X)ᵐᵒᵖ := MulOpposite.op (CategoryTheory.Aut.of
    { hom := Spec.map (CommRingCat.ofHom f.toRingHom)
      inv := Spec.map (CommRingCat.ofHom f.toRingHom)
      hom_inv_id := h
      inv_hom_id := h })
  have hs : a*a = 1 := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact h
  have ha (z : rootsOfUnity N K) : deck z * a = a * deck z⁻¹ := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openDeck N m (algebraMap F K t) z)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (openDeck N m (algebraMap F K t) z⁻¹))
    rw [spec_comp,spec_comp,hdeck z]
  have hcomm (σ : K ≃ₐ[F] K) :
      openCoefficientAut F K N m t σ * a = a * openCoefficientAut F K N m t σ := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openCoefficientMap F K N m t σ)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (openCoefficientMap F K N m t σ))
    rw [spec_comp,spec_comp,hcommRing σ]
  have hlabel (z : rootsOfUnity N K) :
      restrictRootsOfUnity (geometricCoefficient F).symm N z = z⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    apply Subtype.ext
    apply Units.ext
    change ((z : Kˣ) : K)^Fintype.card F * ((z : Kˣ) : K) = 1
    have hz : ((z : Kˣ) : K)^N = 1 :=
      (mem_rootsOfUnity' N (z : Kˣ)).mp z.property
    rw [← pow_succ, hQ, pow_mul, hz, one_pow]
  have hb (z : rootsOfUnity N K) : deck z * b = b * deck z⁻¹ := by
    have h := Effective21.geometric_deck_transport F K N m t (geometricCoefficient F) z
    rw [hlabel z] at h
    exact h
  have hc (z : rootsOfUnity N K) : deck z * (a*b) = (a*b) * deck z := by
    calc
      deck z * (a*b) = (deck z*a)*b := (mul_assoc _ _ _).symm
      _ = (a*deck z⁻¹)*b := by rw [ha z]
      _ = a*(deck z⁻¹*b) := mul_assoc _ _ _
      _ = a*(b*deck z) := by rw [hb z⁻¹, inv_inv]
      _ = (a*b)*deck z := (mul_assoc _ _ _).symm
  let c : DeckCentralizer X deck := ⟨a*b, Subgroup.mem_centralizer_iff.mpr (by
    rintro _ ⟨z,rfl⟩
    exact hc z)⟩
  refine ⟨f,a,rfl,hpoint,hs,ha,hcomm,c,rfl,?_⟩
  exact character_representation_trace X ell L deck χ
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c

/-- The same explicit inversion witness gives both the full finite
geometric fixed-point count and the open cohomological character trace.
The Lefschetz identity and proper boundary comparison remain separate. -/
theorem inert_shared_geometric_cohomological_count
    (F : Type*) [Field F] [Fintype F] (N d m : ℕ)
    (hQ : Fintype.card F + 1 = N*d) (hN : 0 < N)
    (hn : (N : AlgebraicClosure F) ≠ 0) (hm : m ≤ N)
    (t : F) (ht : t ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L]
    [Algebra ℚ_[ell] L] [Fintype (rootsOfUnity N (AlgebraicClosure F))]
    [FiniteDimensional L (CoefficientH1
      (branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t)) ell L)]
    (χ : rootsOfUnity N (AlgebraicClosure F) →* Lˣ) :
    let K := AlgebraicClosure F
    let X := branchFreeScheme N m (algebraMap F K t)
    let deck := openDeckAut N m (algebraMap F K t)
    let b := openCoefficientAut F K N m t (geometricCoefficient F)
    let s := algebraMap F K t
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    let P : K[X] := Polynomial.X^(Fintype.card F+1) - C s⁻¹
    ∃ f : openRootRing N m (algebraMap F K t) →ₐ[K]
        openRootRing N m (algebraMap F K t),
      ∃ a : (Aut X)ᵐᵒᵖ,
      a.unop.asIso.hom = Spec.map (CommRingCat.ofHom f.toRingHom) ∧
      (∀ (φ : openRootRing N m (algebraMap F K t) →ₐ[K] K)
          (z : rootsOfUnity N K),
        let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
        (σ.toRingHom.comp (φ.toRingHom.comp
          (openCoefficientMap F K N m t σ.symm)) =
            φ.toRingHom.comp (f.toRingHom.comp (openDeck N m (algebraMap F K t) z))) ↔
          (φ (xCoordinate N m (algebraMap F K t)) ^ (Fintype.card F + 1) =
            (algebraMap F K t)⁻¹ ∧
            ((z : Kˣ) : K) =
              (GPRVInversionChart.eulerRatio (algebraMap F K t)
                (φ (xCoordinate N m (algebraMap F K t)) ))^(m*d))) ∧
      (∀ z : rootsOfUnity N K,
        let S := {φ : openRootRing N m s →ₐ[K] K //
          σ.toRingHom.comp (φ.toRingHom.comp
            (openCoefficientMap F K N m t σ.symm)) =
            φ.toRingHom.comp (f.toRingHom.comp (openDeck N m s z))}
        Finite S ∧ Nat.card S =
          ∑ x : P.rootSet K, @ite ℕ
            ((x : K) ≠ 0 ∧ 1-(x : K) ≠ 0 ∧ 1-s*(x : K) ≠ 0 ∧
              ((z : Kˣ) : K) = (GPRVInversionChart.eulerRatio s (x : K))^(m*d))
            (Classical.propDecidable _) N 0) ∧
      a*a = 1 ∧
      (∀ z, deck z * a = a * deck z⁻¹) ∧
      (∀ σ : K ≃ₐ[F] K,
        openCoefficientAut F K N m t σ * a =
          a * openCoefficientAut F K N m t σ) ∧
      ∃ c : DeckCentralizer X deck,
        (c : (Aut X)ᵐᵒᵖ) = a*b ∧
        LinearMap.trace L (characterSpace X ell L deck χ)
          (characterRepresentation X ell L deck χ
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c) =
          (Fintype.card (rootsOfUnity N K) : L)⁻¹ *
            ∑ z, (χ z : L)⁻¹ * LinearMap.trace L (CoefficientH1 X ell L)
              ((coefficientAutH1 X ell L c).comp (deckH1 X ell L deck z)) := by
  dsimp only
  obtain ⟨f,a,ha,hpoint,hs,hdeck,hcomm,c,hc,htrace⟩ :=
    inert_shared_geometric_cohomological_action F N d m hQ hN hm t ht ell L χ
  have hcount := actual_inert_arithmetic_fixed_card_of_iff F N d m hQ hN hn hm t ht f hpoint
  exact ⟨f,a,ha,hpoint,hcount,hs,hdeck,hcomm,c,hc,htrace⟩

end
end PaperIII.Inert51
