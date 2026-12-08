import PaperIII.ActualLevelFiveField
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Transfer, rather than recompute, the verified 720-word enumeration.
The field calculation is confined to coefficient identities in ZMod 3.
No decision procedure on the noncomputable quotient field is used. -/
namespace PaperIII.ActualLevelFiveGeneration
open ActualLevelFiveField ParallelFiniteGroup Matrix
open scoped MatrixGroups
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fadd_bound (x y : ℕ) : fadd x y < 9 := by
  unfold fadd
  omega
theorem fmul_bound (x y : ℕ) : fmul x y < 9 := by
  unfold fmul
  omega
theorem fneg_bound (x : ℕ) : fneg x < 9 := by
  unfold fneg
  omega
theorem entry_bound (n i : ℕ) : entry n i < 9 :=
  Nat.mod_lt _ (by decide)

theorem add_coefficients : ∀ x y : Fin 9,
    ((fadd x.val y.val % 3 : ℕ):ZMod 3) = (x.val%3 : ℕ)+(y.val%3 : ℕ) ∧
    ((fadd x.val y.val / 3 : ℕ):ZMod 3) = (x.val/3 : ℕ)+(y.val/3 : ℕ) := by decide

theorem mul_coefficients : ∀ x y : Fin 9,
    ((fmul x.val y.val % 3 : ℕ):ZMod 3) =
      (x.val%3 : ℕ)*(y.val%3 : ℕ)+(x.val/3 : ℕ)*(y.val/3 : ℕ) ∧
    ((fmul x.val y.val / 3 : ℕ):ZMod 3) =
      (x.val%3 : ℕ)*(y.val/3 : ℕ)+(x.val/3 : ℕ)*(y.val%3 : ℕ)+
        2*(x.val/3 : ℕ)*(y.val/3 : ℕ) := by decide

theorem neg_coefficients : ∀ x : Fin 9,
    ((fneg x.val % 3 : ℕ):ZMod 3) = -((x.val%3 : ℕ):ZMod 3) ∧
    ((fneg x.val / 3 : ℕ):ZMod 3) = -((x.val/3 : ℕ):ZMod 3) := by decide

theorem decode_add (x y : ℕ) (hx : x < 9) (hy : y < 9) :
    decode (fadd x y) = decode x + decode y := by
  obtain ⟨h0,h1⟩ := add_coefficients ⟨x,hx⟩ ⟨y,hy⟩
  unfold decode
  rw [h0,h1]
  simp only [map_add]
  ring

theorem decode_mul (x y : ℕ) (hx : x < 9) (hy : y < 9) :
    decode (fmul x y) = decode x * decode y := by
  obtain ⟨h0,h1⟩ := mul_coefficients ⟨x,hx⟩ ⟨y,hy⟩
  unfold decode
  rw [h0,h1]
  simp only [map_add,map_mul,map_ofNat]
  linear_combination
    -(algebraMap (ZMod 3) K ((x/3:ℕ):ZMod 3)) *
      (algebraMap (ZMod 3) K ((y/3:ℕ):ZMod 3)) * root_relation

theorem decode_neg (x : ℕ) (hx : x < 9) :
    decode (fneg x) = -decode x := by
  obtain ⟨h0,h1⟩ := neg_coefficients ⟨x,hx⟩
  unfold decode
  rw [h0,h1]
  simp only [map_neg]
  ring

theorem decode_zero : decode 0 = 0 := by norm_num [decode]
theorem decode_one : decode 1 = 1 := by norm_num [decode]
theorem decode_four : decode 4 = alpha-2 := by
  have h3 : (3:K) = 0 := by
    have h : (3 : ZMod 3) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 3) K) h
  have h : decode 4 = 1+alpha := by norm_num [decode]
  rw [h]
  linear_combination h3

theorem encode_bound (a b c d : ℕ) (ha : a < 9) (hb : b < 9)
    (hc : c < 9) (hd : d < 9) : encode a b c d < 9^4 := by
  unfold encode
  norm_num
  omega

theorem encode_entries (a b c d : ℕ) (ha : a < 9) (hb : b < 9)
    (hc : c < 9) (hd : d < 9) :
    entry (encode a b c d) 0 = a ∧ entry (encode a b c d) 1 = b ∧
    entry (encode a b c d) 2 = c ∧ entry (encode a b c d) 3 = d := by
  unfold entry encode
  norm_num
  omega

def decodeMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  !![decode (entry n 0), decode (entry n 1);
     decode (entry n 2), decode (entry n 3)]

theorem decodeMatrix_encode (a b c d : ℕ) (ha : a < 9) (hb : b < 9)
    (hc : c < 9) (hd : d < 9) :
    decodeMatrix (encode a b c d) = !![decode a,decode b;decode c,decode d] := by
  obtain ⟨h0,h1,h2,h3⟩ := encode_entries a b c d ha hb hc hd
  simp only [decodeMatrix,h0,h1,h2,h3]

theorem decodeMatrix_mul (n m : ℕ) :
    decodeMatrix (matmul n m) = decodeMatrix n * decodeMatrix m := by
  unfold matmul
  dsimp only
  rw [decodeMatrix_encode _ _ _ _ (fadd_bound ..) (fadd_bound ..)
    (fadd_bound ..) (fadd_bound ..)]
  simp only [decode_add _ _ (fmul_bound ..) (fmul_bound ..),
    decode_mul _ _ (entry_bound ..) (entry_bound ..)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decodeMatrix,Matrix.mul_apply,Fin.sum_univ_two]

theorem decodeMatrix_det (n : ℕ) : decode (matdet n) = (decodeMatrix n).det := by
  unfold matdet
  rw [decode_add _ _ (fmul_bound ..) (fneg_bound ..),
    decode_neg _ (fmul_bound ..),
    decode_mul _ _ (entry_bound ..) (entry_bound ..),
    decode_mul _ _ (entry_bound ..) (entry_bound ..)]
  simp [decodeMatrix,Matrix.det_fin_two_of,sub_eq_add_neg]

theorem decodeMatrix_surjective (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ n : ℕ, n < 9^4 ∧ decodeMatrix n = M := by
  obtain ⟨a,ha⟩ := decode_surjective (M 0 0)
  obtain ⟨b,hb⟩ := decode_surjective (M 0 1)
  obtain ⟨c,hc⟩ := decode_surjective (M 1 0)
  obtain ⟨d,hd⟩ := decode_surjective (M 1 1)
  refine ⟨encode a.val b.val c.val d.val,encode_bound _ _ _ _ a.isLt b.isLt c.isLt d.isLt,?_⟩
  rw [decodeMatrix_encode _ _ _ _ a.isLt b.isLt c.isLt d.isLt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd]

theorem decodeMatrix_A : decodeMatrix generatorA = !![1,1;0,1] := by
  unfold generatorA
  rw [decodeMatrix_encode _ _ _ _ (by decide) (by decide) (by decide) (by decide),
    decode_zero,decode_one]
theorem decodeMatrix_B : decodeMatrix generatorB = !![1,0;alpha-2,1] := by
  unfold generatorB
  rw [decodeMatrix_encode _ _ _ _ (by decide) (by decide) (by decide) (by decide),
    decode_zero,decode_one,decode_four]
theorem decodeMatrix_identity : decodeMatrix identity = 1 := by
  unfold identity
  rw [decodeMatrix_encode _ _ _ _ (by decide) (by decide) (by decide) (by decide),
    decode_zero,decode_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def A : SL(2,K) := ⟨!![1,1;0,1],by simp [Matrix.det_fin_two_of]⟩
def B : SL(2,K) := ⟨!![1,0;alpha-2,1],by simp [Matrix.det_fin_two_of]⟩

def generated : Subgroup (SL(2,K)) := Subgroup.closure {A,B}

theorem decode_word_aux (w : List Bool) (n : ℕ) (g : SL(2,K))
    (hg : g ∈ generated) (he : decodeMatrix n = (g : Matrix (Fin 2) (Fin 2) K)) :
    ∃ h : SL(2,K), h ∈ generated ∧
      decodeMatrix (w.foldl (fun n b => matmul n (if b then generatorB else generatorA)) n) =
        (h : Matrix (Fin 2) (Fin 2) K) := by
  induction w generalizing n g with
  | nil => exact ⟨g,hg,he⟩
  | cons b w ih =>
    cases b
    · apply ih (matmul n generatorA) (g*A)
      · exact generated.mul_mem hg (Subgroup.subset_closure (by simp [generated]))
      · rw [decodeMatrix_mul,he,decodeMatrix_A]
        rfl
    · apply ih (matmul n generatorB) (g*B)
      · exact generated.mul_mem hg (Subgroup.subset_closure (by simp [generated]))
      · rw [decodeMatrix_mul,he,decodeMatrix_B]
        rfl

theorem actual_sl2_generated : generated = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨n,hn,he⟩ := decodeMatrix_surjective (g : Matrix (Fin 2) (Fin 2) K)
  have hdet : decode (matdet n) = decode 1 := by
    rw [decodeMatrix_det,he,decode_one,g.property]
  have hdn : matdet n < 9 := fadd_bound _ _
  have hd : matdet n = 1 := by
    exact congrArg Fin.val (code_injective (a₁ := ⟨matdet n,hdn⟩) (a₂ := ⟨1,by decide⟩) hdet)
  obtain ⟨w,hw⟩ := all_encoded_sl2_generated n hn hd
  obtain ⟨h,hh,hword⟩ := decode_word_aux w identity 1 generated.one_mem
    (by simpa using decodeMatrix_identity)
  change decodeMatrix (evaluateWord w) = (h : Matrix (Fin 2) (Fin 2) K) at hword
  rw [hw,he] at hword
  have hgh : g = h := Subtype.ext hword
  exact hgh.symm ▸ hh

end
end PaperIII.ActualLevelFiveGeneration
