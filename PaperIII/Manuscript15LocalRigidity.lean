import PaperIII.ArchiveRigidity
import PaperIII.Manuscript15IntegralTriple

/-! Use the previously verified rigidity theorem to identify the
entire triple once actual local monodromy classes have been supplied.
No assertion that the actual geometric classes have been proved here. -/
namespace PaperIII.Manuscript15LocalRigidity
open Matrix LemmaMonodromy
noncomputable section

theorem local_triple_normal_form {K : Type*} [Field K]
    (A B C : Module.End K (Fin 2 → K))
    (hA : (A-1)^2 = 0) (hB : (B-1)^2 = 0) (hBne : B ≠ 1)
    (hirr : ∀ v, A v = v → B v = v → v = 0)
    (hprod : A*B*C = 1) (t : K)
    (ht : LinearMap.trace K (Fin 2 → K) C = t) :
    ∃ b : Module.Basis (Fin 2) K (Fin 2 → K),
      LinearMap.toMatrix b b A = U0 ∧
      LinearMap.toMatrix b b B = U1 t ∧
      LinearMap.toMatrix b b C = Uinf t := by
  have ht' : LinearMap.trace K (Fin 2 → K) (A*B) = t :=
    (ArchiveRigidity.trace_third_eq_trace_product A B C hA hB hBne hirr hprod).symm.trans ht
  obtain ⟨b,h0,h1⟩ := ArchiveRigidity.exists_basis_unipotent_pair_trace A B hA hB hBne hirr
  rw [ht'] at h1
  refine ⟨b,h0,h1,?_⟩
  have h := congrArg (LinearMap.toMatrix b b) hprod
  have hprod' : U0 * U1 t * LinearMap.toMatrix b b C = 1 := by
    simpa only [LinearMap.toMatrix_mul,LinearMap.toMatrix_one,h0,h1] using h
  have hstd := triple_product t
  have hu : IsUnit ((U0 : Matrix (Fin 2) (Fin 2) K)*U1 t).det := by
    rw [Matrix.det_mul,(triple_det t).1,(triple_det t).2.1,mul_one]
    exact isUnit_one
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => (U0*U1 t)⁻¹*M)
    (hprod'.trans hstd.symm)
  simpa only [← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul] using he

end
end PaperIII.Manuscript15LocalRigidity
