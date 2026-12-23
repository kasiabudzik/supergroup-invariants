import Cauchy
import Frobenius

/-! Coefficients of the geometric series in the Cauchy determinant. -/

namespace Berele
open Finset PowerSeries Equiv YoungDiagram
open scoped Classical

theorem coeff_geometric_prod {k : ℕ} (x t : Fin k → ℂ) (d : ℕ) :
    coeff d (∏ i, (1 - C (x i * t i) * X : ℂ⟦X⟧)⁻¹) =
      ∑ a ∈ finsuppAntidiag (univ : Finset (Fin k)) d,
        mono x (fun i => a i) * mono t (fun i => a i) := by
  have hc (z : ℂ) (n : ℕ) : coeff n (1 - C z * X : ℂ⟦X⟧)⁻¹ = z ^ n := by
    induction n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) (PowerSeries.mul_inv_cancel (1 - C z * X) (by simp))
      rw [sub_mul, one_mul, mul_right_comm (C z), map_sub, coeff_succ_mul_X, coeff_C_mul, ih,
        coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at h
      exact (sub_eq_zero.mp h).trans (pow_succ' _ _).symm
  rw [coeff_prod]
  simp only [hc, mul_pow, prod_mul_distrib, mono]

/-- Frobenius extraction selects the unique exponent vector of shifted row lengths. -/
theorem extract_geometric_det {n k : ℕ} (hk : n ≤ k) (p : Nat.Partition n) (x : Fin k → ℂ) :
    extract k p (fun t => coeff (n + ∑ i : Fin k, (k - 1 - i.val))
      (Matrix.of fun i j => (1 - C (x i * t j) * X : ℂ⟦X⟧)⁻¹).det) =
      numerator (ofPartition p) x (0 : Fin 0 → ℂ) := by
  let d := n + ∑ i : Fin k, (k - 1 - i.val)
  let s := finsuppAntidiag (univ : Finset (Fin k)) d
  let w := Finsupp.equivFunOnFinite.symm (weight (ofPartition p) k 0)
  have hm : w ∈ s := mem_finsuppAntidiag.mpr ⟨sum_weight hk p, subset_univ _⟩
  have he : (fun t : Fin k → ℂ => coeff d
      (Matrix.of fun i j => (1 - C (x i * t j) * X : ℂ⟦X⟧)⁻¹).det) =
      ∑ σ : Perm (Fin k), ((σ.sign : ℤ) : ℂ) •
        ∑ a ∈ s, mono (x ∘ σ) a • (fun t => mono t a) := by
    funext t
    simp only [Matrix.det_apply', Matrix.of_apply, map_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [← map_intCast (C : ℂ →+* ℂ⟦X⟧), coeff_C_mul]
    exact congrArg _ (coeff_geometric_prod (x ∘ σ) t d)
  rw [he, map_sum, numerator_ordinary hk]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [map_smul, map_sum, smul_eq_mul, extract_mono]
  rw [sum_eq_single_of_mem w hm]
  · have hσ : mono (x ∘ σ) w = mono x (weight (ofPartition p) k 0 ∘ σ.symm) := by
      simpa only [mono, Function.comp_apply, Equiv.symm_apply_apply, w,
        Finsupp.equivFunOnFinite_symm_apply_apply] using
        (Equiv.prod_comp σ (fun i => x i ^ weight (ofPartition p) k 0 (σ.symm i)))
    rw [hσ]
    simp [w]
  · intro a _ ha
    have hh : (fun i => a i) ≠ weight (ofPartition p) k 0 := by
      exact fun h => ha (Finsupp.ext (congrFun h))
    simp [hh]

end Berele
