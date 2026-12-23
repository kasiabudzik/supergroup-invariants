import Cauchy
import Frobenius

/-! Extraction in the ordinary Cauchy kernel and orthogonality of Frobenius's rows. -/

namespace Berele
open YoungDiagram Finset PowerSeries
open scoped Classical

variable {n : ℕ}

theorem extract_cauchy (k : ℕ) (p : Nat.Partition n) (x : Fin k → ℂ) :
    extract k p (fun t => coeff (n + ∑ i : Fin k, (k - 1 - i.val))
      (cauchyProduct x (0 : Fin 0 → ℂ) t (0 : Fin 0 → ℂ) * C (vand x * vand t) *
        X ^ (∑ i : Fin k, (k - 1 - i.val)))) =
      HS (frobenius k) p x (0 : Fin 0 → ℂ) * vand x := by
  have he (t : Fin k → ℂ) :
      coeff (n + ∑ i : Fin k, (k - 1 - i.val))
        (cauchyProduct x (0 : Fin 0 → ℂ) t (0 : Fin 0 → ℂ) * C (vand x * vand t) *
          X ^ (∑ i : Fin k, (k - 1 - i.val))) =
      (∑ π : Equiv.Perm (Fin n),
        ((n.factorial : ℂ)⁻¹ * powers π x (0 : Fin 0 → ℂ) * vand x) •
          (fun z => powers π z (0 : Fin 0 → ℂ) * vand z)) t := by
    rw [coeff_mul_X_pow, coeff_mul_C, coeff_cauchyProduct_powers, sum_mul, Finset.sum_apply]
    exact sum_congr rfl fun π _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [funext he, map_sum, HS, sum_mul]
  exact sum_congr rfl fun π _ => by rw [map_smul, smul_eq_mul, frobenius]; ring

/-- Extracting in the second alphabet gives row orthogonality. -/
theorem frobenius_table_of_ordinary (h : HookSchurFormula (@frobenius n n) n 0) :
    CharacterTable (@frobenius n n) := by
  refine ⟨fun p _ _ => frobenius_invariant n p, fun p q => ?_⟩
  have he (x : Fin n → ℂ) :
      (∑ π : Equiv.Perm (Fin n), ((n.factorial : ℂ)⁻¹ * frobenius n p π) •
        (fun z => powers π z (0 : Fin 0 → ℂ) * vand z)) x =
        numerator (ofPartition p) x (0 : Fin 0 → ℂ) := by
    rw [← h, HS, show vand (0 : Fin 0 → ℂ) = 1 by simp [vand], mul_one, sum_mul, Finset.sum_apply]
    exact sum_congr rfl fun π _ => by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have ht := congrArg (extract n q) (funext he)
  rw [extract_numerator le_rfl, map_sum] at ht
  simpa only [map_smul, smul_eq_mul, frobenius, eq_comm (a := q) (b := p)] using ht

end Berele
