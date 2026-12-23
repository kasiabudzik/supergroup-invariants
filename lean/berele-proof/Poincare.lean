import Berele
import Cauchy

/-!
Berele, equations (4)–(5). The formal variable records total degree.
All entries of both alphabets are independent arbitrary complex parameters.
Integration takes each homogeneous coefficient separately.
-/

noncomputable section
namespace Berele
open Finset PowerSeries

variable {α β : Type*} [Fintype α] [Fintype β] {R : ℝ} {k l n : ℕ}

/-- The multiplicity expansion in the two alphabets. -/
def P (χ : ∀ n, Characters n) (k l : ℕ) (t : α → ℂ) (w : β → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ p, m (χ n) p k l * HS (χ n) p t w

/-- Theorem 1, including both numerator and both denominator products. -/
def P' (R : ℝ) (k l : ℕ) (t : α → ℂ) (w : β → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n =>
    contour 1 (fun y : Fin l → ℂ => contour R (fun x : Fin k → ℂ =>
      coeff n (cauchyProduct (Z₀ x y x⁻¹ y⁻¹) (Z₁ x y x⁻¹ y⁻¹) t w) * delta x y)) /
    ((k.factorial : ℂ) * l.factorial)

theorem coeff_P' {χ : Characters n} (hR : 1 < R) (ht : CharacterTable χ)
    (hj : HookSchurFormula χ k l) (t : α → ℂ) (w : β → ℂ) :
    coeff n (P' R k l t w) = ∑ p, m' χ p R k l * HS χ p t w := by
  rw [P', coeff_mk]
  let f (x : Fin k → ℂ) (y : Fin l → ℂ) :=
    coeff n (cauchyProduct (Z₀ x y x⁻¹ y⁻¹) (Z₁ x y x⁻¹ y⁻¹) t w) * delta x y
  have he (x : Fin k → ℂ) (y : Fin l → ℂ) :
      f x y = ∑ p, HS χ p t w * integrand χ p x y := by
    unfold f integrand
    rw [coeff_cauchyProduct ht, sum_mul]
    exact sum_congr rfl fun p _ => by ring
  have hc (p : Nat.Partition n) :
      Continuous (fun z : Angles k l => HS χ p t w * integrand χ p (u R z)⁻¹ (v z)) :=
    continuous_const.mul (continuous_integrand hR ht hj p)
  have hf : Continuous (fun z : Angles k l => f (u R z)⁻¹ (v z)) := by
    simp_rw [he]
    exact continuous_finsetSum _ fun p _ => hc p
  change contour 1 (fun y => contour R (fun x => f x y)) / _ = _
  rw [← avg_eq_contour hR f hf]
  simp_rw [he]
  rw [avg_sum _ (fun p _ => hc p), sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [avg_const_mul, m', ← avg_eq_contour hR (integrand χ p) (continuous_integrand hR ht hj p)]
  ring

variable {χ : ∀ n, Characters n}

/-- Difference form of the Poincaré series identity. -/
theorem poincare_difference (hR : 1 < R) (ht : ∀ n, CharacterTable (χ n))
    (hj : ∀ n, HookSchurFormula (χ n) (k + 1) (l + 1)) (t : α → ℂ) (w : β → ℂ) :
    P' R (k + 1) (l + 1) t w = P χ (k + 1) (l + 1) t w - P χ k l t w := by
  ext n
  rw [coeff_P' hR (ht n) (hj n), map_sub, P, P, coeff_mk, coeff_mk, ← sum_sub_distrib]
  simp only [budzik hR (ht n) (hj n), sub_mul]

/-- Equation (5), as an identity of formal power series. -/
theorem poincare_sum (hR : 1 < R) (ht : ∀ n, CharacterTable (χ n))
    (hj : ∀ n k l, HookSchurFormula (χ n) k l) (k l : ℕ) (t : α → ℂ) (w : β → ℂ) :
    P χ k l t w = ∑ i ∈ range (min k l + 1), P' R (k - i) (l - i) t w := by
  ext n
  rw [P, coeff_mk, map_sum]
  simp_rw [multiplicity_sum hR (ht n) (hj n) _ k l, sum_mul, coeff_P' hR (ht n) (hj n _ _)]
  rw [sum_comm]

/-- Equation (4). An empty second alphabet gives ordinary Schur functions. -/
theorem poincare_ordinary (hR : 1 < R) (ht : ∀ n, CharacterTable (χ n))
    (hj : ∀ n k l, HookSchurFormula (χ n) k l) (k l : ℕ) (t : α → ℂ) :
    P χ k l t (Fin.elim0 : Fin 0 → ℂ) =
      ∑ i ∈ range (min k l + 1), P' R (k - i) (l - i) t (Fin.elim0 : Fin 0 → ℂ) :=
  poincare_sum hR ht hj k l t _

/-- Theorem 1 in each homogeneous degree for the Frobenius rows. -/
theorem coeff_P'_frobenius (hR : 1 < R) (n k l : ℕ) (t : α → ℂ) (w : β → ℂ) :
    coeff n (P' R k l t w) =
      ∑ p : Nat.Partition n, m' (frobenius n) p R k l * HS (frobenius n) p t w :=
  coeff_P' hR (characterTable_frobenius n) (jozefiak_pragacz n k l) t w

/-- Difference form for the Frobenius character table. -/
theorem poincare_difference_frobenius (hR : 1 < R) (k l : ℕ) (t : α → ℂ) (w : β → ℂ) :
    P' R (k + 1) (l + 1) t w =
      P (fun n => frobenius n) (k + 1) (l + 1) t w - P (fun n => frobenius n) k l t w :=
  poincare_difference hR characterTable_frobenius (fun n => jozefiak_pragacz n _ _) t w

/-- Equation (4) for the Frobenius character table. -/
theorem poincare_ordinary_frobenius (hR : 1 < R) (k l : ℕ) (t : α → ℂ) :
    P (fun n => frobenius n) k l t (Fin.elim0 : Fin 0 → ℂ) =
      ∑ i ∈ range (min k l + 1), P' R (k - i) (l - i) t (Fin.elim0 : Fin 0 → ℂ) :=
  poincare_ordinary hR characterTable_frobenius jozefiak_pragacz k l t

/-- Equation (5) for the Frobenius character table. -/
theorem poincare_sum_frobenius (hR : 1 < R) (k l : ℕ) (t : α → ℂ) (w : β → ℂ) :
    P (fun n => frobenius n) k l t w =
      ∑ i ∈ range (min k l + 1), P' R (k - i) (l - i) t w :=
  poincare_sum hR characterTable_frobenius jozefiak_pragacz k l t w

end Berele
