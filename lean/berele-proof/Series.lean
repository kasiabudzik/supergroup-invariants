import Rosas

/-! Summation over hook sizes and the homogeneous Cauchy identity. -/

noncomputable section
namespace Berele
open Equiv Finset

/-- Telescoping along the diagonal of hook sizes, including the final axis term. -/
theorem telescope (M I : ℕ → ℕ → ℂ)
    (step : ∀ k l, I (k + 1) (l + 1) = M (k + 1) (l + 1) - M k l)
    (left : ∀ l, I 0 l = M 0 l) (right : ∀ k, I k 0 = M k 0) (k l : ℕ) :
    M k l = ∑ i ∈ range (min k l + 1), I (k - i) (l - i) := by
  induction k generalizing l with
  | zero => simp [left]
  | succ k ih =>
    cases l with
    | zero => simp [right]
    | succ l =>
      rw [Nat.succ_min_succ, sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, step, ← ih]
      ring

variable {n : ℕ} {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Degreewise Cauchy identity in cycle-index form. -/
theorem cauchy {χ : Characters n} (h : CharacterTable χ)
    (x : α → ℂ) (y : β → ℂ) (t : γ → ℂ) (w : δ → ℂ) :
    (∑ p, HS χ p x y * HS χ p t w) =
      ∑ π : Perm (Fin n), (n.factorial : ℂ)⁻¹ * powers π x y * powers π t w := by
  conv_lhs =>
    enter [2, p, 1]
    rw [HS]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [h.powers_eq t w π, mul_sum]
  exact sum_congr rfl fun p _ => by ring

end Berele
