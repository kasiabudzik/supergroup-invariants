import Mathlib

/-! The Weyl factor in Berele's equation (2). -/

noncomputable section
namespace Berele
open Finset

variable {k l : ℕ}

def vand (x : Fin k → ℂ) : ℂ := ∏ i, ∏ j ∈ univ.filter (i < ·), (x i - x j)

def rect (x : Fin k → ℂ) (y : Fin l → ℂ) : ℂ := ∏ i, ∏ j, (x i + y j)

def delta (x : Fin k → ℂ) (y : Fin l → ℂ) : ℂ :=
  ((∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - x i / x j)) *
   (∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - y i / y j))) /
  ∏ i, ∏ j, ((1 + x i / y j) * (1 + y j / x i))

private theorem vand_pair {x : Fin k → ℂ} (hx : ∀ i, x i ≠ 0) :
    (∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - x i / x j)) = vand x * vand x⁻¹ := by
  have h (i j : Fin k) :
      (if i ≠ j then 1 - x i / x j else 1) =
      (if i < j then 1 - x i / x j else 1) * (if j < i then 1 - x i / x j else 1) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  simp only [prod_filter, h, prod_mul_distrib]
  rw [prod_comm (f := fun i j => if j < i then 1 - x i / x j else 1)]
  simp only [vand, prod_filter, Pi.inv_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split
  · field_simp [hx]
  · rfl

theorem delta_eq {x : Fin k → ℂ} {y : Fin l → ℂ} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) :
    delta x y = (vand x * vand y / rect x y) * (vand y⁻¹ * vand x⁻¹ / rect y⁻¹ x⁻¹) := by
  have hd : (∏ i, ∏ j, ((1 + x i / y j) * (1 + y j / x i))) = rect x y * rect y⁻¹ x⁻¹ := by
    unfold rect
    rw [prod_comm (f := fun j i => y⁻¹ j + x⁻¹ i)]
    simp only [← prod_mul_distrib, Pi.inv_apply]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    field_simp [hx, hy]
    ring
  rw [delta, vand_pair hx, vand_pair hy, hd, div_mul_div_comm]
  ring

end Berele
