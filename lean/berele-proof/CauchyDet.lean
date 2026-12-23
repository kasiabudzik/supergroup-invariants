import Cauchy
import HookSchur

/-! Cauchy's determinant over power series. The factorization by evaluation
of polynomials adapts the argument of BudzikGaiotto/CauchyDet.lean. -/

noncomputable section
namespace Berele

open Finset Matrix PowerSeries

variable {k : ℕ}

private lemma prod_off_diag {R : Type*} [CommMonoid R] (f : Fin k → Fin k → R) :
    (∏ i, ∏ j ∈ univ.erase i, f i j) = ∏ i, ∏ j > i, f i j * f j i := by
  have h (i : Fin k) : univ.erase i = univ.filter (· ≠ i) := by ext; simp
  have he (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
  simp only [h, he, prod_filter, prod_mul_distrib]
  rw [prod_comm (f := fun i j => if i < j then f j i else 1)]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hl | rfl | hl
  · simp [hl, hl.ne', hl.not_gt]
  · simp
  · simp [hl, hl.ne, hl.not_gt]

private lemma det_factors {R : Type*} [CommRing R] [IsDomain R] (a : Fin k → R) :
    ∃ c : R, ∀ b : Fin k → R,
      (Matrix.of fun i j => ∏ l ∈ univ.erase i, (1 - a l * b j)).det =
        (vandermonde b).det * c := by
  let p (i : Fin k) := ∏ l ∈ univ.erase i, (1 - Polynomial.C (a l) * Polynomial.X)
  have hd (i : Fin k) : (p i).natDegree < k := by
    refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
    have h (l : Fin k) : (1 - Polynomial.C (a l) * Polynomial.X).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      exact max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
    refine (sum_le_sum (s := univ.erase i) (fun l _ => h l)).trans_lt ?_
    simp [card_erase_of_mem, show 0 < k from i.pos]
  let M := Matrix.of fun i j : Fin k => (p j).coeff i
  refine ⟨M.det, fun b => ?_⟩
  rw [← Matrix.det_mul, ← Matrix.det_transpose (Matrix.of _)]
  congr 1
  ext i j
  change (∏ l ∈ univ.erase j, (1 - a l * b i)) = _
  have he : (p j).eval (b i) = ∏ l ∈ univ.erase j, (1 - a l * b i) := by
    simp [p, Polynomial.eval_prod]
  rw [← he, Matrix.mul_apply, Polynomial.eval, Polynomial.eval₂_eq_sum]
  rw [Polynomial.sum_eq_of_subset _ (fun t => zero_mul ((b i) ^ t))
    (Polynomial.supp_subset_range (hd j)), ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun t _ => by simp [M, vandermonde, mul_comm]

private lemma det_cleared (x : Fin k → ℂ) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (b : Fin k → ℂ⟦X⟧) :
    (Matrix.of fun i j => ∏ l ∈ univ.erase i, (1 - C (x l) * b j)).det =
      (vandermonde b).det * C (vandermonde x).det := by
  obtain ⟨c, h⟩ := det_factors (fun i => (C (x i) : ℂ⟦X⟧))
  let a (i) := (C ((x i)⁻¹) : ℂ⟦X⟧)
  have ha : Function.Injective a := C_injective.comp (inv_injective.comp hx)
  have he : (Matrix.of fun i j => ∏ l ∈ univ.erase i, (1 - C (x l) * a j)) =
      Matrix.diagonal (fun i => ∏ l ∈ univ.erase i, (1 - C (x l) * a i)) := by
    ext i j : 1
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    split
    next hij => rw [hij]
    next hij =>
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩)
      simp [a, ← map_mul, hx0]
  rw [h]
  congr 1
  apply mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  rw [← h, he, Matrix.det_diagonal, prod_off_diag (fun i j => 1 - C (x j) * a i),
    Matrix.det_vandermonde, Matrix.det_vandermonde]
  simp only [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [a, ← map_mul, ← map_one (C (R := ℂ)), ← map_sub]
  congr 1
  field_simp [hx0]

/-- Cauchy's determinant with a variable for total degree. -/
theorem cauchy_det (x t : Fin k → ℂ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j => (1 - C (x i * t j) * X : ℂ⟦X⟧)⁻¹).det =
      cauchyProduct x (0 : Fin 0 → ℂ) t (0 : Fin 0 → ℂ) *
      C (vand x * vand t) * X ^ (∑ i : Fin k, (k - 1 - i.val)) := by
  let b (j) := (C (t j) * X : ℂ⟦X⟧)
  let f (i j) := 1 - C (x i) * b j
  let v (j) := ∏ i, (f i j)⁻¹
  let M := Matrix.of fun i j => ∏ l ∈ univ.erase i, f l j
  have he : (Matrix.of fun i j => (1 - C (x i * t j) * X : ℂ⟦X⟧)⁻¹) =
      Matrix.of fun i j => v j * M i j := by
    ext i j : 1
    simp only [Matrix.of_apply, v, M, map_mul, mul_assoc]
    rw [← univ.mul_prod_erase (fun l => (f l j)⁻¹) (mem_univ i), mul_assoc,
      ← prod_mul_distrib, prod_eq_one (fun l _ => PowerSeries.inv_mul_cancel _ (by simp [f, b])),
      mul_one]
  have hv : (∏ j, v j) = cauchyProduct x (0 : Fin 0 → ℂ) t (0 : Fin 0 → ℂ) := by
    unfold v
    rw [prod_comm]
    simp [cauchyProduct, f, b, mul_assoc]
  rw [he, Matrix.det_mul_row, hv, show M.det = _ from det_cleared x hx hx0 b,
    mul_assoc (cauchyProduct _ _ _ _)]
  congr 1
  have hi (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, vand, vand]
  simp only [← hi, map_prod, map_mul, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.card_Ioi i, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [b, map_sub]
  ring

end Berele
