import HookSchur

/-! Berele's product over cells with the two alphabets extended by zero. -/

noncomputable section
namespace Berele
open YoungDiagram Finset
open scoped Classical

variable {k l : ℕ} {μ : YoungDiagram}

def cellProduct (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) : ℂ :=
  ∏ c ∈ μ.cells, ((if h : c.1 < k then x ⟨c.1, h⟩ else 0) +
    (if h : c.2 < l then y ⟨c.2, h⟩ else 0))

theorem cellProduct_zero (h : ¬ InHook μ k l) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    cellProduct μ x y = 0 := by
  apply prod_eq_zero ((mem_cells (μ := μ) (k, l)).mpr (not_not.mp h))
  simp

private lemma row_product (μ : YoungDiagram) (k l : ℕ) (f : ℕ → ℂ) :
    (∏ c ∈ μ.cells, if c.1 < k ∧ l ≤ c.2 then f c.1 else 1) =
      ∏ i : Fin k, f i ^ (μ.rowLen i - l) := by
  rw [← prod_filter, Fin.prod_univ_eq_prod_range (fun i => f i ^ (μ.rowLen i - l))]
  have ht : ∀ c ∈ μ.cells.filter (fun c => c.1 < k ∧ l ≤ c.2), c.1 ∈ range k :=
    fun _ hc => mem_range.mpr (mem_filter.mp hc).2.1
  rw [← prod_fiberwise_of_maps_to ht]
  refine prod_congr rfl fun i hi => ?_
  have hr : {c ∈ μ.cells.filter (fun c => c.1 < k ∧ l ≤ c.2) | c.1 = i} =
      {i} ×ˢ Ico l (μ.rowLen i) := by
    ext ⟨a, b⟩
    by_cases ha : a = i
    · simp [ha, mem_range.mp hi, mem_iff_lt_rowLen, and_comm]
    · simp [ha, Ne.symm ha]
  rw [hr, prod_product]
  simp

theorem cellProduct_eq (h : InHook μ k l) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    cellProduct μ x y = mono x (fun i => μ.rowLen i - l) *
      mono y (fun j => μ.transpose.rowLen j - k) *
      ∏ i, ∏ j, if (i.val, j.val) ∈ μ then x i + y j else 1 := by
  let X (i : ℕ) := if h : i < k then x ⟨i, h⟩ else 0
  let Y (j : ℕ) := if h : j < l then y ⟨j, h⟩ else 0
  have hx : (∏ c ∈ μ.cells, if c.1 < k ∧ l ≤ c.2 then X c.1 else 1) =
      mono x (fun i => μ.rowLen i - l) := by
    rw [row_product]
    simp [mono, X]
  have hy : (∏ c ∈ μ.cells, if c.2 < l ∧ k ≤ c.1 then Y c.2 else 1) =
      mono y (fun j => μ.transpose.rowLen j - k) := by
    refine Eq.trans (prod_equiv (Equiv.prodComm _ _) (t := μ.transpose.cells)
      (g := fun c => if c.1 < l ∧ k ≤ c.2 then Y c.1 else 1)
      (fun c => by simp) (fun c _ => rfl)) ?_
    rw [row_product]
    simp [mono, Y]
  have hxy : (∏ c ∈ μ.cells, if c.1 < k ∧ c.2 < l then X c.1 + Y c.2 else 1) =
      ∏ i, ∏ j, if (i.val, j.val) ∈ μ then x i + y j else 1 := by
    have hr : {c ∈ μ.cells | c.1 < k ∧ c.2 < l} =
        {c ∈ range k ×ˢ range l | c ∈ μ} := by
      ext c
      simp [and_comm]
    rw [← prod_filter, hr, prod_filter, prod_product]
    rw [← Fin.prod_univ_eq_prod_range]
    simp_rw [← Fin.prod_univ_eq_prod_range]
    simp [X, Y]
  rw [← hx, ← hy, ← hxy, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun ⟨i, j⟩ hc => ?_
  by_cases hi : i < k <;> by_cases hj : j < l
  · simp [X, Y, hi, hj, hi.not_ge, hj.not_ge]
  · simp [X, Y, hi, hj, not_lt.mp hj]
  · simp [X, Y, hi, hj, not_lt.mp hi]
  · exact (h (μ.up_left_mem (not_lt.mp hi) (not_lt.mp hj) ((mem_cells _).mp hc))).elim

end Berele
