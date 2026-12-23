import Mathlib

/-! Hook diagrams and the exponents in the two Schur alternants. -/

namespace Berele

open YoungDiagram

/-- Row and column indices start at zero. -/
def InHook (μ : YoungDiagram) (k l : ℕ) : Prop := (k, l) ∉ μ

/-- The diagram covers the full rectangle. Hook membership is imposed separately. -/
def Typical (μ : YoungDiagram) (k l : ℕ) : Prop :=
  ∀ i < k, ∀ j < l, (i, j) ∈ μ

variable {μ ν : YoungDiagram} {k l : ℕ}

theorem typical_iff (μ : YoungDiagram) (k l : ℕ) :
    Typical μ (k + 1) (l + 1) ↔ ¬ InHook μ k l := by
  rw [InHook, not_not]
  exact ⟨fun h => h k (Nat.lt_succ_self _) l (Nat.lt_succ_self _),
    fun h _ hi _ hj => μ.up_left_mem (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) h⟩

theorem inHook_mono (h : InHook μ k l) : InHook μ (k + 1) (l + 1) :=
  fun hm => h (μ.up_left_mem (Nat.le_succ _) (Nat.le_succ _) hm)

theorem typical_zero_left (μ : YoungDiagram) (l : ℕ) : Typical μ 0 l :=
  fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem typical_zero_right (μ : YoungDiagram) (k : ℕ) : Typical μ k 0 :=
  fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim

theorem Typical.transpose (h : Typical μ k l) : Typical μ.transpose l k :=
  fun j hj i hi => mem_transpose.mpr (h i hi j hj)

theorem Typical.le_rowLen (h : Typical μ k l) {i : ℕ} (hi : i < k) : l ≤ μ.rowLen i := by
  by_contra! hlt
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp (h i hi _ hlt))

theorem not_typical_row (h : ¬ Typical μ k l) :
    ∃ i : Fin k, k - 1 - i.val = 0 ∧ μ.rowLen i < l := by
  unfold Typical at h
  push Not at h
  obtain ⟨i, hi, j, hj, hm⟩ := h
  rw [mem_iff_lt_rowLen] at hm
  refine ⟨⟨k - 1, by omega⟩, Nat.sub_self _, ?_⟩
  exact (μ.rowLen_anti i (k - 1) (by omega)).trans_lt ((not_lt.mp hm).trans_lt hj)

/-- Shifted arm lengths. Applying this to the transpose gives the shifted legs. -/
def weight (μ : YoungDiagram) (k l : ℕ) (i : Fin k) : ℕ :=
  μ.rowLen i - l + (k - 1 - i.val)

theorem weight_strictAnti (μ : YoungDiagram) (k l : ℕ) : StrictAnti (weight μ k l) := by
  intro i j hij
  have := μ.rowLen_anti i j (Fin.le_iff_val_le_val.mp hij.le)
  unfold weight
  omega

private theorem rows_of_weight {σ σ' : Equiv.Perm (Fin k)}
    (tμ : Typical μ k l) (tν : Typical ν k l)
    (hx : ∀ i, weight μ k l (σ i) = weight ν k l (σ' i)) :
    σ = σ' ∧ ∀ i < k, μ.rowLen i = ν.rowLen i := by
  have hmono : StrictMono (fun i => σ' (σ.symm i)) := by
    intro i j hij
    apply (weight_strictAnti ν k l).lt_iff_gt.mp
    rw [← hx, ← hx, σ.apply_symm_apply, σ.apply_symm_apply]
    exact weight_strictAnti μ k l hij
  have hs : σ = σ' := by
    apply Equiv.ext
    intro i
    simpa using (hmono.apply_eq (x := σ i)).symm
  refine ⟨hs, fun i hi => ?_⟩
  subst σ'
  have hw := hx (σ.symm ⟨i, hi⟩)
  simp only [σ.apply_symm_apply, weight] at hw
  have := tμ.le_rowLen hi
  have := tν.le_rowLen hi
  omega

/-- Equality of the permuted exponents fixes both the diagram and the permutations. -/
theorem weight_ext {σ σ' : Equiv.Perm (Fin k)} {τ τ' : Equiv.Perm (Fin l)}
    (hμ : InHook μ k l) (hν : InHook ν k l) (tμ : Typical μ k l) (tν : Typical ν k l)
    (hx : ∀ i, weight μ k l (σ i) = weight ν k l (σ' i))
    (hy : ∀ j, weight μ.transpose l k (τ j) = weight ν.transpose l k (τ' j)) :
    μ = ν ∧ σ = σ' ∧ τ = τ' := by
  obtain ⟨hs, rows⟩ := rows_of_weight tμ tν hx
  obtain ⟨ht, cols⟩ := rows_of_weight tμ.transpose tν.transpose hy
  refine ⟨SetLike.ext ?_, hs, ht⟩
  rintro ⟨i, j⟩
  by_cases hi : i < k
  · rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rows i hi]
  by_cases hj : j < l
  · simp only [rowLen_transpose] at cols
    rw [mem_iff_lt_colLen, mem_iff_lt_colLen, cols j hj]
  exact iff_of_false (fun h => hμ (μ.up_left_mem (not_lt.mp hi) (not_lt.mp hj) h))
    (fun h => hν (ν.up_left_mem (not_lt.mp hi) (not_lt.mp hj) h))

end Berele
