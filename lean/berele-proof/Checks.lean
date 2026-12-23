import Berele

/-! Direct checks with no hook Schur hypothesis. -/

noncomputable section
namespace Berele
open Equiv YoungDiagram Finset

private theorem small_table (n : ℕ) [Unique (Nat.Partition n)] [Unique (Perm (Fin n))]
    (hf : n.factorial = 1) : CharacterTable (n := n) (fun _ _ => 1) := by
  constructor
  · intros; rfl
  · intro p q
    simp [hf, Subsingleton.elim p q]

private theorem empty_vand {k : ℕ} (x : Fin k → ℂ) :
    vand x = ∑ σ : Perm (Fin k), (σ.sign : ℤ) * mono x (fun i => k - 1 - (σ i).val) := by
  have h := Matrix.det_projVandermonde 1 x
  rw [← Matrix.det_transpose, Matrix.det_apply'] at h
  have he (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
  simpa [vand, he, Matrix.projVandermonde_apply, mono, Nat.sub_sub, add_comm] using h.symm

/-- The constant term tests the empty partition, including both axes. -/
theorem degree_zero (k l : ℕ) {R : ℝ} (hR : 1 < R) :
    m' (n := 0) (fun _ _ => 1) default R k l = if k = 0 ∨ l = 0 then 1 else 0 := by
  have empty (p : Nat.Partition 0) : ofPartition p = ⊥ := by
    apply SetLike.ext
    intro c
    have he : (ofPartition p).cells = ∅ := card_eq_zero.mp (card_ofPartition p)
    simp [← mem_cells, he]
  have jp : HookSchurFormula (n := 0) (fun _ _ => 1) k l := by
    intro p x y
    have h0 : (⊥ : YoungDiagram).transpose = ⊥ := by ext; simp
    have hr (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
      simp [rowLen_eq_card, row]
    simp [HS, powers, Equiv.Perm.parts_partition, numerator, empty, InHook, h0,
      weight, hr, empty_vand, Perms, Fintype.sum_prod_type, sum_mul_sum, sign, Function.comp_def]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [m'_typical hR (small_table 0 rfl) jp]
  have t : Typical ⊥ k l ↔ k = 0 ∨ l = 0 := by
    constructor
    · intro h
      by_contra! hn
      exact notMem_bot _ (h 0 (Nat.pos_of_ne_zero hn.1) 0 (Nat.pos_of_ne_zero hn.2))
    · rintro (rfl | rfl)
      · exact typical_zero_left _ _
      · exact typical_zero_right _ _
  simp [empty, t, gamma, InHook]

/-- The one-box partition is typical in the one-by-one hook. -/
theorem degree_one {R : ℝ} (hR : 1 < R) :
    m' (n := 1) (fun _ _ => 1) default R 1 1 = 1 := by
  have cell (p : Nat.Partition 1) (i j : ℕ) : (i, j) ∈ ofPartition p ↔ i = 0 ∧ j = 0 := by
    obtain ⟨⟨r,s⟩, h⟩ := card_eq_one.mp (show (ofPartition p).cells.card = 1 from card_ofPartition _)
    have h0 := (ofPartition p).up_left_mem (Nat.zero_le r) (Nat.zero_le s)
      (show (r,s) ∈ ofPartition p by simp [← mem_cells, h])
    rw [← mem_cells, h, mem_singleton] at h0
    simp [← mem_cells, h, ← h0]
  have jp : HookSchurFormula (n := 1) (fun _ _ => 1) 1 1 := by
    intro p x y
    have hr : (ofPartition p).rowLen 0 ≤ 1 := not_lt.mp (by rw [← mem_iff_lt_rowLen]; simp [cell])
    have hc : (ofPartition p).transpose.rowLen 0 ≤ 1 := not_lt.mp (by
      rw [← mem_iff_lt_rowLen]; simp [cell])
    rw [rowLen_transpose] at hc
    have he (σ : Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
    simp [HS, powers, Perm.parts_partition, numerator, InHook, vand, prod_filter, cell,
      mono, weight, Nat.sub_eq_zero_of_le hr, Nat.sub_eq_zero_of_le hc, sign, he]
  rw [m'_typical hR (small_table 1 rfl) jp]
  simp [gamma, typical_iff, InHook, cell]

end Berele
