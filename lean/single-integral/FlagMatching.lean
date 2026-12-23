import FlagVacuum

/-! A nonzero vacuum forces alternation. A unit vacuum also determines
which u and v positions are paired. -/

noncomputable section
namespace Interlaced
open Finset Matrix

variable {k : ℕ} {r s : Fin k → ℝ}

/-- Each interval starts with its u radius and ends before the next one starts. -/
def Paired (r s : Fin k → ℝ) : Prop :=
  (∀ i, r i < s i) ∧ ∀ i j, r i < r j → s i < r j

private lemma matching (h : Circles r s) (hd : (orderMatrix r s).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Paired r (s ∘ σ) := by
  have hp (i : Fin k) : ∃ j, r i < s j ∧ ∀ l, r i < r l → s j < r l := by
    have hn : (univ.filter fun j => r i < s j).Nonempty := by
      by_contra he
      apply hd
      apply det_eq_zero_of_row_eq_zero i
      intro j
      have hh : ¬r i < s j := fun hj => he ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      simp [orderMatrix, hh]
    obtain ⟨j,hj,hmin⟩ := exists_min_image _ s hn
    refine ⟨j, (mem_filter.mp hj).2, ?_⟩
    intro l hl
    by_contra! hh
    have hlt := lt_of_le_of_ne hh (h.apart l j)
    apply hd
    apply det_zero_of_row_eq (show i ≠ l from ne_of_apply_ne r hl.ne)
    funext a
    have he : r i < s a ↔ r l < s a :=
      ⟨fun ha => hlt.trans_le (hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩)), hl.trans⟩
    simp only [orderMatrix, Matrix.of_apply, he]
  choose f hf using hp
  have hi : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy (r i) (r j) with hl|he|hl
    · exact False.elim ((hf i).2 j hl |>.not_ge ((hf j).1.le.trans_eq (congrArg s hij.symm)))
    · exact h.injLeft he
    · exact False.elim ((hf j).2 i hl |>.not_ge ((hf i).1.le.trans_eq (congrArg s hij)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    fun i => (hf i).1, fun i => (hf i).2⟩

private lemma Paired.unique (hp : Paired r s) (hi : Function.Injective r)
    (σ : Equiv.Perm (Fin k)) (h : ∀ i, r (σ i) < s i) : σ = 1 := by
  have hle (i) : r (σ i) ≤ r i :=
    le_of_not_gt fun he => (h i).not_ge (hp.2 i (σ i) he).le
  apply Equiv.ext
  intro i
  apply hi
  change r (σ i) = r i
  exact (hle i).eq_of_not_lt fun hl => (Equiv.sum_comp σ r).not_lt
    (sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, hl⟩)

lemma Paired.det (hp : Paired r s) (hi : Function.Injective r) :
    (orderMatrix r s).det = 1 := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [orderMatrix, hp.1]
  intro σ _ hn
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hp.unique hi σ) hn)
  rw [prod_eq_zero (mem_univ i) (by simp [orderMatrix, hi]), mul_zero]

private lemma det_abs (h : Circles r s) (hd : (orderMatrix r s).det ≠ 0) :
    ‖(orderMatrix r s).det‖ = 1 := by
  obtain ⟨σ,hp⟩ := matching h hd
  have he : (orderMatrix r (s ∘ σ)).det =
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (orderMatrix r s).det :=
    Matrix.det_permute' σ (orderMatrix r s)
  rw [hp.det h.injLeft] at he
  have hn := congrArg norm he.symm
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs] using hn

private lemma opposite_zero (hk : 0 < k) (h : Circles r s) (hd : (orderMatrix r s).det ≠ 0) :
    (orderMatrix s r).det = 0 ∧ ∏ i, (orderMatrix s r) i i = 0 := by
  obtain ⟨σ,hp⟩ := matching h hd
  obtain ⟨i,_,hi⟩ := exists_max_image univ s ⟨⟨0,hk⟩, mem_univ _⟩
  have he (j) : (orderMatrix s r) i j = 0 := by
    have hn : r j < s i := (hp.1 j).trans_le (hi (σ j) (mem_univ _))
    simp [orderMatrix, hn.not_gt]
  exact ⟨det_eq_zero_of_row_eq_zero i he, prod_eq_zero (mem_univ i) (he i)⟩

private lemma paired_of_diag (h : Circles r s) (hd : (orderMatrix r s).det ≠ 0)
    (ha : ∀ i, r i < s i) : Paired r s := by
  obtain ⟨σ,hp⟩ := matching h hd
  have he := hp.unique h.injLeft σ (fun i => ha (σ i))
  subst σ
  exact hp


lemma label_factorial (k : ℕ) : (∏ i : Fin k, (label i : ℂ)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : Fin k) : label i.succ = label i := by simp [label]
    rw [Fin.prod_univ_succ, Nat.factorial_succ, Nat.cast_mul]
    simp only [he, ih, show label (0 : Fin (k+1)) = k+1 by simp [label]]

private lemma forward_diag (h : Circles r s) (hd : (orderMatrix r s).det ≠ 0)
    (he : (orderMatrix r s).det * (∏ i, ((orderMatrix s r) i i + label i)) = k.factorial) :
    Paired r s := by
  apply paired_of_diag h hd
  have hh := congrArg norm he
  rw [norm_mul, det_abs h hd, one_mul, ← label_factorial, norm_prod, norm_prod] at hh
  have hl (j : ℕ) : ‖(1:ℂ) + j‖ = (j:ℝ) + 1 := by
    rw [add_comm, ← Nat.cast_one (R:=ℂ), ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add,
      Nat.cast_one]
  intro i
  by_contra hn
  have hi := lt_of_le_of_ne (not_lt.mp hn) (h.apart i i).symm
  apply hh.not_gt
  apply prod_lt_prod₀
  · intro j _
    rw [Complex.norm_natCast]
    exact_mod_cast label_pos j
  · intro j _
    by_cases h' : s j < r j <;> simp [orderMatrix, h', hl]
  · exact ⟨i, mem_univ _, by simp [orderMatrix, hi, hl]⟩

private lemma reverse_diag (h : Circles r s) (hd : (orderMatrix s r).det ≠ 0)
    (he : (orderMatrix s r).det * (∏ i, ((orderMatrix r s) i i - label i)) = k.factorial) :
    Paired s r := by
  apply paired_of_diag h.swap hd
  have hh := congrArg norm he
  rw [norm_mul, det_abs h.swap hd, one_mul, ← label_factorial, norm_prod, norm_prod] at hh
  have hl (i : Fin k) : ‖(1:ℂ) - label i‖ = (label i:ℝ) - 1 := by
    have hj : 1 ≤ label i := label_pos i
    rw [norm_sub_rev, ← Nat.cast_one (R:=ℂ), ← Nat.cast_sub hj, Complex.norm_natCast,
      Nat.cast_sub hj, Nat.cast_one]
  intro i
  by_contra hn
  have hi := lt_of_le_of_ne (not_lt.mp hn) (h.apart i i)
  apply hh.not_lt
  apply prod_lt_prod₀
  · have hp := hh.trans (show (∏ j : Fin k, ‖(label j : ℂ)‖) = (k.factorial : ℝ) by
      rw [← norm_prod, label_factorial, Complex.norm_natCast])
    intro j hj
    exact lt_of_le_of_ne (norm_nonneg _) (prod_ne_zero_iff.mp
      (hp.trans_ne (by positivity)) j hj).symm
  · intro j _
    by_cases h' : r j < s j <;> simp [orderMatrix, h', hl]
  · exact ⟨i, mem_univ _, by simp [orderMatrix, hi, hl]⟩

theorem unit_vacuum (hk : 0 < k) (h : Circles r s)
    (he : integralOn r s (fun _ _ _ => 1) = 1) :
    Paired r s ∨ (Paired s r ∧ (-1 : ℂ)^k = 1) := by
  have hn : (k.factorial : ℂ) ≠ 0 := by positivity
  rw [vacuum h, div_eq_one_iff_eq hn, combination] at he
  by_cases hd : (orderMatrix r s).det = 0
  · rw [hd, zero_mul, zero_mul, zero_add, sub_zero] at he
    have hh : (orderMatrix s r).det ≠ 0 := left_ne_zero_of_mul (he.trans_ne hn)
    have hp := reverse_diag h hh he
    refine Or.inr ⟨hp, ?_⟩
    rw [hp.det h.injRight, one_mul] at he
    have hz (i) : (orderMatrix r s) i i = 0 := by simp [orderMatrix, (hp.1 i).not_gt]
    have hneg (i : Fin k) : -(label i : ℂ) = -1 * label i := (neg_one_mul _).symm
    simp only [hz, zero_sub, hneg, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, label_factorial] at he
    exact (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
  · obtain ⟨hz,hp⟩ := opposite_zero hk h hd
    rw [hz, zero_mul, hp, mul_zero, add_zero, sub_zero] at he
    exact Or.inl (forward_diag h hd he)

end Interlaced
