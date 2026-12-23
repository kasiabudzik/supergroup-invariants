import FlagFirst

/-! Classification of all orders of distinct concentric circles for (1)–(2). -/

noncomputable section
namespace Interlaced
open Finset PowerSeries

variable {k : ℕ} {r s : Fin k → ℝ}

/-- Sort the pairs by their inner radii and extend the resulting finite
sequence by one lower bound and an increasing tail. -/
theorem Paired.realize (h : Circles r s) (hp : Paired r s) :
    ∃ ρ : ℕ → ℝ, StrictMono ρ ∧ 0 < ρ 0 ∧ ∃ σ : Equiv.Perm (Fin k),
      r = (fun i => radius ρ false (label (σ i))) ∧
      s = (fun i => radius ρ true (label (σ i))) := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun n => (n : ℝ)+1, fun _ _ hn => add_lt_add_left (by exact_mod_cast hn) _,
      by norm_num, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hk := Nat.pos_of_ne_zero hk
  let τ := Tuple.sort r
  have hs : StrictMono (r ∘ τ) :=
    (Tuple.monotone_sort r).strictMono_of_injective (h.injLeft.comp τ.injective)
  obtain ⟨a,_,ha⟩ := exists_max_image univ s ⟨⟨0,hk⟩, mem_univ _⟩
  let t (j : ℕ) (b : Bool) : ℝ :=
    if hj : j < k then
      if b then s (τ ⟨j,hj⟩) else r (τ ⟨j,hj⟩)
    else s a + 2*j + if b then 2 else 1
  have h1 (j) : t j false < t j true := by
    by_cases hj : j < k
    · simpa [t, hj] using hp.1 (τ ⟨j,hj⟩)
    · simp [t, hj]
  have h2 (j) : t j true < t (j+1) false := by
    by_cases hj : j+1 < k
    · have hj' : j < k := by omega
      have he : r (τ ⟨j,hj'⟩) < r (τ ⟨j+1,hj⟩) := hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      simpa [t, hj, hj'] using hp.2 _ _ he
    by_cases hj' : j < k
    · have he := ha (τ ⟨j,hj'⟩) (mem_univ _)
      simp [t, hj, hj']
      linarith
    · simp [t, hj, hj']
      linarith
  let ρ : ℕ → ℝ
    | 0 => t 0 false / 2
    | n+1 => t (n/2) (decide (n%2 = 1))
  have hx (j : ℕ) : ρ (2*j+1) = t j false := by
    simp only [ρ, Nat.mul_div_cancel_left _ zero_lt_two]
    simp
  have hy (j : ℕ) : ρ (2*j+2) = t j true := by
    simp only [ρ, show (2*j+1)/2 = j by omega, show (2*j+1)%2 = 1 by omega, decide_true]
  have ht : 0 < t 0 false := by simpa [t, hk] using h.left (τ ⟨0,hk⟩)
  have hρ : StrictMono ρ := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero =>
      change t 0 false / 2 < t 0 false
      linarith
    | succ n =>
      obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' n
      · rw [hx, hy]
        exact h1 _
      · change ρ (2*j+2) < ρ (2*j+3)
        rw [hy, show 2*j+3 = 2*(j+1)+1 by omega, hx]
        exact h2 _
  let σ := τ.symm.trans Fin.revPerm
  have hl (i) : label (σ i) = (τ.symm i).val + 1 := by
    simp only [label, σ, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  refine ⟨ρ,hρ,half_pos ht,σ,?_,?_⟩
  · funext i
    simp only [radius, Bool.false_eq_true, ↓reduceIte, hl,
      show 2*((τ.symm i).val+1)-1 = 2*(τ.symm i).val+1 by omega, hx]
    simp [t, (τ.symm i).isLt]
  · funext i
    simp only [radius, ↓reduceIte, hl, mul_add, mul_one, hy]
    simp [t, (τ.symm i).isLt]


/-- Already the vacuum and one even letter in degree one force the order (19). -/
theorem paired_of_first_two (h : Circles r s)
    (hv : integralOn r s (fun _ _ _ => 1) = 1)
    (hl : integralOn r s (coefficient 1 (fun _ => 1)) = 1) : Paired r s := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rcases unit_vacuum (Nat.pos_of_ne_zero hk) h hv with hp|⟨hp,he⟩
  · exact hp
  obtain ⟨ρ,hρ,h₀,σ,hs,hr⟩ := hp.realize h.swap
  rw [hr, hs, reverse_one hρ h₀ σ, he, one_mul] at hl
  have hn := congrArg Complex.re hl
  simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hn
  exfalso
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Among products of centered circles of distinct positive radii, the
proposed density works for every input if and only if the u and v radii
are interlaced as whole forward pairs, in any order. -/
theorem contour_iff (h : Circles r s) :
    (∀ a : ℕ → ℂ, Z k a = PowerSeries.mk fun n => integralOn r s (coefficient n a)) ↔
      Paired r s := by
  constructor
  · intro he
    by_cases hk : k = 0
    · subst k
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hc (n) (hn : n ≤ 1) :
        integralOn r s (coefficient n (fun _ => 1)) = 1 := by
      have hh := first_coeff (Nat.pos_of_ne_zero hk) hn
      rwa [he, coeff_mk] at hh
    exact paired_of_first_two h (by simpa only [coefficient_zero] using hc 0 zero_le_one)
      (hc 1 le_rfl)
  · intro hp a
    obtain ⟨ρ,hρ,h₀,σ,hr,hs⟩ := hp.realize h
    ext n
    rw [hr, hs, Z_single hρ h₀, coeff_singleIntegral hρ h₀,
      coeff_mk, forward_pairs hρ h₀ σ]

end Interlaced
