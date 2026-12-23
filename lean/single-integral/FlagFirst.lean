import FlagMatching

/-! The one-letter degree-one test for the reversed order. -/

noncomputable section
namespace Interlaced
open Berele Finset PowerSeries Metric

variable {k : ℕ}

private lemma higher (k : ℕ) :
    ordinary (coefficient 1 (fun _ => 1)) (k+2) = 0 := by
  let rot (t : Circle) : Angles (k+2) (k+2) := (fun _ => t, 1)
  have hc : Continuous rot := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  apply avg_rotation (continuous_block (unmarked (k+2)) (test_coefficient 2 1 (fun _ => 1))) rot hc
  intro z
  let x (t : ℂ) (i) := t * U z i
  let b (t : ℂ) := ∏ i, U z i / (x t i - V z i)
  let a (t : ℂ) := ((∑ i, x t i) - ∑ i, V z i) *
    ((∑ i, (U z i)⁻¹) - t * ∑ i, (V z i)⁻¹)
  let g (t : ℂ) := cauchy (x t) (V z) * (t^(k+1) * b t * a t)
  have hd : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 := by simpa [mem_closedBall] using ht
    have hx (i j) : x t i ≠ V z j := by
      apply ne_of_apply_ne norm
      rw [show x t i = t * U z i by rfl, norm_mul, norm_U, norm_V, mul_one]
      exact (ht'.trans_lt one_lt_two).ne
    have hM (i j) : DifferentiableAt ℂ (fun s => M (x s i) (V z j)) t :=
      diff_M (a := fun s => x s i) (b := fun _ => V z j)
        (by unfold x; fun_prop) (differentiableAt_const _) (hx i j)
    have hb : DifferentiableAt ℂ b t :=
      DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_div
        (differentiableAt_const _) (by unfold x; fun_prop) (sub_ne_zero.mpr (hx i i))
    have ha : DifferentiableAt ℂ a t := by unfold a x; fun_prop
    apply DifferentiableAt.differentiableWithinAt
    simp only [g, cauchy, Matrix.det_apply', Matrix.of_apply]
    fun_prop
  have he (t : Circle) :
      value (unmarked (k+2)) (coefficient 1 (fun _ => 1)) (U (rot t * z)) (V (rot t * z)) =
        g (pt 1 t) := by
    have hu : U (rot t * z) = x (t : ℂ) := by
      funext i
      simp [U, pt, x, rot]
    have hv : V (rot t * z) = V z := by
      funext i
      simp [V, rot]
    have hf : factors (unmarked (k+2)) (x (t : ℂ)) (V z) = (t : ℂ)^(k+2) * b t := by
      simp only [factors, unmarked, Bool.false_eq_true, ↓reduceIte, M, b, x, mul_div_assoc,
        prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have ht := Circle.coe_ne_zero t
    have ha : (t : ℂ) * coefficient 1 (fun _ => 1) (k+2) (x (t : ℂ)) (V z) = a t := by
      simp only [coefficient_one, tracePower, zpow_one, zpow_neg, x, mul_inv, ← mul_sum, a]
      rw [mul_left_comm, mul_sub, mul_inv_cancel_left₀ ht]
    rw [hu, hv, value, hf]
    simp only [g, pt, Complex.ofReal_one, one_mul, ← ha, pow_succ]
    ring
  have hz : g 0 = 0 := by simp [g]
  exact (congrArg avg (funext he)).trans ((ct_disk one_pos hd).trans hz)


lemma ordinary_one (r : ℕ) : ordinary (coefficient 1 (fun _ => 1)) r = if r = 1 then 1 else 0 := by
  match r with
  | 0 => simp [ordinary, block, value, coefficient_one, tracePower]
  | 1 =>
    have he (z : Angles 1 1) :
        value (unmarked 1) (coefficient 1 (fun _ => 1)) (U z) (V z) = 1 := by
      have hu := (inside_U le_rfl z default).1
      have hv := (inside_V le_rfl z default).1
      have ha := sub_ne_zero.mpr (U_ne_V z default default)
      have hb := sub_ne_zero.mpr (U_ne_V z default default).symm
      simp only [value, cauchy, Matrix.det_unique, Matrix.of_apply, factors, unmarked,
        Bool.false_eq_true, ↓reduceIte, Fintype.prod_unique, coefficient_one, tracePower,
        Fintype.sum_unique, zpow_one, zpow_neg, M]
      field_simp
    rw [ordinary, block, funext he, avg_const, ite_eq_left rfl]
  | k+2 => simpa using higher k

/-- The character series for one even letter has vacuum and linear coefficient one. -/
theorem first_coeff (hk : 0 < k) {n : ℕ} (hn : n ≤ 1) :
    coeff n (Z k (fun _ => 1)) = 1 := by
  have hi (p : Nat.Partition n) : InHook (YoungDiagram.ofPartition p) k k := fun h =>
    inHook_ordinary (hn.trans hk) p ((YoungDiagram.ofPartition p).up_left_mem le_rfl (Nat.zero_le _) h)
  have he (p : Nat.Partition n) := (characterTable_frobenius n).orthogonal p p
  interval_cases n <;> simp [Z, Znm, m, gamma, hi] at he ⊢ <;>
    rw [he, one_mul, he]

private lemma reverse_steps (k r : ℕ) :
    steps (-1) (List.ofFn (@label k)) (ordinary (coefficient 1 (fun _ => 1))) r =
      (-1 : ℂ)^k * k.factorial * (if r = 0 then -(k : ℂ) else if r = 1 then (k : ℂ)+1 else 0) := by
  induction k generalizing r with
  | zero =>
    rw [List.ofFn_zero, steps, ordinary_one]
    by_cases hr : r = 0 <;> simp [hr]
  | succ k ih =>
    rw [labels_succ, steps, shift, ih, ih, Nat.factorial_succ, pow_succ]
    match r with
    | 0 => simp; ring
    | 1 => simp; ring
    | n+2 => simp

/-- Equation (23) on any sequence of reversed pairs. -/
theorem reverse_one {ρ : ℕ → ℝ} (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (σ : Equiv.Perm (Fin k)) :
    integralOn (fun i => radius ρ true (label (σ i))) (fun i => radius ρ false (label (σ i)))
      (coefficient 1 (fun _ => 1)) = (-1 : ℂ)^k * -(k : ℂ) := by
  have he := coeff_on_pairs hρ h₀ true σ 1 (fun _ => 1)
  rw [ite_eq_left rfl, reverse_steps, ite_eq_left rfl] at he
  refine he.trans ?_
  have hn : (k.factorial : ℂ) ≠ 0 := by positivity
  field_simp

end Interlaced
