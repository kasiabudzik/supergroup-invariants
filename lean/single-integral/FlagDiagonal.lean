import FlagCircle

/-! The mean of the logarithmic derivative in the first slot, evaluated at a
merged pair. A paired factor contributes zero. Each unpaired exterior variable contributes one. -/

noncomputable section
namespace Interlaced
open Berele Real Finset

variable {d e : ℕ} {R : ℝ} {f g : ℂ → ℂ → ℂ} {a b : ℂ}

/-- The value at a merged pair is constant. The first transverse derivative
has logarithmic average d times this value on the common circle. -/
structure Balanced (R : ℝ) (d : ℕ) (f : ℂ → ℂ → ℂ) (a : ℂ) : Prop where
  diag : ∀ z, ‖z‖ = R → f z z = a
  diff : ∀ z, ‖z‖ = R → DifferentiableAt ℂ (fun s => f s z) z
  cont : Continuous (fun w => pt R w * deriv (fun s => f s (pt R w)) (pt R w))
  mean : ct R (fun z => z * deriv (fun s => f s z) z) = d * a

namespace Balanced

theorem of_slope (hr : 0 < R) {slope : ℂ → ℂ} (hd : ∀ z, ‖z‖ = R → f z z = a)
    (hf : ∀ z, ‖z‖ = R → DifferentiableAt ℂ (fun s => f s z) z)
    (he : ∀ z, ‖z‖ = R → z * deriv (fun s => f s z) z = slope z)
    (hc : Continuous fun w => slope (pt R w)) (hz : ct R slope = d * a) : Balanced R d f a := by
  refine ⟨hd, hf, ?_, (ct_congr hr he).trans hz⟩
  rwa [funext (fun w => he (pt R w) (norm_pt hr w))]

theorem const (R : ℝ) (a : ℂ) : Balanced R 0 (fun _ _ => a) a := by
  exact ⟨fun _ _ => rfl, fun _ _ => differentiableAt_const _, by simp; exact continuous_const, by simp⟩

theorem add (hr : 0 < R) (hf : Balanced R d f a) (hg : Balanced R d g b) :
    Balanced R d (fun s t => f s t + g s t) (a+b) := by
  refine of_slope hr (fun z hz => by rw [hf.diag z hz, hg.diag z hz])
    (fun z hz => (hf.diff z hz).fun_add (hg.diff z hz))
    (slope := fun z => z * deriv (fun s => f s z) z + z * deriv (fun s => g s z) z) ?_
    (hf.cont.add hg.cont) ?_
  · intro z hz
    rw [((hf.diff z hz).hasDerivAt.fun_add (hg.diff z hz).hasDerivAt).deriv, mul_add]
  · rw [ct_add (f := fun z => z * deriv (fun s => f s z) z)
        (g := fun z => z * deriv (fun s => g s z) z) hf.cont hg.cont, hf.mean, hg.mean, mul_add]

theorem mul (hr : 0 < R) (hf : Balanced R d f a) (hg : Balanced R e g b) :
    Balanced R (d+e) (fun s t => f s t * g s t) (a*b) := by
  refine of_slope hr (fun z hz => by rw [hf.diag z hz, hg.diag z hz])
    (fun z hz => (hf.diff z hz).fun_mul (hg.diff z hz))
    (slope := fun z => z * deriv (fun s => f s z) z * b + a * (z * deriv (fun s => g s z) z)) ?_
    ((hf.cont.mul continuous_const).add (continuous_const.mul hg.cont)) ?_
  · intro z hz
    rw [((hf.diff z hz).hasDerivAt.fun_mul (hg.diff z hz).hasDerivAt).deriv,
      hf.diag z hz, hg.diag z hz]
    ring
  · rw [ct_add (f := fun z => z * deriv (fun s => f s z) z * b)
        (g := fun z => a * (z * deriv (fun s => g s z) z))
        (hf.cont.mul continuous_const) (continuous_const.mul hg.cont),
      ct_mul_const, ct_const_mul, hf.mean, hg.mean, Nat.cast_add]
    ring

theorem prod (hr : 0 < R) {ι : Type*} (I : Finset ι)
    {f : ι → ℂ → ℂ → ℂ} {a : ι → ℂ} (h : ∀ i ∈ I, Balanced R 0 (f i) (a i)) :
    Balanced R 0 (fun s t => ∏ i ∈ I, f i s t) (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [const]
  | insert i I hi ih =>
    simp_rw [prod_insert hi]
    exact mul hr (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem power (hr : 0 < R) (m : ℤ) :
    Balanced R 0 (fun s t => s^m - t^m) 0 := by
  have hd (z : ℂ) (hz : ‖z‖ = R) :=
    (hasDerivAt_zpow m z (Or.inl (norm_ne_zero_iff.mp (hz.trans_ne hr.ne')))).sub_const (z^m)
  refine of_slope hr (fun _ _ => sub_self _) (fun z hz => (hd z hz).differentiableAt)
    (slope := fun z => (m : ℂ) * z^m) ?_
    (continuous_const.mul ((continuous_pt R).zpow₀ _ fun w => Or.inl (pt_ne hr w))) ?_
  · intro z hz
    have hn := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
    rw [(hd z hz).deriv, zpow_sub₀ hn, zpow_one]
    field_simp
  · rw [ct_const_mul, mul_zero]
    by_cases hm : m = 0
    · simp [hm]
    have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hn : ((Circle.exp (π / m) : Circle) : ℂ) ^ m ≠ 1 := by
      rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ h]
      exact fun e => Circle.exp_pi_ne_one (Circle.coe_injective (by simpa using e))
    unfold ct
    rw [avg_zero_of_rotate _ hn, mul_zero]
    intro w
    simp only [pt, Circle.coe_mul, mul_left_comm (R : ℂ) _ (w : ℂ), mul_zpow]
    ring

private theorem cross_mean (hr : 0 < R) {x y : ℂ} (hx : ‖x‖ ≠ R) (hy : ‖y‖ ≠ R)
    (hav : ct R (M x) - ct R (M y) = d) :
    Balanced R d (fun s t => cross s t x y) 1 := by
  have hne (z : ℂ) (hz : ‖z‖ = R) : z ≠ x ∧ z ≠ y :=
    ⟨fun h => hx ((congrArg norm h).symm.trans hz),
     fun h => hy ((congrArg norm h).symm.trans hz)⟩
  have hd (z : ℂ) (hz : ‖z‖ = R) :=
    (((hasDerivAt_id' z).sub_const x).mul_const (z-y)).fun_div
      (((hasDerivAt_id' z).sub_const y).mul_const (z-x))
      (mul_ne_zero (sub_ne_zero.mpr (hne z hz).2) (sub_ne_zero.mpr (hne z hz).1))
  have hc := continuous_M (continuous_const (y := x)) (continuous_pt R)
    fun w => (hne _ (norm_pt hr w)).1.symm
  have hc' := continuous_M (continuous_const (y := y)) (continuous_pt R)
    fun w => (hne _ (norm_pt hr w)).2.symm
  refine of_slope hr ?_ (fun z hz => (hd z hz).differentiableAt)
    (slope := fun z => M x z - M y z) ?_ (hc.sub hc') ?_
  · intro z hz
    rw [cross, mul_comm, div_self (mul_ne_zero (sub_ne_zero.mpr (hne z hz).2)
      (sub_ne_zero.mpr (hne z hz).1))]
  · intro z hz
    have ha := sub_ne_zero.mpr (hne z hz).1
    have hb := sub_ne_zero.mpr (hne z hz).2
    unfold cross M
    rw [(hd z hz).deriv]
    field_simp
  · rw [mul_one]
    change avg (fun w => M x (pt R w) - M y (pt R w)) = d
    rw [avg_sub hc hc']
    exact hav

theorem cross_pair (hr : 0 < R) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (‖x‖ < R ∧ ‖y‖ < R) ∨ (R < ‖x‖ ∧ R < ‖y‖)) :
    Balanced R 0 (fun s t => cross s t x y) 1 := by
  rcases h with h|h
  · apply cross_mean hr h.1.ne h.2.ne
    rw [(ct_outside hx h.1).2.1, (ct_outside hy h.2).2.1, sub_self, Nat.cast_zero]
  · apply cross_mean hr h.1.ne' h.2.ne'
    rw [(ct_inside hr h.1).2.1, (ct_inside hr h.2).2.1, sub_self, Nat.cast_zero]

/-- The factor for one unpaired variable is a cross ratio with endpoints 0 and y. -/
theorem unpaired (hr : 0 < R) {y : ℂ} (hy : R < ‖y‖) :
    Balanced R 1 (fun s t => cross s t 0 y) 1 := by
  apply cross_mean hr (by simpa using hr.ne) hy.ne'
  have he : ct R (M 0) = 1 := by
    rw [ct_congr (g := fun _ => 1) hr (fun z hz => by
      simp [M, norm_ne_zero_iff.mp (hz.trans_ne hr.ne')])]
    exact avg_const _
  rw [he, (ct_inside hr hy).2.1, sub_zero, Nat.cast_one]

end Balanced

end Interlaced
