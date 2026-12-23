import Torus
import Shapes

/-!
Berele, §§2–3. The two ordinary Vandermondes clear the denominators in
the Józefiak–Pragacz formula. Divide its numerator by the whole rectangle.
Only missing cells then contribute denominators. In the angular variables
the first alphabet is inverted, so those factors extend to the unit disk.
-/

noncomputable section
namespace Berele
open Equiv Finset YoungDiagram Metric

abbrev Perms (k l : ℕ) := Perm (Fin k) × Perm (Fin l)

variable {k l : ℕ} {R : ℝ} {μ ν : YoungDiagram}

def sign (p : Perms k l) : ℂ := ((p.1.sign * p.2.sign : ℤˣ) : ℤ)

theorem sign_sq (p : Perms k l) : sign p * sign p = 1 := by
  unfold sign
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- A single term after dividing out the full rectangle. The arguments are
the inverse first alphabet and the ordinary second alphabet. -/
def term (μ : YoungDiagram) (p : Perms k l) (a : Fin k → ℂ) (b : Fin l → ℂ) : ℂ :=
  mono (fun i => (a i)⁻¹) (weight μ k l ∘ p.1) *
  mono b (weight μ.transpose l k ∘ p.2) *
  ∏ i, ∏ j, if ((p.1 i).val, (p.2 j).val) ∈ μ then 1 else a i / (1 + a i * b j)

theorem u_ne (hR : 1 < R) (z : Angles k l) (i : Fin k) : u R z i ≠ 0 := by
  have : 0 < R := by linarith
  exact div_ne_zero (Circle.coe_ne_zero _) (by exact_mod_cast this.ne')

theorem v_ne (z : Angles k l) (j : Fin l) : v z j ≠ 0 := Circle.coe_ne_zero _

theorem uv_lt (hR : 1 < R) (z : Angles k l) (i : Fin k) (j : Fin l) :
    ‖u R z i * v z j‖ < 1 := by
  have h : 0 < R := by linarith
  simpa [u, v, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    using inv_lt_one_of_one_lt₀ hR

theorem denom_ne {x : ℂ} (h : ‖x‖ < 1) : 1 + x ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

theorem continuous_u (R : ℝ) (i : Fin k) :
    Continuous (fun z : Angles k l => u R z i) :=
  (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)).div_const _

theorem continuous_v (j : Fin l) : Continuous (fun z : Angles k l => v z j) :=
  continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)

theorem continuous_term {T : Type} [TopologicalSpace T] (μ : YoungDiagram) (p : Perms k l)
    {a : T → Fin k → ℂ} {b : T → Fin l → ℂ}
    (ha : ∀ i, Continuous fun z => a z i) (hb : ∀ j, Continuous fun z => b z j)
    (hn : ∀ z i, a z i ≠ 0) (hlt : ∀ z i j, ‖a z i * b z j‖ < 1) :
    Continuous fun z => term μ p (a z) (b z) := by
  unfold term mono
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact continuous_finsetProd _ fun i _ => ((ha i).inv₀ fun z => hn z i).pow _
  · exact continuous_finsetProd _ fun j _ => (hb j).pow _
  · refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    split
    · exact continuous_const
    · exact (ha i).div (continuous_const.add ((ha i).mul (hb j))) fun z =>
        denom_ne (hlt z i j)

theorem continuous_pair (hR : 1 < R) (μ ν : YoungDiagram) (p q : Perms k l) :
    Continuous fun z : Angles k l =>
      term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z) :=
  (continuous_term μ p (continuous_u R) continuous_v (u_ne hR) (uv_lt hR)).mul
    (continuous_term ν.transpose q.swap continuous_v (continuous_u R) v_ne
      fun z j i => by rw [mul_comm]; exact uv_lt hR z i j)

/-- Holomorphicity of a summand. A coordinate with exponent zero may vanish. -/
private theorem diff_term (μ : YoungDiagram) (p : Perms k l)
    {a : ℂ → Fin k → ℂ} {b : ℂ → Fin l → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (fun w => a w i) (closedBall 0 1))
    (hb : ∀ j, DifferentiableOn ℂ (fun w => b w j) (closedBall 0 1))
    (hn : ∀ i, weight μ k l (p.1 i) ≠ 0 → ∀ w ∈ closedBall (0 : ℂ) 1, a w i ≠ 0)
    (hlt : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ i j, ‖a w i * b w j‖ < 1) :
    DifferentiableOn ℂ (fun w => term μ p (a w) (b w)) (closedBall 0 1) := by
  unfold term mono
  refine DifferentiableOn.fun_mul (DifferentiableOn.fun_mul ?_ ?_) ?_
  · refine DifferentiableOn.fun_finsetProd fun i _ => ?_
    by_cases hi : weight μ k l (p.1 i) = 0
    · simp only [Function.comp_apply, hi, pow_zero]
      exact differentiableOn_const _
    · exact ((ha i).fun_inv (hn i hi)).fun_pow _
  · exact DifferentiableOn.fun_finsetProd fun j _ => (hb j).fun_pow _
  · refine DifferentiableOn.fun_finsetProd fun i _ =>
      DifferentiableOn.fun_finsetProd fun j _ => ?_
    split
    · exact differentiableOn_const _
    · exact (ha i).fun_div ((differentiableOn_const _).fun_add ((ha i).fun_mul (hb j)))
        fun w hw => denom_ne (hlt w hw i j)

/-- The last row has no negative power and has a missing cell.
This is the degree estimate in Lemma 9 in the inverse coordinate. -/
private theorem disk_pair (hμ : ¬ Typical μ k l) (ν : YoungDiagram) (p : Perms k l)
    (q : Perms l k) :
    ∃ i : Fin k, ∀ (a : Fin k → ℂ) (b : Fin l → ℂ), (∀ r, a r ≠ 0) →
      (∀ j, b j ≠ 0) → (∀ r j, ‖a r * b j‖ < 1) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall 0 1) ∧ g 0 = 0 ∧
      ∀ w : Circle, let A := fun r => (if r = i then (w : ℂ) else 1) * a r
                   term μ p A b * term ν q b A = g w := by
  obtain ⟨r, hr, hl⟩ := not_typical_row hμ
  let i := p.1.symm r
  let j := p.2.symm ⟨μ.rowLen r, hl⟩
  have hi : weight μ k l (p.1 i) = 0 := by
    simp [i, weight, hr, Nat.sub_eq_zero_of_le hl.le]
  have hm : ((p.1 i).val, (p.2 j).val) ∉ μ := by
    simp [i, j, mem_iff_lt_rowLen]
  refine ⟨i, fun a b ha hb hlt => ?_⟩
  let A (w : ℂ) (s : Fin k) := (if s = i then w else 1) * a s
  have hA (s) : DifferentiableOn ℂ (fun w => A w s) (closedBall 0 1) := by
    unfold A
    split <;> fun_prop
  have hB (t) : DifferentiableOn ℂ (fun _ : ℂ => b t) (closedBall 0 1) :=
    differentiableOn_const _
  have hsmall (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) (s t) : ‖A w s * b t‖ < 1 := by
    simp only [mem_closedBall, dist_zero_right] at hw
    unfold A
    rw [mul_assoc, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (by split <;> simp [hw])) (hlt s t)
  refine ⟨fun w => term μ p (A w) b * term ν q b (A w), ?_, ?_, fun _ => rfl⟩
  · refine (diff_term μ p (a := A) (b := fun _ => b) hA hB ?_ hsmall).fun_mul
      (diff_term ν q (a := fun _ => b) (b := A) hB hA (fun t _ _ _ => hb t)
        fun w hw t s => by rw [mul_comm]; exact hsmall w hw s t)
    intro s hs w _
    have hsi : s ≠ i := by rintro rfl; contradiction
    simpa [A, hsi] using ha s
  · have hz : term μ p (A 0) b = 0 := by
      unfold term
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_))
      simp [hm, A]
    exact mul_eq_zero_of_left hz _

/-- First half of Lemma 7, averaging in an exterior variable. -/
theorem atypical_left (hR : 1 < R) (hμ : ¬ Typical μ k l) (ν : YoungDiagram)
    (p q : Perms k l) : avg (fun z : Angles k l =>
      term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z)) = 0 := by
  obtain ⟨i, hi⟩ := disk_pair hμ ν.transpose p q.swap
  let rot (w : Circle) : Angles k l := (fun s => if s = i then w else 1, 1)
  refine avg_zero_of_disk (continuous_pair hR μ ν p q) rot ?_ fun z => ?_
  · exact (continuous_pi fun s => by split <;> fun_prop).prodMk continuous_const
  obtain ⟨g, hg, hg0, he⟩ := hi (u R z) (v z) (u_ne hR z) (v_ne z) (uv_lt hR z)
  refine ⟨g, hg, hg0, fun w => ?_⟩
  have hu : u R (rot w * z) = fun s => (if s = i then (w : ℂ) else 1) * u R z s := by
    ext s
    by_cases hs : s = i <;> simp [u, rot, hs, mul_div_assoc]
  have hv : v (rot w * z) = v z := by ext; simp [v, rot]
  rw [hu, hv]
  exact he w

/-- Second half of Lemma 7, averaging in an interior variable.
Transposition interchanges the two alphabets in the inverse factor. -/
theorem atypical_right (hR : 1 < R) (hν : ¬ Typical ν k l) (μ : YoungDiagram)
    (p q : Perms k l) : avg (fun z : Angles k l =>
      term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z)) = 0 := by
  have ht : ¬ Typical ν.transpose l k := fun h => hν (by simpa using h.transpose)
  obtain ⟨j, hj⟩ := disk_pair ht μ q.swap p
  let rot (w : Circle) : Angles k l := (1, fun t => if t = j then w else 1)
  refine avg_zero_of_disk (continuous_pair hR μ ν p q) rot ?_ fun z => ?_
  · exact continuous_const.prodMk (continuous_pi fun t => by split <;> fun_prop)
  obtain ⟨g, hg, hg0, he⟩ := hj (v z) (u R z) (v_ne z) (u_ne hR z)
    fun t s => by rw [mul_comm]; exact uv_lt hR z s t
  refine ⟨g, hg, hg0, fun w => ?_⟩
  have hv : v (rot w * z) = fun t => (if t = j then (w : ℂ) else 1) * v z t := by
    ext t
    by_cases ht : t = j <;> simp [v, rot, ht]
  have hu : u R (rot w * z) = u R z := by ext; simp [u, rot]
  rw [hu, hv, mul_comm]
  exact he w

theorem typical_term (h : Typical μ k l) (p : Perms k l) (a : Fin k → ℂ) (b : Fin l → ℂ) :
    term μ p a b = mono (fun i => (a i)⁻¹) (weight μ k l ∘ p.1) *
      mono b (weight μ.transpose l k ∘ p.2) := by
  unfold term
  rw [prod_eq_one (fun i _ => prod_eq_one (fun j _ => ite_eq_left
    (h _ (p.1 i).isLt _ (p.2 j).isLt))), mul_one]

end Berele
