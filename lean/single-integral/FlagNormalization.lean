import FlagDensity

/-! Normalization of the proposed contour and the ordinary separated contours. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {ρ : ℕ → ℝ} {k : ℕ} {F : Family}

def points (r : Fin k → ℝ) (z : Fin k → Circle) (i : Fin k) : ℂ := pt (r i) (z i)

/-- The normalized integral in (2) for specified radii in the two alphabets. -/
def integralOn (r s : Fin k → ℝ) (F : Family) : ℂ :=
  avg (fun z : Angles k k =>
    D (points r z.1) (points s z.2) * F k (points r z.1) (points s z.2)) /
      ((k.factorial : ℂ) * k.factorial)

/-- The interlaced order (3). -/
def integral (ρ : ℕ → ℝ) (k : ℕ) (F : Family) : ℂ :=
  integralOn (fun i : Fin k => radius ρ false (label i))
    (fun i => radius ρ true (label i)) F

/-- The ordinary separated integral, with inner radius one and outer radius two. -/
def plus (k : ℕ) (F : Family) : ℂ :=
  avg (fun z : Angles k k => superDelta (U z) (V z) * F k (U z) (V z)) /
    ((k.factorial : ℂ) * k.factorial)

private lemma term_perm {R : ℝ} (hF : Test R 0 F) (a : ℂ) (u v : Fin k → ℂ)
    (σ : Equiv.Perm (Fin k)) :
    term a label F (u ∘ σ) (v ∘ σ) = term a (label ∘ σ.symm) F u v := by
  rw [term, term, hF.perm, cauchy_perm]
  simp only [Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun i => M (v i) (u i) + a * label (σ.symm i))]
  simp only [Equiv.symm_apply_apply]

private lemma density_times (u v : Fin k → ℂ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : ∀ i j, u i ≠ v j) (hi : Function.Injective u) (hj : Function.Injective v)
    (hsym : ∀ u v, F k v u = F k u v) :
    D u v * F k u v =
      (k.factorial : ℂ) * (term 1 label F u v + term (-1) label F v u - term 0 label F u v) := by
  rw [density_expansion hu hv hn hi hj]
  simp only [term, hsym u v, one_mul, neg_one_mul, zero_mul, add_zero, sub_eq_add_neg]
  ring

set_option maxHeartbeats 500000 in
/-- Whole pairs can be placed in arbitrary order. Reversing every pair
changes the sign of every label in the product of shifts. -/
theorem integral_on_pairs (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0)
    (b : Bool) (σ : Equiv.Perm (Fin k)) (hF : Test (radius ρ true k) 0 F)
    (hsym : ∀ u v, F k v u = F k u v) :
    integralOn (fun i => radius ρ b (label (σ i))) (fun i => radius ρ (!b) (label (σ i))) F =
      steps (if b then -1 else 1) (List.ofFn (@label k)) (ordinary F) 0 / k.factorial := by
  let l := label ∘ σ.symm
  let f (a : ℂ) (z : Angles k k) := term a l F (vars ρ b z.1) (vars ρ (!b) z.2)
  let q (z : Angles k k) := term (-1) l F (vars ρ (!b) z.1) (vars ρ b z.2)
  let g : Angles k k → ℂ := q ∘ Prod.swap
  have hf (a) : Continuous (f a) := continuous_term hρ h₀ b a l hF
  have hq : Continuous q := by
    simpa only [Bool.not_not] using continuous_term hρ h₀ (!b) (-1) l hF
  have hg : Continuous g := hq.comp (continuous_swap (X := Fin k → Circle) (Y := Fin k → Circle))
  let p := reindex σ.symm σ.symm
  have hvec (z : Angles k k) (c : Bool) :
      points (fun i => radius ρ c (label (σ i))) z.1 = vars ρ c (p z).1 ∘ σ := by
    funext i
    simp [points, vars, reindex, p]
  have he (z : Angles k k) :
      let u := points (fun i => radius ρ b (label (σ i))) z.1
      let v := points (fun i => radius ρ (!b) (label (σ i))) z.2
      D u v * F k u v = (k.factorial : ℂ) * (f 1 (p z) + g (p z) - f 0 (p z)) := by
    have hv : points (fun i => radius ρ (!b) (label (σ i))) z.2 =
        vars ρ (!b) (p z).2 ∘ σ := hvec z.swap (!b)
    dsimp only
    rw [hvec z b, hv]
    rw [density_times (vars ρ b (p z).1 ∘ σ) (vars ρ (!b) (p z).2 ∘ σ)
      (fun i => (in_vars hρ h₀ b (p z).1 (σ i)).1)
      (fun i => (in_vars hρ h₀ (!b) (p z).2 (σ i)).1)
      (fun i j => vars_apart hρ h₀ b (p z).1 (p z).2 (σ i) (σ j))
      ((vars_injective hρ h₀ b (p z).1).comp σ.injective)
      ((vars_injective hρ h₀ (!b) (p z).2).comp σ.injective) hsym,
      term_perm hF, term_perm hF, term_perm hF]
    rfl
  have hswap : avg g = flag ρ (!b) (-1) l F := by
    simp only [flag, Bool.not_not]
    exact avg_map (G := Angles k k) Prod.swap continuous_swap (fun x => ⟨x.swap, by simp⟩)
      (fun _ _ => rfl) hq
  have ha := avg_reindex (f := fun z => f 1 z + g z - f 0 z)
    (((hf 1).add hg).sub (hf 0)) σ.symm σ.symm
  dsimp only at he ha
  rw [integralOn, funext he, avg_const_mul, ha,
    avg_sub (f := fun z => f 1 z + g z) ((hf 1).add hg) (hf 0), avg_add (hf 1) hg, hswap]
  change (k.factorial : ℂ) *
    (flag ρ b 1 l F + flag ρ (!b) (-1) l F - flag ρ b 0 l F) / _ = _
  rw [flag_combination hρ h₀ b l hF, steps_perm _ (Equiv.Perm.ofFn_comp_perm σ.symm label)]
  have h : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The separated numerator receives the same contribution from each
permutation in the expansion of the second determinant. -/
lemma ordinary_average (k : ℕ) (hF : Test 2 0 F) :
    avg (fun z : Angles k k => superDelta (U z) (V z) * F k (U z) (V z)) =
      (k.factorial : ℂ) * ordinary F k := by
  let f (σ : Equiv.Perm (Fin k)) (z : Angles k k) :=
    value (unmarked k) F (U z ∘ σ) (V z ∘ ⇑(1 : Equiv.Perm (Fin k)))
  have h (x y : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
      value (unmarked k) F (x ∘ σ) (y ∘ ⇑(1 : Equiv.Perm (Fin k))) =
        cauchy x y * ((↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (y i) (x (σ i))) *
          F k x y := by
    rw [value, hF.perm]
    change cauchy (x ∘ σ) y * (factors (unmarked k) (x ∘ σ) y * _) = _
    rw [cauchy_swap]
    simp only [factors, unmarked, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    ring
  have he (z : Angles k k) : superDelta (U z) (V z) * F k (U z) (V z) = ∑ σ, f σ z := by
    rw [delta_cauchy (fun i => (inside_U le_rfl z i).1)
      (fun i => (inside_V le_rfl z i).1) (U_ne_V z)]
    conv_lhs =>
      lhs
      rhs
      unfold cauchy
      rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.of_apply, mul_sum, sum_mul, f, h]
  have hf (σ) : Continuous (f σ) :=
    continuous_value (unmarked k) hF (fun i => continuous_U (σ i)) continuous_V
      (fun z i => inside_U le_rfl z (σ i)) (inside_V le_rfl) (fun z i => U_ne_V z (σ i))
  have ha (σ) : avg (f σ) = ordinary F k :=
    avg_perm (f := value (unmarked k) F) (continuous_block _ hF) σ 1
  rw [funext he, avg_sum _ (fun σ _ => hf σ)]
  simp only [ha, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem sum_ordinary_eq_plus (k : ℕ) (hF : Test 2 0 F) :
    (∑ r ∈ range (k+1), ordinary F r / r.factorial) = ∑ r ∈ range (k+1), plus r F := by
  refine sum_congr rfl fun r _ => ?_
  rw [plus, ordinary_average r hF]
  have h : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  field_simp

end Interlaced
