import FlagAction

/-! Interlaced circles with a new outermost pair at each successor step.
Lean index zero labels the outermost pair, so label i runs from k down to 1. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {F : Family}

/-- Consecutive positive radii. Pair j uses positions 2j-1 and 2j.
Position zero is a lower bound and carries no integration variable. -/
def radius (ρ : ℕ → ℝ) (rev : Bool) (j : ℕ) : ℝ :=
  ρ (if rev then 2*j else 2*j-1)

def vars (ρ : ℕ → ℝ) (rev : Bool) (z : Fin k → Circle) (i : Fin k) : ℂ :=
  pt (radius ρ rev (label i)) (z i)

variable {ρ : ℕ → ℝ}

lemma label_pos (i : Fin k) : 0 < label i := Nat.sub_pos_of_lt i.isLt

lemma radius_pos (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (j : ℕ) :
    0 < radius ρ b j :=
  (zero_lt_two.trans_le h₀).trans_le (hρ.monotone (Nat.zero_le _))

lemma radius_lt (hρ : StrictMono ρ) (i : Fin k) (b : Bool) :
    radius ρ b (label i) ≤ radius ρ true k := by
  apply hρ.monotone
  unfold label
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

lemma radii_apart (hρ : StrictMono ρ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (b : Bool) :
    radius ρ b i ≠ radius ρ (!b) j := by
  apply hρ.injective.ne
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma paired (hρ : StrictMono ρ) (k : ℕ) :
    radius ρ false (k+1) < radius ρ true (k+1) := by
  apply hρ
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

lemma earlier (hρ : StrictMono ρ) (k : ℕ) (b : Bool) :
    radius ρ true k < radius ρ b (k+1) := by
  apply hρ
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

lemma radius_gt (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (k : ℕ) (b : Bool) :
    2 < radius ρ b (k+1) :=
  lt_of_le_of_lt (h₀.trans (hρ.monotone (Nat.zero_le _))) (earlier hρ k b)

lemma order_radii (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (k : ℕ) (b : Bool) :
    Radii (radius ρ true (k+1)) (radius ρ b (k+1)) (radius ρ (!b) (k+1)) := by
  cases b
  · exact .forward (radius_gt hρ h₀ k false) (paired hρ k) le_rfl
  · exact .reverse (radius_gt hρ h₀ k false) (paired hρ k) le_rfl

lemma norm_vars (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (z : Fin k → Circle) (i) :
    ‖vars ρ b z i‖ = radius ρ b (label i) := norm_pt (radius_pos hρ h₀ _ _) _

lemma in_vars (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (z : Fin k → Circle) (i) :
    Inside (radius ρ true k) (vars ρ b z i) :=
  inside_pt (radius_pos hρ h₀ _ _) (radius_lt hρ i b) _

lemma vars_apart (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (z w : Fin k → Circle) (i j) :
    vars ρ b z i ≠ vars ρ (!b) w j := fun e =>
  radii_apart hρ (label_pos i) (label_pos j) b ((norm_vars hρ h₀ b z i).symm.trans
    ((congrArg norm e).trans (norm_vars hρ h₀ (!b) w j)))

lemma vars_injective (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (z : Fin k → Circle) :
    Function.Injective (vars ρ b z) := by
  intro i j hij
  have h := congrArg norm hij
  rw [norm_vars hρ h₀, norm_vars hρ h₀] at h
  have he := hρ.injective h
  apply Fin.ext
  unfold label at he
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> omega

lemma vars_cons (ρ : ℕ → ℝ) (b : Bool) (z : Fin k → Circle) (w : Circle) :
    vars ρ b (Fin.cons w z) = Fin.cons (pt (radius ρ b (k+1)) w) (vars ρ b z) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [vars, label]
  | succ i => simp [vars, label]

/-- One of the three determinant terms, before the choice of radii. -/
def term (a : ℂ) (l : Fin k → ℕ) (F : Family) (u v : Fin k → ℂ) : ℂ :=
  cauchy u v * ((∏ i, (M (v i) (u i) + a * l i)) * F k u v)

def flag (ρ : ℕ → ℝ) (b : Bool) (a : ℂ) (l : Fin k → ℕ) (F : Family) : ℂ :=
  avg fun z : Angles k k => term a l F (vars ρ b z.1) (vars ρ (!b) z.2)

lemma continuous_term (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (a : ℂ)
    (l : Fin k → ℕ) (hF : Test (radius ρ true k) d F) :
    Continuous fun z : Angles k k => term a l F (vars ρ b z.1) (vars ρ (!b) z.2) := by
  let u (z : Angles k k) := vars ρ b z.1
  let v (z : Angles k k) := vars ρ (!b) z.2
  have cu (i) : Continuous fun z => u z i :=
    (continuous_pt _).comp ((continuous_apply i).comp continuous_fst)
  have cv (i) : Continuous fun z => v z i :=
    (continuous_pt _).comp ((continuous_apply i).comp continuous_snd)
  have hn (z : Angles k k) := vars_apart hρ h₀ b z.1 z.2
  exact (continuous_cauchy (u := u) (v := v) cu cv hn).mul
    ((continuous_finsetProd univ fun i _ =>
      (continuous_M (cv i) (cu i) (fun z => (hn z i i).symm)).add (continuous_const (y := a * l i))).mul
      (hF.continuous (u := u) (v := v) cu cv (fun z => in_vars hρ h₀ b z.1)
        fun z => in_vars hρ h₀ (!b) z.2))

lemma term_cons (a : ℂ) (l : Fin (k+1) → ℕ) (F : Family) (s t : ℂ) (u v : Fin k → ℂ)
    (ht : t ≠ 0) (hst : s ≠ t) (hu : ∀ i, u i ≠ t) (hv : ∀ i, v i ≠ s)
    (huv : ∀ i j, u i ≠ v j) :
    term a l F (Fin.cons s u) (Fin.cons t v) =
      M s t * (M t s + a * l 0) * term a (fun i => l i.succ) (slice s t F) u v := by
  rw [term, term, cauchy_cons _ _ _ _ ht hst hu hv huv, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, slice, exterior]
  ring

lemma flag_succ (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (b : Bool) (a : ℂ)
    (l : Fin (k+1) → ℕ) (hF : Test (radius ρ true (k+1)) d F) :
    flag ρ b a l F = avg fun w : Circle × Circle =>
      let s := pt (radius ρ b (k+1)) w.2
      let t := pt (radius ρ (!b) (k+1)) w.1
      M s t * (M t s + a * l 0) * flag ρ b a (fun i => l i.succ) (slice s t F) := by
  rw [flag, avg_insert (continuous_term hρ h₀ b a l hF)]
  refine congrArg avg (funext fun w => ?_)
  let s := pt (radius ρ b (k+1)) w.2
  let t := pt (radius ρ (!b) (k+1)) w.1
  have hs : ‖s‖ = radius ρ b (k+1) := norm_pt (radius_pos hρ h₀ _ _) _
  have ht : ‖t‖ = radius ρ (!b) (k+1) := norm_pt (radius_pos hρ h₀ _ _) _
  have hst : s ≠ t := fun e => radii_apart hρ (Nat.succ_pos k) (Nat.succ_pos k) b
    (hs.symm.trans ((congrArg norm e).trans ht))
  have ht0 := pt_ne (radius_pos hρ h₀ (!b) (k+1)) w.1
  dsimp only [insertPair, flag]
  rw [← avg_const_mul]
  refine congrArg avg (funext fun z => ?_)
  rw [vars_cons, vars_cons]
  exact term_cons a l F s t _ _ ht0 hst
    (fun i => (in_vars hρ h₀ b z.1 i).lt ((earlier hρ k _).trans_eq ht.symm))
    (fun i => (in_vars hρ h₀ (!b) z.2 i).lt ((earlier hρ k _).trans_eq hs.symm))
    (vars_apart hρ h₀ b z.1 z.2)

end Interlaced
