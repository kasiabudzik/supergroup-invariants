import FlagTest

/-! The separated inner block. A marked position omits its diagonal M(v,u). -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {R : ℝ} {F : Family}

def U (z : Angles k k) (i : Fin k) : ℂ := pt 1 (z.1 i)
def V (z : Angles k k) (i : Fin k) : ℂ := pt 2 (z.2 i)

@[simp] lemma norm_U (z : Angles k k) (i) : ‖U z i‖ = 1 := norm_pt one_pos _
@[simp] lemma norm_V (z : Angles k k) (i) : ‖V z i‖ = 2 := norm_pt zero_lt_two _

lemma inside_U (h : 2 ≤ R) (z : Angles k k) (i) : Inside R (U z i) :=
  inside_pt one_pos (one_le_two.trans h) _

lemma inside_V (h : 2 ≤ R) (z : Angles k k) (i) : Inside R (V z i) :=
  inside_pt zero_lt_two h _

lemma U_ne_V (z : Angles k k) (i j) : U z i ≠ V z j :=
  fun he => (by norm_num : (1 : ℝ) ≠ 2) ((norm_U z i).symm.trans ((congrArg norm he).trans (norm_V z j)))

@[fun_prop] lemma continuous_U (i : Fin k) : Continuous fun z : Angles k k => U z i := by
  unfold U; fun_prop

@[fun_prop] lemma continuous_V (i : Fin k) : Continuous fun z : Angles k k => V z i := by
  unfold V; fun_prop

def factors (m : Fin k → Bool) (u v : Fin k → ℂ) : ℂ :=
  ∏ i, if m i then 1 else M (v i) (u i)

def value (m : Fin k → Bool) (F : Family) (u v : Fin k → ℂ) : ℂ :=
  cauchy u v * (factors m u v * F k u v)

def block (m : Fin k → Bool) (F : Family) : ℂ :=
  avg (fun z : Angles k k => value m F (U z) (V z))

def unmarked (r : ℕ) : Fin r → Bool := fun _ => false

def marked (r : ℕ) : Fin (r+1) → Bool := Fin.cons true (unmarked r)

section Continuity

variable {X : Type*} [TopologicalSpace X] {u v : X → Fin k → ℂ}

lemma continuous_cauchy (cu : ∀ i, Continuous fun x => u x i) (cv : ∀ i, Continuous fun x => v x i)
    (hne : ∀ x i j, u x i ≠ v x j) : Continuous fun x => cauchy (u x) (v x) := by
  simp only [cauchy, Matrix.det_apply', Matrix.of_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => continuous_M (cu _) (cv _) fun x => hne x (σ i) i)

lemma continuous_factors (m : Fin k → Bool)
    (cu : ∀ i, Continuous fun x => u x i) (cv : ∀ i, Continuous fun x => v x i)
    (hne : ∀ x i j, u x i ≠ v x j) : Continuous fun x => factors m (u x) (v x) := by
  refine continuous_finsetProd _ fun i _ => ?_
  cases m i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact continuous_M (cv i) (cu i) fun x => (hne x i i).symm
  · exact continuous_const

lemma continuous_value (m : Fin k → Bool) (hF : Test R d F)
    (cu : ∀ i, Continuous fun x => u x i) (cv : ∀ i, Continuous fun x => v x i)
    (hu : ∀ x i, Inside R (u x i)) (hv : ∀ x i, Inside R (v x i))
    (hne : ∀ x i j, u x i ≠ v x j) :
    Continuous fun x => value m F (u x) (v x) :=
  (continuous_cauchy cu cv hne).mul
    ((continuous_factors m cu cv hne).mul (hF.continuous cu cv hu hv))

lemma continuous_block (m : Fin k → Bool) (hF : Test 2 d F) :
    Continuous fun z : Angles k k => value m F (U z) (V z) :=
  continuous_value m hF continuous_U continuous_V (inside_U le_rfl) (inside_V le_rfl) U_ne_V

end Continuity

lemma diff_value (m : Fin k → Bool) (hF : Test R d F) {z : ℂ} {u v : ℂ → Fin k → ℂ}
    (cu : ∀ i, DifferentiableAt ℂ (fun x => u x i) z)
    (cv : ∀ i, DifferentiableAt ℂ (fun x => v x i) z)
    (hu : ∀ i, Inside R (u z i)) (hv : ∀ i, Inside R (v z i)) (hn : ∀ i j, u z i ≠ v z j) :
    DifferentiableAt ℂ (fun x => value m F (u x) (v x)) z := by
  refine DifferentiableAt.fun_mul ?_ (DifferentiableAt.fun_mul ?_ (hF.diff cu cv hu hv))
  · simp only [cauchy, Matrix.det_apply', Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_mul
      (differentiableAt_const _) (DifferentiableAt.fun_finsetProd fun i _ =>
        diff_M (cu _) (cv _) (hn (σ i) i))
  · refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    cases m i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact diff_M (cv i) (cu i) (hn i i).symm
    · exact differentiableAt_const _

def reindex (σ τ : Equiv.Perm (Fin k)) (z : Angles k k) : Angles k k :=
  (z.1 ∘ σ, z.2 ∘ τ)

lemma avg_reindex {f : Angles k k → ℂ} (hf : Continuous f) (σ τ : Equiv.Perm (Fin k)) :
    avg (fun z => f (reindex σ τ z)) = avg f := by
  let p := reindex σ τ
  have hp : Continuous p :=
    (continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
  have hs : Function.Surjective p := by
    rintro ⟨x,y⟩
    exact ⟨(x ∘ σ.symm, y ∘ τ.symm), by simp [p, reindex, Function.comp_def]⟩
  have hm (x y) : p (x*y) = p x * p y := by
    apply Prod.ext <;> funext i <;> simp [p, reindex]
  exact avg_map p hp hs hm hf

set_option maxHeartbeats 550000 in
/-- Independent permutations of each phase vector preserve the average. -/
lemma avg_perm {f : (Fin k → ℂ) → (Fin k → ℂ) → ℂ}
    (hf : Continuous fun z : Angles k k => f (U z) (V z)) (σ τ : Equiv.Perm (Fin k)) :
    avg (fun z : Angles k k => f (U z ∘ σ) (V z ∘ τ)) = avg (fun z => f (U z) (V z)) := by
  have he (z) : f (U (reindex σ τ z)) (V (reindex σ τ z)) = f (U z ∘ σ) (V z ∘ τ) := by
    apply congrArg₂ f <;> funext i <;> simp [reindex, U, V]
  have h := avg_reindex (f := fun z => f (U z) (V z)) hf σ τ
  simp_rw [he] at h
  exact h

theorem block_perm (hF : Test 2 d F) (m : Fin k → Bool) (σ : Equiv.Perm (Fin k)) :
    block (m ∘ σ) F = block m F := by
  have he (u v : Fin k → ℂ) : value (m ∘ σ) F (u ∘ σ) (v ∘ σ) = value m F u v := by
    rw [value, value, cauchy_perm, hF.perm]
    have h : factors (m ∘ σ) (u ∘ σ) (v ∘ σ) = factors m u v :=
      Equiv.prod_comp σ (fun i => if m i then 1 else M (v i) (u i))
    rw [h]
  unfold block
  rw [← avg_perm (f := value (m ∘ σ) F) (continuous_block _ hF) σ σ]
  simp_rw [he]

set_option maxHeartbeats 550000 in
theorem two_marks (hF : Test 2 d F) (m : Fin k → Bool) {i j} (hij : i ≠ j)
    (hi : m i = true) (hj : m j = true) : block m F = 0 := by
  let σ := Equiv.swap i j
  have he (u v : Fin k → ℂ) : value m F (u ∘ σ) (v ∘ ⇑(1 : Equiv.Perm (Fin k))) =
      -1 * value m F u v := by
    have h : factors m (u ∘ σ) v = factors m u v := by
      refine prod_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · simp [hl, hi]
      by_cases hl' : l = j
      · simp [hl', hj]
      simp [σ, Equiv.swap_apply_of_ne_of_ne hl hl']
    rw [value, value, hF.perm]
    change cauchy (u ∘ σ) v * (factors m (u ∘ σ) v * _) = _
    rw [cauchy_swap, h]
    simp [σ, Equiv.Perm.sign_swap hij]
  have ht := avg_perm (f := value m F) (continuous_block m hF) σ 1
  simp_rw [he] at ht
  rw [avg_const_mul] at ht
  unfold block
  linear_combination -ht / 2

end Interlaced
