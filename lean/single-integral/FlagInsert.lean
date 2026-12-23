import FlagBlock

/-! Integration of a fresh pair and resampling a single phase. -/

noncomputable section
namespace Interlaced
open Berele

variable {d k : ℕ} {R : ℝ} {F : Family}

/-- A new pair is parametrized in the order (v,u). -/
def insertPair (w : Circle × Circle) (z : Angles k k) : Angles (k+1) (k+1) :=
  (Fin.cons w.2 z.1, Fin.cons w.1 z.2)

theorem avg_insert {f : Angles (k+1) (k+1) → ℂ} (hf : Continuous f) :
    avg f = avg (fun w => avg (fun z => f (insertPair w z))) := by
  let p : (Circle × Circle) × Angles k k → Angles (k+1) (k+1) := Function.uncurry insertPair
  have hp : Continuous p := by
    exact ((continuous_snd.comp continuous_fst).finCons (A := fun _ => Circle)
      (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_fst.comp continuous_fst).finCons (A := fun _ => Circle)
        (continuous_snd.comp continuous_snd))
  have hs : Function.Surjective p := by
    rintro ⟨x,y⟩
    refine ⟨((y 0,x 0), Fin.tail x, Fin.tail y), ?_⟩
    simp [p, insertPair]
  have hm (x y) : p (x*y) = p x * p y := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> simp [p, Function.uncurry, insertPair]
  rw [← avg_map p hp hs hm hf]
  exact avg_pair (hf.comp hp)

/-- Averaging an independent phase into slot i leaves the original average. -/
theorem resample {f : (Fin k → ℂ) → (Fin k → ℂ) → ℂ}
    (hf : Continuous fun z : Angles k k => f (U z) (V z)) (i : Fin k) :
    avg (fun z : Angles k k => ct 2 fun t => f (U z) (Function.update (V z) i t)) =
      avg (fun z => f (U z) (V z)) := by
  let p (x : Angles k k × Circle) : Angles k k :=
    (x.1.1, Function.update x.1.2 i x.2)
  have hp : Continuous p :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).update i continuous_snd)
  have hs : Function.Surjective p := by
    rintro ⟨x,y⟩
    exact ⟨((x,y), y i), by simp [p]⟩
  have hm (x y) : p (x*y) = p x * p y := by
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j = i <;> simp [p,h]
  have h := avg_map p hp hs hm (f := fun z => f (U z) (V z)) hf
  have he (x) : f (U (p x)) (V (p x)) = f (U x.1) (Function.update (V x.1) i (pt 2 x.2)) := by
    apply congrArg₂ f
    · rfl
    · funext j
      by_cases hj : j = i <;> simp [p, V, hj]
  rw [avg_pair (f := fun x => f (U (p x)) (V (p x))) (hf.comp hp)] at h
  simp_rw [he] at h
  exact h

def joined (m : Fin k → Bool) (c : ℂ) (F : Family) (u v : Fin k → ℂ) (s t : ℂ) : ℂ :=
  cauchy (Fin.cons s u) (Fin.cons t v) *
    ((M t s + c) * (factors m u v * F (k+1) (Fin.cons s u) (Fin.cons t v)))

lemma joined_slice (m : Fin k → Bool) (c : ℂ) (F : Family) (u v : Fin k → ℂ) (s t : ℂ)
    (ht : t ≠ 0) (hst : s ≠ t) (hu : ∀ i, u i ≠ t) (hv : ∀ i, v i ≠ s)
    (huv : ∀ i j, u i ≠ v j) :
    joined m c F u v s t = M s t * (M t s + c) * value m (slice s t F) u v := by
  rw [joined, cauchy_cons s t u v ht hst hu hv huv, value, slice, exterior]
  ring

lemma joined_add (m : Fin k → Bool) (c : ℂ) (F : Family) (u v : Fin k → ℂ) (s t : ℂ) :
    joined m c F u v s t =
      value (Fin.cons false m) F (Fin.cons s u) (Fin.cons t v) +
      c * value (Fin.cons true m) F (Fin.cons s u) (Fin.cons t v) := by
  simp only [joined, value, factors, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  ring

lemma joined_block (m : Fin k → Bool) (c : ℂ) (hF : Test 2 d F) :
    ct 2 (fun t => ct 1 (fun s =>
      avg (fun z : Angles k k => joined m c F (U z) (V z) s t))) =
      block (Fin.cons false m) F + c * block (Fin.cons true m) F := by
  let g (b : Bool) (z : Angles (k+1) (k+1)) :=
    value (Fin.cons b m) F (U z) (V z)
  let f (z) := g false z + c * g true z
  have hg (b) : Continuous (g b) := continuous_block _ hF
  have hf : Continuous f := (hg false).add (continuous_const.mul (hg true))
  have h : avg f = block (Fin.cons false m) F + c * block (Fin.cons true m) F := by
    unfold f block
    rw [avg_add (hg false) (g := fun z => c * g true z) (continuous_const.mul (hg true)),
      avg_const_mul]
  have he (w : Circle × Circle) (z : Angles k k) :
      f (insertPair w z) = joined m c F (U z) (V z) (pt 1 w.2) (pt 2 w.1) := by
    have hu : U (insertPair w z) = Fin.cons (pt 1 w.2) (U z) := by
      funext i; cases i using Fin.cases <;> simp [U, insertPair]
    have hv : V (insertPair w z) = Fin.cons (pt 2 w.1) (V z) := by
      funext i; cases i using Fin.cases <;> simp [V, insertPair]
    simp only [f, g, hu, hv, joined_add]
  have hc : Continuous fun w => avg fun z => f (insertPair w z) := by
    apply continuous_avg
    exact hf.comp (((continuous_snd.comp continuous_fst).finCons (A := fun _ => Circle)
      (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_fst.comp continuous_fst).finCons (A := fun _ => Circle)
        (continuous_snd.comp continuous_snd)))
  rw [← h, avg_insert hf, avg_pair hc]
  simp_rw [he]
  rfl

end Interlaced
