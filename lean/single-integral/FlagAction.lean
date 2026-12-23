import FlagReverse

/-! The two kinds of separated blocks transform independently in the
basis consisting of the omitted block and the difference of the blocks. -/

noncomputable section
namespace Interlaced
open Berele Finset

def ordinary (F : Family) (r : ℕ) : ℂ := block (unmarked r) F
def omitted (F : Family) (r : ℕ) : ℂ := block (marked r) F

def shift (a : ℂ) (f : ℕ → ℂ) (r : ℕ) : ℂ := f (r+1) + (a - r) * f r

variable {d k : ℕ} {R S T : ℝ} {F : Family} {p q : ℂ}

private lemma step (m : Fin k → Bool) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T)
    (hpq : (S < T ∧ p = 0) ∨ (T < S ∧ q = -(d : ℂ))) :
    avg (fun w : Circle × Circle => addPair m (q-p) F (pt S w.2) (pt T w.1)) =
      block (Fin.cons false m) F + (q-p) * block (Fin.cons true m) F +
      ((∑ i, if m i then q-p else -1) + p) * block m F := by
  rcases hpq with ⟨hst, rfl⟩|⟨hst, rfl⟩
  · rw [step_forward m _ hF hs hst h.right, add_zero]
  · rw [step_reverse m _ hF ht hst h.left, add_mul]
    ring

lemma ordinary_step (r : ℕ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T)
    (hpq : (S < T ∧ p = 0) ∨ (T < S ∧ q = -(d : ℂ))) :
    avg (fun w : Circle × Circle => addPair (unmarked r) (q-p) F (pt S w.2) (pt T w.1)) =
      shift p (ordinary F) r + (q-p) * omitted F r := by
  have he : (Fin.cons false (unmarked r) : Fin (r+1) → Bool) = unmarked (r+1) := by
    funext i; cases i using Fin.cases <;> simp [unmarked]
  rw [step _ hF h hs ht hpq, he, shift, ordinary, ordinary, omitted, marked]
  have ha : (∑ i, if unmarked r i then q-p else (-1 : ℂ)) = -(r : ℂ) := by
    simp [unmarked]
  rw [ha]
  ring

lemma omitted_step (r : ℕ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T)
    (hpq : (S < T ∧ p = 0) ∨ (T < S ∧ q = -(d : ℂ))) :
    avg (fun w : Circle × Circle => addPair (marked r) (q-p) F (pt S w.2) (pt T w.1)) =
      shift q (omitted F) r := by
  let i : Fin (r+2) := (0 : Fin (r+1)).succ
  have hi : i ≠ 0 := Fin.succ_ne_zero _
  have h₂ := hF.restrict (h.outer.trans h.right)
  have he : (Fin.cons false (marked r) : Fin (r+2) → Bool) =
      marked (r+1) ∘ Equiv.swap 0 i := by
    funext j
    cases j using Fin.cases with
    | zero => simp [i, marked, unmarked]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [i, marked]
      | succ j =>
        have hn : j.succ.succ ≠ i := fun e => (Fin.succ_ne_zero j) (Fin.succ_inj.mp e)
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn, marked, unmarked]
  have hb : block (Fin.cons true (marked r)) F = 0 :=
    two_marks h₂ _ hi.symm (by simp) (by simp [i, marked])
  have ha : (∑ j, if marked r j then q-p else (-1 : ℂ)) = q-p-r := by
    rw [Fin.sum_univ_succ]
    simp [marked, unmarked, sub_eq_add_neg]
  rw [step _ hF h hs ht hpq, he, block_perm h₂, hb, ha, shift, omitted, omitted]
  ring

lemma difference_step (r : ℕ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T)
    (hpq : (S < T ∧ p = 0) ∨ (T < S ∧ q = -(d : ℂ))) :
    avg (fun w : Circle × Circle =>
      addPair (unmarked r) (q-p) F (pt S w.2) (pt T w.1) -
      addPair (marked r) (q-p) F (pt S w.2) (pt T w.1)) =
      shift p (ordinary F - omitted F) r := by
  rw [avg_sub (addPair_cont _ _ hF h hs ht) (addPair_cont _ _ hF h hs ht),
    ordinary_step r hF h hs ht hpq, omitted_step r hF h hs ht hpq]
  simp only [shift, Pi.sub_apply]
  ring

/-- The one-based pair number, in descending order for the recursion. -/
def label (i : Fin k) : ℕ := k - i.val

lemma labels_succ (k : ℕ) :
    List.ofFn (@label (k+1)) = (k+1) :: List.ofFn (@label k) := by
  rw [List.ofFn_succ]
  simp [label]
  rfl

/-- Apply one shift for each pair label, in the given radial order. -/
def steps (a : ℂ) : List ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], f => f
  | j :: l, f => shift (a * j) (steps a l f)

lemma shift_comm (a c : ℂ) (f : ℕ → ℂ) : shift a (shift c f) = shift c (shift a f) := by
  funext r
  simp only [shift]
  ring

lemma steps_comm (a c : ℂ) (l : List ℕ) (f : ℕ → ℂ) :
    steps a l (shift c f) = shift c (steps a l f) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [steps, ih, steps, shift_comm]

lemma steps_perm (a : ℂ) {l m : List ℕ} (h : l.Perm m) (f : ℕ → ℂ) :
    steps a l f = steps a m f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [steps, steps, ih]
  | swap => simp only [steps]; exact shift_comm _ _ _
  | trans _ _ ih ih' => exact ih.trans ih'

lemma steps_add (a : ℂ) (l : List ℕ) (f g : ℕ → ℂ) :
    steps a l (f + g) = steps a l f + steps a l g := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [steps, ih, steps, steps]
    funext r
    simp only [shift, Pi.add_apply]
    ring

lemma steps_integral {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a : ℂ) (l : List ℕ) (g : G → ℂ) (f : G → ℕ → ℂ)
    (hc : ∀ r, Continuous fun w => g w * f w r) (r : ℕ) :
    Continuous (fun w => g w * steps a l (f w) r) ∧
    avg (fun w => g w * steps a l (f w) r) =
      steps a l (fun j => avg fun w => g w * f w j) r := by
  induction l generalizing r with
  | nil => exact ⟨hc _, rfl⟩
  | cons j l ih =>
    let d := a * j - r
    let h (i : ℕ) (w) := g w * steps a l (f w) i
    have he (w) : g w * steps a (j :: l) (f w) r = h (r+1) w + d * h r w := by
      simp only [steps, shift, d, h]
      ring
    have hh (i) : Continuous (h i) := (ih i).1
    rw [funext he]
    refine ⟨(hh _).add (continuous_const.mul (hh r)), ?_⟩
    rw [avg_add (hh (r+1)) (g := fun w => d * h r w) (continuous_const.mul (hh r)),
      avg_const_mul]
    unfold h
    rw [(ih (r+1)).2, (ih r).2, steps]
    rfl

lemma steps_at_one (n : ℕ) (f : ℕ → ℂ) : steps 1 (List.ofFn (@label n)) f 1 = f (n+1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [labels_succ, steps, ← steps_comm, ih]
    simp [shift]

theorem steps_at_zero (k : ℕ) (f : ℕ → ℂ) :
    steps 1 (List.ofFn (@label k)) f 0 = (k.factorial : ℂ) * ∑ r ∈ range (k+1), f r / r.factorial := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    rw [labels_succ, steps, shift, zero_add, steps_at_one, ih]
    conv_rhs =>
      rw [sum_range_succ, mul_add, mul_div_cancel₀ _ (by positivity : ((k+1).factorial : ℂ) ≠ 0)]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_zero]
    ring

end Interlaced
