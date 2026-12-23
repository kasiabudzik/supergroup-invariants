import FlagMerge

/-! Integrate one new pair through the separated block. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {R S T : ℝ} {F : Family}

structure Radii (R S T : ℝ) : Prop where
  pos : 0 < S
  outer : 2 ≤ T
  different : S ≠ T
  clear : S ≠ 2
  left : S ≤ R
  right : T ≤ R

lemma Radii.unit (ht : 2 ≤ T) (ht' : T ≤ R) : Radii R 1 T :=
  ⟨one_pos, ht, (one_lt_two.trans_le ht).ne, one_lt_two.ne,
    (one_le_two.trans ht).trans ht', ht'⟩

lemma Radii.forward (hs : 2 < S) (hst : S < T) (ht : T ≤ R) : Radii R S T :=
  ⟨zero_lt_two.trans hs, (hs.trans hst).le, hst.ne, hs.ne', hst.le.trans ht, ht⟩

lemma Radii.reverse (ht : 2 < T) (hst : T < S) (hs : S ≤ R) : Radii R S T :=
  ⟨zero_lt_two.trans (ht.trans hst), ht.le, hst.ne', (ht.trans hst).ne', hs, hst.le.trans hs⟩

lemma continuous_joined (m : Fin k → Bool) (c : ℂ) (hF : Test R d F) (h : Radii R S T)
    {X : Type*} [TopologicalSpace X] {s t : X → ℂ} {z : X → Angles k k}
    (cz : Continuous z) (cs : Continuous s) (ct' : Continuous t)
    (hs : ∀ x, ‖s x‖ = S) (ht : ∀ x, ‖t x‖ = T) :
    Continuous fun x => joined m c F (U (z x)) (V (z x)) (s x) (t x) := by
  let u (x) : Fin (k+1) → ℂ := Fin.cons (s x) (U (z x))
  let v (x) : Fin (k+1) → ℂ := Fin.cons (t x) (V (z x))
  have hR := h.outer.trans h.right
  have hu (x i) : Inside R (u x i) :=
    inside_cons ⟨norm_ne_zero_iff.mp ((hs x).trans_ne h.pos.ne'), (hs x).trans_le h.left⟩
      (inside_U hR (z x)) i
  have hv (x i) : Inside R (v x i) :=
    inside_cons ⟨norm_ne_zero_iff.mp ((ht x).trans_ne (zero_lt_two.trans_le h.outer).ne'),
      (ht x).trans_le h.right⟩ (inside_V hR (z x)) i
  have hn (x) : s x ≠ t x := fun e => h.different ((hs x).symm.trans ((congrArg norm e).trans (ht x)))
  have hap (x) : ∀ i j, u x i ≠ v x j :=
    apart_cons (hn x) (fun i e => (one_lt_two.trans_le h.outer).ne
      ((norm_U _ i).symm.trans ((congrArg norm e).trans (ht x))))
      (fun i e => h.clear ((hs x).symm.trans ((congrArg norm e.symm).trans (norm_V _ i))))
      (U_ne_V (z x))
  have cu : ∀ i, Continuous fun x => u x i :=
    continuous_cons (u := fun x => U (z x)) cs (fun i => (continuous_U i).comp cz)
  have cv : ∀ i, Continuous fun x => v x i :=
    continuous_cons (u := fun x => V (z x)) ct' (fun i => (continuous_V i).comp cz)
  exact (continuous_cauchy (u := u) (v := v) cu cv hap).mul
    (((continuous_M ct' cs fun x => (hn x).symm).add continuous_const).mul
      ((continuous_factors m (fun i => (continuous_U i).comp cz)
        (fun i => (continuous_V i).comp cz) (fun x => U_ne_V (z x))).mul
      (hF.continuous (u := u) (v := v) cu cv hu hv)))

/-- The additional factor for one pair of circles outside the block. -/
def addPair (m : Fin k → Bool) (c : ℂ) (F : Family) (s t : ℂ) : ℂ :=
  M s t * (M t s + c) * block m (slice s t F)

lemma addPair_eq (m : Fin k → Bool) (c : ℂ) (F : Family) {s t : ℂ}
    (hs : 2 < ‖s‖) (ht : 2 < ‖t‖) (hst : s ≠ t) :
    addPair m c F s t = avg fun z : Angles k k => joined m c F (U z) (V z) s t := by
  rw [addPair, block, ← avg_const_mul]
  refine congrArg avg (funext fun z => ?_)
  exact (joined_slice m c F _ _ s t (norm_pos_iff.mp (zero_lt_two.trans ht)) hst
    (fun i => (inside_U le_rfl z i).lt ht) (fun i => (inside_V le_rfl z i).lt hs) (U_ne_V z)).symm

lemma joined_cont (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (h : Radii R S T) :
    Continuous (fun p : (Circle × Circle) × Angles k k =>
      joined m c F (U p.2) (V p.2) (pt S p.1.2) (pt T p.1.1)) :=
  continuous_joined (X := (Circle × Circle) × Angles k k) m c hF h (z := Prod.snd)
    (s := fun x => pt S x.1.2) (t := fun x => pt T x.1.1)
    continuous_snd ((continuous_pt S).comp (continuous_snd.comp continuous_fst))
    ((continuous_pt T).comp (continuous_fst.comp continuous_fst))
    (fun _ => norm_pt h.pos _) (fun _ => norm_pt (zero_lt_two.trans_le h.outer) _)

lemma addPair_cont (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T) :
    Continuous fun w : Circle × Circle => addPair m c F (pt S w.2) (pt T w.1) := by
  have he (w : Circle × Circle) := addPair_eq m c F
    (hs.trans_eq (norm_pt h.pos w.2).symm)
    (ht.trans_eq (norm_pt (zero_lt_two.trans ht) w.1).symm)
    (fun e => h.different ((norm_pt h.pos w.2).symm.trans
      ((congrArg norm e).trans (norm_pt (zero_lt_two.trans ht) w.1))))
  simp_rw [he]
  exact continuous_avg (f := fun w : Circle × Circle => fun z =>
    joined m c F (U z) (V z) (pt S w.2) (pt T w.1)) (joined_cont m c hF h)

set_option maxHeartbeats 450000 in
/-- Put the block first in the average, keeping the new pair innermost. -/
lemma addPair_avg (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T) :
    avg (fun w : Circle × Circle => addPair m c F (pt S w.2) (pt T w.1)) =
      avg (fun z : Angles k k => ct T fun t => ct S fun s => joined m c F (U z) (V z) s t) := by
  let f (w : Circle × Circle) (z : Angles k k) :=
    joined m c F (U z) (V z) (pt S w.2) (pt T w.1)
  have hf : Continuous (Function.uncurry f) := joined_cont m c hF h
  have he (w : Circle × Circle) : addPair m c F (pt S w.2) (pt T w.1) = avg (f w) :=
    addPair_eq m c F (by rw [norm_pt h.pos]; exact hs)
      (by rw [norm_pt (zero_lt_two.trans ht)]; exact ht)
      (fun e => h.different ((norm_pt h.pos w.2).symm.trans
        ((congrArg norm e).trans (norm_pt (zero_lt_two.trans ht) w.1))))
  rw [funext he, avg_switch (f := f) hf]
  refine congrArg avg (funext fun z => ?_)
  have hc : Continuous (fun w : Circle × Circle => f w z) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      (hf.comp (f := fun w : Circle × Circle => (w,z)) (continuous_id.prodMk continuous_const))
  unfold ct
  exact avg_pair hc

end Interlaced
