import FlagInsert

/-! Move the new u circle through the inner v circles. Expanding the first
row leaves one simple pole per summand, even for coincident inner phases. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {S T R : ℝ} {t : ℂ} {F : Family}

lemma diff_cons {s : ℂ → ℂ} {u : ℂ → Fin k → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℂ s z) (hu : ∀ i, DifferentiableAt ℂ (fun x => u x i) z) :
    ∀ i, DifferentiableAt ℂ (fun x => (Fin.cons (s x) (u x) : Fin (k+1) → ℂ) i) z := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hs
  | succ i => simpa using hu i

lemma continuous_cons {X : Type*} [TopologicalSpace X] {s : X → ℂ} {u : X → Fin k → ℂ}
    (hs : Continuous s) (hu : ∀ i, Continuous fun x => u x i) :
    ∀ i, Continuous fun x => (Fin.cons (s x) (u x) : Fin (k+1) → ℂ) i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hs
  | succ i => simpa using hu i

lemma apart_cons {s t : ℂ} {u v : Fin k → ℂ} (hst : s ≠ t)
    (hu : ∀ i, u i ≠ t) (hv : ∀ i, v i ≠ s) (huv : ∀ i j, u i ≠ v j) :
    ∀ i j, (Fin.cons s u : Fin (k+1) → ℂ) i ≠ (Fin.cons t v : Fin (k+1) → ℂ) j := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hst, hu, fun i => (hv i).symm, huv]

private lemma ct_row (u v : Fin k → ℂ) (hv : ∀ i, ‖v i‖ = 2) (hs : 2 < S)
    (ht : S < ‖t‖) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (band 1 S)) :
    ct S (fun s => cauchy (Fin.cons s u) (Fin.cons t v) * g s) =
    ct 1 (fun s => cauchy (Fin.cons s u) (Fin.cons t v) * g s) +
      ∑ i, cauchy u (Function.update v i t) * g (v i) := by
  let p (b a z : ℂ) := M z b * (a * g z)
  let d (i) := cauchy u (Function.update v i t)
  have hs1 : 1 < S := one_lt_two.trans hs
  have he (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ S) (hn : r ≠ 2) :
      ct r (fun s => cauchy (Fin.cons s u) (Fin.cons t v) * g s) =
      ct r (p t (cauchy u v)) - ∑ i, ct r (p (v i) (d i)) := by
    have hr0 := one_pos.trans_le hr
    have hc (b a : ℂ) (hb : r ≠ ‖b‖) : Continuous (fun w => p b a (pt r w)) :=
      (continuous_M (continuous_pt r) continuous_const
        (fun w e => hb ((norm_pt hr0 w).symm.trans (congrArg norm e)))).mul
      (continuous_const.mul (on_circle hr0 hg.continuousOn
        fun z hz => by change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ S; rw [hz]; exact ⟨hr, hr'⟩))
    have hc' (i) : Continuous (fun w => p (v i) (d i) (pt r w)) := hc _ _ (by rw [hv]; exact hn)
    have eq (s) : cauchy (Fin.cons s u) (Fin.cons t v) * g s =
        p t (cauchy u v) s - ∑ i, p (v i) (d i) s := by
      rw [cauchy_row, sub_mul, sum_mul]
      simp only [p, d, mul_assoc]
    simp_rw [eq]
    unfold ct
    rw [avg_sub (f := fun w => p t (cauchy u v) (pt r w))
      (g := fun w => ∑ i, p (v i) (d i) (pt r w))
      (hc _ _ (hr'.trans_lt ht).ne) (continuous_finsetSum _ fun i _ => hc' i),
      avg_sum _ (f := fun i w => p (v i) (d i) (pt r w)) (fun i _ => hc' i)]
  have hd (a : ℂ) : DifferentiableOn ℂ (fun z => a * g z) (band 1 S) :=
    (differentiableOn_const _).fun_mul hg
  have h0 : ct S (p t (cauchy u v)) = ct 1 (p t (cauchy u v)) := by
    apply ct_move one_pos hs1.le
    refine DifferentiableOn.fun_mul ?_ (hd _)
    exact fun z hz => (diff_M differentiableAt_id (differentiableAt_const _)
      (show z ≠ t from fun e => (hz.2.trans_lt ht).ne (congrArg norm e))).differentiableWithinAt
  have hi (i) : ct S (p (v i) (d i)) = ct 1 (p (v i) (d i)) - d i * g (v i) :=
    ct_jump one_pos (by rw [hv]; norm_num) (by rw [hv]; exact hs) (hd _)
  rw [he S hs1.le le_rfl hs.ne', he 1 le_rfl hs1.le one_lt_two.ne, h0]
  simp_rw [hi]
  rw [sum_sub_distrib, sub_sub_eq_add_sub]
  unfold d
  ring

/-- At the off-diagonal pole, the surviving v entry is replaced by t. -/
def merged (m : Fin k → Bool) (c : ℂ) (F : Family) (i : Fin k) (t : ℂ) (u v : Fin k → ℂ) : ℂ :=
  cauchy u (Function.update v i t) *
    ((M t (v i) + c) * (factors m u v * F k u (Function.update v i t)))

theorem ct_crossing (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (hs : 2 < S) (ht : S < ‖t‖) (ht' : ‖t‖ ≤ R) (z : Angles k k) :
    ct S (fun s => joined m c F (U z) (V z) s t) =
      ct 1 (fun s => joined m c F (U z) (V z) s t) +
      ∑ i, merged m c F i t (U z) (V z) := by
  have hR := (hs.trans ht).le.trans ht'
  let g (s : ℂ) := (M t s + c) * (factors m (U z) (V z) *
    F (k+1) (Fin.cons s (U z)) (Fin.cons t (V z)))
  have hg : DifferentiableOn ℂ g (band 1 S) := by
    intro x hx
    have ht0 : Inside R t :=
      ⟨norm_pos_iff.mp (zero_lt_two.trans (hs.trans ht)), ht'⟩
    have hx0 : Inside R x :=
      ⟨norm_pos_iff.mp (one_pos.trans_le hx.1), hx.2.trans (ht.le.trans ht')⟩
    have hx' := diff_M (z := x) (b := id) (differentiableAt_const t) differentiableAt_id
      (show t ≠ x from fun e => (hx.2.trans_lt ht).ne (congrArg norm e.symm))
    exact ((hx'.fun_add (differentiableAt_const _)).fun_mul
      ((differentiableAt_const _).fun_mul (hF.diff
        (u := fun s => Fin.cons s (U z)) (v := fun _ => Fin.cons t (V z))
        (diff_cons (s := id) (u := fun _ => U z) differentiableAt_id (fun _ => differentiableAt_const _))
        (fun _ => differentiableAt_const _)
        (inside_cons hx0 (inside_U hR z)) (inside_cons ht0 (inside_V hR z))))).differentiableWithinAt
  unfold joined
  rw [ct_row (U z) (V z) (norm_V z) hs ht hg]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  simp only [g, merged, hF.merge (U z) (V z) i t (inside_V hR z i)]

end Interlaced
