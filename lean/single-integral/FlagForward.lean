import FlagStep

/-! First integrate the new u variable, keeping the new v fixed. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {R S T : ℝ} {F : Family} {t : ℂ}

private def innerMean (m : Fin k → Bool) (c : ℂ) (F : Family) (S : ℝ) (t : ℂ) :=
  ct S fun s => avg fun z : Angles k k => joined m c F (U z) (V z) s t

private lemma inner_cont (m : Fin k → Bool) (c : ℂ) (hF : Test R d F) (h : Radii R S T) :
    Continuous fun w => innerMean m c F S (pt T w) := by
  let g (p : Circle × Circle) (z : Angles k k) := joined m c F (U z) (V z) (pt S p.2) (pt T p.1)
  have hc : Continuous (fun p => avg (g p)) := continuous_avg (f := g) (joined_cont m c hF h)
  exact continuous_avg (f := fun w w' => avg (g (w,w'))) hc

private lemma in_block (m : Fin k → Bool) (c : ℂ) (hF : Test R d F) (h : Radii R S ‖t‖) :
    innerMean m c F S t = avg (fun z : Angles k k =>
      ct S fun s => joined m c F (U z) (V z) s t) ∧
    Continuous (fun z : Angles k k => ct S fun s => joined m c F (U z) (V z) s t) := by
  let g (w : Circle) (z : Angles k k) := joined m c F (U z) (V z) (pt S w) t
  have hc : Continuous (Function.uncurry g) :=
    continuous_joined (X := Circle × Angles k k) m c hF h (z := Prod.snd)
      (s := fun x => pt S x.1) (t := fun _ => t)
      continuous_snd ((continuous_pt S).comp continuous_fst) continuous_const
      (fun _ => norm_pt h.pos _) (fun _ => rfl)
  exact ⟨avg_switch (f := g) hc,
    continuous_avg (f := fun z w => g w z) (by
      simpa only [Function.uncurry_def, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
        hc.comp (f := Prod.swap) continuous_swap)⟩

private lemma inner_crossing (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (hs : 2 < S) (ht : S < ‖t‖) (ht' : ‖t‖ ≤ R) :
    innerMean m c F S t = innerMean m c F 1 t +
      ∑ i, (if m i then c else -1) *
        avg (fun z : Angles k k => value m F (U z) (Function.update (V z) i t)) := by
  have h := hs.trans ht
  have h₁ := in_block m c hF (.unit h.le ht')
  rw [(in_block m c hF (.forward hs ht ht')).1, h₁.1]
  simp_rw [ct_crossing m c hF hs ht ht']
  let g (i) (z : Angles k k) := merged m c F i t (U z) (V z)
  have hg (i) : Continuous (g i) := continuous_merged m c hF i h ht'
  rw [avg_add (f := fun z => ct 1 fun s => joined m c F (U z) (V z) s t)
    (g := fun z => ∑ i, g i z) h₁.2 (continuous_finsetSum _ fun i _ => hg i),
    avg_sum _ (f := g) (fun i _ => hg i)]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => avg_merged m c hF i h ht')

private lemma move_outer (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (ht : 2 ≤ T) (ht' : T ≤ R) (z : Angles k k) {s : ℂ} (hs : ‖s‖ = 1) :
    ct T (joined m c F (U z) (V z) s) = ct 2 (joined m c F (U z) (V z) s) := by
  apply ct_move zero_lt_two ht
  intro t ht0
  have hR := ht.trans ht'
  have hu : Inside R s := ⟨norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero),
    hs.trans_le (one_le_two.trans hR)⟩
  have hv : Inside R t := ⟨norm_pos_iff.mp (zero_lt_two.trans_le ht0.1), ht0.2.trans ht'⟩
  have hn := one_lt_two.trans_le ht0.1
  have hd (b : Bool) : DifferentiableAt ℂ (fun t =>
      value (Fin.cons b m) F (Fin.cons s (U z)) (Fin.cons t (V z))) t := by
    refine diff_value _ hF (u := fun _ => Fin.cons s (U z)) (v := fun t => Fin.cons t (V z))
      (fun _ => differentiableAt_const _)
      (diff_cons (s := id) (u := fun _ => V z) differentiableAt_id (fun _ => differentiableAt_const _))
      (inside_cons hu (inside_U hR z)) (inside_cons hv (inside_V hR z)) ?_
    exact apart_cons (fun e => hn.ne (hs.symm.trans (congrArg norm e)))
      (fun i e => hn.ne ((norm_U z i).symm.trans (congrArg norm e)))
      (fun i e => one_lt_two.ne (hs.symm.trans ((congrArg norm e.symm).trans (norm_V z i))))
      (U_ne_V z)
  rw [show joined m c F (U z) (V z) s = _ from funext (joined_add m c F (U z) (V z) s)]
  exact ((hd false).fun_add ((differentiableAt_const c).fun_mul (hd true))).differentiableWithinAt

private lemma outer_first (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (ht : 2 ≤ T) (ht' : T ≤ R) :
    ct T (innerMean m c F 1) =
      avg (fun p : Circle × Angles k k => ct T
        (joined m c F (U p.2) (V p.2) (pt 1 p.1))) := by
  let g (w : Circle) (p : Circle × Angles k k) :=
    joined m c F (U p.2) (V p.2) (pt 1 p.1) (pt T w)
  have hc : Continuous (Function.uncurry g) :=
    continuous_joined (X := Circle × Circle × Angles k k) m c hF (.unit ht ht')
      (z := fun x => x.2.2) (s := fun x => pt 1 x.2.1) (t := fun x => pt T x.1)
      (continuous_snd.comp continuous_snd)
      ((continuous_pt 1).comp (continuous_fst.comp continuous_snd))
      ((continuous_pt T).comp continuous_fst)
      (fun _ => norm_pt one_pos _) (fun _ => norm_pt (zero_lt_two.trans_le ht) _)
  have he (w) : avg (g w) = innerMean m c F 1 (pt T w) := by
    have hg : Continuous (g w) := by
      simpa only [Function.uncurry_def, Function.comp_def] using
        hc.comp (f := fun p : Circle × Angles k k => (w,p)) (continuous_const.prodMk continuous_id)
    exact avg_pair hg
  have he' := avg_switch (f := g) hc
  simp_rw [he] at he'
  exact he'

private lemma separated (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (ht : 2 ≤ T) (ht' : T ≤ R) :
    ct T (innerMean m c F 1) = block (Fin.cons false m) F + c * block (Fin.cons true m) F := by
  have hR := ht.trans ht'
  rw [← joined_block m c (hF.restrict hR), outer_first m c hF ht ht']
  refine Eq.trans ?_ (outer_first m c hF le_rfl hR).symm
  exact congrArg avg (funext fun p => move_outer m c hF ht ht' p.2 (norm_pt one_pos p.1))

/-- A forward pair creates a new position, or merges at one of the existing
positions. A mark contributes c at a merger, and an unmarked position −1. -/
theorem step_forward (m : Fin k → Bool) (c : ℂ) (hF : Test R d F)
    (hs : 2 < S) (hst : S < T) (ht : T ≤ R) :
    avg (fun w : Circle × Circle => addPair m c F (pt S w.2) (pt T w.1)) =
      block (Fin.cons false m) F + c * block (Fin.cons true m) F +
        (∑ i, if m i then c else -1) * block m F := by
  have h := Radii.forward hs hst ht
  have hT := hs.trans hst
  have hT0 := zero_lt_two.trans hT
  let g (i : Fin k) (t : ℂ) := avg (fun z : Angles k k =>
    value m F (U z) (Function.update (V z) i t))
  let d (i) := if m i then c else -1
  have he (w : Circle) : avg (fun a : Circle => addPair m c F (pt S a) (pt T w)) =
      innerMean m c F 1 (pt T w) + ∑ i, d i * g i (pt T w) := by
    refine Eq.trans ?_ (inner_crossing m c hF hs (hst.trans_eq (norm_pt hT0 w).symm)
      ((norm_pt hT0 w).trans_le ht))
    refine congrArg avg (funext fun a => ?_)
    exact addPair_eq m c F (by rw [norm_pt h.pos]; exact hs) (by rw [norm_pt hT0]; exact hT)
      fun e => hst.ne ((norm_pt h.pos a).symm.trans ((congrArg norm e).trans (norm_pt hT0 w)))
  have hg (i) : Continuous (fun w => g i (pt T w)) :=
    continuous_avg (f := fun w (z : Angles k k) =>
      value m F (U z) (Function.update (V z) i (pt T w))) (continuous_reinsert m hF i hT.le ht)
  have hd (i) : Continuous (fun w => d i * g i (pt T w)) := continuous_const.mul (hg i)
  rw [avg_pair (addPair_cont m c hF h hs hT)]
  simp_rw [he]
  rw [avg_add (f := fun w => innerMean m c F 1 (pt T w)) (g := fun w => ∑ i, d i * g i (pt T w))
    (inner_cont m c hF (.unit hT.le ht)) (continuous_finsetSum _ fun i _ => hd i),
    avg_sum _ (f := fun i w => d i * g i (pt T w)) (fun i _ => hd i), sum_mul]
  apply congrArg₂ (· + ·)
  · exact separated m c hF hT.le ht
  · refine sum_congr rfl fun i _ => ?_
    rw [avg_const_mul]
    exact congrArg (d i * ·) (ct_reinsert m hF i hT.le ht)

end Interlaced
