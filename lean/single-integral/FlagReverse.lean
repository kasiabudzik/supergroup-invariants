import FlagForward

/-! Reverse the two circles of the new pair. The averaged jump includes
one extra term per unpaired exterior variable. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {w k : ℕ} {R S T A : ℝ} {F : Family}

private lemma balanced_slice (m : Fin k → Bool) (hF : Test R w F)
    (ht : 2 < T) (ht' : T ≤ R) (z : Angles k k) :
    Balanced T w (fun s t => value m (slice s t F) (U z) (V z)) (value m F (U z) (V z)) := by
  have h0 := zero_lt_two.trans ht
  have hc : Balanced T 0 (fun s t => exterior s t k (U z) (V z)) 1 := by
    have he (i : Fin k) (_ : i ∈ univ) :
        Balanced T 0 (fun s t => cross s t (U z i) (V z i)) 1 :=
      Balanced.cross_pair h0 (inside_U le_rfl z i).1 (inside_V le_rfl z i).1
        (Or.inl ⟨by rw [norm_U]; exact one_lt_two.trans ht, by rw [norm_V]; exact ht⟩)
    simpa only [prod_const_one, exterior] using
      (Balanced.prod h0 univ (f := fun i s t => cross s t (U z i) (V z i)) (a := fun _ => 1) he)
  have h := Balanced.mul h0 hc (hF.balanced h0 ht' (U z) (V z))
  rw [one_mul] at h
  simpa only [Nat.zero_add, value, slice] using
    Balanced.mul h0 (Balanced.const T (cauchy (U z) (V z)))
      (Balanced.mul h0 (Balanced.const T (factors m (U z) (V z))) h)

private lemma diff_slice (m : Fin k → Bool) (hF : Test R w F)
    (ha : 2 < A) (hs : S ≤ R) {t : ℂ} (ht : 2 < ‖t‖) (ht' : ‖t‖ ≤ R) (z : Angles k k) :
    DifferentiableOn ℂ (fun s => value m (slice s t F) (U z) (V z)) (band A S) := by
  have hR := ht.le.trans ht'
  have hit : Inside R t := ⟨norm_pos_iff.mp (zero_lt_two.trans ht), ht'⟩
  intro s h
  have h2 := ha.trans_le h.1
  have his : Inside R s := ⟨norm_pos_iff.mp (zero_lt_two.trans h2), h.2.trans hs⟩
  apply DifferentiableAt.differentiableWithinAt
  unfold value slice
  refine DifferentiableAt.fun_mul (differentiableAt_const _) (DifferentiableAt.fun_mul
    (differentiableAt_const _) (DifferentiableAt.fun_mul ?_ ?_))
  · exact DifferentiableAt.fun_finsetProd fun i _ =>
      diff_cross differentiableAt_id (differentiableAt_const _) (differentiableAt_const _)
        (differentiableAt_const _) ((inside_V le_rfl z i).lt h2).symm
        ((inside_U le_rfl z i).lt ht).symm
  · exact hF.diff (u := fun s => Fin.cons s (U z)) (v := fun _ => Fin.cons t (V z))
      (diff_cons (s := id) (u := fun _ => U z) differentiableAt_id (fun _ => differentiableAt_const _))
      (fun _ => differentiableAt_const _)
      (inside_cons his (inside_U hR z)) (inside_cons hit (inside_V hR z))

private lemma join_eq (m : Fin k → Bool) (c : ℂ) (F : Family) (z : Angles k k)
    (hs : 2 < S) {t : ℂ} (ht : 2 < ‖t‖) (hn : S ≠ ‖t‖) :
    ct S (fun s => joined m c F (U z) (V z) s t) =
      ct S (fun s => M s t * ((M t s + c) * value m (slice s t F) (U z) (V z))) := by
  apply ct_congr (zero_lt_two.trans hs)
  intro s he
  rw [joined_slice _ _ _ _ _ s t (norm_pos_iff.mp (zero_lt_two.trans ht))
    (fun e => hn (he.symm.trans (congrArg norm e))) (fun i => (inside_U le_rfl z i).lt ht)
    (fun i => (inside_V le_rfl z i).lt (hs.trans_eq he.symm)) (U_ne_V z), mul_assoc]

private lemma pair_jump (m : Fin k → Bool) (c : ℂ) (hF : Test R w F)
    (ha : 2 < A) (ht : A < T) (hs : T < S) (hs' : S ≤ R) (z : Angles k k) :
    ct T (fun t => ct S fun s => joined m c F (U z) (V z) s t) =
    ct T (fun t => ct A fun s => joined m c F (U z) (V z) s t) -
      (c + w) * value m F (U z) (V z) := by
  have h2 := ha.trans ht
  have ht0 := zero_lt_two.trans h2
  have ht' := hs.le.trans hs'
  let f (s t : ℂ) := value m (slice s t F) (U z) (V z)
  let d (t : ℂ) := t * deriv (fun s => f s t) t
  let g (t : ℂ) := ct A (fun s => joined m c F (U z) (V z) s t)
  let e := c * value m F (U z) (V z)
  have hb := balanced_slice m hF h2 ht' z
  have he (t : ℂ) (hn : ‖t‖ = T) :
      ct S (fun s => joined m c F (U z) (V z) s t) = g t - (d t + e) := by
    have hlt := ht.trans_eq hn.symm
    have hgt := hn.trans_lt hs
    have h2t := h2.trans_eq hn.symm
    unfold g
    rw [join_eq m c F z (h2.trans hs) h2t hgt.ne', join_eq m c F z ha h2t hlt.ne,
      ct_pair_jump (zero_lt_two.trans ha) hlt hgt
        (diff_slice m hF ha hs' h2t (hn.trans_le ht') z) c, hb.diag t hn]
  have hc : Continuous fun w => g (pt T w) :=
    continuous_avg (f := fun x y => joined m c F (U z) (V z) (pt A y) (pt T x))
      (continuous_joined (X := Circle × Circle) m c hF (.forward ha ht ht')
        (z := fun _ => z) (s := fun w => pt A w.2) (t := fun w => pt T w.1)
        continuous_const ((continuous_pt _).comp continuous_snd) ((continuous_pt _).comp continuous_fst)
        (fun _ => norm_pt (zero_lt_two.trans ha) _) (fun _ => norm_pt ht0 _))
  have hz : avg (fun w => d (pt T w)) = w * value m F (U z) (V z) := hb.mean
  rw [ct_congr ht0 he]
  change avg (fun w => g (pt T w) - (d (pt T w) + e)) = avg (fun w => g (pt T w)) - (c + w) * value m F (U z) (V z)
  rw [avg_sub (g := fun w => d (pt T w) + e) hc (hb.cont.add continuous_const),
    avg_add (f := fun w => d (pt T w)) (g := fun _ => e) hb.cont continuous_const,
    hz, avg_const]
  unfold e
  ring

theorem step_reverse (m : Fin k → Bool) (c : ℂ) (hF : Test R w F)
    (ht : 2 < T) (hst : T < S) (hs : S ≤ R) :
    avg (fun w : Circle × Circle => addPair m c F (pt S w.2) (pt T w.1)) =
      block (Fin.cons false m) F + c * block (Fin.cons true m) F +
        (∑ i, if m i then c else -1) * block m F - (c + w) * block m F := by
  obtain ⟨A, ha, hat⟩ := exists_between ht
  have hT := hst.le.trans hs
  have h := Radii.forward ha hat hT
  let f (z : Angles k k) (x y : Circle) := joined m c F (U z) (V z) (pt A y) (pt T x)
  have hc : Continuous (fun p : Angles k k × Circle => avg (f p.1 p.2)) := by
    refine continuous_avg (f := fun p : Angles k k × Circle => f p.1 p.2) ?_
    exact continuous_joined (X := (Angles k k × Circle) × Circle) m c hF h
      (z := fun p => p.1.1) (s := fun p => pt A p.2) (t := fun p => pt T p.1.2)
      (continuous_fst.comp continuous_fst) ((continuous_pt _).comp continuous_snd)
      ((continuous_pt _).comp (continuous_snd.comp continuous_fst))
      (fun _ => norm_pt h.pos _) (fun _ => norm_pt (zero_lt_two.trans ht) _)
  have hg := continuous_avg (f := fun z x => avg (f z x)) hc
  have hv : Continuous (fun z : Angles k k => (c + w) * value m F (U z) (V z)) :=
    continuous_const.mul (continuous_block m (hF.restrict (ht.le.trans hT)))
  rw [addPair_avg m c hF (.reverse ht hst hs) (ht.trans hst) ht,
    ← step_forward m c hF ha hat hT, addPair_avg m c hF h ha ht]
  simp_rw [pair_jump m c hF ha hat hst hs]
  unfold ct block
  rw [avg_sub (f := fun z => avg fun x => avg (f z x)) (g := fun z => (c + w) * value m F (U z) (V z))
    hg hv, avg_const_mul]

end Interlaced
