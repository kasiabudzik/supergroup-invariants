import FlagCrossing

/-! Convolution on the circle of the identified eigenvalues. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d k : ℕ} {T R : ℝ} {t x : ℂ} {F : Family}

private lemma convolution (b : Bool) (c : ℂ) (hx : ‖x‖ = 1) (ht : 2 < ‖t‖) :
    ct 2 (fun q => (M t q + c) * (if b then 1 else M q x)) =
      (if b then c else -1) * (if b then 1 else M t x) := by
  have hm := continuous_M (continuous_const (y := t)) (continuous_pt 2)
    (fun w e => ht.ne (((congrArg norm e).trans (norm_pt zero_lt_two w)).symm))
  have ht' := (ct_inside zero_lt_two ht).2.1
  cases b with
  | true =>
    simp only [↓reduceIte, mul_one]
    rw [ct_add (f := M t) (g := fun _ => c) hm continuous_const, ht', ct_const, zero_add]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := (ct_outside (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
      (hx.trans_lt one_lt_two)).1
    have hg := continuous_M (continuous_pt 2) (continuous_const (y := x))
      (fun w e => one_lt_two.ne (hx.symm.trans ((congrArg norm e.symm).trans (norm_pt zero_lt_two w))))
    have he (q : ℂ) (hq : ‖q‖ = 2) :
        (M t q + c) * M q x = M t x * (M t q + M q x - 1) + c * M q x := by
      have h1 : q ≠ x := fun e => one_lt_two.ne (hx.symm.trans ((congrArg norm e.symm).trans hq))
      have h2 : q ≠ t := fun e => ht.ne (hq.symm.trans (congrArg norm e))
      have h3 : x ≠ t := fun e => (one_lt_two.trans ht).ne (hx.symm.trans (congrArg norm e))
      have ha := sub_ne_zero.mpr h1.symm
      have hb := sub_ne_zero.mpr h2
      have hd := sub_ne_zero.mpr h3
      unfold M
      field_simp
      ring
    rw [ct_congr zero_lt_two he, ct_add (f := fun q => M t x * (M t q + M q x - 1))
      (g := fun q => c * M q x) (continuous_const.mul ((hm.add hg).sub continuous_const))
      (continuous_const.mul hg), ct_const_mul, ct_const_mul, hx']
    have hh : ct 2 (fun q => M t q + M q x - 1) = 0 + 0 - 1 := by
      unfold ct
      rw [avg_sub (f := fun w => M t (pt 2 w) + M (pt 2 w) x) (g := fun _ => 1)
        (hm.add hg) continuous_const, avg_const,
        avg_add (f := fun w => M t (pt 2 w)) (g := fun w => M (pt 2 w) x) hm hg]
      change ct 2 (M t) + ct 2 (fun z => M z x) - 1 = _
      rw [ht', hx']
    rw [hh]
    ring

lemma ct_merged (m : Fin k → Bool) (c : ℂ) (F : Family) (i : Fin k)
    (u v : Fin k → ℂ) (hx : ‖u i‖ = 1) (ht : 2 < ‖t‖) :
    ct 2 (fun q => merged m c F i t u (Function.update v i q)) =
      (if m i then c else -1) * value m F u (Function.update v i t) := by
  let p := ∏ j ∈ univ.erase i, if m j then 1 else M (v j) (u j)
  have hp (q : ℂ) :
      factors m u (Function.update v i q) = (if m i then 1 else M q (u i)) * p := by
    unfold factors
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  let a := cauchy u (Function.update v i t) * (p * F k u (Function.update v i t))
  have he (q) : merged m c F i t u (Function.update v i q) =
      ((M t q + c) * (if m i then 1 else M q (u i))) * a := by
    rw [merged, Function.update_idem, Function.update_self, hp]
    unfold a
    ring
  simp_rw [he]
  rw [ct_mul_const, convolution _ _ hx ht, value, hp]
  unfold a
  ring

lemma updated_inside (hR : 2 ≤ R) (z : Angles k k) (i : Fin k) {t} (ht : Inside R t) :
    ∀ j, Inside R (Function.update (V z) i t j) := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [h] using inside_V hR z j

lemma updated_apart (z : Angles k k) (i : Fin k) {t : ℂ} (ht : 1 < ‖t‖) :
    ∀ a b, U z a ≠ Function.update (V z) i t b := by
  intro a b
  by_cases h : b = i
  · rw [h, Function.update_self]
    exact fun e => ht.ne ((norm_U z a).symm.trans (congrArg norm e))
  · rw [Function.update_of_ne h]
    exact U_ne_V z _ _

lemma continuous_update {X : Type*} [TopologicalSpace X] {z : X → Angles k k} {t : X → ℂ}
    (hz : Continuous z) (ht : Continuous t) (i : Fin k) :
    ∀ j, Continuous fun x => Function.update (V (z x)) i (t x) j := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simp only [Function.update_of_ne h]
    exact (continuous_V j).comp hz

lemma continuous_merged (m : Fin k → Bool) (c : ℂ) (hF : Test R d F) (i : Fin k)
    (ht : 2 < ‖t‖) (ht' : ‖t‖ ≤ R) :
    Continuous fun z : Angles k k => merged m c F i t (U z) (V z) := by
  have hR := ht.le.trans ht'
  have hn := norm_pos_iff.mp (zero_lt_two.trans ht)
  have hv := continuous_update (continuous_id (X := Angles k k)) (continuous_const (y := t)) i
  have hne (z : Angles k k) := updated_apart z i (one_lt_two.trans ht)
  exact (continuous_cauchy (u := U) (v := fun z => Function.update (V z) i t)
    continuous_U hv hne).mul
    (((continuous_M continuous_const (continuous_V i) (fun z e =>
      ht.ne ((norm_V z i).symm.trans (congrArg norm e.symm)))).add continuous_const).mul
      ((continuous_factors m continuous_U continuous_V U_ne_V).mul
        (hF.continuous continuous_U hv (inside_U hR) fun z => updated_inside hR z i ⟨hn, ht'⟩)))

theorem avg_merged (m : Fin k → Bool) (c : ℂ) (hF : Test R d F) (i : Fin k)
    (ht : 2 < ‖t‖) (ht' : ‖t‖ ≤ R) :
    avg (fun z : Angles k k => merged m c F i t (U z) (V z)) =
      (if m i then c else -1) *
        avg (fun z : Angles k k => value m F (U z) (Function.update (V z) i t)) := by
  rw [← resample (f := merged m c F i t) (continuous_merged m c hF i ht ht') i]
  simp_rw [fun z : Angles k k => ct_merged m c F i (U z) (V z) (norm_U z i) ht]
  rw [avg_const_mul]

lemma continuous_reinsert (m : Fin k → Bool) (hF : Test R d F) (i : Fin k)
    (ht : 2 ≤ T) (ht' : T ≤ R) :
    Continuous (fun x : Circle × Angles k k =>
      value m F (U x.2) (Function.update (V x.2) i (pt T x.1))) := by
  have hR := ht.trans ht'
  have ht0 := zero_lt_two.trans_le ht
  exact continuous_value m hF
    (u := fun x : Circle × Angles k k => U x.2)
    (v := fun x => Function.update (V x.2) i (pt T x.1))
    (fun j => (continuous_U j).comp continuous_snd)
    (continuous_update continuous_snd ((continuous_pt T).comp continuous_fst) i)
    (fun x => inside_U hR x.2) (fun x => updated_inside hR x.2 i (inside_pt ht0 ht' _))
    fun x => updated_apart x.2 i (by rw [norm_pt ht0]; exact one_lt_two.trans_le ht)

theorem ct_reinsert (m : Fin k → Bool) (hF : Test R d F) (i : Fin k)
    (ht : 2 ≤ T) (ht' : T ≤ R) :
    ct T (fun t => avg fun z : Angles k k =>
      value m F (U z) (Function.update (V z) i t)) = block m F := by
  have hR := ht.trans ht'
  have he (z : Angles k k) :
      ct T (fun t => value m F (U z) (Function.update (V z) i t)) =
      ct 2 (fun t => value m F (U z) (Function.update (V z) i t)) := by
    apply ct_move zero_lt_two ht
    intro t ht0
    have h1 := one_lt_two.trans_le ht0.1
    have hit : Inside R t := ⟨norm_pos_iff.mp (one_pos.trans h1), ht0.2.trans ht'⟩
    have hd (j) : DifferentiableAt ℂ (fun x => Function.update (V z) i x j) t := by
      by_cases hj : j = i
      · simp only [hj, Function.update_self]; exact differentiableAt_id
      · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
    exact (diff_value m hF (u := fun _ => U z) (v := fun x => Function.update (V z) i x)
      (fun _ => differentiableAt_const _) hd (inside_U hR z)
      (updated_inside hR z i hit) (updated_apart z i h1)).differentiableWithinAt
  unfold ct
  rw [avg_switch (f := fun w (z : Angles k k) =>
    value m F (U z) (Function.update (V z) i (pt T w))) (continuous_reinsert m hF i ht ht')]
  exact (congrArg avg (funext he)).trans
    (resample (f := value m F) (continuous_block m (hF.restrict hR)) i)

end Interlaced
