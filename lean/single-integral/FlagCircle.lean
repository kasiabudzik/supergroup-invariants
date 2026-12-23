import Contour
import FlagKernel

/-! Normalized logarithmic circles. The two contour jumps below are proved by
removing the simple and double principal parts on a closed annulus. -/

noncomputable section
namespace Interlaced
open Berele MeasureTheory Measure Metric Real Set

section Average
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [SecondCountableTopology G] in
lemma avg_add {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun z => f z + g z) = avg f + avg g :=
  integral_add (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))

omit [SecondCountableTopology G] in
lemma avg_sub {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun z => f z - g z) = avg f - avg g :=
  integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))

omit [SecondCountableTopology G] in
lemma avg_mul_const (f : G → ℂ) (a : ℂ) :
    avg (fun z => f z * a) = avg f * a := integral_mul_const a f

lemma avg_switch {f : G → H → ℂ} (hf : Continuous (Function.uncurry f)) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

lemma avg_pair {f : G × H → ℂ} (hf : Continuous f) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  have h : (haarMeasure ⊤ : Measure (G × H)) =
      (haarMeasure ⊤ : Measure G).prod (haarMeasure ⊤ : Measure H) := by
    rw [haarMeasure_eq_iff, TopologicalSpace.PositiveCompacts.coe_top,
      ← univ_prod_univ, prod_prod]
    have hg : (haarMeasure ⊤ : Measure G) univ = 1 := haarMeasure_self (K₀ := ⊤)
    have hh : (haarMeasure ⊤ : Measure H) univ = 1 := haarMeasure_self (K₀ := ⊤)
    rw [hg, hh, one_mul]
  unfold avg
  rw [h, integral_prod _ (hf.integrable_of_hasCompactSupport (.of_compactSpace _))]

omit [SecondCountableTopology G] in
lemma avg_map (p : G → H) (hp : Continuous p) (hs : Function.Surjective p)
    (hm : ∀ x y, p (x*y) = p x * p y) {f : H → ℂ} (hf : Continuous f) :
    avg (fun x => f (p x)) = avg f := by
  let μ := (haarMeasure ⊤ : Measure G)
  have : IsHaarMeasure (μ.map p) :=
    isHaarMeasure_map_of_isFiniteMeasure μ (MonoidHom.mk' p hm) hp hs
  have h : (haarMeasure ⊤ : Measure H) = μ.map p := by
    rw [haarMeasure_eq_iff, TopologicalSpace.PositiveCompacts.coe_top,
      map_apply hp.measurable MeasurableSet.univ, preimage_univ]
    exact haarMeasure_self (K₀ := ⊤)
  unfold avg
  rw [h, integral_map hp.aemeasurable hf.aestronglyMeasurable]

omit [SecondCountableTopology G] in
lemma continuous_avg {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → G → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => avg (f x)) := by
  simpa only [avg, Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := haarMeasure ⊤) (f := f) hf isCompact_univ

end Average

variable {r R : ℝ} {b : ℂ} {f g : ℂ → ℂ}

def pt (r : ℝ) (w : Circle) : ℂ := r * (w : ℂ)

@[fun_prop] lemma continuous_pt (r : ℝ) : Continuous (pt r) := by unfold pt; fun_prop

lemma norm_pt (hr : 0 < r) (w : Circle) : ‖pt r w‖ = r := by
  simp [pt, abs_of_pos hr]

lemma pt_ne (hr : 0 < r) (w : Circle) : pt r w ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_pt hr w).trans_ne hr.ne')

/-- Normalized average with respect to dz/(2πi z). -/
def ct (r : ℝ) (f : ℂ → ℂ) : ℂ := avg (fun w => f (pt r w))

lemma ct_congr (hr : 0 < r) (he : ∀ z, ‖z‖ = r → f z = g z) : ct r f = ct r g :=
  congrArg avg (funext fun w => he _ (norm_pt hr w))

lemma ct_add (hf : Continuous (fun w => f (pt r w))) (hg : Continuous (fun w => g (pt r w))) :
    ct r (fun z => f z + g z) = ct r f + ct r g := avg_add hf hg

lemma ct_mul_const (r : ℝ) (f : ℂ → ℂ) (a : ℂ) :
    ct r (fun z => f z * a) = ct r f * a := avg_mul_const _ _

lemma ct_const_mul (r : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    ct r (fun z => a * f z) = a * ct r f := avg_const_mul _ _

@[simp] lemma ct_const (r : ℝ) (a : ℂ) : ct r (fun _ => a) = a := avg_const _

private theorem avg_circle {R : ℝ} (f : ℂ → ℂ)
    (hf : Continuous (fun w : Circle => f (R * (w : ℂ)))) :
    avg (fun w : Circle => f (R * (w : ℂ))) = circleAverage f 0 R := by
  let F (t : ℝ) (w : Circle) := f (R * ((Circle.exp t * w : Circle) : ℂ))
  let μ : Measure Circle := haarMeasure ⊤
  have hi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 (2 * π))).prod μ) := by
    have hF : Continuous (Function.uncurry F) :=
      hf.comp ((Circle.exp.continuous.comp continuous_fst).mul continuous_snd)
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_univ)).mono_set
        (Set.prod_mono uIoc_subset_uIcc (Set.Subset.refl _))
  have hw (w : Circle) :
      (2 * π)⁻¹ • (∫ t in (0 : ℝ)..2 * π, F t w) = circleAverage f 0 R := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    rw [circleAverage_eq_integral_add s]
    simp only [F, ← Circle.exp_add, Circle.coe_exp, circleMap_zero]
  have ht (t : ℝ) :
      (∫ w, F t w ∂μ) = avg (fun w : Circle => f (R * (w : ℂ))) :=
    integral_mul_left_eq_self (fun w : Circle => f (R * (w : ℂ))) _
  have hs := congrArg ((2 * π)⁻¹ • ·) (intervalIntegral_integral_swap hi)
  simp_rw [ht] at hs
  rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ two_pi_pos.ne',
    ← integral_smul] at hs
  simp_rw [hw] at hs
  exact hs.trans (avg_const _)

def band (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

lemma on_circle (hr : 0 < r) {s : Set ℂ} (hf : ContinuousOn f s)
    (h : ∀ z, ‖z‖ = r → z ∈ s) : Continuous (fun w => f (pt r w)) :=
  hf.comp_continuous (continuous_pt r) (fun w => h _ (norm_pt hr w))

lemma ct_disk (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall 0 r)) :
    ct r f = f 0 := by
  have hc := on_circle hr hf.continuousOn (fun z hz => by simp [mem_closedBall, hz])
  exact (avg_circle f hc).trans (DiffContOnCl.circleAverage
    (DifferentiableOn.diffContOnCl (by rwa [abs_of_pos hr, closure_ball _ hr.ne'])))

lemma ct_move (hr : 0 < r) (hle : r ≤ R) (hf : DifferentiableOn ℂ f (band r R)) :
    ct R f = ct r f := by
  have hR := hr.trans_le hle
  have hc := on_circle hr hf.continuousOn (fun z hz => by simp [band, hz, hle])
  have hc' := on_circle hR hf.continuousOn (fun z hz => by simp [band, hz, hle])
  have hb : closedBall (0 : ℂ) R \ ball 0 r = band r R := by
    ext; simp [band, mem_closedBall, mem_ball, and_comm]
  unfold ct pt
  rw [avg_circle f hc', avg_circle f hc, circleAverage_eq_circleIntegral hR.ne',
    circleAverage_eq_circleIntegral hr.ne']
  refine congrArg _ (Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hle countable_empty (by rw [hb]; exact hf.continuousOn) ?_)
  intro z hz
  have hz' : band r R ∈ nhds z := by
    rw [← hb]
    exact Filter.mem_of_superset (Filter.inter_mem (closedBall_mem_nhds_of_mem hz.1.1)
      (isClosed_closedBall.isOpen_compl.mem_nhds hz.1.2))
      (fun _ h => ⟨h.1, fun hx => h.2 (ball_subset_closedBall hx)⟩)
  exact hf.differentiableAt hz'

lemma ct_inv (r : ℝ) (f : ℂ → ℂ) : ct r f = ct r⁻¹ (fun z => f z⁻¹) := by
  unfold ct pt avg
  simp only [Complex.ofReal_inv, mul_inv, inv_inv, ← Circle.coe_inv]
  exact (integral_inv_eq_self (fun w : Circle => f ((r : ℂ) * w)) _).symm

lemma continuous_M {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hne : ∀ x, a x ≠ b x) :
    Continuous (fun x => M (a x) (b x)) :=
  hb.div (hb.sub ha) (fun x => sub_ne_zero.mpr (hne x).symm)

lemma diff_M {a b : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z) (hne : a z ≠ b z) :
    DifferentiableAt ℂ (fun x => M (a x) (b x)) z :=
  hb.fun_div (hb.fun_sub ha) (sub_ne_zero.mpr hne.symm)

lemma M_inv {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    M x⁻¹ y⁻¹ = M y x := by
  by_cases e : x = y
  · subst y; simp [M]
  unfold M
  field_simp

lemma ct_inside (hr : 0 < r) (h : r < ‖b‖) :
    ct r (fun z => M z b) = 1 ∧ ct r (M b) = 0 ∧
    ct r (fun z => M z b * M b z) = 0 := by
  have hb := norm_pos_iff.mp (hr.trans h)
  have hn {z} (hz : z ∈ closedBall (0 : ℂ) r) : z ≠ b := by
    rintro rfl; simp [mem_closedBall, h.not_ge] at hz
  have hf : DifferentiableOn ℂ (fun z => M z b) (closedBall 0 r) :=
    fun z hz => (diff_M (differentiableAt_id) (differentiableAt_const b) (hn hz)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (M b) (closedBall 0 r) :=
    fun z hz => (diff_M (differentiableAt_const b) differentiableAt_id (hn hz).symm).differentiableWithinAt
  rw [ct_disk hr hf, ct_disk hr hg, ct_disk hr (hf.fun_mul hg)]
  simp [M, hb]

lemma ct_outside (hb : b ≠ 0) (h : ‖b‖ < r) :
    ct r (fun z => M z b) = 0 ∧ ct r (M b) = 1 ∧
    ct r (fun z => M z b * M b z) = 0 := by
  have h0 := (norm_pos_iff.mpr hb).trans h
  have hr := inv_pos.mpr h0
  have hi := ct_inside (b := b⁻¹) hr (by
    rw [norm_inv]
    exact (inv_lt_inv₀ h0 (norm_pos_iff.mpr hb)).mpr h)
  have he (z : ℂ) (hz : ‖z‖ = r⁻¹) : M z⁻¹ b = M b⁻¹ z ∧ M b z⁻¹ = M z b⁻¹ := by
    have hz0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
    exact ⟨by simpa using M_inv hz0 (inv_ne_zero hb), by simpa using M_inv (inv_ne_zero hb) hz0⟩
  rw [ct_inv, ct_inv r (M b), ct_inv r (fun z => M z b * M b z)]
  refine ⟨(ct_congr hr fun z hz => (he z hz).1).trans hi.2.1,
    (ct_congr hr fun z hz => (he z hz).2).trans hi.1, ?_⟩
  refine Eq.trans (ct_congr hr ?_) hi.2.2
  intro z hz
  rw [(he z hz).1, (he z hz).2, mul_comm]

lemma band_nhds (hl : r < ‖b‖) (hu : ‖b‖ < R) : band r R ∈ nhds b := by
  exact Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const) |>.mem_nhds ⟨hl, hu⟩)
    fun _ h => ⟨le_of_lt h.1, le_of_lt h.2⟩

/-- Moving out across a simple Cauchy pole. -/
lemma ct_jump (hr : 0 < r) (hl : r < ‖b‖) (hu : ‖b‖ < R)
    (hf : DifferentiableOn ℂ f (band r R)) :
    ct R (fun z => M z b * f z) = ct r (fun z => M z b * f z) - f b := by
  let g := dslope f b
  have hg : DifferentiableOn ℂ g (band r R) :=
    (Complex.differentiableOn_dslope (band_nhds hl hu)).mpr hf
  have he (s : ℝ) (hs : 0 < s) (hs' : r ≤ s ∧ s ≤ R) (hne : s ≠ ‖b‖) :
      ct s (fun z => M z b * f z) = ct s (fun z => M z b) * f b + -b * ct s g := by
    rw [← ct_mul_const, ← ct_const_mul, ← ct_add]
    · apply ct_congr hs
      intro z hz
      have hn : z ≠ b := fun e => hne (hz.symm.trans (congrArg norm e))
      simp only [g, dslope_of_ne f hn, slope_def_field, M]
      rw [← neg_sub z b]
      field_simp
      ring
    · exact (continuous_M (continuous_pt s) continuous_const
        (fun w e => hne ((norm_pt hs w).symm.trans (congrArg norm e)))).mul continuous_const
    · exact continuous_const.mul (on_circle hs hg.continuousOn fun _ hz => by unfold band; simpa [hz] using hs')
  have hb := norm_pos_iff.mp (hr.trans hl)
  have hle := (hl.trans hu).le
  rw [he R (hr.trans_le hle) ⟨hle, le_rfl⟩ hu.ne', he r hr ⟨le_rfl, hle⟩ hl.ne,
    (ct_inside hr hl).1, (ct_outside hb hu).1, ct_move hr hle hg]
  ring

/-- Moving out across the paired double pole. -/
lemma ct_pair_jump (hr : 0 < r) (hl : r < ‖b‖) (hu : ‖b‖ < R)
    (hf : DifferentiableOn ℂ f (band r R)) (c : ℂ) :
    ct R (fun z => M z b * ((M b z + c) * f z)) =
      ct r (fun z => M z b * ((M b z + c) * f z)) - (b * deriv f b + c * f b) := by
  let g (z) := z * dslope f b z + c * f z
  have hg : DifferentiableOn ℂ g (band r R) :=
    (differentiableOn_id.fun_mul
      ((Complex.differentiableOn_dslope (band_nhds hl hu)).mpr hf)).fun_add
      ((differentiableOn_const c).fun_mul hf)
  have he (s : ℝ) (hs : 0 < s) (hs' : r ≤ s ∧ s ≤ R) (hne : s ≠ ‖b‖)
      (h0 : ct s (fun z => M z b * M b z) = 0) :
      ct s (fun z => M z b * ((M b z + c) * f z)) = ct s (fun z => M z b * g z) := by
    have hn (w) : pt s w ≠ b := fun e => hne ((norm_pt hs w).symm.trans (congrArg norm e))
    have hm := continuous_M (continuous_pt s) continuous_const hn
    have hm' := continuous_M continuous_const (continuous_pt s) fun w => (hn w).symm
    have hc := on_circle hs hg.continuousOn (fun z hz => by unfold band; simpa [hz] using hs')
    have he : ct s (fun z => M z b * ((M b z + c) * f z)) =
        ct s (fun z => (M z b * M b z * f b) + M z b * g z) := by
      apply ct_congr hs
      intro z hz
      have hh : z ≠ b := fun e => hne (hz.symm.trans (congrArg norm e))
      simp only [g, dslope_of_ne f hh, slope_def_field, M]
      field_simp
      ring
    rw [he, ct_add (f := fun z => M z b * M b z * f b) (g := fun z => M z b * g z)
      ((hm.mul hm').mul continuous_const) (hm.mul hc), ct_mul_const, h0, zero_mul, zero_add]
  have hb := norm_pos_iff.mp (hr.trans hl)
  have hle := (hl.trans hu).le
  rw [he R (hr.trans_le hle) ⟨hle, le_rfl⟩ hu.ne' (ct_outside hb hu).2.2,
    he r hr ⟨le_rfl, hle⟩ hl.ne (ct_inside hr hl).2.2, ct_jump hr hl hu hg]
  simp only [g, dslope_same]

end Interlaced
