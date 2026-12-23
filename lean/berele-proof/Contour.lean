import Torus

/-! The angular parametrization of the normalized contours in Berele's equation (2). -/

noncomputable section
namespace Berele
open MeasureTheory Measure Real Set

/-- Iterate the positively oriented normalized logarithmic contour integral. -/
def contour (R : ℝ) : {n : ℕ} → ((Fin n → ℂ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | n+1, f => (2 * π * Complex.I)⁻¹ * ∮ z in C(0, R),
      z⁻¹ * contour R (n := n) (fun x => f (Fin.cons z x))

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

section
variable {A B G : Type}
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A] [CompactSpace A] [SecondCountableTopology A] [T2Space A]
  [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B] [SecondCountableTopology B]
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

private theorem avg_prod (p : A × B → G) (hp : Continuous p) (hs : Function.Surjective p)
    (hm : ∀ z w, p (z * w) = p z * p w) {f : G → ℂ} (hf : Continuous f) :
    avg f = avg (fun a => avg (fun b => f (p (a,b)))) ∧
      Continuous (fun a => avg (fun b => f (p (a,b)))) := by
  let μ := (haarMeasure ⊤ : Measure A).prod (haarMeasure ⊤ : Measure B)
  have : IsHaarMeasure (μ.map p) :=
    isHaarMeasure_map_of_isFiniteMeasure μ (MonoidHom.mk' p hm) hp hs
  have hμ : (haarMeasure ⊤ : Measure G) = μ.map p := by
    rw [haarMeasure_eq_iff, TopologicalSpace.PositiveCompacts.coe_top, map_apply hp.measurable
      MeasurableSet.univ, preimage_univ, ← univ_prod_univ, prod_prod]
    have hA : (haarMeasure ⊤ : Measure A) univ = 1 := haarMeasure_self (K₀ := ⊤)
    have hB : (haarMeasure ⊤ : Measure B) univ = 1 := haarMeasure_self (K₀ := ⊤)
    rw [hA, hB, one_mul]
  constructor
  · unfold avg
    rw [hμ, integral_map hp.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ ((hf.comp hp).integrable_of_hasCompactSupport (.of_compactSpace _))
  · simpa only [avg, Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := haarMeasure ⊤)
        (f := fun a b => f (p (a,b))) (hf.comp hp) isCompact_univ

end

private theorem avg_contour {n : ℕ} {R : ℝ} (hR : R ≠ 0) (f : (Fin n → ℂ) → ℂ)
    (hf : Continuous (fun w : Fin n → Circle => f (fun i => R * (w i : ℂ)))) :
    avg (fun w : Fin n → Circle => f (fun i => R * (w i : ℂ))) = contour R f := by
  induction n with
  | zero =>
    rw [contour]
    refine Eq.trans (congrArg avg (funext (fun _ => ?_))) (avg_const (G := Fin 0 → Circle) _)
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    let p : Circle × (Fin n → Circle) → (Fin (n+1) → Circle) := Fin.consEquiv (fun _ => Circle)
    have hp : Continuous p := continuous_fst.finCons (A := fun _ => Circle) continuous_snd
    have hm (z w) : p (z * w) = p z * p w := by
      funext i
      cases i using Fin.cases <;> simp [p]
    obtain ⟨he, hc⟩ := avg_prod p hp (Fin.consEquiv _).surjective hm hf
    let F (z : ℂ) := contour R (n := n) (fun x => f (Fin.cons z x))
    have e (w : Circle) :
        avg (fun t : Fin n → Circle => f (fun i => R * (p (w,t) i : ℂ))) = F (R * w) := by
      have et (t : Fin n → Circle) :
          (fun i => R * (p (w,t) i : ℂ)) =
          (Fin.cons (R * (w : ℂ)) (fun i => R * (t i : ℂ)) : Fin (n+1) → ℂ) := by
        funext i
        cases i using Fin.cases <;> simp [p]
      simp_rw [et]
      apply ih (fun x => f (Fin.cons (R * (w : ℂ)) x))
      simp_rw [← et]
      exact hf.comp (hp.comp (continuous_const.prodMk continuous_id))
    rw [he]
    simp_rw [e] at hc ⊢
    rw [avg_circle F hc, circleAverage_eq_circleIntegral hR, contour]
    simp only [sub_zero, smul_eq_mul, F]

/-- Inverting the phases of the exterior variables preserves normalized Haar
measure. Both contours on the right run counterclockwise. -/
theorem avg_eq_contour {k l : ℕ} {R : ℝ} (hR : 1 < R)
    (f : (Fin k → ℂ) → (Fin l → ℂ) → ℂ)
    (hf : Continuous (fun z : Angles k l => f (u R z)⁻¹ (v z))) :
    avg (fun z : Angles k l => f (u R z)⁻¹ (v z)) =
      contour 1 (fun y => contour R (fun x => f x y)) := by
  let p : Angles l k → Angles k l := fun z => (z.2⁻¹, z.1)
  have hp : Continuous p := continuous_snd.inv.prodMk continuous_fst
  have hs : Function.Surjective p := fun z => ⟨(z.2, z.1⁻¹), by simp [p]⟩
  have hm (z w) : p (z * w) = p z * p w := by simp [p, mul_comm]
  obtain ⟨he, hc⟩ := avg_prod p hp hs hm hf
  have e (w : Fin l → Circle) :
      avg (fun t : Fin k → Circle => f (u R (p (w,t)))⁻¹ (v (p (w,t)))) =
        contour R (fun x => f x (fun j => (1 : ℝ) * (w j : ℂ))) := by
    have et (t : Fin k → Circle) : (u R (p (w,t)))⁻¹ = fun i => R * (t i : ℂ) := by
      funext i
      simp [p, u, div_eq_mul_inv]
    simp only [et, Complex.ofReal_one, one_mul]
    apply avg_contour (zero_lt_one.trans hR).ne' (fun x => f x (fun j => (w j : ℂ)))
    simp_rw [← et]
    exact hf.comp (hp.comp (continuous_const.prodMk continuous_id))
  rw [he]
  simp_rw [e] at hc ⊢
  exact avg_contour one_ne_zero (fun y => contour R (fun x => f x y)) hc

end Berele
