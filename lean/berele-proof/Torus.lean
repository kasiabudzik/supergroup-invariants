import Mathlib

/-! Normalized integration over the angular variables in Berele's equation (2). -/

open MeasureTheory Measure Set Real Metric

noncomputable section
namespace Berele

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure with mass one on the whole compact group. -/
def avg (f : G → ℂ) : ℂ := ∫ z, f z ∂(haarMeasure ⊤ : Measure G)

@[simp] theorem avg_const (c : ℂ) : avg (fun _ : G => c) = c := by
  have h : (haarMeasure ⊤ : Measure G) univ = 1 :=
    haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
  simp [avg, integral_const, measureReal_def, h]

theorem avg_const_mul (c : ℂ) (f : G → ℂ) :
    avg (fun z => c * f z) = c * avg f :=
  integral_const_mul c f

theorem avg_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg (f i) :=
  integral_finsetSum s fun i hi =>
    (hf i hi).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem avg_zero_of_rotate {f : G → ℂ} (a : G) {c : ℂ} (hc : c ≠ 1)
    (h : ∀ z, f (a * z) = c * f z) : avg f = 0 := by
  have he : avg f = c * avg f := by
    rw [← avg_const_mul, ← funext h]
    exact (integral_mul_left_eq_self f a).symm
  exact (mul_eq_zero.mp (show (c - 1) * avg f = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hc)

/-- Vanishing of an angular integral by holomorphic extension in one variable.
An exterior coordinate is parametrized by the inverse unit phase. -/
theorem avg_zero_of_disk [T2Space G] [SecondCountableTopology G] {f : G → ℂ} (hf : Continuous f)
    (rot : Circle → G) (hr : Continuous rot)
    (h : ∀ z : G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall 0 1) ∧
      g 0 = 0 ∧ ∀ w : Circle, f (rot w * z) = g w) :
    avg f = 0 := by
  let F (t : ℝ) (z : G) := f (rot (Circle.exp t) * z)
  let μ : Measure G := haarMeasure ⊤
  have hi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 (2 * π))).prod μ) := by
    have hF : Continuous (Function.uncurry F) :=
      hf.comp (((hr.comp Circle.exp.continuous).comp continuous_fst).mul continuous_snd)
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_univ)).mono_set
        (Set.prod_mono uIoc_subset_uIcc (Set.Subset.refl _))
  have hz (z : G) : (∫ t in (0 : ℝ)..2 * π, F t z) = 0 := by
    obtain ⟨g, hg, hg0, he⟩ := h z
    have hm : circleAverage g 0 1 = 0 := by
      refine Eq.trans ?_ hg0
      apply DiffContOnCl.circleAverage
      apply DifferentiableOn.diffContOnCl
      rwa [abs_one, closure_ball _ one_ne_zero]
    rw [circleAverage_def, smul_eq_zero] at hm
    simpa only [F, he, circleMap_zero, Complex.ofReal_one, one_mul, Circle.coe_exp] using
      hm.resolve_left (inv_ne_zero two_pi_pos.ne')
  have hs := intervalIntegral_integral_swap hi
  have ht (t : ℝ) : (∫ z, F t z ∂μ) = avg f := integral_mul_left_eq_self f _
  simp_rw [ht, hz] at hs
  rw [intervalIntegral.integral_const, sub_zero, integral_zero, smul_eq_zero] at hs
  exact hs.resolve_left two_pi_pos.ne'

abbrev Angles (k l : ℕ) := (Fin k → Circle) × (Fin l → Circle)

def u {k l : ℕ} (R : ℝ) (z : Angles k l) (i : Fin k) : ℂ := (z.1 i : ℂ) / (R : ℂ)

def v {k l : ℕ} (z : Angles k l) (j : Fin l) : ℂ := (z.2 j : ℂ)

def mono {n : ℕ} (x : Fin n → ℂ) (a : Fin n → ℕ) : ℂ := ∏ i, x i ^ a i

private theorem separate {a b : ℕ} (h : a ≠ b) :
    ∃ w : Circle, (w : ℂ) ^ a ≠ (w : ℂ) ^ b := by
  have hn : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  refine ⟨Circle.exp (π / (a - (b : ℝ))), ?_⟩
  rw [← Circle.coe_pow, ← Circle.coe_pow, Ne, Circle.coe_inj, ← div_eq_one,
    ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_sub, ← sub_mul,
    mul_div_cancel₀ _ hn]
  exact Circle.exp_pi_ne_one

private theorem mono_rotate {n : ℕ} (i : Fin n) (w : Circle) (x : Fin n → ℂ) (a : Fin n → ℕ) :
    mono (fun j => (((Pi.mulSingle i w : _ → Circle) j) : ℂ) * x j) a =
      (w : ℂ) ^ a i * mono x a := by
  simp only [mono, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i), Pi.mulSingle_eq_same]
  exact fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj]

/-- Orthogonality of monomials on the product of the two tori. -/
theorem avg_mono {k l : ℕ} {R : ℝ} (hR : 1 < R) (a b : Fin k → ℕ) (c d : Fin l → ℕ) :
    avg (fun z : Angles k l => (mono (fun i => (u R z i)⁻¹) a * mono (v z) c) *
      (mono (fun j => (v z j)⁻¹) d * mono (u R z) b)) =
      if a = b ∧ c = d then 1 else 0 := by
  have hinv {n : ℕ} (x : Fin n → ℂ) (p : Fin n → ℕ) :
      mono (fun i => (x i)⁻¹) p = (mono x p)⁻¹ := by
    simp [mono, inv_pow, Finset.prod_inv_distrib]
  simp only [hinv]
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    have hn : (R : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hR).ne'
    refine Eq.trans (congrArg avg (funext (fun z => ?_))) (avg_const (G := Angles k l) 1)
    have hu : mono (u R z) a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (div_ne_zero (Circle.coe_ne_zero _) hn)
    have hv : mono (v z) c ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Circle.coe_ne_zero _)
    field_simp
  next h =>
    rcases not_and_or.mp h with hu | hv
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      obtain ⟨w, hw⟩ := separate hi
      apply avg_zero_of_rotate (Pi.mulSingle i w, 1)
        (show ((w : ℂ) ^ a i)⁻¹ * (w : ℂ) ^ b i ≠ 1 by
          rwa [Ne, inv_mul_eq_one₀ (pow_ne_zero _ w.coe_ne_zero)])
      intro z
      have he : u R ((Pi.mulSingle i w, 1) * z) =
          fun j => (((Pi.mulSingle i w : _ → Circle) j) : ℂ) * u R z j := by
        funext j
        simp [u, mul_div_assoc]
      have hv : v ((Pi.mulSingle i w, 1) * z) = v z := by funext j; simp [v]
      simp only [he, hv, mono_rotate, mul_inv_rev]
      ring
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      obtain ⟨w, hw⟩ := separate hi
      apply avg_zero_of_rotate (1, Pi.mulSingle i w)
        (show (w : ℂ) ^ c i * ((w : ℂ) ^ d i)⁻¹ ≠ 1 by
          rwa [Ne, mul_inv_eq_one₀ (pow_ne_zero _ w.coe_ne_zero)])
      intro z
      have he : v ((1, Pi.mulSingle i w) * z) =
          fun j => (((Pi.mulSingle i w : _ → Circle) j) : ℂ) * v z j := by
        funext j
        simp [v]
      have hu : u R ((1, Pi.mulSingle i w) * z) = u R z := by funext j; simp [u]
      simp only [he, hu, mono_rotate, mul_inv_rev]
      ring

end Berele
