import FlagNormalization
import Poincare

/-! The single contour formula for the balanced character series. -/

noncomputable section
namespace Interlaced
open Berele Finset PowerSeries

variable {ρ : ℕ → ℝ} {α β : Type*} [Fintype α] [Fintype β] {k l : ℕ}

/-- The character expansion of Z. The entry a m is the m-th power sum of
the letter index, with arbitrary complex cycle weights allowed. -/
def Znm (k l : ℕ) (a : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, m (frobenius n) p k l *
    ∑ π, (n.factorial : ℂ)⁻¹ * frobenius n p π * (π.partition.parts.map a).prod

def Z (k : ℕ) (a : ℕ → ℂ) : ℂ⟦X⟧ := Znm k k a

/-- The plethystic exponential in (2), graded by total degree. -/
def adjoint (a : ℕ → ℂ) (u : Fin k → ℂ) (v : Fin l → ℂ) : ℂ⟦X⟧ :=
  cycleIndex fun m =>
    ((∑ i, u i ^ (m : ℤ)) - ∑ i, v i ^ (m : ℤ)) *
    ((∑ i, u i ^ (-(m : ℤ))) - ∑ i, v i ^ (-(m : ℤ))) * a m

def coefficient (n : ℕ) (a : ℕ → ℂ) : Family :=
  fun _ u v => coeff n (adjoint a u v)

/-- Equation (2), on the positively oriented interlaced circles (3). -/
def singleIntegral (ρ : ℕ → ℝ) (k : ℕ) (a : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => integral ρ k (coefficient n a)

lemma adjoint_symm (a : ℕ → ℂ) (u : Fin k → ℂ) (v : Fin l → ℂ) :
    adjoint a v u = adjoint a u v := by
  apply congrArg cycleIndex
  funext m
  ring

lemma coefficient_symm (n : ℕ) (a : ℕ → ℂ) (u v : Fin k → ℂ) :
    coefficient n a k v u = coefficient n a k u v :=
  congrArg (coeff n) (adjoint_symm a u v)

lemma Test.sum {ι : Type} {R : ℝ} (s : Finset ι) {f : ι → Family}
    (h : ∀ i ∈ s, Test R 0 (f i)) : Test R 0 (fun k u v => ∑ i ∈ s, f i k u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Test.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma test_coefficient (R : ℝ) (n : ℕ) (a : ℕ → ℂ) : Test R 0 (coefficient n a) := by
  unfold coefficient adjoint
  simp only [coeff_cycleIndex]
  refine Test.sum _ fun π _ => Test.mul (e := 0) (.const _) ?_
  induction π.partition.parts using Multiset.induction_on with
  | empty => simp [Test.const]
  | cons m s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((Test.trace m).mul (.trace (-(m : ℤ)))).mul (.const (a m))).mul ih

lemma adjoint_scale {c : ℂ} (hc : c ≠ 0) (a : ℕ → ℂ) (u : Fin k → ℂ) (v : Fin l → ℂ) :
    adjoint a (fun i => c * u i) (fun i => c * v i) = adjoint a u v := by
  have h (m : ℤ) :
      ((∑ i, (c * u i) ^ m) - ∑ i, (c * v i) ^ m) = c ^ m * ((∑ i, u i ^ m) - ∑ i, v i ^ m) := by
    simp only [mul_zpow, mul_sub, mul_sum]
  unfold adjoint
  apply congrArg cycleIndex
  funext m
  rw [h, h, mul_mul_mul_comm, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hc), one_mul]

/-- A common rescaling does not change a coefficient, so the auxiliary
radii one and two impose no restriction on the proposed contour. -/
lemma integral_scale {c : ℝ} (hc : 0 < c) (r s : Fin k → ℝ) (n : ℕ) (a : ℕ → ℂ) :
    integralOn (fun i => c * r i) (fun i => c * s i) (coefficient n a) =
      integralOn r s (coefficient n a) := by
  have h : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hv (t : Fin k → ℝ) (z : Fin k → Circle) :
      points (fun i => c * t i) z = fun i => (c : ℂ) * points t z i := by
    funext i
    simp only [points, pt, Complex.ofReal_mul, mul_assoc]
  simp only [integralOn, hv, coefficient, D_scale h, adjoint_scale h]

lemma coeff_on_pairs (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (b : Bool)
    (σ : Equiv.Perm (Fin k)) (n : ℕ) (a : ℕ → ℂ) :
    integralOn (fun i => radius ρ b (label (σ i))) (fun i => radius ρ (!b) (label (σ i)))
        (coefficient n a) =
      steps (if b then -1 else 1) (List.ofFn (@label k)) (ordinary (coefficient n a)) 0 /
        k.factorial := by
  let c := 2 / ρ 0
  have hc : 0 < c := div_pos zero_lt_two h₀
  have hs : StrictMono (fun i => c * ρ i) := fun _ _ h => mul_lt_mul_of_pos_left (hρ h) hc
  have h : 2 ≤ c * ρ 0 := (div_mul_cancel₀ (2 : ℝ) h₀.ne').symm.le
  rw [← integral_scale hc]
  exact integral_on_pairs hs h b σ (test_coefficient _ n a) (coefficient_symm n a)

/-- The result is unchanged when whole pairs are permuted. -/
theorem forward_pairs (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (σ : Equiv.Perm (Fin k))
    (n : ℕ) (a : ℕ → ℂ) :
    integralOn (fun i => radius ρ false (label (σ i))) (fun i => radius ρ true (label (σ i)))
        (coefficient n a) = ∑ r ∈ range (k+1), plus r (coefficient n a) := by
  have he := coeff_on_pairs hρ h₀ false σ n a
  rw [ite_eq_right Bool.false_ne_true, steps_at_zero, mul_div_cancel_left₀ _
    (by positivity : (k.factorial : ℂ) ≠ 0), sum_ordinary_eq_plus k (test_coefficient 2 n a)] at he
  exact he

/-- The separated-block reduction for the full plethystic exponential. -/
lemma coeff_singleIntegral (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (k n : ℕ) (a : ℕ → ℂ) :
    coeff n (singleIntegral ρ k a) = ∑ r ∈ range (k+1), plus r (coefficient n a) := by
  rw [singleIntegral, coeff_mk]
  exact forward_pairs hρ h₀ 1 n a

lemma coeff_adjoint (n : ℕ) (a : ℕ → ℂ) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    coeff n (adjoint a (-y) x) = ∑ π : Equiv.Perm (Fin n),
      (n.factorial : ℂ)⁻¹ * (powers π x y * powers π x⁻¹ y⁻¹) * (π.partition.parts.map a).prod := by
  have he (m : ℕ) : ((∑ i, (-y) i ^ (m : ℤ)) - ∑ i, x i ^ (m : ℤ)) *
      ((∑ i, (-y) i ^ (-(m : ℤ))) - ∑ i, x i ^ (-(m : ℤ))) =
      ((∑ i, x i ^ m) - ∑ i, (-y i)^m) * ((∑ i, (x i)⁻¹ ^ m) - ∑ i, (-(y i)⁻¹)^m) := by
    simp only [zpow_neg, zpow_natCast, Pi.neg_apply, ← inv_pow, inv_neg]
    ring
  rw [adjoint, coeff_cycleIndex]
  simp only [he, powers, Pi.inv_apply, mul_assoc, Multiset.prod_map_mul]

theorem adjoint_letters (t : α → ℂ) (w : β → ℂ) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    adjoint (fun r => (∑ i, t i ^ r) - ∑ i, (-w i) ^ r) (-y) x =
      cauchyProduct (Z₀ x y x⁻¹ y⁻¹) (Z₁ x y x⁻¹ y⁻¹) t w := by
  ext n
  rw [coeff_adjoint, coeff_cauchyProduct_powers]
  simp only [powers_tensor]
  rfl


/-- Change from Berele's angles to the two separated alphabets in (8). -/
private lemma change_angles (f : (Fin k → ℂ) → (Fin l → ℂ) → ℂ)
    (hf : Continuous fun z : Angles k l => f (u 2 z)⁻¹ (v z)) :
    avg (fun z : Angles l k => f (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i)))) =
      avg (fun z : Angles k l => f (u 2 z)⁻¹ (v z)) := by
  let p (z : Angles l k) : Angles k l := (z.2⁻¹, z.1)
  let e : Angles k l := (1, -1)
  let g (z : Angles k l) := f (u 2 z)⁻¹ (v z)
  have hp : Continuous p := continuous_snd.inv.prodMk continuous_fst
  have hs : Function.Surjective p := by
    rintro ⟨x,y⟩
    exact ⟨(y,x⁻¹), by simp [p]⟩
  have hm (x y) : p (x*y) = p x * p y := by simp [p, mul_comm]
  have he (z) : f (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i))) = g (e * p z) := by
    apply congrArg₂ f
    · funext i
      norm_num [pt, u, e, p, div_eq_mul_inv, mul_comm]
    · funext i
      norm_num [pt, v, e, p, Circle.coe_neg]
  have hg : Continuous (fun z => g (e*z)) := hf.comp (continuous_const.mul continuous_id)
  rw [funext he, avg_map p hp hs hm hg]
  exact MeasureTheory.integral_mul_left_eq_self g e

def separated (k l n : ℕ) (a : ℕ → ℂ) : ℂ :=
  avg (fun z : Angles l k =>
    delta (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i))) *
      coeff n (adjoint a (fun i => pt 2 (z.2 i)) (fun i => pt 1 (z.1 i)))) /
    (k.factorial * l.factorial : ℂ)

/-- The character expansion on the separated contours. -/
theorem separated_eq (k l n : ℕ) (a : ℕ → ℂ) :
    separated k l n a = ∑ p : Nat.Partition n, m' (frobenius n) p 2 k l *
      ∑ π, (n.factorial : ℂ)⁻¹ * frobenius n p π * (π.partition.parts.map a).prod := by
  let A (p : Nat.Partition n) :=
    ∑ π, (n.factorial : ℂ)⁻¹ * frobenius n p π * (π.partition.parts.map a).prod
  let f (x : Fin k → ℂ) (y : Fin l → ℂ) := coeff n (adjoint a (-y) x) * delta x y
  let G (p : Nat.Partition n) (z : Angles k l) :=
    A p * integrand (frobenius n) p (u 2 z)⁻¹ (v z)
  have he (z) : f (u 2 z)⁻¹ (v z) = ∑ p, G p z := by
    unfold f
    rw [coeff_adjoint, sum_mul]
    simp_rw [← powers_tensor, (characterTable_frobenius n).powers_eq
      (Z₀ (u 2 z)⁻¹ (v z) ((u 2 z)⁻¹)⁻¹ (v z)⁻¹)
      (Z₁ (u 2 z)⁻¹ (v z) ((u 2 z)⁻¹)⁻¹ (v z)⁻¹), mul_sum, sum_mul]
    rw [sum_comm]
    unfold G A integrand
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hi (p : Nat.Partition n) := continuous_integrand (by norm_num : (1 : ℝ) < 2)
    (characterTable_frobenius n) (jozefiak_pragacz n k l) p
  have hg (p) : Continuous (G p) := continuous_const.mul (hi p)
  have hf : Continuous fun z => f (u 2 z)⁻¹ (v z) := by
    rw [funext he]
    exact continuous_finsetSum _ fun p _ => hg p
  have h (z : Angles l k) :
      delta (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i))) *
        coeff n (adjoint a (fun i => pt 2 (z.2 i)) (fun i => pt 1 (z.1 i))) =
      f (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i))) := by
    simp only [f, neg_neg, adjoint_symm a (fun i => pt 2 (z.2 i)), mul_comm]
  rw [separated, funext h, change_angles f hf, funext he, avg_sum _ (fun p _ => hg p), sum_div]
  refine sum_congr rfl fun p _ => ?_
  unfold G A
  rw [avg_const_mul, m', ← avg_eq_contour (by norm_num : (1 : ℝ) < 2) _ (hi p)]
  ring

theorem plus_eq (k n : ℕ) (a : ℕ → ℂ) :
    plus k (coefficient n a) = ∑ p : Nat.Partition n, m' (frobenius n) p 2 k k *
      ∑ π, (n.factorial : ℂ)⁻¹ * frobenius n p π * (π.partition.parts.map a).prod := by
  rw [← separated_eq]
  unfold plus separated
  simp only [superDelta_eq, coefficient, fun z : Angles k k => adjoint_symm a (V z) (U z)]
  rfl

lemma coeff_Znm (d k n : ℕ) (a : ℕ → ℂ) :
    coeff n (Znm (d+k) k a) = ∑ r ∈ range (k+1), separated (d+r) r n a := by
  rw [Znm, coeff_mk]
  simp_rw [multiplicity_sum_frobenius (by norm_num : (1 : ℝ) < 2) _ (d+k) k,
    min_eq_right (Nat.le_add_left k d), sum_mul]
  rw [sum_comm]
  have href := sum_range_reflect (fun r => separated (d+r) r n a) (k+1)
  rw [Nat.add_sub_cancel] at href
  rw [← href]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show d+k-i = d+(k-i) by omega, separated_eq]

/-- Equation (2), for every rank, degree, and sequence of cycle weights. -/
theorem Z_single (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (k : ℕ) (a : ℕ → ℂ) : Z k a = singleIntegral ρ k a := by
  ext n
  rw [Z, coeff_singleIntegral hρ h₀]
  simpa only [zero_add, separated_eq, plus_eq] using coeff_Znm 0 k n a

/-- Specialization to Berele's two finite alphabets of letters. -/
theorem poincare_single (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (k : ℕ) (t : α → ℂ) (w : β → ℂ) :
    P (fun n => frobenius n) k k t w =
      singleIntegral ρ k (fun m => (∑ i, t i ^ m) - ∑ i, (-w i) ^ m) :=
  Z_single hρ h₀ k _

/-- The same single integral equals Budzik's sum with any separated
outer radius R greater than one. -/
theorem single_eq_sum (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) {R : ℝ} (hR : 1 < R)
    (k : ℕ) (t : α → ℂ) (w : β → ℂ) :
    singleIntegral ρ k (fun m => (∑ i, t i ^ m) - ∑ i, (-w i) ^ m) =
      ∑ r ∈ range (k+1), P' R r r t w := by
  rw [← poincare_single hρ h₀, poincare_sum_frobenius hR, min_self]
  simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun r => P' R r r t w) (k+1)

/-- The explicit choice (4). -/
theorem Z_single_explicit (k : ℕ) (a : ℕ → ℂ) :
    Z k a = singleIntegral (fun i => (i : ℝ) + 2) k a :=
  Z_single (fun _ _ h => add_lt_add_left (by exact_mod_cast h) _) (by norm_num) k a

end Interlaced
