import Alternating

/-! One angular integral on the original eigenvalue circles.
There are k pairs and d additional positive variables. -/

noncomputable section
namespace Interlaced
open Berele Finset PowerSeries

variable {d k : ℕ} {ρ : ℕ → ℝ} {R : ℝ}

/-- The d extra positive variables are denoted x. Fin.append places them before the
paired ones, which leaves the power sums of all positive variables unchanged. -/
def productIntegrand (ρ : ℕ → ℝ) (R : ℝ) (n : ℕ) (a : ℕ → ℂ) (p : SplitAngles d k) : ℂ :=
  let x := outerVars R p.1
  let u := vars ρ false p.2.1
  let v := vars ρ true p.2.2
  weyl x * (pairWeight u v * bracket d u v *
    (link x u v * coeff n (adjoint a (Fin.append x u) v)))

/-- One normalized Haar average, coefficient by coefficient. -/
def singleProduct (ρ : ℕ → ℝ) (R : ℝ) (d k : ℕ) (a : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => avg (productIntegrand (d := d) (k := k) ρ R n a) /
    ((d.factorial : ℂ) * k.factorial)

lemma singleProduct_scale {c : ℝ} (hc : 0 < c) (ρ : ℕ → ℝ) (R : ℝ) (d k : ℕ) (a : ℕ → ℂ) :
    singleProduct (fun i => c * ρ i) (c*R) d k a = singleProduct ρ R d k a := by
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hu (b) (w : Fin k → Circle) :
      vars (fun i => c * ρ i) b w = fun i => (c : ℂ) * vars ρ b w i := by
    funext i
    simp only [vars, pt, radius, Complex.ofReal_mul, mul_assoc]
  have hx (w : Fin d → Circle) :
      outerVars (c*R) w = fun i => (c : ℂ) * outerVars R w i := by
    funext i
    simp only [outerVars, pt, Complex.ofReal_mul, mul_assoc]
  have ha (x : Fin d → ℂ) (u : Fin k → ℂ) :
      Fin.append (fun i => (c : ℂ) * x i) (fun i => (c : ℂ) * u i) =
        fun i => (c : ℂ) * Fin.append x u i := by
    funext i
    cases i using Fin.addCases <;> simp
  have h (x y z : ℂ) : z * (c*x) / (c*y) = z*x / y := by
    rw [mul_left_comm, mul_div_mul_left _ _ hn]
  have hp (w x y z : ℂ) : ((c*w)*(c*x)) / ((c*y)*(c*z)) = (w*x) / (y*z) := by
    rw [mul_mul_mul_comm (c : ℂ) w, mul_mul_mul_comm (c : ℂ) y,
      mul_div_mul_left _ _ (mul_ne_zero hn hn)]
  unfold singleProduct productIntegrand
  simp only [hu, hx, ha, adjoint_scale hn, weyl, link,
    pairWeight, ratios, cross, bracket, ← mul_sub (c : ℂ), mul_div_mul_left _ _ hn, h, hp]

private lemma continuous_bracket {X : Type*} [TopologicalSpace X] {u v : X → Fin k → ℂ}
    (d : ℕ) (cu : ∀ i, Continuous fun p => u p i) (cv : ∀ i, Continuous fun p => v p i)
    (hu : ∀ p i, u p i ≠ 0) (hv : ∀ p i, v p i ≠ 0) :
    Continuous fun p => bracket d (u p) (v p) := by
  unfold bracket
  split
  · refine Continuous.sub (Continuous.add (continuous_finsetProd _ fun i _ => ?_)
        (continuous_finsetProd _ fun i _ => ?_)) continuous_const
    · exact continuous_const.sub ((continuous_const.mul (cv i)).div (cu i) fun p => hu p i)
    · exact continuous_const.add ((continuous_const.mul (cu i)).div (cv i) fun p => hv p i)
  · exact continuous_finsetProd _ fun i _ =>
      continuous_const.add ((continuous_const.mul (cu i)).div (cv i) fun p => hv p i)

lemma continuous_productIntegrand (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0)
    (hR : ∀ _ : Fin d, ρ (2*k) < R) (n : ℕ) (a : ℕ → ℂ) :
    Continuous (productIntegrand (d := d) (k := k) ρ R n a) := by
  let x (p : SplitAngles d k) := outerVars R p.1
  let u (p : SplitAngles d k) := vars ρ false p.2.1
  let v (p : SplitAngles d k) := vars ρ true p.2.2
  have cx (i) : Continuous fun p => x p i := (continuous_pt _).comp
    ((continuous_apply i).comp continuous_fst)
  have cu (i) : Continuous fun p => u p i := (continuous_pt _).comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have cv (i) : Continuous fun p => v p i := (continuous_pt _).comp
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hp (i : Fin d) : 0 < R := (radius_pos hρ h₀ true k).trans (hR i)
  have hx (p i) : x p i ≠ 0 := pt_ne (hp i) _
  have hu (p i) : u p i ≠ 0 := (in_vars hρ h₀ false p.2.1 i).1
  have hv (p i) : v p i ≠ 0 := (in_vars hρ h₀ true p.2.2 i).1
  have huv (p i j) : u p i ≠ v p j := vars_apart hρ h₀ false p.2.1 p.2.2 i j
  have hw : Continuous fun p => weyl (x p) := continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ => continuous_const.sub ((cx i).div (cx j) fun p => hx p j)
  have hc : Continuous fun p => pairWeight (u p) (v p) := by
    simp_rw [fun p => pairWeight_eq (hu p) (hv p) (huv p)]
    exact (continuous_cauchy cv cu (fun p i j => (huv p j i).symm)).mul
      (continuous_finsetProd _ fun i _ => continuous_M (cu i) (cv i) fun p => huv p i i)
  have hl : Continuous fun p => link (x p) (u p) (v p) := by
    simp_rw [fun p => link_exterior (x p) (hu p) (hv p)]
    refine continuous_finsetProd _ fun b _ => continuous_finsetProd _ fun i _ =>
      continuous_cross continuous_const (cx b) (cv i) (cu i) (fun p => (hu p i).symm) ?_
    intro p
    exact ((in_vars hρ h₀ true p.2.2 i).lt ((hR b).trans_eq (norm_pt (hp b) _).symm)).symm
  refine hw.mul ((hc.mul (continuous_bracket d cu cv hu hv)).mul (hl.mul ?_))
  refine continuous_coeff_adjoint (X := SplitAngles d k)
    (u := fun p => Fin.append (x p) (u p)) (v := v) n a ?_ cv
      (fun p => append_ne (hx p) (hu p)) hv
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact cx i
  | right i => simp only [Fin.append_right]; exact cu i

private lemma shifted_pairWeight (hd : 0 < d) {u v : Fin k → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (huv : ∀ i j, u i ≠ v j) :
    pairWeight u v * bracket d u v =
      cauchy v u * ∏ i, (M (u i) (v i) + (-1 : ℂ) * (d + label i : ℕ)) := by
  rw [bracket, ite_eq_right hd.ne', weighted_pair (fun i => d + label i) hu hv huv]
  simp only [neg_one_mul, sub_eq_add_neg]

private lemma inner_average (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0)
    (hd : 0 < d) (hR : ρ (2*k) < R) (w : Fin d → Circle) (n : ℕ) (a : ℕ → ℂ) :
    avg (fun z : Angles k k => productIntegrand ρ R n a (w,z)) =
      weyl (outerVars R w) *
        flag ρ true (-1) (fun i : Fin k => d + label i) (withExtras (outerVars R w) n a) := by
  let x := outerVars R w
  let f (z : Angles k k) :=
    term (-1) (fun i => d + label i) (withExtras x n a) (vars ρ true z.1) (vars ρ false z.2)
  have he (z : Angles k k) : productIntegrand ρ R n a (w,z) = weyl x * f z.swap := by
    have hu (i) := (in_vars hρ h₀ false z.1 i).1
    have hv (i) := (in_vars hρ h₀ true z.2 i).1
    have hu' : ∀ i j, vars ρ false z.1 i ≠ vars ρ true z.2 j :=
      vars_apart hρ h₀ false z.1 z.2
    simp only [productIntegrand, shifted_pairWeight hd hu hv hu', link_exterior _ hu hv,
      f, x, Prod.fst_swap, Prod.snd_swap, term, withExtras, mul_assoc]
  have ht : Test (radius ρ true k) d (withExtras x n a) :=
    test_withExtras (fun i => hR.trans_eq (norm_pt ((radius_pos hρ h₀ true k).trans hR) (w i)).symm) n a
  have hf : Continuous f := continuous_term hρ h₀ true (-1) _ ht
  rw [funext he, avg_const_mul, avg_map (G := Angles k k) Prod.swap continuous_swap
    (fun z => ⟨z.swap, by simp⟩) (fun _ _ => rfl) hf]
  rfl

private lemma steps_zero (l : List ℕ) : steps (-1) l (fun _ => 0) = (fun _ => 0) := by
  induction l with
  | nil => rfl
  | cons j l ih => funext r; simp [steps, ih, shift]

/-- The averaged recurrence has only the ordinary separated terms when d is positive. -/
theorem coeff_singleProduct (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0)
    (hd : 0 < d) (hR : ρ (2*k) < R) (n : ℕ) (a : ℕ → ℂ) :
    coeff n (singleProduct ρ R d k a) =
      ∑ r ∈ range (k+1), separated (d+r) r n a := by
  have h2 : 2 ≤ R := (h₀.trans (hρ.monotone (Nat.zero_le _))).trans hR.le
  let g (w : Fin d → Circle) := weyl (outerVars R w)
  let F (w : Fin d → Circle) := withExtras (outerVars R w) n a
  let B (w) := omitted (F w)
  let A (w) := ordinary (F w) - B w
  have hb (r) : Continuous (fun w => g w * B w r) :=
    continuous_extraBlock h2 (marked r) n a
  have ha (r) : Continuous (fun w => g w * A w r) := by
    simp only [A, Pi.sub_apply, mul_sub]
    exact (continuous_extraBlock h2 (unmarked r) n a).sub (hb r)
  have eb : (fun r => avg fun w => g w * B w r) = (fun _ => 0) :=
    funext fun r => omitted_zero hd h2 r n a
  have ea (r) : avg (fun w => g w * A w r) =
      (d.factorial : ℂ) * (r.factorial * separated (d+r) r n a) := by
    simp only [A, Pi.sub_apply, mul_sub]
    rw [avg_sub (f := fun w => g w * ordinary (F w) r)
      (continuous_extraBlock h2 (unmarked r) n a) (hb r), congrFun eb r, sub_zero]
    exact ordinary_extra h2 d r n a
  have h1 := steps_integral 1 (List.ofFn (@label k)) g A ha 0
  have h2' := steps_integral (-1) (List.ofFn (fun _ : Fin k => d)) g B hb 0
  have he (w : Fin d → Circle) :
      avg (fun z : Angles k k => productIntegrand ρ R n a (w,z)) =
      g w * steps 1 (List.ofFn (@label k)) (A w) 0 +
      g w * steps (-1) (List.ofFn (fun _ : Fin k => d)) (B w) 0 := by
    have ht : Test (radius ρ true k) d (withExtras (outerVars R w) n a) :=
      test_withExtras (fun i => hR.trans_eq (norm_pt (zero_lt_two.trans_le h2) (w i)).symm) n a
    rw [inner_average hρ h₀ hd hR, flag_unpaired hρ h₀ ht, mul_add]
  rw [singleProduct, coeff_mk, avg_pair (continuous_productIntegrand hρ h₀ (fun _ => hR) n a),
    funext he, avg_add h1.1 h2'.1, h1.2, h2'.2, eb, steps_zero, add_zero, funext ea, steps_at_zero]
  have hf (r : ℕ) :
      (d.factorial : ℂ) * (r.factorial * separated (d+r) r n a) / r.factorial =
        d.factorial * separated (d+r) r n a := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (r.factorial : ℂ) ≠ 0)]
  simp_rw [hf, ← mul_sum]
  field_simp

/-- At zero difference the second product and subtraction in the bracket
recover exactly the proposed balanced density with denominator (k!)². -/
private theorem balanced_reduction (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0)
    (R : ℝ) (k : ℕ) (a : ℕ → ℂ) :
    singleProduct ρ R 0 k a = singleIntegral ρ k a := by
  ext n
  let f (z : Angles k k) := pairWeight (vars ρ false z.1) (vars ρ true z.2) *
    bracket 0 (vars ρ false z.1) (vars ρ true z.2) *
    coefficient n a k (vars ρ false z.1) (vars ρ true z.2)
  have he (w : Fin 0 → Circle) (z : Angles k k) :
      productIntegrand ρ R n a (w,z) = f z := by
    simp only [productIntegrand, weyl, link, Fintype.prod_empty, one_mul, f, coefficient,
      adjoint, Fin.sum_univ_add, Fin.append_right, Fintype.sum_empty, zero_add]
  have hd (z : Angles k k) :
      D (vars ρ false z.1) (vars ρ true z.2) * coefficient n a k
        (vars ρ false z.1) (vars ρ true z.2) = k.factorial * f z := by
    rw [D_reduced (fun i => (in_vars hρ h₀ false z.1 i).1)
      (fun i => (in_vars hρ h₀ true z.2 i).1) (vars_apart hρ h₀ false z.1 z.2)
      (vars_injective hρ h₀ false z.1) (vars_injective hρ h₀ true z.2)]
    simp only [f, mul_assoc]
  have hc := continuous_productIntegrand (d := 0) (k := k) (R := R) hρ h₀
    (fun i => Fin.elim0 i) n a
  rw [singleProduct, coeff_mk, avg_pair hc, singleIntegral, coeff_mk]
  simp only [he, avg_const, Nat.factorial_zero, Nat.cast_one, one_mul]
  change avg f / k.factorial =
    avg (fun z : Angles k k => D (vars ρ false z.1) (vars ρ true z.2) *
      coefficient n a k (vars ρ false z.1) (vars ρ true z.2)) /
      ((k.factorial : ℂ) * k.factorial)
  rw [funext hd, avg_const_mul, mul_div_mul_left _ _ (by positivity)]

/-- The reduced product and the original balanced density give the same integral. -/
theorem balanced_eq_original (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (R : ℝ) (k : ℕ) (a : ℕ → ℂ) :
    singleProduct ρ R 0 k a = singleIntegral ρ k a := by
  let c := 2 / ρ 0
  have hc : 0 < c := div_pos zero_lt_two h₀
  have hs : StrictMono (fun i => c * ρ i) := fun _ _ h => mul_lt_mul_of_pos_left (hρ h) hc
  have h : 2 ≤ c * ρ 0 := (div_mul_cancel₀ (2 : ℝ) h₀.ne').symm.le
  rw [← singleProduct_scale hc, balanced_reduction hs h, ← Z_single hs (zero_lt_two.trans_le h),
    Z_single hρ h₀]

/-- The equal-rank product formula. R carries no variable here. -/
theorem Z_balanced (hρ : StrictMono ρ) (h₀ : 0 < ρ 0) (R : ℝ) (k : ℕ) (a : ℕ → ℂ) :
    Z k a = singleProduct ρ R 0 k a :=
  (Z_single hρ h₀ k a).trans (balanced_eq_original hρ h₀ R k a).symm

/-- The unequal-rank product formula. The unpaired positive variables
are all integrated at the same radius outside every pair. -/
theorem Z_unpaired (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (hd : 0 < d) (hR : ρ (2*k) < R) (a : ℕ → ℂ) :
    Znm (d+k) k a = singleProduct ρ R d k a := by
  let c := 2 / ρ 0
  have hc : 0 < c := div_pos zero_lt_two h₀
  have hs : StrictMono (fun i => c * ρ i) := fun _ _ h => mul_lt_mul_of_pos_left (hρ h) hc
  have h : 2 ≤ c * ρ 0 := (div_mul_cancel₀ (2 : ℝ) h₀.ne').symm.le
  rw [← singleProduct_scale hc]
  ext n
  rw [coeff_Znm, coeff_singleProduct hs h hd (mul_lt_mul_of_pos_left hR hc)]

variable {N M : ℕ}

theorem Z_unequal (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (hMN : M < N) (hR : ρ (2*M) < R) (a : ℕ → ℂ) :
    Znm N M a = singleProduct ρ R (N-M) M a := by
  simpa only [Nat.sub_add_cancel hMN.le] using
    Z_unpaired hρ h₀ (Nat.sub_pos_of_lt hMN) hR a

/-- Both cases on a common contour prescription. -/
theorem Z_product (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (hMN : M ≤ N) (hR : ρ (2*M) < R) (a : ℕ → ℂ) :
    Znm N M a = singleProduct ρ R (N-M) M a := by
  rcases hMN.eq_or_lt with rfl|h
  · rw [Nat.sub_self]
    exact Z_balanced hρ h₀ R _ a
  · exact Z_unequal hρ h₀ h hR a

/-- Explicit contours arbitrarily close to the unit circle. -/
theorem Z_product_explicit (hMN : M ≤ N) {ε : ℝ} (hε : 0 < ε) (a : ℕ → ℂ) :
    Znm N M a =
      singleProduct (fun i => 1 + (i : ℝ) * ε) (1 + ((2*M+1 : ℕ) : ℝ) * ε) (N-M) M a := by
  have hs : StrictMono (fun i : ℕ => 1 + (i : ℝ) * ε) := by
    intro i j h
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) hε) _
  exact Z_product hs (by simp) hMN (hs (Nat.lt_succ_self (2*M))) a

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite even and odd alphabets in the conventions of the character proof. -/
theorem poincare_product (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (hMN : M ≤ N) (hR : ρ (2*M) < R) (t : α → ℂ) (w : β → ℂ) :
    P (fun n => frobenius n) N M t w =
      singleProduct ρ R (N-M) M (fun j => (∑ i, t i ^ j) - ∑ i, (-w i) ^ j) :=
  Z_product hρ h₀ hMN hR _

/-- Direct comparison with Budzik's sum, for any separated radius S > 1. -/
theorem product_eq_sum (hρ : StrictMono ρ) (h₀ : 0 < ρ 0)
    (hMN : M ≤ N) (hR : ρ (2*M) < R) {S : ℝ} (hS : 1 < S) (t : α → ℂ) (w : β → ℂ) :
    singleProduct ρ R (N-M) M (fun j => (∑ i, t i ^ j) - ∑ i, (-w i) ^ j) =
      ∑ r ∈ range (M+1), P' S (N-r) (M-r) t w := by
  rw [← poincare_product hρ h₀ hMN hR, poincare_sum_frobenius hS, min_eq_right hMN]

end Interlaced
