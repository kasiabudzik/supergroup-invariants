import FlagIteration

/-! The proposed density as written, and its exact determinant expansion. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {k : ℕ} {u v : Fin k → ℂ}

/-- Budzik's super-Vandermonde in the two original alphabets. -/
def superDelta (u v : Fin k → ℂ) : ℂ :=
  ((∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - u i / u j)) *
   (∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - v i / v j))) /
  ∏ i, ∏ j, ((1 - u i / v j) * (1 - v j / u i))

/-- The proposed density before the cancellations giving (1). The pair label is one-based. -/
def D (u v : Fin k → ℂ) : ℂ :=
  (k.factorial : ℂ) * superDelta u v *
    (∏ i, ∏ j ∈ univ.filter (i < ·),
      (u i - v j) * (v i - u j) / ((u i - u j) * (v i - v j))) *
    ((∏ j, (1 + label j - label j * v j / u j)) +
      (∏ j, (1 - label j + label j * u j / v j)) - 1)

/-- Berele uses the opposite sign in the second alphabet. -/
lemma superDelta_eq (u v : Fin k → ℂ) : superDelta u v = delta v (-u) := by
  simp only [superDelta, delta, Pi.neg_apply, neg_div, div_neg, neg_neg, ← sub_eq_add_neg]
  rw [mul_comm (∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - u i / u j)), prod_comm
    (f := fun i j => (1 - u i / v j) * (1 - v j / u i))]
  simp_rw [mul_comm (1 - u _ / v _) (1 - v _ / u _)]

def ratios (u v : Fin k → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), cross (u i) (v i) (u j) (v j)

private lemma ratios_cons (s t : ℂ) (u v : Fin k → ℂ) :
    ratios (Fin.cons s u) (Fin.cons t v) =
      (∏ i, cross s t (u i) (v i)) * ratios u v := by
  simp only [ratios, prod_filter, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_pos, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
    ↓reduceIte, one_mul]

lemma cauchy_product (hv : ∀ i, v i ≠ 0) (huv : ∀ i j, u i ≠ v j) :
    cauchy u v = (∏ i, M (u i) (v i)) * ratios u v := by
  induction k with
  | zero => simp [cauchy, ratios]
  | succ k ih =>
    have he (s t : ℂ) (u v : Fin k → ℂ) (ht : t ≠ 0) (hst : s ≠ t)
        (hv : ∀ i, v i ≠ 0) (huv : ∀ i j, u i ≠ v j) (hut : ∀ i, u i ≠ t)
        (hvs : ∀ i, v i ≠ s) :
        cauchy (Fin.cons s u) (Fin.cons t v) =
        (∏ i, M ((Fin.cons s u : Fin (k+1) → ℂ) i) ((Fin.cons t v : Fin (k+1) → ℂ) i)) *
          ratios (Fin.cons s u) (Fin.cons t v) := by
      rw [cauchy_cons s t u v ht hst hut hvs huv, ih hv huv,
        ratios_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
    simpa only [Fin.cons_self_tail] using he (u 0) (v 0) (Fin.tail u) (Fin.tail v)
      (hv 0) (huv 0 0) (fun i => hv i.succ) (fun i j => huv i.succ j.succ)
      (fun i => huv i.succ 0) (fun i => (huv 0 i.succ).symm)

lemma ratios_flip (u v : Fin k → ℂ) : ratios v u = ratios u v :=
  prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => cross_flip _ _ _ _

private lemma ratios_sq (u v : Fin k → ℂ) :
    ratios u v * ratios u v =
      ∏ i, ∏ j ∈ univ.filter (i ≠ ·), cross (u i) (v i) (u j) (v j) := by
  let f (i j : Fin k) := if i < j then cross (u i) (v i) (u j) (v j) else 1
  have he : ratios u v = ∏ i, ∏ j, f i j := by simp only [ratios, prod_filter, f]
  conv_lhs =>
    lhs
    rw [he, prod_comm]
  rw [he, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij|rfl|hij
  · simp [f, hij, hij.not_gt, hij.ne]
  · simp [f]
  · simp [f, hij, hij.not_gt, hij.ne', cross_comm (u j) (v j)]

private lemma cross_ratios {a b x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    cross a b x y =
      ((1 - a / x) * (1 - b / y)) / ((1 - a / y) * (1 - b / x)) := by
  rw [one_sub_div hx, one_sub_div hx, one_sub_div hy, one_sub_div hy,
    div_mul_div_comm, div_mul_div_comm, mul_comm x y, div_div_div_cancel_right₀ (mul_ne_zero hy hx)]
  exact congrArg₂ (· / ·) (by ring) (by ring)

lemma delta_cauchy (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (huv : ∀ i j, u i ≠ v j) :
    superDelta u v = cauchy u v * cauchy v u := by
  have h (i : Fin k) :
      (M (u i) (v i) * M (v i) (u i)) * (∏ j ∈ univ.filter (i ≠ ·),
        cross (u i) (v i) (u j) (v j)) =
      ∏ j, ((if i ≠ j then 1 - u i / u j else 1) *
        (if i ≠ j then 1 - v i / v j else 1)) /
        ((1 - u i / v j) * (1 - v i / u j)) := by
    rw [← Fintype.prod_ite_eq i (fun j => M (u j) (v j) * M (v j) (u j)), prod_filter,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [M, ne_eq, not_true_eq_false, ↓reduceIte, mul_one,
        one_sub_div (hv i), one_sub_div (hu i), one_div, mul_inv, inv_div]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
      exact cross_ratios (hu j) (hv j)
  rw [cauchy_product hv huv, cauchy_product hu (fun i j => (huv j i).symm),
    ratios_flip u v, mul_mul_mul_comm, ratios_sq, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [h]
  simp only [superDelta, prod_filter, prod_div_distrib, prod_mul_distrib]
  rw [prod_comm (f := fun i j => 1 - v i / u j)]

/-- Common paired factor after cancellation, including the diagonal factors. -/
def pairWeight (u v : Fin k → ℂ) : ℂ :=
  ratios u v * ∏ i, 1 / ((1 - u i / v i) * (1 - v i / u i))

/-- The two-product bracket of (1) or the shifted numerator of (25). -/
def bracket (d : ℕ) (u v : Fin k → ℂ) : ℂ :=
  if d = 0 then
    (∏ j, (1 + label j - label j * v j / u j)) +
    (∏ j, (1 - label j + label j * u j / v j)) - 1
  else
    ∏ j, (1 - (d + label j : ℕ) + (d + label j : ℕ) * u j / v j)

lemma pairWeight_eq (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j, u i ≠ v j) :
    pairWeight u v = cauchy v u * ∏ i, M (u i) (v i) := by
  have he (i) : 1 / ((1 - u i / v i) * (1 - v i / u i)) = M (u i) (v i) * M (v i) (u i) := by
    simp only [M, one_sub_div (hu i), one_sub_div (hv i), one_div, mul_inv, inv_div]
  rw [pairWeight, cauchy_product hu (fun i j => (huv j i).symm), ratios_flip u v]
  simp only [he, prod_mul_distrib]
  ring

theorem D_reduced (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j, u i ≠ v j) (hi : Function.Injective u) (hj : Function.Injective v) :
    D u v = (k.factorial : ℂ) * pairWeight u v * bracket 0 u v := by
  have hn : ratios u v ≠ 0 := by
    unfold ratios
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j h => ?_
    have hij : i ≠ j := (show i < j from (mem_filter.mp h).2).ne
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hi.ne hij)) (sub_ne_zero.mpr (hj.ne hij)))
      (mul_ne_zero (sub_ne_zero.mpr (huv i j)) (sub_ne_zero.mpr (huv j i).symm))
  have he : (∏ i, ∏ j ∈ univ.filter (i < ·),
      (u i - v j) * (v i - u j) / ((u i - u j) * (v i - v j))) = (ratios u v)⁻¹ := by
    simp only [ratios, cross, ← prod_inv_distrib, inv_div]
  have h₂ : superDelta u v * (ratios u v)⁻¹ = cauchy v u * ∏ i, M (u i) (v i) := by
    rw [delta_cauchy hu hv huv, mul_comm (cauchy u v), cauchy_product hv huv,
      mul_assoc, mul_inv_cancel_right₀ hn]
  rw [D, he, mul_assoc (k.factorial : ℂ), h₂, pairWeight_eq hu hv huv, bracket, ite_eq_left rfl]

lemma weighted_pair (l : Fin k → ℕ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j, u i ≠ v j) :
    pairWeight u v * (∏ j, (1 - l j + l j * u j / v j)) =
      cauchy v u * ∏ j, (M (u j) (v j) - l j) := by
  rw [pairWeight_eq hu hv huv, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  have h := sub_ne_zero.mpr (huv i i).symm
  unfold M
  field_simp [hv]
  ring

/-- Equation (7) in the note. The two determinants differ by the exchange
of the eigenvalue alphabets. -/
theorem density_expansion (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j, u i ≠ v j) (hi : Function.Injective u) (hj : Function.Injective v) :
    D u v = (k.factorial : ℂ) *
      (cauchy u v * (∏ i, (M (v i) (u i) + label i)) +
       cauchy v u * (∏ i, (M (u i) (v i) - label i)) -
       cauchy u v * (∏ i, M (v i) (u i))) := by
  have h₁ : pairWeight u v = cauchy u v * ∏ i, M (v i) (u i) := by
    rw [pairWeight_eq hu hv huv, cauchy_product hv huv,
      cauchy_product hu (fun i j => (huv j i).symm), ratios_flip u v]
    ring
  have ha (i) : M (v i) (u i) * (1 + label i - label i * v i / u i) =
      M (v i) (u i) + label i := by
    have hx := hu i
    have hy := sub_ne_zero.mpr (huv i i)
    unfold M
    field_simp
    ring
  rw [D_reduced hu hv huv hi hj, bracket, ite_eq_left rfl, mul_assoc]
  apply congrArg ((k.factorial : ℂ) * ·)
  rw [mul_sub, mul_one, mul_add]
  have ha' : (∏ i, M (v i) (u i) * (1 + label i - label i * v i / u i)) =
      ∏ i, (M (v i) (u i) + label i) := prod_congr rfl fun i _ => ha i
  rw [prod_mul_distrib] at ha'
  rw [weighted_pair label hu hv huv, ← ha', ← mul_assoc (cauchy u v), ← h₁]


lemma D_scale {c : ℂ} (hc : c ≠ 0) (u v : Fin k → ℂ) :
    D (fun i => c * u i) (fun i => c * v i) = D u v := by
  have h (x y z : ℂ) : z * (c*x) / (c*y) = z*x / y := by
    rw [mul_left_comm, mul_div_mul_left _ _ hc]
  have hp (w x y z : ℂ) : ((c*w)*(c*x)) / ((c*y)*(c*z)) = (w*x) / (y*z) := by
    rw [mul_mul_mul_comm c w, mul_mul_mul_comm c y, mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  simp only [D, superDelta, ← mul_sub c, mul_div_mul_left _ _ hc, h, hp]

end Interlaced
