import Interlaced

/-! The vacuum on arbitrary concentric circles. Rotating the smaller
coordinates faster turns each mixed kernel into a holomorphic disk function.
Its mean is the corresponding entry of the order matrix. -/

noncomputable section
namespace Interlaced
open Berele Finset Matrix Metric

variable {k : ℕ} {r s : Fin k → ℝ}

/-- Pairwise distinct, strictly positive radii. -/
structure Circles (r s : Fin k → ℝ) : Prop where
  left : ∀ i, 0 < r i
  right : ∀ i, 0 < s i
  injLeft : Function.Injective r
  injRight : Function.Injective s
  apart : ∀ i j, r i ≠ s j

lemma Circles.swap (h : Circles r s) : Circles s r :=
  ⟨h.right, h.left, h.injRight, h.injLeft, fun i j => (h.apart j i).symm⟩

def orderMatrix (r s : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if r i < s j then 1 else 0

/-- The right hand side of (7), with the second matrix transposed. -/
def combination (A B : Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  A.det * (∏ i, (B i i + label i)) + B.det * (∏ i, (A i i - label i)) -
    A.det * (∏ i, B i i)

lemma avg_rotation {f : Angles k k → ℂ} (hf : Continuous f)
    (p : Circle → Angles k k) (hp : Continuous p) {c : ℂ}
    (he : ∀ z, avg (fun w => f (p w * z)) = c) : avg f = c := by
  have h (w : Circle) : avg (fun z => f (p w * z)) = avg f :=
    MeasureTheory.integral_mul_left_eq_self f (p w)
  have hc : Continuous (Function.uncurry (fun w z => f (p w * z))) :=
    hf.comp ((hp.comp continuous_fst).mul continuous_snd)
  have hs := avg_switch (f := fun w z => f (p w * z)) hc
  simp only [h, he, avg_const] at hs
  exact hs

private def entry (x y : ℂ) (m n : ℕ) (z : ℂ) : ℂ :=
  M (z^(m-n) * x) (z^(n-m) * y)

private lemma entry_eq (x y : ℂ) (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    M (z^m * x) (z^n * y) = entry x y m n z := by
  have h (a b : ℂ) : M (z^(min m n) * a) (z^(min m n) * b) = M a b := by
    rw [M, M, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero _ hz)]
  rw [entry, ← h (z^(m-n) * x) (z^(n-m) * y), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  rw [show min m n + (m-n) = m by omega, show min m n + (n-m) = n by omega]

private lemma entry_lt {x y z : ℂ} (h : ‖x‖ < ‖y‖) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    z^n * x ≠ y := by
  apply ne_of_apply_ne norm
  rw [norm_mul, norm_pow]
  exact (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) h).ne

private lemma entry_diff {x y z : ℂ} {m n : ℕ} (h : ‖x‖ ≠ ‖y‖) (hz : ‖z‖ ≤ 1)
    (he : ‖x‖ < ‖y‖ ↔ n < m) : DifferentiableAt ℂ (entry x y m n) z := by
  unfold entry
  apply diff_M (by fun_prop) (by fun_prop)
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [Nat.sub_eq_zero_of_le (he.mp hl).le, pow_zero, one_mul]
    exact entry_lt hl hz _
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt he.mpr hl.not_gt)), pow_zero, one_mul]
    exact (entry_lt hl hz _).symm

private lemma entry_zero {x y : ℂ} {m n : ℕ} (he : ‖x‖ < ‖y‖ ↔ n < m)
    (he' : ‖y‖ < ‖x‖ ↔ m < n) (h : ‖x‖ ≠ ‖y‖) :
    entry x y m n 0 = if ‖x‖ < ‖y‖ then 1 else 0 := by
  rcases lt_or_gt_of_ne h with hl|hl
  · have hn := he.mp hl
    have hy := norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)
    simp [entry, M, hl, zero_pow (Nat.sub_pos_of_lt hn).ne', Nat.sub_eq_zero_of_le hn.le, hy]
  · have hn := he'.mp hl
    simp [entry, M, hl.not_gt, zero_pow (Nat.sub_pos_of_lt hn).ne']


private lemma combination_diff {A B : ℂ → Matrix (Fin k) (Fin k) ℂ} {z : ℂ}
    (ha : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) z)
    (hb : ∀ i j, DifferentiableAt ℂ (fun t => B t i j) z) :
    DifferentiableAt ℂ (fun t => combination (A t) (B t)) z := by
  simp only [combination, Matrix.det_apply']
  fun_prop

private lemma combination_cont {X : Type} [TopologicalSpace X]
    {A B : X → Matrix (Fin k) (Fin k) ℂ}
    (ha : ∀ i j, Continuous (fun t => A t i j))
    (hb : ∀ i j, Continuous (fun t => B t i j)) :
    Continuous (fun t => combination (A t) (B t)) := by
  simp only [combination, Matrix.det_apply']
  fun_prop

private lemma frequencies (r s : Fin k → ℝ) :
    ∃ p q : Fin k → ℕ, (∀ i j, r i < s j ↔ q j < p i) ∧
                        (∀ i j, s i < r j ↔ p j < q i) := by
  let S := univ.image r ∪ univ.image s
  let d (x : ℝ) := #(S.filter (x < ·))
  have sub {a b : ℝ} (h : a ≤ b) : S.filter (b < ·) ⊆ S.filter (a < ·) :=
    fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1, h.trans_lt (mem_filter.mp hh).2⟩
  have he {x y : ℝ} (hy : y ∈ S) : x < y ↔ d y < d x := by
    constructor
    · intro h
      apply card_lt_card
      apply (ssubset_iff_of_subset (sub h.le)).2
      exact ⟨y, mem_filter.mpr ⟨hy, h⟩, by simp⟩
    · exact fun h => lt_of_not_ge fun h' => h.not_ge
        (card_le_card (sub h'))
  exact ⟨d ∘ r, d ∘ s, fun _ j => he (mem_union_right _ (mem_image_of_mem _ (mem_univ j))),
    fun _ j => he (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))⟩

lemma norm_points (hr : ∀ i, 0 < r i) (z : Fin k → Circle) (i) : ‖points r z i‖ = r i :=
  norm_pt (hr i) _

lemma points_apart (h : Circles r s) (z w : Fin k → Circle) (i j) :
    points r z i ≠ points s w j := by
  apply ne_of_apply_ne norm
  rw [norm_points h.left, norm_points h.right]
  exact h.apart i j

lemma points_inj (h : Circles r s) (z : Fin k → Circle) : Function.Injective (points r z) := by
  intro i j hi
  have hn := congrArg norm hi
  rw [norm_points h.left, norm_points h.left] at hn
  exact h.injLeft hn

/-- The rotation at a fixed phase vector extends holomorphically to the disk. -/
private lemma matrix_path (h : Circles r s) {p q : Fin k → ℕ}
    (hp : ∀ i j, r i < s j ↔ q j < p i) (hq : ∀ i j, s i < r j ↔ p j < q i)
    (z w : Fin k → Circle) :
    ∃ A : ℂ → Matrix (Fin k) (Fin k) ℂ,
      (A 0 = orderMatrix r s) ∧
      (∀ t, ‖t‖ ≤ 1 → ∀ i j, DifferentiableAt ℂ (fun x => A x i j) t) ∧
      ∀ t : Circle, A t = Matrix.of fun i j =>
        M (points r ((fun i => t^(p i)) * z) i) (points s ((fun i => t^(q i)) * w) j) := by
  let A (t : ℂ) := Matrix.of fun i j => entry (points r z i) (points s w j) (p i) (q j) t
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp only [A, Matrix.of_apply, orderMatrix]
    rw [entry_zero (by rw [norm_points h.left, norm_points h.right]; exact hp i j)
      (by rw [norm_points h.left, norm_points h.right]; exact hq j i)
      (by rw [norm_points h.left, norm_points h.right]; exact h.apart i j),
      norm_points h.left, norm_points h.right]
  · intro t ht i j
    exact entry_diff (x := points r z i) (y := points s w j)
      (by rw [norm_points h.left, norm_points h.right]; exact h.apart i j)
      ht (by rw [norm_points h.left, norm_points h.right]; exact hp i j)
  · intro t
    ext i j
    simp only [A, Matrix.of_apply, ← entry_eq _ _ _ _ (Circle.coe_ne_zero t),
      points, pt, Pi.mul_apply, Circle.coe_mul, Circle.coe_pow]
    exact congrArg₂ M (mul_left_comm _ _ _) (mul_left_comm _ _ _)


private lemma kernel_average (h : Circles r s)
    (G : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ → ℂ)
    (hc : ∀ A B : Angles k k → Matrix (Fin k) (Fin k) ℂ,
      (∀ i j, Continuous fun z => A z i j) → (∀ i j, Continuous fun z => B z i j) →
      Continuous fun z => G (A z) (B z))
    (hd : ∀ (A B : ℂ → Matrix (Fin k) (Fin k) ℂ) (t : ℂ),
      (∀ i j, DifferentiableAt ℂ (fun z => A z i j) t) →
      (∀ i j, DifferentiableAt ℂ (fun z => B z i j) t) →
      DifferentiableAt ℂ (fun z => G (A z) (B z)) t) :
    avg (fun z : Angles k k => G
      (Matrix.of fun i j => M (points r z.1 i) (points s z.2 j))
      (Matrix.of fun i j => M (points s z.2 i) (points r z.1 j))) =
      G (orderMatrix r s) (orderMatrix s r) := by
  let A (z : Angles k k) := Matrix.of fun i j => M (points r z.1 i) (points s z.2 j)
  let B (z : Angles k k) := Matrix.of fun i j => M (points s z.2 i) (points r z.1 j)
  let f (z : Angles k k) := G (A z) (B z)
  have ha (i) : Continuous (fun z : Angles k k => points r z.1 i) :=
    (continuous_pt _).comp ((continuous_apply i).comp continuous_fst)
  have hb (i) : Continuous (fun z : Angles k k => points s z.2 i) :=
    (continuous_pt _).comp ((continuous_apply i).comp continuous_snd)
  have hf : Continuous f := hc A B
    (fun i j => continuous_M (ha i) (hb j) fun z => points_apart h z.1 z.2 i j)
    (fun i j => continuous_M (hb i) (ha j) fun z => points_apart h.swap z.2 z.1 i j)
  obtain ⟨p,q,hp,hq⟩ := frequencies r s
  let rot (t : Circle) : Angles k k := (fun i => t^(p i), fun i => t^(q i))
  have hc : Continuous rot :=
    (continuous_pi fun i => continuous_id.pow _).prodMk (continuous_pi fun i => continuous_id.pow _)
  have hm : avg f = G (orderMatrix r s) (orderMatrix s r) := by
    apply avg_rotation hf rot hc
    intro z
    obtain ⟨X,hx,hx',hx''⟩ := matrix_path h hp hq z.1 z.2
    obtain ⟨Y,hy,hy',hy''⟩ := matrix_path h.swap hq hp z.2 z.1
    have hd : DifferentiableOn ℂ (fun t => G (X t) (Y t)) (closedBall 0 1) := by
      intro t ht
      have ht' : ‖t‖ ≤ 1 := by simpa [mem_closedBall] using ht
      exact (hd X Y t (hx' t ht') (hy' t ht')).differentiableWithinAt
    have hdisk := ct_disk one_pos hd
    simp only [ct, pt, Complex.ofReal_one, one_mul, hx'', hy'', hx, hy] at hdisk
    exact hdisk
  exact hm

/-- Equation (21), including the Weyl normalization. -/
theorem vacuum (h : Circles r s) :
    integralOn r s (fun _ _ _ => 1) =
      combination (orderMatrix r s) (orderMatrix s r) / k.factorial := by
  let A (z : Angles k k) := Matrix.of fun i j => M (points r z.1 i) (points s z.2 j)
  let B (z : Angles k k) := Matrix.of fun i j => M (points s z.2 i) (points r z.1 j)
  let f (z : Angles k k) := combination (A z) (B z)
  have he (z : Angles k k) :
      D (points r z.1) (points s z.2) * 1 = (k.factorial : ℂ) * f z := by
    rw [mul_one]
    exact density_expansion (u := points r z.1) (v := points s z.2)
      (fun i => pt_ne (h.left i) _) (fun i => pt_ne (h.right i) _)
      (points_apart h z.1 z.2) (points_inj h z.1) (points_inj h.swap z.2)
  have hm : avg f = combination (orderMatrix r s) (orderMatrix s r) :=
    kernel_average h combination (fun _ _ => combination_cont) (fun _ _ _ => combination_diff)
  rw [integralOn, funext he, avg_const_mul, hm]
  have hn : (k.factorial : ℂ) ≠ 0 := by positivity
  field_simp


/-- Setting the rank difference to zero in the unequal product alone gives
vacuum zero whenever one negative circle encloses every positive circle. -/
theorem one_product_vacuum (h : Circles r s) (j : Fin k) (hj : ∀ i, r i < s j) :
    avg (fun z : Angles k k =>
      pairWeight (points r z.1) (points s z.2) *
        ∏ i, (1 - label i + label i * points r z.1 i / points s z.2 i)) / k.factorial = 0 := by
  let G (A B : Matrix (Fin k) (Fin k) ℂ) := B.det * ∏ i, (A i i - label i)
  have he (z : Angles k k) := weighted_pair label
    (u := points r z.1) (v := points s z.2) (fun i => pt_ne (h.left i) _)
    (fun i => pt_ne (h.right i) _) (points_apart h z.1 z.2)
  have hz : (orderMatrix s r).det = 0 := by
    apply det_eq_zero_of_row_eq_zero j
    intro i
    simp [orderMatrix, (hj i).not_gt]
  have hm := kernel_average h G
    (by intros; simp only [G, Matrix.det_apply']; fun_prop)
    (by intros; simp only [G, Matrix.det_apply']; fun_prop)
  rw [funext he]
  change avg (fun z : Angles k k => G
    (Matrix.of fun i j => M (points r z.1 i) (points s z.2 j))
    (Matrix.of fun i j => M (points s z.2 i) (points r z.1 j))) / _ = 0
  rw [hm]
  simp only [G, hz, zero_mul, zero_div]

lemma coefficient_zero (a : ℕ → ℂ) : coefficient 0 a = (fun _ _ _ => 1) := by
  funext k u v
  simp [coefficient, adjoint, coeff_cycleIndex, Equiv.Perm.parts_partition]

lemma coefficient_one :
    coefficient 1 (fun _ => 1) = (fun k u v => tracePower 1 k u v * tracePower (-1) k u v) := by
  funext k u v
  simp [coefficient, tracePower, adjoint, coeff_cycleIndex, Equiv.Perm.parts_partition]

end Interlaced
