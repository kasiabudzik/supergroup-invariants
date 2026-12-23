import Rectangular

/-! The extra positive variables are exterior to the paired circles.
The paired arguments of the recurrence are in negative, positive order. -/

noncomputable section
namespace Interlaced
open Berele PowerSeries Finset

variable {d k l : ℕ} {R : ℝ}

def withExtras (x : Fin d → ℂ) (n : ℕ) (a : ℕ → ℂ) : Family :=
  fun r v u => (∏ b, exterior 0 (x b) r v u) * coeff n (adjoint a (Fin.append x u) v)

lemma test_withExtras {x : Fin d → ℂ} (hx : ∀ i, R < ‖x i‖) (n : ℕ) (a : ℕ → ℂ) :
    Test R d (withExtras x n a) := by
  have ht (m : ℤ) : Test R 0 (fun (r : ℕ) (v u : Fin r → ℂ) =>
      (∑ i, (Fin.append x u i) ^ m) - ∑ i, v i ^ m) := by
    have he (r) (v u : Fin r → ℂ) :
        (∑ i, (Fin.append x u i) ^ m) - ∑ i, v i ^ m =
          (∑ i, x i ^ m) + (-1) * tracePower m r v u := by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, tracePower]
      ring
    simp_rw [he]
    exact (Test.const _).add ((Test.const _).mul (Test.trace m))
  have hc : Test R 0 (fun (r : ℕ) (v u : Fin r → ℂ) =>
      coeff n (adjoint a (Fin.append x u) v)) := by
    simp only [adjoint, coeff_cycleIndex]
    refine Test.sum _ fun π _ => Test.mul (e := 0) (.const _) ?_
    induction π.partition.parts using Multiset.induction_on with
    | empty => simp [Test.const]
    | cons m s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (((ht m).mul (ht (-(m : ℤ)))).mul (.const (a m))).mul ih
  suffices h : Test R d (fun r v u => ∏ b, exterior 0 (x b) r v u) from h.mul hc
  clear ht hc
  induction d with
  | zero => simp [Test.const]
  | succ d ih =>
    simp only [Fin.prod_univ_succ]
    simpa only [Nat.add_comm 1 d] using
      (Test.unpaired (hx 0)).mul (ih (x := fun i => x i.succ) fun i => hx i.succ)

lemma continuous_coeff_adjoint {X : Type*} [TopologicalSpace X]
    {u : X → Fin k → ℂ} {v : X → Fin l → ℂ} (n : ℕ) (a : ℕ → ℂ)
    (cu : ∀ i, Continuous fun z => u z i) (cv : ∀ i, Continuous fun z => v z i)
    (hu : ∀ z i, u z i ≠ 0) (hv : ∀ z i, v z i ≠ 0) :
    Continuous fun z => coeff n (adjoint a (u z) (v z)) := by
  have ht (m : ℤ) : Continuous (fun z => (∑ i, u z i ^ m) - ∑ i, v z i ^ m) :=
    (continuous_finsetSum _ fun i _ => (cu i).zpow₀ m fun z => Or.inl (hu z i)).sub
      (continuous_finsetSum _ fun i _ => (cv i).zpow₀ m fun z => Or.inl (hv z i))
  simp only [adjoint, coeff_cycleIndex]
  refine continuous_finsetSum _ fun π _ => continuous_const.mul ?_
  induction π.partition.parts using Multiset.induction_on with
  | empty => simp [continuous_const]
  | cons m s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((ht m).mul (ht (-(m : ℤ)))).mul continuous_const).mul ih

lemma diff_coeff_adjoint {u : ℂ → Fin k → ℂ} {v : ℂ → Fin l → ℂ} {z : ℂ}
    (n : ℕ) (a : ℕ → ℂ) (cu : ∀ i, DifferentiableAt ℂ (fun t => u t i) z)
    (cv : ∀ i, DifferentiableAt ℂ (fun t => v t i) z)
    (hu : ∀ i, u z i ≠ 0) (hv : ∀ i, v z i ≠ 0) :
    DifferentiableAt ℂ (fun t => coeff n (adjoint a (u t) (v t))) z := by
  have ht (m : ℤ) : DifferentiableAt ℂ (fun t => (∑ i, u t i ^ m) - ∑ i, v t i ^ m) z :=
    (DifferentiableAt.fun_sum fun i _ => (cu i).zpow (m := m) (Or.inl (hu i))).fun_sub
      (DifferentiableAt.fun_sum fun i _ => (cv i).zpow (m := m) (Or.inl (hv i)))
  simp only [adjoint, coeff_cycleIndex]
  refine DifferentiableAt.fun_sum fun π _ => DifferentiableAt.fun_mul (differentiableAt_const _) ?_
  induction π.partition.parts using Multiset.induction_on with
  | empty => simp
  | cons m s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((ht m).fun_mul (ht (-(m : ℤ)))).fun_mul (differentiableAt_const _)).fun_mul ih

lemma extra_ne {x : Fin d → ℂ} (hx : ∀ i, 2 ≤ ‖x i‖) (i) : x i ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_two.trans_le (hx i)).ne'

lemma extra_apart {x : Fin d → ℂ} (hx : ∀ i, 2 ≤ ‖x i‖) (z : Angles k k) (i j) :
    x i ≠ U z j :=
  (inside_pt one_pos le_rfl (z.1 j)).lt ((by norm_num : (1 : ℝ) < 2).trans_le (hx i)) |>.symm

lemma append_ne {x : Fin d → ℂ} {u : Fin k → ℂ} (hx : ∀ i, x i ≠ 0) (hu : ∀ i, u i ≠ 0) :
    ∀ i, Fin.append x u i ≠ 0 := by
  intro i
  cases i using Fin.addCases <;> simp [hx, hu]

def extraValue (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) (x : Fin d → ℂ) (z : Angles k k) : ℂ :=
  weyl x * value m (withExtras x n a) (U z) (V z)

lemma continuous_extraValue {X : Type*} [TopologicalSpace X] {x : X → Fin d → ℂ}
    {z : X → Angles k k} (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ)
    (cx : ∀ i, Continuous fun w => x w i) (cz : Continuous z) (hx : ∀ w i, 2 ≤ ‖x w i‖) :
    Continuous fun w => extraValue m n a (x w) (z w) := by
  have cu (i) := (continuous_U i).comp cz
  have cv (i) := (continuous_V i).comp cz
  have hw : Continuous fun w => weyl (x w) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      continuous_const.sub ((cx i).div (cx j) fun w => extra_ne (hx w) j)
  have hc : Continuous fun w => ∏ b, exterior 0 (x w b) k (U (z w)) (V (z w)) :=
    continuous_finsetProd _ fun b _ => continuous_finsetProd _ fun j _ =>
      continuous_cross continuous_const (cx b) (cu j) (cv j)
        (fun w => (pt_ne zero_lt_two _).symm) (fun w => extra_apart (hx w) (z w) b j)
  refine hw.mul ((continuous_cauchy (u := fun w => U (z w)) (v := fun w => V (z w))
    cu cv (fun w => U_ne_V (z w))).mul ((continuous_factors m cu cv (fun w => U_ne_V (z w))).mul
      (hc.mul ?_)))
  refine continuous_coeff_adjoint (u := fun w => Fin.append (x w) (V (z w))) (v := fun w => U (z w))
    n a ?_ cu (fun w => append_ne (extra_ne (hx w)) fun _ => pt_ne zero_lt_two _)
      (fun _ _ => pt_ne one_pos _)
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact cx i
  | right i => simp only [Fin.append_right]; exact cv i

lemma diff_extraValue {x : ℂ → Fin d → ℂ} {s : ℂ}
    (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) (z : Angles k k)
    (cx : ∀ i, DifferentiableAt ℂ (fun t => x t i) s) (hx : ∀ i, 2 ≤ ‖x s i‖) :
    DifferentiableAt ℂ (fun t => extraValue m n a (x t) z) s := by
  have hw : DifferentiableAt ℂ (fun t => weyl (x t)) s :=
    DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun j _ =>
      (differentiableAt_const _).fun_sub ((cx i).fun_div (cx j) (extra_ne hx j))
  have hc : DifferentiableAt ℂ (fun t => ∏ b, exterior 0 (x t b) k (U z) (V z)) s :=
    DifferentiableAt.fun_finsetProd fun b _ => DifferentiableAt.fun_finsetProd fun j _ =>
      diff_cross (differentiableAt_const _) (cx b) (differentiableAt_const _)
        (differentiableAt_const _) (pt_ne zero_lt_two _).symm (extra_apart hx z b j)
  refine hw.fun_mul ((differentiableAt_const _).fun_mul
    ((differentiableAt_const _).fun_mul (hc.fun_mul ?_)))
  refine diff_coeff_adjoint (u := fun t => Fin.append (x t) (V z)) (v := fun _ => U z)
    n a ?_ (fun _ => differentiableAt_const _) (append_ne (extra_ne hx) fun _ => pt_ne zero_lt_two _)
      (fun _ => pt_ne one_pos _)
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact cx i
  | right i => simp only [Fin.append_right]; exact differentiableAt_const _

def outerVars (R : ℝ) (w : Fin d → Circle) (i : Fin d) : ℂ := pt R (w i)

lemma outer_bound (hR : 2 ≤ R) (w : Fin d → Circle) (i) : 2 ≤ ‖outerVars R w i‖ :=
  hR.trans_eq (norm_pt (zero_lt_two.trans_le hR) _).symm

lemma continuous_outerValue (hR : 2 ≤ R) (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) :
    Continuous (fun p : (Fin d → Circle) × Angles k k =>
      extraValue m n a (outerVars R p.1) p.2) :=
  continuous_extraValue (X := (Fin d → Circle) × Angles k k)
    (x := fun p => outerVars R p.1) (z := Prod.snd) m n a
    (fun i => (continuous_pt R).comp ((continuous_apply i).comp continuous_fst))
    continuous_snd fun p => outer_bound hR p.1

lemma continuous_extraBlock (hR : 2 ≤ R) (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) :
    Continuous (fun w : Fin d → Circle =>
      weyl (outerVars R w) * block m (withExtras (outerVars R w) n a)) := by
  simp only [block, ← avg_const_mul]
  exact continuous_avg (f := fun (w : Fin d → Circle) z => extraValue m n a (outerVars R w) z)
    (continuous_outerValue hR m n a)

/-- Simultaneously rotate the exterior variables, then deform the common scalar.
Only poles at the negative variables could obstruct this deformation. -/
theorem move_extra (hR : 2 ≤ R) (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) :
    avg (fun w : Fin d → Circle => weyl (outerVars R w) *
      block m (withExtras (outerVars R w) n a)) =
    avg (fun p : (Fin d → Circle) × Angles k k => extraValue m n a (outerVars 2 p.1) p.2) := by
  let f (p : (Fin d → Circle) × Angles k k) (t : ℂ) :=
    extraValue m n a (fun i => t * (p.1 i : ℂ)) p.2
  have hs (r : ℝ) (hr : 2 ≤ r) :
      avg (fun p : (Fin d → Circle) × Angles k k => extraValue m n a (outerVars r p.1) p.2) =
        avg (fun p => ct r (f p)) := by
    let g (p : (Fin d → Circle) × Angles k k) := extraValue m n a (outerVars r p.1) p.2
    let e (c : Circle) : (Fin d → Circle) × Angles k k := (fun _ => c, 1)
    have he (c p) : g (e c * p) = f p (pt r c) := by
      have heq : outerVars r (e c * p).1 = fun i => pt r c * (p.1 i : ℂ) := by
        funext i
        simp [e, outerVars, pt, mul_assoc]
      simp only [g, f, heq, Prod.snd_mul, e, one_mul]
    have hg : Continuous g := continuous_outerValue hr m n a
    have hc : Continuous (Function.uncurry fun c p => g (e c * p)) := by
      have hec : Continuous e := (continuous_pi fun _ => continuous_id).prodMk continuous_const
      have hmul : Continuous (fun p : Circle × ((Fin d → Circle) × Angles k k) =>
          e p.1 * p.2) := (hec.comp continuous_fst).mul continuous_snd
      exact hg.comp hmul
    have hl (c) : avg (fun p => g (e c * p)) = avg g :=
      MeasureTheory.integral_mul_left_eq_self g (e c)
    have h := avg_switch (f := fun c p => g (e c * p)) hc
    simp only [hl, avg_const] at h
    change avg g = _
    rw [h]
    simp only [he, ct]
  have hm (p) : ct R (f p) = ct 2 (f p) := by
    apply ct_move zero_lt_two hR
    intro s hs'
    refine (diff_extraValue (x := fun t i => t * (p.1 i : ℂ)) m n a p.2
      (fun _ => by fun_prop) fun i => ?_).differentiableWithinAt
    simpa [norm_mul] using hs'.1
  have hc := continuous_outerValue (d := d) hR m n a
  rw [hs 2 le_rfl, ← funext hm, ← hs R hR, avg_pair hc]
  simp only [extraValue, block, avg_const_mul]

end Interlaced
