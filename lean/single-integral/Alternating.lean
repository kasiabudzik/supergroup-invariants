import Unpaired

/-! Antisymmetrization on the common positive circle. -/

noncomputable section
namespace Interlaced
open Berele Finset Matrix PowerSeries

variable {d k : ℕ}

abbrev SplitAngles (d k : ℕ) := (Fin d → Circle) × Angles k k

private def positiveVars (p : SplitAngles d k) : Fin d ⊕ Fin k → ℂ :=
  Sum.elim (outerVars 2 p.1) (V p.2)

private def shuffle (σ : Equiv.Perm (Fin d ⊕ Fin k)) (p : SplitAngles d k) : SplitAngles d k :=
  (fun i => Sum.elim p.1 p.2.2 (σ (.inl i)), p.2.1, fun j => Sum.elim p.1 p.2.2 (σ (.inr j)))

private lemma continuous_shuffle (σ : Equiv.Perm (Fin d ⊕ Fin k)) :
    Continuous (shuffle σ) := by
  have h (i : Fin d ⊕ Fin k) : Continuous fun p : SplitAngles d k => Sum.elim p.1 p.2.2 i := by
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  exact (continuous_pi fun _ => h _).prodMk
    ((continuous_fst.comp continuous_snd).prodMk (continuous_pi fun _ => h _))

private lemma avg_shuffle (σ : Equiv.Perm (Fin d ⊕ Fin k)) {f : SplitAngles d k → ℂ}
    (hf : Continuous f) : avg (fun p => f (shuffle σ p)) = avg f := by
  apply avg_map (shuffle σ) (continuous_shuffle σ) _ _ hf
  · intro p
    refine ⟨shuffle σ.symm p, ?_⟩
    have he (i : Fin d ⊕ Fin k) : Sum.elim (shuffle σ.symm p).1 (shuffle σ.symm p).2.2 i =
        Sum.elim p.1 p.2.2 (σ.symm i) := by cases i <;> rfl
    apply Prod.ext
    · funext i
      exact (he (σ (.inl i))).trans (by simp)
    · refine Prod.ext rfl ?_
      funext i
      exact (he (σ (.inr i))).trans (by simp)
  · intro p q
    have he (i : Fin d ⊕ Fin k) : Sum.elim (p*q).1 (p*q).2.2 i =
        Sum.elim p.1 p.2.2 i * Sum.elim q.1 q.2.2 i := by cases i <;> rfl
    exact Prod.ext (funext fun i => he (σ (.inl i))) (Prod.ext rfl (funext fun i => he (σ (.inr i))))

private lemma positiveVars_shuffle (σ : Equiv.Perm (Fin d ⊕ Fin k)) (p : SplitAngles d k) :
    positiveVars (shuffle σ p) = positiveVars p ∘ σ := by
  have h (i) : pt 2 (Sum.elim p.1 p.2.2 i) = positiveVars p i := by cases i <;> rfl
  funext i
  cases i with
  | inl i => exact h (σ (.inl i))
  | inr i => exact h (σ (.inr i))

private lemma adjoint_perm (a : ℕ → ℂ) (y : Fin d ⊕ Fin k → ℂ) (v : Fin k → ℂ)
    (σ : Equiv.Perm (Fin d ⊕ Fin k)) :
    adjoint a (Fin.append (fun i => y (σ (.inl i))) (fun j => y (σ (.inr j)))) v =
      adjoint a (Fin.append (fun i => y (.inl i)) (fun j => y (.inr j))) v := by
  have h (m : ℤ) := Equiv.sum_comp σ (fun i => y i ^ m)
  simp only [Fintype.sum_sum_type] at h
  unfold adjoint
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, h]

/-- One monomial in the expansion of the determinant with positive powers. -/
private def basic (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) (p : SplitAngles d k) : ℂ :=
  (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det *
    ((∏ b : Fin d, outerVars 2 p.1 b ^ b.val) * factors m (U p.2) (V p.2)) *
    coeff n (adjoint a (Fin.append (outerVars 2 p.1) (V p.2)) (U p.2))

private lemma basic_shuffle (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) (p : SplitAngles d k)
    (σ : Equiv.Perm (Fin d ⊕ Fin k)) :
    basic m n a (shuffle σ p) =
      (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det *
      ((↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ((∏ b : Fin d, positiveVars p (σ (.inl b)) ^ b.val) *
        factors m (U p.2) (fun i => positiveVars p (σ (.inr i))))) *
      coeff n (adjoint a (Fin.append (outerVars 2 p.1) (V p.2)) (U p.2)) := by
  have hx : outerVars 2 (shuffle σ p).1 = fun i => positiveVars p (σ (.inl i)) :=
    funext fun i => congrFun (positiveVars_shuffle σ p) (.inl i)
  have hu : V (shuffle σ p).2 = fun i => positiveVars p (σ (.inr i)) :=
    funext fun i => congrFun (positiveVars_shuffle σ p) (.inr i)
  have hv : U (shuffle σ p).2 = U p.2 := rfl
  have hd : (rectMatrix (positiveVars p ∘ σ)⁻¹ (U p.2)⁻¹).det =
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det :=
    det_permute σ (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹)
  rw [basic, positiveVars_shuffle, hv, hd, hx, hu, adjoint_perm]
  rw [mul_assoc _ _ (_ * _), mul_left_comm]
  rfl

private lemma continuous_basic (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) :
    Continuous (basic (d := d) m n a) := by
  have cx (i : Fin d) : Continuous fun p : SplitAngles d k => outerVars 2 p.1 i :=
    (continuous_pt 2).comp ((continuous_apply i).comp continuous_fst)
  have cu (i) : Continuous fun p : SplitAngles d k => U p.2 i :=
    (continuous_U i).comp continuous_snd
  have cv (i) : Continuous fun p : SplitAngles d k => V p.2 i :=
    (continuous_V i).comp continuous_snd
  have cy (i) : Continuous fun p : SplitAngles d k => (positiveVars p i)⁻¹ := by
    cases i with
    | inl j => exact (cx j).inv₀ (fun _ => pt_ne zero_lt_two _)
    | inr j => exact (cv j).inv₀ (fun _ => pt_ne zero_lt_two _)
  have hc : Continuous fun p : SplitAngles d k => (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det := by
    simp only [det_apply', rectMatrix, of_apply, Pi.inv_apply]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
    cases j with
    | inl j => exact (cy _).pow _
    | inr j =>
      refine continuous_M (cy _) ((cu j).inv₀ (fun _ => pt_ne one_pos _)) fun p =>
        inv_injective.ne ?_
      cases σ (.inr j) with
      | inl i => exact extra_apart (outer_bound le_rfl p.1) p.2 i j
      | inr i => exact (U_ne_V p.2 j i).symm
  have hf := continuous_factors (u := fun p : SplitAngles d k => U p.2)
    (v := fun p => V p.2) m cu cv (fun p => U_ne_V p.2)
  refine (hc.mul ((continuous_finsetProd _ fun i _ => (cx i).pow i.val).mul hf)).mul ?_
  refine continuous_coeff_adjoint (X := SplitAngles d k) (u := fun p => Fin.append (outerVars 2 p.1) (V p.2))
    (v := fun p => U p.2) n a ?_ cu (fun p => append_ne (x := outerVars 2 p.1) (u := V p.2) (fun _ => pt_ne zero_lt_two _)
      (fun _ => pt_ne zero_lt_two _)) (fun _ _ => pt_ne one_pos _)
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact cx i
  | right i => simp only [Fin.append_right]; exact cv i

private lemma avg_basic_sum {ι : Type} [Fintype ι] (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ)
    (σ : ι → Equiv.Perm (Fin d ⊕ Fin k)) :
    avg (fun p => ∑ i, basic m n a (shuffle (σ i) p)) =
      (Fintype.card ι : ℂ) * avg (basic (d := d) m n a) := by
  have hc := continuous_basic (d := d) m n a
  rw [avg_sum _ (f := fun i p => basic m n a (shuffle (σ i) p)) (fun i _ => hc.comp (continuous_shuffle (σ i)))]
  simp only [fun i => avg_shuffle (σ i) hc, sum_const, card_univ, nsmul_eq_mul]

private lemma extra_average (m : Fin k → Bool) (n : ℕ) (a : ℕ → ℂ) :
    avg (fun p : SplitAngles d k => extraValue m n a (outerVars 2 p.1) p.2) =
      (d.factorial : ℂ) * avg (basic (d := d) m n a) := by
  let σ (τ : Equiv.Perm (Fin d)) := τ.sumCongr (1 : Equiv.Perm (Fin k))
  have he (p : SplitAngles d k) :
      extraValue m n a (outerVars 2 p.1) p.2 = ∑ τ, basic m n a (shuffle (σ τ) p) := by
    let x := outerVars 2 p.1
    have hx : ∀ i, x i ≠ 0 := fun _ => pt_ne zero_lt_two _
    have hu : ∀ i, V p.2 i ≠ 0 := fun _ => pt_ne zero_lt_two _
    have hv : ∀ i, U p.2 i ≠ 0 := fun _ => pt_ne one_pos _
    have h (τ) : basic m n a (shuffle (σ τ) p) =
        (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det *
        (((↑(↑(Equiv.Perm.sign τ) : ℤ) : ℂ) * ∏ b, x (τ b) ^ b.val) * factors m (U p.2) (V p.2)) *
        coeff n (adjoint a (Fin.append x (V p.2)) (U p.2)) := by
      rw [basic_shuffle, show Equiv.Perm.sign (σ τ) = Equiv.Perm.sign τ by simp [σ], mul_assoc
        (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℂ)]
      rfl
    simp only [h, ← sum_mul, ← mul_sum]
    have hd := det_rect_inv hx hu hv (extra_apart (outer_bound le_rfl p.1) p.2)
      (fun i j => (U_ne_V p.2 j i).symm)
    rw [link_exterior x hu hv] at hd
    change (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det = _ at hd
    rw [hd]
    change weyl x * value m (withExtras x n a) (U p.2) (V p.2) = _
    rw [weyl_det hx]
    simp only [value, withExtras, det_apply' (vandermonde x), vandermonde_apply]
    ring
  rw [funext he, avg_basic_sum, Fintype.card_perm, Fintype.card_fin]

/-- Swapping the two positive variables with weight one exchanges two rows
of the inverse-power determinant and negates the integrand. -/
theorem omitted_zero {R : ℝ} (hd : 0 < d) (hR : 2 ≤ R) (k n : ℕ) (a : ℕ → ℂ) :
    avg (fun w : Fin d → Circle => weyl (outerVars R w) *
      omitted (withExtras (outerVars R w) n a) k) = 0 := by
  let b : Fin d := ⟨0, hd⟩
  let σ : Equiv.Perm (Fin d ⊕ Fin (k+1)) := Equiv.swap (.inl b) (.inr 0)
  have hs : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by simp)
  have he (p : SplitAngles d (k+1)) :
      basic (marked k) n a (shuffle σ p) = (-1 : ℂ) * basic (marked k) n a p := by
    have hx (i : Fin d) : positiveVars p (σ (.inl i)) ^ i.val = outerVars 2 p.1 i ^ i.val := by
      by_cases h : i = b
      · subst i; simp [b]
      · rw [show σ (.inl i) = .inl i from Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)]
        rfl
    have hf : factors (marked k) (U p.2) (fun i => positiveVars p (σ (.inr i))) =
        factors (marked k) (U p.2) (V p.2) := by
      refine prod_congr rfl fun i _ => ?_
      cases i using Fin.cases with
      | zero => simp [marked]
      | succ i =>
        dsimp only
        rw [show σ (.inr i.succ) = .inr i.succ from
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        rfl
    rw [basic_shuffle, hs, hf, basic]
    simp only [hx, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  have h := avg_shuffle σ (continuous_basic (marked k) n a)
  rw [funext he, avg_const_mul] at h
  have hz : avg (basic (d := d) (marked k) n a) = 0 := by
    linear_combination -(1/2 : ℂ) * h
  unfold omitted
  rw [move_extra hR, extra_average, hz, mul_zero]

private lemma full_sum (n : ℕ) (a : ℕ → ℂ) (p : SplitAngles d k) :
    Berele.delta (Fin.append (outerVars 2 p.1) (V p.2)) (-U p.2) *
      coeff n (adjoint a (Fin.append (outerVars 2 p.1) (V p.2)) (U p.2)) =
    ∑ σ : Equiv.Perm (Fin d ⊕ Fin k), basic (unmarked k) n a (shuffle σ p) := by
  rw [rect_pair (x := outerVars 2 p.1) (u := V p.2) (v := U p.2)
    (fun _ => pt_ne zero_lt_two _) (fun _ => pt_ne zero_lt_two _)
    (fun _ => pt_ne one_pos _) (extra_apart (outer_bound le_rfl p.1) p.2)
    (fun i j => (U_ne_V p.2 j i).symm)]
  change (rectMatrix (positiveVars p)⁻¹ (U p.2)⁻¹).det *
    (rectMatrix (positiveVars p) (U p.2)).det * _ = _
  rw [det_apply' (rectMatrix (positiveVars p) (U p.2)), mul_sum, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [basic_shuffle, Fintype.prod_sum_type]
  simp only [rectMatrix, of_apply, Sum.elim_inl, Sum.elim_inr, factors, unmarked,
    Bool.false_eq_true, ↓reduceIte]

private lemma separated_average (d k n : ℕ) (a : ℕ → ℂ) :
    separated (d+k) k n a = avg (basic (d := d) (unmarked k) n a) / k.factorial := by
  let q (z : Angles k (d+k)) : SplitAngles d k :=
    (fun i => z.2 (i.castAdd k), z.1, fun i => z.2 (i.natAdd d))
  have hq : Continuous q := by unfold q; fun_prop
  have hs : Function.Surjective q := by
    rintro ⟨x,v,u⟩
    exact ⟨(v, Fin.append x u), by simp [q]⟩
  have hm (z w) : q (z*w) = q z * q w := rfl
  let f (p : SplitAngles d k) := ∑ σ : Equiv.Perm (Fin d ⊕ Fin k),
    basic (unmarked k) n a (shuffle σ p)
  have hc : Continuous f := continuous_finsetSum _ fun σ _ =>
    (continuous_basic _ _ _).comp (continuous_shuffle σ)
  have he (z : Angles k (d+k)) :
      Berele.delta (fun i => pt 2 (z.2 i)) (-(fun i => pt 1 (z.1 i))) *
      coeff n (adjoint a (fun i => pt 2 (z.2 i)) (fun i => pt 1 (z.1 i))) = f (q z) := by
    have h : Fin.append (outerVars 2 (q z).1) (V (q z).2) = fun i => pt 2 (z.2 i) :=
      Fin.append_castAdd_natAdd (f := fun i => pt 2 (z.2 i))
    have ht := full_sum n a (q z)
    rw [h] at ht
    exact ht
  rw [separated, funext he, avg_map q hq hs hm hc]
  unfold f
  rw [avg_basic_sum (unmarked k) n a (fun σ : Equiv.Perm (Fin d ⊕ Fin k) => σ),
    Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    mul_div_mul_left _ _ (by positivity)]

theorem ordinary_extra {R : ℝ} (hR : 2 ≤ R) (d k n : ℕ) (a : ℕ → ℂ) :
    avg (fun w : Fin d → Circle => weyl (outerVars R w) *
      ordinary (withExtras (outerVars R w) n a) k) =
        (d.factorial : ℂ) * (k.factorial * separated (d+k) k n a) := by
  unfold ordinary
  rw [move_extra hR, extra_average, separated_average,
    mul_div_cancel₀ _ (by positivity : (k.factorial : ℂ) ≠ 0)]

end Interlaced
