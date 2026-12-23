import Interlaced

/-! The determinant with power columns for unpaired eigenvalues. -/

noncomputable section
namespace Interlaced
open Matrix Finset

variable {d k : ℕ}

def rectMatrix (y : Fin d ⊕ Fin k → ℂ) (v : Fin k → ℂ) :
    Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ :=
  Matrix.of fun i => Sum.elim (fun a : Fin d => y i ^ a.val) (fun j => M (y i) (v j))

private lemma det_first (A : Matrix (Fin (d+1) ⊕ Fin k) (Fin (d+1) ⊕ Fin k) ℂ)
    (h : A (.inl 0) (.inl 0) = 1)
    (hz : ∀ j : Fin d ⊕ Fin k, A (.inl 0) (Sum.map Fin.succ id j) = 0) :
    A.det = (A.submatrix (Sum.map Fin.succ id) (Sum.map Fin.succ id)).det := by
  let e : (Unit ⊕ (Fin d ⊕ Fin k)) ≃ (Fin (d+1) ⊕ Fin k) :=
    { toFun := Sum.elim (fun _ => .inl 0) (Sum.map Fin.succ id)
      invFun := Sum.elim (Fin.cases (.inl ()) (fun i => .inr (.inl i))) (fun j => .inr (.inr j))
      left_inv := by rintro (⟨⟩|⟨i⟩|⟨j⟩) <;> simp
      right_inv := by
        rintro (i|j)
        · cases i using Fin.cases <;> simp
        · rfl }
  have he : A.submatrix e e = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0
      (Matrix.of fun i _ => A (Sum.map Fin.succ id i) (.inl 0))
      (A.submatrix (Sum.map Fin.succ id) (Sum.map Fin.succ id)) := by
    ext i j
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j
    · exact h
    · exact hz j
    · rfl
    · rfl
  rw [← det_submatrix_equiv_self e A, he, det_fromBlocks_zero₁₂, det_one, one_mul]

private lemma vand_cons (a : ℂ) (x : Fin d → ℂ) :
    (vandermonde (Fin.cons a x)).det = (∏ i, (x i - a)) * (vandermonde x).det := by
  rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, prod_map]
  simp only [Fin.prod_Ioi_succ, Fin.coe_succEmb, Fin.cons_succ, Fin.cons_zero]

private lemma rect_cons (a : ℂ) (x : Fin d → ℂ) (u v : Fin k → ℂ)
    (ha : ∀ j, a ≠ v j) (hx : ∀ i j, x i ≠ v j) (hu : ∀ i j, u i ≠ v j) :
    (rectMatrix (Sum.elim (Fin.cons a x) u) v).det =
      (∏ i, (x i - a)) * (∏ i, (u i - a) / (v i - a)) * (rectMatrix (Sum.elim x u) v).det := by
  let y : Fin (d+1) ⊕ Fin k → ℂ := Sum.elim (Fin.cons a x) u
  let A := rectMatrix y v
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℂ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (if i.val+1 = j.val then a else 0)
  let C : Matrix (Fin (d+1)) (Fin k) ℂ := Matrix.of fun i j => if i = 0 then -M a (v j) else 0
  let P := Matrix.fromBlocks B C 0 (1 : Matrix (Fin k) (Fin k) ℂ)
  have hb : B.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [B, h.ne', show i.val+1 ≠ j.val by omega]
  have hp : P.det = 1 := by
    unfold P
    rw [det_fromBlocks_zero₂₁, det_of_isUpperTriangular hb]
    simp [B]
  have h0 (i) : (A * P) i (.inl 0) = 1 := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, P, B, mul_ite, A, rectMatrix]
  have h1 (i) (j : Fin d) :
      (A * P) i (.inl j.succ) = (y i - a) * y i ^ j.val := by
    have he (l : Fin (d+1)) : l.val = j.val ↔ l = j.castSucc := by
      simp [Fin.ext_iff]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, P, B, mul_sub, mul_ite,
      sum_sub_distrib, he, A, rectMatrix, pow_succ]
    ring
  have h2 (i) (j : Fin k) :
      (A * P) i (.inr j) = (y i - a) * ((v j - a)⁻¹ * M (y i) (v j)) := by
    have hi : y i ≠ v j := by
      rcases i with i|i
      · cases i using Fin.cases
        · simpa [y] using ha j
        · simpa [y] using hx _ j
      · exact hu i j
    have hi' := sub_ne_zero.mpr hi.symm
    have ha' := sub_ne_zero.mpr (ha j).symm
    simp [Matrix.mul_apply, Fintype.sum_sum_type, P, C, mul_ite, Matrix.one_apply,
      A, rectMatrix, M]
    field_simp
    ring
  have hz (j : Fin d ⊕ Fin k) : (A * P) (.inl 0) (Sum.map Fin.succ id j) = 0 := by
    cases j <;> simp [h1, h2, y]
  let z := Sum.elim x u
  let t := Sum.elim (fun _ : Fin d => (1 : ℂ)) (fun i => (v i - a)⁻¹)
  have hm : (A * P).submatrix (Sum.map Fin.succ id) (Sum.map Fin.succ id) =
      Matrix.of fun i j => (z i - a) * (t j * rectMatrix z v i j) := by
    ext i j
    cases i <;> cases j <;> simp [h1, h2, y, z, t, rectMatrix]
  change A.det = _
  rw [← mul_one A.det, ← hp, ← det_mul, det_first _ (h0 _) hz, hm]
  erw [det_mul_column (fun i => z i - a) (Matrix.of fun i j => t j * rectMatrix z v i j),
    det_mul_row t (rectMatrix z v)]
  simp only [Fintype.prod_sum_type, z, t, Sum.elim_inl, Sum.elim_inr, prod_const_one,
    prod_div_distrib, prod_inv_distrib]
  rw [div_eq_mul_inv]
  ring

theorem det_rect {x : Fin d → ℂ} {u v : Fin k → ℂ}
    (hx : ∀ i j, x i ≠ v j) (hu : ∀ i j, u i ≠ v j) :
    (rectMatrix (Sum.elim x u) v).det =
      (vandermonde x).det * cauchy u v * ∏ a, ∏ i, (u i - x a) / (v i - x a) := by
  induction d with
  | zero =>
    rw [← det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin k)).symm]
    simp only [det_isEmpty, one_mul, Fintype.prod_empty, mul_one]
    rfl
  | succ d ih =>
    have hs (a : ℂ) (z : Fin d → ℂ) (ha : ∀ j, a ≠ v j) (hz : ∀ i j, z i ≠ v j) :
        (rectMatrix (Sum.elim (Fin.cons a z) u) v).det =
          (vandermonde (Fin.cons a z)).det * cauchy u v *
          ∏ b, ∏ i, (u i - (Fin.cons a z : Fin (d+1) → ℂ) b) /
            (v i - (Fin.cons a z : Fin (d+1) → ℂ) b) := by
      rw [rect_cons a z u v ha hz hu, ih hz, vand_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simpa only [Fin.cons_self_tail] using hs (x 0) (Fin.tail x) (hx 0)
      (fun i j => hx i.succ j)

/-- Ordered product on the unpaired positive eigenvalues. -/
def weyl (x : Fin d → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ univ.filter (i ≠ ·), (1 - x i / x j)

/-- Coupling between unpaired and paired eigenvalues. -/
def link (x : Fin d → ℂ) (u v : Fin k → ℂ) : ℂ :=
  ∏ a, ∏ i, (1 - x a / u i) / (1 - x a / v i)

variable {x : Fin d → ℂ} {u v : Fin k → ℂ}

lemma weyl_det (hx : ∀ i, x i ≠ 0) :
    weyl x = (vandermonde x).det * (vandermonde x⁻¹).det := by
  have h (i j : Fin d) :
      (if i ≠ j then 1 - x i / x j else 1) =
      (if i < j then 1 - x i / x j else 1) * (if j < i then 1 - x i / x j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  simp only [weyl, prod_filter, h, prod_mul_distrib]
  rw [prod_comm (f := fun i j => if j < i then 1 - x i / x j else 1)]
  have he (i : Fin d) : Finset.Ioi i = univ.filter (i < ·) := by ext; simp
  simp only [det_vandermonde, he, prod_filter, Pi.inv_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split
  · field_simp [hx]
  · rfl

lemma weyl_append (x : Fin d → ℂ) (u : Fin k → ℂ) :
    weyl (Fin.append x u) =
      weyl x * weyl u * ∏ a, ∏ i, (1 - x a / u i) * (1 - u i / x a) := by
  have hn (a : Fin d) (i : Fin k) : a.castAdd k ≠ i.natAdd d := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp only [weyl, prod_filter, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    ne_eq, hn, fun a i => (hn a i).symm, not_false_eq_true, ↓reduceIte,
    Fin.castAdd_inj, Fin.natAdd_inj, prod_mul_distrib]
  rw [prod_comm (f := fun i a => 1 - u i / x a)]
  ring

lemma link_exterior (x : Fin d → ℂ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    link x u v = ∏ a, exterior 0 (x a) k v u := by
  refine prod_congr rfl fun a _ => prod_congr rfl fun i _ => ?_
  rw [one_sub_div (hu i), one_sub_div (hv i), div_div_eq_mul_div, div_mul_eq_mul_div, div_div, cross]
  exact congrArg₂ (· / ·) (by ring) (by ring)

lemma det_rect_inv (hx : ∀ a, x a ≠ 0) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hxv : ∀ a j, x a ≠ v j) (huv : ∀ i j, u i ≠ v j) :
    (rectMatrix (Sum.elim x u)⁻¹ v⁻¹).det =
      (vandermonde x⁻¹).det * cauchy v u * link x u v := by
  have h (a i) : ((u i)⁻¹ - (x a)⁻¹) / ((v i)⁻¹ - (x a)⁻¹) =
      (1 - x a / u i) / (1 - x a / v i) := by
    rw [one_sub_div (hu i), one_sub_div (hv i)]
    have ha := sub_ne_zero.mpr (hxv a i).symm
    have hb := sub_ne_zero.mpr (hxv a i)
    field_simp [hx, hu, hv]
    ring
  have hm : cauchy u⁻¹ v⁻¹ = cauchy v u := by
    rw [cauchy, cauchy, ← det_transpose]
    exact congrArg det (Matrix.ext fun i j => M_inv (hu j) (hv i))
  rw [show (Sum.elim x u)⁻¹ = Sum.elim x⁻¹ u⁻¹ by funext i; cases i <;> rfl,
    det_rect (x := x⁻¹) (u := u⁻¹) (v := v⁻¹) (fun a j => inv_injective.ne (hxv a j))
      (fun i j => inv_injective.ne (huv i j)), hm]
  simp only [Pi.inv_apply, h, link]

/-- The two determinants on separated circles reproduce the original measure. -/
theorem rect_pair (hx : ∀ a, x a ≠ 0) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hxv : ∀ a j, x a ≠ v j) (huv : ∀ i j, u i ≠ v j) :
    Berele.delta (Fin.append x u) (-v) =
      (rectMatrix (Sum.elim x u)⁻¹ v⁻¹).det * (rectMatrix (Sum.elim x u) v).det := by
  have he : Berele.delta (Fin.append x u) (-v) =
      weyl (Fin.append x u) * weyl v /
        ((∏ a, ∏ j, (1 - x a / v j) * (1 - v j / x a)) *
         (∏ i, ∏ j, (1 - u i / v j) * (1 - v j / u i))) := by
    simp only [Berele.delta, Pi.neg_apply, neg_div, div_neg, neg_neg, ← sub_eq_add_neg,
      weyl, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have h (a i) : (u i - x a) / (v i - x a) = (1 - u i / x a) / (1 - v i / x a) := by
    rw [one_sub_div (hx a), one_sub_div (hx a), div_div_div_cancel_right₀ (hx a),
      ← neg_sub (x a), ← neg_sub (x a), neg_div_neg_eq]
  rw [he, weyl_append, weyl_det hx, det_rect_inv hx hu hv hxv huv, det_rect hxv huv]
  simp_rw [h]
  have hh := delta_cauchy hu hv huv
  change weyl u * weyl v / _ = _ at hh
  rw [mul_mul_mul_comm _ (link x u v), mul_mul_mul_comm _ (cauchy v u),
    mul_comm (cauchy v u), ← hh]
  simp only [link, prod_mul_distrib, div_eq_mul_inv, mul_inv, prod_inv_distrib]
  ring

end Interlaced
