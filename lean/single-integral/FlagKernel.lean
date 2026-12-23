import Delta

/-! The Cauchy determinant, its paired factorization, and its first-row expansion. -/

noncomputable section
namespace Interlaced
open Finset Matrix
open scoped Matrix

variable {k : ℕ}

/-- The second kernel is obtained by interchanging the arguments. -/
def M (s t : ℂ) : ℂ := t / (t-s)

def cross (s t x y : ℂ) : ℂ := (s-x)*(t-y) / ((s-y)*(t-x))

def cauchy (u v : Fin k → ℂ) : ℂ := (Matrix.of fun i j => M (u i) (v j)).det

lemma cross_comm (s t x y : ℂ) : cross s t x y = cross x y s t := by
  unfold cross
  exact congrArg₂ (· / ·) (by ring) (by ring)

lemma cross_flip (s t x y : ℂ) : cross s t x y = cross t s y x := by
  unfold cross
  rw [mul_comm (s-x), mul_comm (s-y)]

lemma cauchy_swap (u v : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
    cauchy (u ∘ σ) v = (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * cauchy u v :=
  Matrix.det_permute σ (Matrix.of fun i j => M (u i) (v j))

lemma cauchy_perm (u v : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
    cauchy (u ∘ σ) (v ∘ σ) = cauchy u v :=
  Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => M (u i) (v j))

/-- Pivot on the upper-left entry, clearing the rest of its row. -/
private theorem pivot (A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (ha : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin k =>
      A i.succ j.succ - A i.succ 0 * (A 0 j.succ / A 0 0)).det := by
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then -(A 0 j / A 0 0) else 0
  have hb : B.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hij).ne'
    simp [B, hij.ne', hi]
  have hd : B.det = 1 := by rw [Matrix.det_of_isUpperTriangular hb]; simp [B]
  have h1 (i) : (A * B) i 0 = A i 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [B]
  have h2 (i) (j : Fin k) :
      (A * B) i j.succ = A i j.succ - A i 0 * (A 0 j.succ / A 0 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [B, mul_ite, sub_eq_add_neg, add_comm, Ne.symm (Fin.succ_ne_zero j)]
  have h3 (j : Fin k) : (A * B) 0 j.succ = 0 := by rw [h2, mul_div_cancel₀ _ ha, sub_self]
  rw [← mul_one A.det, ← hd, ← det_mul, det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h1, h3, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  exact congrArg (A 0 0 * ·) (congrArg Matrix.det (Matrix.ext fun i j => h2 i.succ j))

theorem cauchy_cons (s t : ℂ) (u v : Fin k → ℂ) (ht : t ≠ 0) (hst : s ≠ t)
    (hu : ∀ i, u i ≠ t) (hv : ∀ i, v i ≠ s) (huv : ∀ i j, u i ≠ v j) :
    cauchy (Fin.cons s u) (Fin.cons t v) =
      M s t * cauchy u v * ∏ i, cross s t (u i) (v i) := by
  let A := Matrix.of fun i j => M ((Fin.cons s u : Fin (k+1) → ℂ) i)
    ((Fin.cons t v : Fin (k+1) → ℂ) j)
  have ha : A 0 0 ≠ 0 := by simpa [A, M] using div_ne_zero ht (sub_ne_zero.mpr hst.symm)
  have he (i j : Fin k) :
      A i.succ j.succ - A i.succ 0 * (A 0 j.succ / A 0 0) =
        ((s-u i)/(t-u i)) * (((t-v j)/(s-v j)) * M (u i) (v j)) := by
    simp only [A, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, M]
    have h1 := sub_ne_zero.mpr (hu i).symm
    have h2 := sub_ne_zero.mpr (hv j)
    have h3 := sub_ne_zero.mpr (hv j).symm
    have h4 := sub_ne_zero.mpr (huv i j).symm
    have h5 := sub_ne_zero.mpr hst.symm
    field_simp
    ring
  change A.det = _
  rw [pivot A ha]
  simp_rw [he]
  erw [det_mul_column (fun i => (s-u i)/(t-u i))
    (Matrix.of fun i j => ((t-v j)/(s-v j)) * M (u i) (v j)),
    det_mul_row (fun j => (t-v j)/(s-v j)) (Matrix.of fun i j => M (u i) (v j))]
  have hc (i) : cross s t (u i) (v i) = ((s-u i)/(t-u i))*((t-v i)/(s-v i)) := by
    rw [div_mul_div_comm, mul_comm (t-u i), cross]
  simp only [hc, prod_mul_distrib, A, Matrix.of_apply, Fin.cons_zero, cauchy]
  ring

private lemma first_row (A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      ∑ j : Fin k, A 0 j.succ *
        (A.submatrix Fin.succ ((Equiv.swap 0 j.succ) ∘ Fin.succ)).det := by
  let B (j : Fin (k+1)) := Matrix.of fun i l => if i = 0 ∧ l ≠ j then 0 else A i l
  have h : A.det = ∑ j, (B j).det := by
    rw [det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [det_succ_row_zero, sum_eq_single_of_mem j (mem_univ _)]
    · have hb : (B j).submatrix Fin.succ j.succAbove = A.submatrix Fin.succ j.succAbove := by
        ext; simp [B]
      simp [hb, B]
    · intro l _ hl
      simp [B, hl]
  have g (j : Fin (k+1)) (σ : Equiv.Perm (Fin (k+1))) (hσ : σ 0 = j) :
      ((B j).submatrix id σ).det = A 0 j * (A.submatrix Fin.succ (σ ∘ Fin.succ)).det := by
    subst j
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    have he : ((B (σ 0)).submatrix id σ).submatrix Fin.succ Fin.succ =
        A.submatrix Fin.succ (σ ∘ Fin.succ) := by ext; simp [B]
    simp only [Fin.succAbove_zero, he]
    simp [B]
  rw [h, Fin.sum_univ_succ, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · simpa using g 0 1 rfl
  · refine sum_congr rfl fun j _ => ?_
    have he := g j.succ (Equiv.swap 0 j.succ) (by simp)
    rw [Matrix.det_permute', Equiv.Perm.sign_swap (Fin.succ_ne_zero j).symm] at he
    simpa using congrArg Neg.neg he

theorem cauchy_row (s t : ℂ) (u v : Fin k → ℂ) :
    cauchy (Fin.cons s u) (Fin.cons t v) =
      M s t * cauchy u v - ∑ j, M s (v j) * cauchy u (Function.update v j t) := by
  let A := Matrix.of fun i j => M ((Fin.cons s u : Fin (k+1) → ℂ) i)
    ((Fin.cons t v : Fin (k+1) → ℂ) j)
  change A.det = _
  rw [first_row]
  apply congrArg₂ (· - ·)
  · simp [A, cauchy, Matrix.submatrix]
  refine sum_congr rfl fun j _ => ?_
  have he : A.submatrix Fin.succ ((Equiv.swap 0 j.succ) ∘ Fin.succ) =
      Matrix.of fun a b => M (u a) (Function.update v j t b) := by
    ext a b
    by_cases hb : b = j
    · simp [A, hb]
    · simp [A, hb, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b)
        (show b.succ ≠ j.succ by simpa)]
  rw [he]
  simp [A, cauchy]

end Interlaced
