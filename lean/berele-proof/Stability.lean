import HookSchur

/-! Specialization of the Józefiak–Pragacz numerator at a zero variable. -/

noncomputable section
namespace Berele
open Equiv Finset YoungDiagram
open scoped Classical

variable {k l : ℕ}

theorem vand_snoc (x : Fin k → ℂ) (t : ℂ) :
    vand (Fin.snoc x t) = (∏ i, (x i - t)) * vand x := by
  simp only [vand, prod_filter, Fin.prod_univ_castSucc, Fin.castSucc_lt_last,
    Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, Fin.snoc_last,
    show ∀ i : Fin (k + 1), ¬Fin.last k < i from fun i => not_lt.mpr (Fin.le_last i),
    ↓reduceIte, prod_const_one, mul_one, prod_mul_distrib]
  rw [mul_comm]

private theorem sum_perm_last (f : Perm (Fin (k + 1)) → ℂ)
    (h : ∀ σ, σ (Fin.last k) ≠ Fin.last k → f σ = 0) :
    ∑ σ, f σ = ∑ σ : Perm (Fin k), f (σ.extendDomain (finSuccAboveEquiv (Fin.last k))) := by
  let e := finSuccAboveEquiv (Fin.last k)
  symm
  refine Fintype.sum_of_injective _ (Perm.extendDomainHom_injective e) _ _ ?_ (fun _ => rfl)
  intro σ hσ
  apply h σ
  intro he
  have hf (i : Fin (k + 1)) : σ i ≠ Fin.last k ↔ i ≠ Fin.last k := by
    rw [← he, σ.injective.ne_iff, he]
  refine hσ ⟨e.symm.permCongr (σ.subtypePerm hf), ?_⟩
  apply Equiv.ext
  intro i
  change (e.symm.permCongr (σ.subtypePerm hf)).extendDomain e i = σ i
  by_cases hi : i ≠ Fin.last k
  · rw [Perm.extendDomain_apply_subtype _ e (b := i) hi]
    simp [Equiv.permCongr_apply]
  · rw [Perm.extendDomain_apply_not_subtype _ e (b := i) hi, not_ne_iff.mp hi, he]

/-- Adding zero to the first alphabet contributes the extra Vandermonde factors.
Cells of the last row move into the column exponents of the smaller hook. -/
theorem numerator_zero (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    numerator μ (Fin.snoc x (0 : ℂ)) y = (∏ i, x i) * numerator μ x y := by
  have vanish (σ : Perm (Fin (k + 1))) (hi : weight μ (k + 1) l (σ (Fin.last k)) ≠ 0) :
      mono (Fin.snoc x (0 : ℂ)) (weight μ (k + 1) l ∘ σ) = 0 := by
    apply prod_eq_zero (mem_univ (Fin.last k))
    simp [zero_pow hi]
  by_cases hh : InHook μ k l
  · have hh' : InHook μ (k + 1) l := fun h => hh (μ.up_left_mem (Nat.le_succ _) le_rfl h)
    rw [numerator, numerator, ite_eq_left hh, ite_eq_left hh']
    simp only [Perms, Fintype.sum_prod_type]
    rw [sum_perm_last]
    · rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      let e := finSuccAboveEquiv (Fin.last k)
      have he (i : Fin k) : σ.extendDomain e i.castSucc = (σ i).castSucc := by
        simpa [e, finSuccAboveEquiv_apply] using σ.extendDomain_apply_image e i
      have he' : σ.extendDomain e (Fin.last k) = Fin.last k :=
        σ.extendDomain_apply_not_subtype e (not_not.mpr rfl)
      have hw (i : Fin k) : weight μ (k + 1) l (σ i).castSucc = weight μ k l (σ i) + 1 := by
        unfold weight
        simp only [Fin.val_castSucc]
        omega
      have hw' : weight μ (k + 1) l (Fin.last k) = 0 := by
        have hle : μ.rowLen k ≤ l := not_lt.mp (mt mem_iff_lt_rowLen.mpr hh)
        simp [weight, Nat.sub_eq_zero_of_le hle]
      have hx : mono (Fin.snoc x (0 : ℂ)) (weight μ (k + 1) l ∘ σ.extendDomain e) =
          mono x (weight μ k l ∘ σ) * ∏ i, x i := by
        simp only [mono, Fin.prod_univ_castSucc, Function.comp_apply, he, he',
          Fin.snoc_castSucc, Fin.snoc_last, hw, hw', pow_zero, mul_one, pow_succ, prod_mul_distrib]
      have hy : mono y (weight μ.transpose l (k + 1) ∘ τ) *
          (∏ j, if (k, (τ j).val) ∈ μ then y j else 1) = mono y (weight μ.transpose l k ∘ τ) := by
        rw [mono, mono, ← prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, weight, rowLen_transpose, mem_iff_lt_colLen]
        split
        · rw [← pow_succ]
          congr 1
          omega
        · rw [mul_one]
          congr 1
          omega
      rw [hx, ← hy]
      dsimp only [e] at he he'
      simp only [sign, Perm.sign_extendDomain, Fin.prod_univ_castSucc, he, he',
        Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, zero_add]
      ring
    · intro σ hσ
      have hi := Fin.val_lt_last hσ
      rw [vanish σ (by unfold weight; omega)]
      simp
  · rw [numerator, numerator, ite_eq_right hh, mul_zero]
    split
    · have hm : l < μ.rowLen k := mem_iff_lt_rowLen.mp (not_not.mp hh)
      refine sum_eq_zero fun p _ => ?_
      have hi := μ.rowLen_anti _ _ (Fin.le_last (p.1 (Fin.last k)))
      rw [Fin.val_last] at hi
      rw [vanish p.1 (by unfold weight; omega), zero_mul, zero_mul, mul_zero]
    · rfl

end Berele
