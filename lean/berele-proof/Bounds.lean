import HookSchur

/-! Degree bounds for interpolation in the Józefiak–Pragacz identity. -/

noncomputable section
namespace Berele
open YoungDiagram Finset Polynomial
open scoped Classical

variable {n k l : ℕ}

theorem height_le (p : Nat.Partition n) : (ofPartition p).transpose.rowLen 0 ≤ n := by
  rw [rowLen_eq_card]
  refine le_trans (b := (ofPartition p).transpose.card) ?_ (by simp [card_ofPartition])
  exact card_le_card (filter_subset _ _)

theorem hs_snoc_poly (χ : Characters n) (p : Nat.Partition n)
    (x : Fin k → ℂ) (y : Fin l → ℂ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ t : ℂ, P.eval t = HS χ p x (Fin.snoc y t) := by
  let f (r : ℕ) : Polynomial ℂ :=
    C ((∑ i, x i ^ r) - ∑ j, (-y j) ^ r) - (-X) ^ r
  refine ⟨∑ π, C ((n.factorial : ℂ)⁻¹ * χ p π) * (π.partition.parts.map f).prod,
    natDegree_sum_le_of_forall_le _ _ (fun π _ => ?_), fun t => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)
    have hd (s : Multiset ℕ) : ((s.map f).map natDegree).sum ≤ s.sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact Nat.add_le_add ((natDegree_sub_le _ _).trans (by
          simp only [natDegree_C, natDegree_pow, natDegree_neg, natDegree_X, mul_one, zero_le,
            max_eq_right, le_refl])) ih
    simpa only [Nat.Partition.parts_sum, Fintype.card_fin] using hd π.partition.parts
  · simp [HS, powers, eval_finsetSum, eval_multiset_prod, Multiset.map_map,
      f, Fin.sum_univ_castSucc, sub_sub]

private theorem row_bound (μ : YoungDiagram) (i : ℕ) (q : Equiv.Perm (Fin l)) (d : ℕ) :
    (∑ j, if (i, (q j).val) ∈ μ then d else 0) ≤ μ.rowLen i * d := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← Nat.card_Iio (μ.rowLen i)]
  exact card_le_card_of_injOn (fun j => (q j).val)
    (fun _ h => mem_Iio.mpr (mem_iff_lt_rowLen.mp (mem_filter.mp h).2))
    (Fin.val_injective.comp q.injective).injOn

/-- Count each cell touching a varying coordinate once for that coordinate.
A zero cell factor eliminates the entire summand. -/
private theorem numerator_poly (μ : YoungDiagram) (x : Fin k → Polynomial ℂ)
    (y : Fin l → Polynomial ℂ)
    (hd : ∀ p : Perms k l, (∀ i j, ((p.1 i).val, (p.2 j).val) ∈ μ → x i + y j ≠ 0) →
      (∑ i, (weight μ k l (p.1 i) + μ.rowLen (p.1 i)) * (x i).natDegree) +
      (∑ j, (weight μ.transpose l k (p.2 j) + μ.transpose.rowLen (p.2 j)) * (y j).natDegree)
        ≤ n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ t, P.eval t = numerator μ (eval t ∘ x) (eval t ∘ y) := by
  by_cases h : InHook μ k l
  · refine ⟨∑ p : Perms k l, C (sign p) * ((∏ i, x i ^ weight μ k l (p.1 i)) *
        (∏ j, y j ^ weight μ.transpose l k (p.2 j)) *
        ∏ i, ∏ j, if ((p.1 i).val, (p.2 j).val) ∈ μ then x i + y j else 1),
        natDegree_sum_le_of_forall_le _ _ (fun p _ => ?_), fun t => ?_⟩
    · by_cases hn : ∀ i j, ((p.1 i).val, (p.2 j).val) ∈ μ → x i + y j ≠ 0
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have hc := hd p hn
        simp only [add_mul, sum_add_distrib] at hc
        rw [add_add_add_comm] at hc
        refine le_trans (Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_prod_le _ _) (natDegree_prod_le _ _)))
          ((natDegree_prod_le _ _).trans (sum_le_sum fun _ _ => natDegree_prod_le _ _))) ?_
        simp only [natDegree_pow]
        refine le_trans (Nat.add_le_add_left ?_ _) hc
        refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
          show _ ≤ (if ((p.1 i).val, (p.2 j).val) ∈ μ then (x i).natDegree else 0) +
            (if ((p.1 i).val, (p.2 j).val) ∈ μ then (y j).natDegree else 0) from ?_) ?_
        · split
          · exact (natDegree_add_le _ _).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
          · simp
        · simp only [sum_add_distrib]
          refine Nat.add_le_add (sum_le_sum fun i _ => row_bound μ _ p.2 _) ?_
          rw [sum_comm]
          exact sum_le_sum fun j _ => by
            simpa only [mem_transpose, Prod.swap_prod_mk] using
              row_bound μ.transpose (p.2 j) p.1 (y j).natDegree
      · push Not at hn
        obtain ⟨i, j, hm, hz⟩ := hn
        suffices ht : (∏ s, ∏ t, if ((p.1 s).val, (p.2 t).val) ∈ μ then x s + y t else 1) = 0 by
          simp [ht]
        exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by rw [ite_eq_left hm, hz]))
    · simp [numerator, h, mono, eval_finsetSum, eval_prod, apply_ite (eval t)]
  · exact ⟨0, by simp, fun t => by simp [numerator, h]⟩

private theorem eval_snoc {m : ℕ} (x : Fin m → ℂ) (P : Polynomial ℂ) (t : ℂ) :
    eval t ∘ Fin.snoc (C ∘ x) P = Fin.snoc x (P.eval t) := by
  rw [Fin.comp_snoc, ← Function.comp_assoc]
  simp [Function.comp_def]

theorem numerator_snoc_poly (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ)
    (hμ : μ.transpose.rowLen 0 ≤ k) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + l ∧
      ∀ t : ℂ, P.eval t = numerator μ x (Fin.snoc y t) := by
  have h := numerator_poly (n := k + l) μ (C ∘ x) (Fin.snoc (C ∘ y) X)
  have he (t : ℂ) : eval t ∘ C ∘ x = x := by simp [Function.comp_def]
  simp only [eval_snoc, eval_X, he] at h
  apply h
  intro p _
  simp only [Function.comp_apply, natDegree_C, mul_zero, sum_const_zero, zero_add]
  rw [Fin.sum_univ_castSucc]
  have := (μ.transpose.rowLen_anti 0 (p.2 (Fin.last l)) (Nat.zero_le _)).trans hμ
  simp only [Fin.snoc_castSucc, Function.comp_apply, natDegree_C, mul_zero, sum_const_zero,
    zero_add, Fin.snoc_last, natDegree_X, mul_one, weight]
  omega

theorem numerator_pair_poly (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + l ∧
      ∀ t : ℂ, P.eval t = numerator μ (Fin.snoc x t) (Fin.snoc y (-t)) := by
  have h := numerator_poly (n := k + l) μ (Fin.snoc (C ∘ x) X) (Fin.snoc (C ∘ y) (-X))
  simp only [eval_snoc, eval_X, eval_neg] at h
  apply h
  intro p hn
  have hm : ((p.1 (Fin.last k)).val, (p.2 (Fin.last l)).val) ∉ μ :=
    fun hmem => hn _ _ hmem (by simp)
  have hr := not_lt.mp (mt mem_iff_lt_rowLen.mpr hm)
  have hc := not_lt.mp (mt mem_iff_lt_colLen.mpr hm)
  rw [← rowLen_transpose] at hc
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Function.comp_apply, natDegree_C, mul_zero,
    sum_const_zero, zero_add, Fin.snoc_last, natDegree_X, natDegree_neg, mul_one, weight]
  omega

end Berele
