import HookSchur

/-! Extension from distinct nonzero coordinates and alternation in each alphabet. -/

noncomputable section
namespace Berele
open Filter Topology Finset Equiv YoungDiagram
open scoped Classical

variable {k l n : ℕ}

/-- Perturb the coordinates along a line of distinct nonzero slopes. -/
theorem eq_of_regular {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, Function.Injective z → (∀ i, z i ≠ 0) → f z = g z) (x : ι → ℂ) : f x = g x := by
  let a (i : ι) : ℂ := ((Fintype.equivFin ι i).val : ℂ) + 1
  have ha : Function.Injective a := fun i j e => (Fintype.equivFin ι).injective
    (Fin.val_injective (Nat.cast_injective (add_right_cancel e)))
  have hn (i) : a i ≠ 0 := by
    rw [show a i = (((Fintype.equivFin ι i).val + 1 : ℕ) : ℂ) by simp [a]]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let z (t : ℂ) (i : ι) := x i + a i * t
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ)
      (hc.tendsto 0)
  have line (b c : ℂ) (hc : c ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), b + c * t ≠ 0 := by
    by_cases hb : b = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      simpa [hb] using mul_ne_zero hc (show t ≠ 0 from ht)
    exact ((show Continuous (fun t : ℂ => b + c * t) by fun_prop).continuousAt.eventually_ne
      (x := 0) (by simpa using hb)).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, i ≠ j → z t i ≠ z t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · simp [e]
    filter_upwards [line (x i - x j) (a i - a j) (sub_ne_zero.mpr (ha.ne e))] with t ht
    intro _ he
    apply ht
    unfold z at he
    linear_combination he
  apply tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto x).comp hz) ((hg.tendsto x).comp hz)
  filter_upwards [hi, eventually_all.mpr (fun i => line (x i) (a i) (hn i))] with t ht he
  exact h _ (fun i j hij => by_contra fun hne => ht i j hne hij) he

theorem continuous_vand : Continuous (vand (k := k)) := by
  unfold vand
  fun_prop

theorem continuous_numerator (μ : YoungDiagram) :
    Continuous (fun z : (Fin k → ℂ) × (Fin l → ℂ) => numerator μ z.1 z.2) := by
  unfold numerator
  split
  · refine continuous_finsetSum _ fun p _ =>
      continuous_const.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_)
    · unfold mono; fun_prop
    · unfold mono; fun_prop
    · refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      split <;> fun_prop
  · exact continuous_const

theorem continuous_HS (χ : Characters n) (p : Nat.Partition n) :
    Continuous (fun z : (Fin k → ℂ) × (Fin l → ℂ) => HS χ p z.1 z.2) := by
  unfold HS
  refine continuous_finsetSum _ fun π _ => continuous_const.mul ?_
  unfold powers
  exact continuous_multiset_prod _ fun r _ => by fun_prop

theorem numerator_perm (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ)
    (σ : Perm (Fin k)) :
    numerator μ (x ∘ σ) y = (σ.sign : ℤ) * numerator μ x y := by
  unfold numerator
  split
  · rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulRight σ) (Equiv.refl _)) _ _ fun p => ?_
    rw [show (Equiv.prodCongr (Equiv.mulRight σ) (Equiv.refl (Perm (Fin l)))) p =
        (p.1 * σ, p.2) from rfl]
    simp only [Perm.mul_apply,
      Function.comp_apply, sign, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have hm : mono (x ∘ σ) (weight μ k l ∘ ⇑(p.1 * σ)) = mono x (weight μ k l ∘ p.1) :=
      Equiv.prod_comp σ (fun i => x i ^ weight μ k l (p.1 i))
    erw [hm, Equiv.prod_comp σ (fun i => ∏ j, if ((p.1 i).val, (p.2 j).val) ∈ μ then x i + y j else 1)]
    ring
  · simp

theorem numerator_repeat (μ : YoungDiagram) {x : Fin k → ℂ} (y : Fin l → ℂ)
    {i j : Fin k} (h : i ≠ j) (he : x i = x j) : numerator μ x y = 0 := by
  have hs := numerator_perm μ x y (swap i j)
  rw [show x ∘ swap i j = x from funext fun r => by
    simp only [Function.comp_apply, swap_apply_def]; split_ifs <;> grind,
    Perm.sign_swap h] at hs
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hs
  linear_combination hs / 2

theorem vand_perm (x : Fin k → ℂ) (σ : Perm (Fin k)) :
    vand (x ∘ σ) = (σ.sign : ℤ) * vand x := by
  have hd (v : Fin k → ℂ) : vand v = (Matrix.projVandermonde 1 v).det := by
    have he (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
    simp [Matrix.det_projVandermonde, vand, he]
  rw [hd, hd, show Matrix.projVandermonde 1 (x ∘ σ) =
      (Matrix.projVandermonde 1 x).submatrix σ id by ext; simp [Matrix.projVandermonde_apply],
    Matrix.det_permute]

theorem HS_perm (χ : Characters n) (p : Nat.Partition n) (x : Fin k → ℂ) (y : Fin l → ℂ)
    (σ : Perm (Fin k)) : HS χ p (x ∘ σ) y = HS χ p x y := by
  have he (r : ℕ) := Equiv.sum_comp σ (fun i => x i ^ r)
  simp only [HS, powers, Function.comp_apply, he]

end Berele
