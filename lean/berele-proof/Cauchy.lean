import Series

/-! The product form of the Cauchy identity as a formal power series. -/

noncomputable section
namespace Berele

open Equiv Finset PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

private theorem class_size {n : ℕ} (p : Nat.Partition n) :
    #{σ : Perm (Fin n) | σ.partition.parts = p.parts} *
      (p.parts.prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i).factorial) = n.factorial := by
  let s := p.parts.filter (2 ≤ ·)
  have hs (i) (hi : i ∈ s) : 2 ≤ i := (Multiset.mem_filter.mp hi).2
  have h1 : 1 ∉ s := fun h => by have := hs 1 h; omega
  have hp : p.parts = s + Multiset.replicate (p.parts.count 1) 1 := by
    rw [← Multiset.filter_eq]
    refine (Multiset.filter_add_not (2 ≤ ·) p.parts).symm.trans (congrArg (s + ·) ?_)
    exact Multiset.filter_congr fun i hi => by have := p.parts_pos hi; omega
  have hn : s.sum + p.parts.count 1 = n := by
    simpa using (congrArg Multiset.sum hp.symm).trans p.parts_sum
  have he (σ : Perm (Fin n)) : σ.partition.parts = p.parts ↔ σ.cycleType = s := by
    constructor
    · intro h
      rw [← Perm.filter_parts_partition_eq_cycleType, h]
    · intro h
      rw [Perm.parts_partition, ← Perm.sum_cycleType, h, Fintype.card_fin, show n - s.sum =
        p.parts.count 1 by omega]
      exact hp.symm
  have hd : p.parts.prod = s.prod := by simpa using congrArg Multiset.prod hp
  have hf : (∏ i ∈ p.parts.toFinset, (p.parts.count i).factorial) =
      (p.parts.count 1).factorial * ∏ i ∈ s.toFinset, (s.count i).factorial := by
    have hsub : p.parts.toFinset ⊆ insert 1 s.toFinset := by
      intro i hi
      rw [Multiset.mem_toFinset] at hi
      have := p.parts_pos hi
      simp only [mem_insert, Multiset.mem_toFinset, s, Multiset.mem_filter, hi, true_and]
      omega
    rw [prod_subset hsub (fun i _ hi => by
      simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi)]),
      prod_insert (by simpa using h1)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    exact congrArg Nat.factorial (Multiset.count_filter_of_pos (hs i (Multiset.mem_toFinset.mp hi))).symm
  simp only [he, hd, hf]
  have hc := Perm.card_of_cycleType_mul_eq (Fin n) s
  rw [Fintype.card_fin, ite_eq_left ⟨by omega, hs⟩, show n - s.sum = p.parts.count 1 by omega] at hc
  convert hc using 1
  ring

/-- Each cycle of length i contributes f i, with its rotational and permutation factors. -/
def cycleIndex (f : ℕ → ℂ) : ℂ⟦X⟧ :=
  genFun fun i j => (f i / i) ^ j / (j.factorial : ℂ)

theorem coeff_cycleIndex (f : ℕ → ℂ) (n : ℕ) :
    coeff n (cycleIndex f) = ∑ π : Perm (Fin n),
      (n.factorial : ℂ)⁻¹ * (π.partition.parts.map f).prod := by
  let c (π : Perm (Fin n)) : Nat.Partition n :=
    ⟨π.partition.parts, π.partition.parts_pos, by rw [π.partition.parts_sum, Fintype.card_fin]⟩
  rw [cycleIndex, coeff_genFun, ← sum_fiberwise univ c]
  refine sum_congr rfl fun p _ => ?_
  have he (π : Perm (Fin n)) : c π = p ↔ π.partition.parts = p.parts := Nat.Partition.ext_iff
  simp only [he]
  rw [sum_congr rfl (fun π hπ => show (n.factorial : ℂ)⁻¹ * (π.partition.parts.map f).prod =
      (n.factorial : ℂ)⁻¹ * (p.parts.map f).prod by rw [(mem_filter.mp hπ).2]), sum_const,
    nsmul_eq_mul]
  have hp : p.parts.prod ≠ 0 := (Multiset.prod_pos (fun _ h => p.parts_pos h)).ne'
  have hf : (∏ i ∈ p.parts.toFinset, (p.parts.count i).factorial) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  have hc := congrArg (Nat.cast : ℕ → ℂ) (class_size p)
  simp only [Nat.cast_mul] at hc
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, div_pow,
    prod_div_distrib, ← prod_multiset_map_count _ f, ← Nat.cast_pow, ← Nat.cast_prod,
    ← prod_multiset_count]
  field_simp [hp, hf]
  linear_combination -(p.parts.map f).prod * hc

private theorem hasProd_cycleIndex (f : ℕ → ℂ) :
    HasProd (fun i : ℕ => expand (i + 1) (Nat.succ_ne_zero i)
      (rescale (f (i + 1) / (i + 1 : ℕ)) (exp ℂ))) (cycleIndex f) := by
  apply (hasProd_genFun (fun i j => (f i / i) ^ j / (j.factorial : ℂ))).congr_fun
  intro i
  let a := f (i + 1) / (i + 1 : ℕ)
  have H : HasSum (fun j : ℕ => (a ^ j / (j.factorial : ℂ)) • (X : ℂ⟦X⟧) ^ ((i + 1) * j))
      (expand (i + 1) (Nat.succ_ne_zero i) (rescale a (exp ℂ))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, coeff_expand]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _), coeff_rescale, coeff_exp]
      simp only [Nat.mul_right_inj (Nat.succ_ne_zero i), map_div₀, map_one, map_natCast,
        mul_one_div]
      refine (hasSum_ite_eq' j (a ^ j / (j.factorial : ℂ))).congr_fun fun m => ?_
      by_cases hm : j = m <;> simp [hm]
    · simp [show ∀ j, d ≠ (i + 1) * j from fun j hj => hd ⟨j, hj⟩]
  have h := ((hasSum_nat_add_iff' 1).mpr H).tsum_eq
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    mul_zero] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

theorem cycleIndex_add (f g : ℕ → ℂ) :
    cycleIndex (f + g) = cycleIndex f * cycleIndex g := by
  refine (hasProd_cycleIndex (f + g)).unique
    (((hasProd_cycleIndex f).mul (hasProd_cycleIndex g)).congr_fun ?_)
  intro i
  simp only [Pi.add_apply, add_div, ← exp_mul_exp_eq_exp_add, map_mul]

private theorem cycleIndex_geom (a : ℂ) :
    cycleIndex (fun r => a ^ r) * (1 - C a * X) = 1 := by
  have hc (n : ℕ) : coeff n (cycleIndex (fun r => a ^ r)) = a ^ n := by
    have hf (m : Multiset ℕ) : (m.map (fun r => a ^ r)).prod = a ^ m.sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons r m ih => simp [ih, pow_add]
    rw [coeff_cycleIndex]
    simp only [hf, Nat.Partition.parts_sum, Fintype.card_fin, sum_const, card_univ,
      Fintype.card_perm, nsmul_eq_mul]
    field_simp
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (C a)]
  ext i
  cases i with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc 0
  | succ i => simp [coeff_succ_mul_X, coeff_C_mul, hc, pow_succ']

private theorem cycleIndex_zero : cycleIndex 0 = 1 := by
  have h := cycleIndex_add 0 (fun r => (0 : ℂ) ^ r)
  simpa [show cycleIndex (fun r => (0 : ℂ) ^ r) = 1 by simpa using cycleIndex_geom 0] using h.symm

private theorem cycleIndex_pos (a : ℂ) :
    cycleIndex (fun r => a ^ r) = (1 - C a * X)⁻¹ := by
  conv_lhs => rw [← mul_one (cycleIndex _), ← PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)]
  rw [← mul_assoc, cycleIndex_geom, one_mul]

private theorem cycleIndex_neg (a : ℂ) :
    cycleIndex (fun r => -(a ^ r)) = 1 - C a * X := by
  change cycleIndex (-(fun r => a ^ r) : ℕ → ℂ) = _
  conv_lhs => rw [← mul_one (cycleIndex _), ← cycleIndex_geom a]
  rw [← mul_assoc, ← cycleIndex_add, neg_add_cancel, cycleIndex_zero, one_mul]

private theorem cycleIndex_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) :
    cycleIndex (∑ i ∈ s, f i) = ∏ i ∈ s, cycleIndex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cycleIndex_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, cycleIndex_add, ih]

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The series variable records total degree in the auxiliary alphabets. -/
def cauchyProduct (x : α → ℂ) (y : β → ℂ) (t : γ → ℂ) (w : δ → ℂ) : ℂ⟦X⟧ :=
  (∏ i, ∏ j, (1 + C (x i * w j) * X)) * (∏ i, ∏ j, (1 + C (y i * t j) * X)) *
  (∏ i, ∏ j, (1 - C (x i * t j) * X)⁻¹) * (∏ i, ∏ j, (1 - C (y i * w j) * X)⁻¹)

/-- The Cauchy kernel in power sums, before choosing the character labels. -/
theorem coeff_cauchyProduct_powers (n : ℕ)
    (x : α → ℂ) (y : β → ℂ) (t : γ → ℂ) (w : δ → ℂ) :
    coeff n (cauchyProduct x y t w) =
      ∑ π : Perm (Fin n), (n.factorial : ℂ)⁻¹ * powers π x y * powers π t w := by
  let f (r : ℕ) := ((∑ i, x i ^ r) - ∑ j, (-y j) ^ r) * ((∑ i, t i ^ r) - ∑ j, (-w j) ^ r)
  have hf : f = (∑ i, ∑ j, fun r => -((-(x i * w j)) ^ r)) +
      (∑ i, ∑ j, fun r => -((-(y i * t j)) ^ r)) +
      (∑ i, ∑ j, fun r => (x i * t j) ^ r) + (∑ i, ∑ j, fun r => (y i * w j) ^ r) := by
    funext r
    simp only [f, Pi.add_apply, Finset.sum_apply]
    simp_rw [← neg_mul_neg (y _) (w _), ← mul_neg (x _) (w _), ← neg_mul (y _) (t _),
      mul_pow, sum_neg_distrib, ← mul_sum, ← sum_mul]
    ring
  have hg : cycleIndex f = cauchyProduct x y t w := by
    rw [hf]
    simp only [cycleIndex_add, cycleIndex_sum, cycleIndex_neg, cycleIndex_pos, map_neg,
      neg_mul, sub_neg_eq_add, cauchyProduct]
  rw [← hg, coeff_cycleIndex]
  exact sum_congr rfl fun π _ => by rw [mul_assoc, powers, powers, ← Multiset.prod_map_mul]

/-- Berele–Remmel Cauchy identity (Theorem 6), in each homogeneous degree. -/
theorem coeff_cauchyProduct {n : ℕ} {χ : Characters n} (ht : CharacterTable χ)
    (x : α → ℂ) (y : β → ℂ) (t : γ → ℂ) (w : δ → ℂ) :
    coeff n (cauchyProduct x y t w) = ∑ p, HS χ p x y * HS χ p t w := by
  rw [coeff_cauchyProduct_powers, cauchy ht]

end Berele
