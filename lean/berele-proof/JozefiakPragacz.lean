import CauchyDet
import Geometric
import Ordinary
import Interpolation
import CellProduct

/-! Berele, Theorems 2 and 3. Frobenius's ordinary coefficient formula
fixes the partition labels. No hook Schur identity is assumed. -/

noncomputable section
namespace Berele
open Finset YoungDiagram Equiv
open scoped Classical

variable {n k l : ℕ}

/-- The ordinary bialternant formula follows by taking the same coefficient
on the two sides of Cauchy's determinant. -/
theorem ordinary_schur (hk : n ≤ k) : HookSchurFormula (@frobenius n n) k 0 := by
  rw [← frobenius_eq hk]
  apply HookSchurFormula.of_regular
  intro p x y hx _ _ hx0 _
  rw [Subsingleton.elim y 0, show vand (0 : Fin 0 → ℂ) = 1 by simp [vand], mul_one,
    ← extract_cauchy, ← extract_geometric_det hk]
  simp only [cauchy_det x _ hx hx0]

/-- The Frobenius rows are conjugacy invariant and orthonormal. -/
theorem characterTable_frobenius (n : ℕ) : CharacterTable (@frobenius n n) :=
  frobenius_table_of_ordinary (ordinary_schur le_rfl)

/-- Józefiak–Pragacz with both Vandermondes cleared. This includes repeated
coordinates, empty alphabets and partitions outside the hook. -/
theorem jozefiak_pragacz (n k l : ℕ) : HookSchurFormula (@frobenius n n) k l :=
  HookSchurFormula.of_ordinary (fun _ hk => ordinary_schur hk) k l

private theorem vand_ne {x : Fin k → ℂ} (hx : Function.Injective x) : vand x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (hx.ne (mem_filter.mp h).2.ne)

/-- Quotient form of Berele's Theorem 3 for distinct coordinates. -/
theorem jozefiak_pragacz_div (p : Nat.Partition n) {x : Fin k → ℂ} {y : Fin l → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    HS (frobenius n) p x y = numerator (ofPartition p) x y / (vand x * vand y) :=
  (eq_div_iff (mul_ne_zero (vand_ne hx) (vand_ne hy))).mpr (jozefiak_pragacz n k l p x y)

/-- Berele's Theorem 2, including singular specializations. -/
theorem hook_vanishing (p : Nat.Partition n) (h : ¬ InHook (ofPartition p) k l)
    (x : Fin k → ℂ) (y : Fin l → ℂ) : HS (frobenius n) p x y = 0 := by
  refine eq_alphabets (k := k) (l := l) (f := HS (frobenius n) p) (g := fun _ _ => 0)
    (continuous_HS _ _) continuous_const ?_ x y
  intro a b ha hb _ _ _
  simp [jozefiak_pragacz_div p ha hb, numerator, h]

/-- For a given character table it suffices to check the ordinary labels in
one alphabet of size equal to the degree. -/
theorem CharacterTable.eq_frobenius {χ : Characters n} (ht : CharacterTable χ)
    (h : HookSchurFormula χ n 0) : χ = frobenius n := by
  funext p π
  have he (x : Fin n → ℂ) : powers π x (0 : Fin 0 → ℂ) * vand x =
      (∑ q, χ q π • (fun z => numerator (ofPartition q) z (0 : Fin 0 → ℂ))) x := by
    rw [ht.powers_eq, sum_mul, Finset.sum_apply]
    refine sum_congr rfl fun q _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← h, show vand (0 : Fin 0 → ℂ) = 1 by simp [vand],
      mul_one, mul_assoc]
  rw [frobenius, funext he, map_sum]
  simp only [map_smul, extract_numerator le_rfl, smul_eq_mul]
  simp

def weylDenominator (x : Fin k → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ Ioi i, (1 - x j / x i)

private theorem weyl_eq (x : Fin k → ℂ) (hx : ∀ i, x i ≠ 0) :
    weylDenominator x = vand x / mono x (fun i => k - 1 - i.val) := by
  rw [weylDenominator, vand, mono, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show univ.filter (i < ·) = Ioi i by ext; simp, ← Fin.card_Ioi i, ← prod_const,
    ← prod_div_distrib]
  exact prod_congr rfl fun j _ => by rw [sub_div, div_self (hx i)]

private theorem mono_perm (μ : YoungDiagram) (l : ℕ) (x : Fin k → ℂ) (σ : Perm (Fin k)) :
    mono x (weight μ k l ∘ σ) =
      mono (x ∘ σ.symm) (fun i => μ.rowLen i - l) *
      mono (x ∘ σ.symm) (fun i => k - 1 - i.val) := by
  unfold mono
  rw [← prod_mul_distrib]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp only [Function.comp_apply, symm_apply_apply, weight, pow_add]

private theorem weyl_div (x : Fin k → ℂ) (y : Fin l → ℂ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (p : Perms k l) (z : ℂ) :
    z / (weylDenominator (x ∘ p.1.symm) * weylDenominator (y ∘ p.2.symm)) =
      sign p * (mono (x ∘ p.1.symm) (fun i => k - 1 - i.val) *
        mono (y ∘ p.2.symm) (fun j => l - 1 - j.val) * z) / (vand x * vand y) := by
  have hi : (sign p)⁻¹ = sign p := inv_eq_of_mul_eq_one_right (sign_sq p)
  rw [weyl_eq (x ∘ p.1.symm) (fun _ => hx _), weyl_eq (y ∘ p.2.symm) (fun _ => hy _),
    vand_perm, vand_perm,
    Perm.sign_symm, Perm.sign_symm, div_mul_div_comm, mul_mul_mul_comm _ (vand x),
    show ((p.1.sign : ℤ) : ℂ) * (p.2.sign : ℤ) = sign p by simp [sign],
    div_div_eq_mul_div, div_eq_mul_inv, mul_inv_rev, hi, div_eq_mul_inv]
  ring

/-- Berele's Theorem 3 in its original permutation-sum form. Entries beyond
each alphabet are zero in the product over the cells of the diagram. -/
theorem jozefiak_pragacz_sum (p : Nat.Partition n) {x : Fin k → ℂ} {y : Fin l → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) :
    HS (frobenius n) p x y =
      ∑ σ : Perms k l, cellProduct (ofPartition p) (x ∘ σ.1) (y ∘ σ.2) /
        (weylDenominator (x ∘ σ.1) * weylDenominator (y ∘ σ.2)) := by
  by_cases h : InHook (ofPartition p) k l
  · rw [jozefiak_pragacz_div p hx hy, numerator, ite_eq_left h, sum_div]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
    have hc :
        (∏ i, ∏ j, if ((σ.1 i).val, (σ.2 j).val) ∈ ofPartition p then x i + y j else 1) =
        ∏ i : Fin k, ∏ j : Fin l, if (i.val, j.val) ∈ ofPartition p then
          x (σ.1.symm i) + y (σ.2.symm j) else 1 := by
      refine Fintype.prod_equiv σ.1 _ _ fun i => Fintype.prod_equiv σ.2 _ _ fun j => ?_
      simp only [symm_apply_apply]
    simp only [Equiv.inv_apply, Prod.fst_inv, Prod.snd_inv, Perm.inv_def]
    rw [weyl_div x y hx0 hy0 σ, cellProduct_eq h, mono_perm, mono_perm _ _ y, hc]
    simp only [Function.comp_apply]
    ring
  · simp [hook_vanishing p h, cellProduct_zero h]

end Berele
