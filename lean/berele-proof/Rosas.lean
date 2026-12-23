import Mathlib

/-! Hook Schur functions in power sums and Rosas's tensor product identity (Theorem 5). -/

noncomputable section
namespace Berele

open Equiv Finset
open scoped Matrix

abbrev Characters (n : ℕ) := Nat.Partition n → Perm (Fin n) → ℂ

variable {n k l : ℕ} {α β : Type*} [Fintype α] [Fintype β]

/-- The permutation partition includes the cycles of length one. -/
def powers (π : Perm (Fin n)) (x : α → ℂ) (y : β → ℂ) : ℂ :=
  (π.partition.parts.map fun r => (∑ i, x i ^ r) - ∑ j, (-y j) ^ r).prod

/-- Hook Schur functions in Frobenius power-sum coordinates. -/
def HS (χ : Characters n) (p : Nat.Partition n) (x : α → ℂ) (y : β → ℂ) : ℂ :=
  ∑ π, (n.factorial : ℂ)⁻¹ * χ p π * powers π x y

def gamma (χ : Characters n) (p a b : Nat.Partition n) : ℂ :=
  ∑ π, (n.factorial : ℂ)⁻¹ * χ p π * χ a π * χ b π

structure CharacterTable (χ : Characters n) : Prop where
  invariant : ∀ p {σ τ}, IsConj σ τ → χ p σ = χ p τ
  orthogonal : ∀ p q, (∑ π, (n.factorial : ℂ)⁻¹ * χ p π * χ q π) =
    if p = q then 1 else 0

/-- The character table is square on conjugacy classes. Its orthogonality on rows
therefore gives the inverse Frobenius expansion for every class function. -/
theorem CharacterTable.powers_eq {χ : Characters n} (h : CharacterTable χ)
    (x : α → ℂ) (y : β → ℂ) (π : Perm (Fin n)) :
    powers π x y = ∑ a, χ a π * HS χ a x y := by
  let e := Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n))
  let c (σ : Perm (Fin n)) := e σ.partition
  let A : Matrix n.Partition n.Partition ℂ :=
    Matrix.of fun t p => Function.extend c (χ p) 0 t
  let B : Matrix n.Partition n.Partition ℂ :=
    Matrix.of fun p t => ∑ σ with c σ = t, (n.factorial : ℂ)⁻¹ * χ p σ
  have hA (σ : Perm (Fin n)) (p : Nat.Partition n) : A (c σ) p = χ p σ := by
    have hf : Function.FactorsThrough (χ p) c :=
      fun _ _ he => h.invariant p (Perm.partition_eq_of_isConj.mpr (e.injective he))
    exact hf.extend_apply 0 σ
  have hB (v : Nat.Partition n → ℂ) (p : Nat.Partition n) :
      (B *ᵥ v) p = ∑ σ, (n.factorial : ℂ)⁻¹ * χ p σ * v (c σ) := by
    rw [← sum_fiberwise univ c (fun σ => (n.factorial : ℂ)⁻¹ * χ p σ * v (c σ))]
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun σ hσ => ?_
    rw [(mem_filter.mp hσ).2]
  have hBA : B * A = 1 := by
    ext p q
    rw [Matrix.one_apply, ← h.orthogonal]
    change (B *ᵥ fun t => A t q) p = _
    simp only [hB, hA]
  let v (t : Nat.Partition n) :=
    ((e.symm t).parts.map fun r => (∑ i, x i ^ r) - ∑ j, (-y j) ^ r).prod
  have hv (σ : Perm (Fin n)) : v (c σ) = powers σ x y := by simp only [v, c, symm_apply_apply, powers]
  have hs (p : Nat.Partition n) : (B *ᵥ v) p = HS χ p x y := by simp only [hB, hv, HS]
  have hid : v = A *ᵥ B *ᵥ v := by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hBA, Matrix.one_mulVec]
  rw [← hv]
  conv_lhs => rw [hid]
  rw [Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun p _ => congrArg₂ (· * ·) (hA π p) (hs p)

def Z₀ (x : Fin k → ℂ) (y : Fin l → ℂ) (t : Fin k → ℂ) (w : Fin l → ℂ) :
    (Fin k × Fin k) ⊕ (Fin l × Fin l) → ℂ :=
  Sum.elim (fun ij => x ij.1 * t ij.2) (fun ij => y ij.1 * w ij.2)

def Z₁ (x : Fin k → ℂ) (y : Fin l → ℂ) (t : Fin k → ℂ) (w : Fin l → ℂ) :
    (Fin k × Fin l) ⊕ (Fin l × Fin k) → ℂ :=
  Sum.elim (fun ij => x ij.1 * w ij.2) (fun ij => y ij.1 * t ij.2)

theorem powers_tensor (π : Perm (Fin n))
    (x : Fin k → ℂ) (y : Fin l → ℂ) (t : Fin k → ℂ) (w : Fin l → ℂ) :
    powers π (Z₀ x y t w) (Z₁ x y t w) = powers π x y * powers π t w := by
  unfold powers
  rw [← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Z₀, Z₁, Sum.elim_inl, Sum.elim_inr]
  simp_rw [← neg_mul_neg (y _) (w _), ← mul_neg (x _) (w _), ← neg_mul (y _) (t _),
    mul_pow, ← mul_sum, ← sum_mul]
  ring

theorem rosas (χ : Characters n) (p : Nat.Partition n)
    (x : Fin k → ℂ) (y : Fin l → ℂ) (t : Fin k → ℂ) (w : Fin l → ℂ)
    (hx : ∀ π, powers π x y = ∑ a, χ a π * HS χ a x y)
    (ht : ∀ π, powers π t w = ∑ b, χ b π * HS χ b t w) :
    HS χ p (Z₀ x y t w) (Z₁ x y t w) =
      ∑ a, ∑ b, gamma χ p a b * (HS χ a x y * HS χ b t w) := by
  rw [HS]
  simp_rw [powers_tensor, hx, ht, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [gamma, sum_mul]
  exact sum_congr rfl fun π _ => by ring

end Berele
