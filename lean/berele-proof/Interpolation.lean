import Bounds
import Stability
import Regular

/-! Cancellation and interpolation for the Józefiak–Pragacz numerator. -/

noncomputable section
namespace Berele
open Equiv Finset YoungDiagram Polynomial
open scoped Classical

variable {n k l : ℕ} {χ : Characters n}

/-- Interpolate at zero and the coordinates of both alphabets. -/
private theorem interpolate (x : Fin k → ℂ) (y : Fin l → ℂ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0)
    {P Q : Polynomial ℂ} (hp : P.natDegree ≤ k + l) (hq : Q.natDegree ≤ k + l)
    (h0 : P.eval 0 = Q.eval 0) (h₁ : ∀ i, P.eval (x i) = Q.eval (x i))
    (h₂ : ∀ j, P.eval (y j) = Q.eval (y j)) : P = Q := by
  let s := Sum.elim x y
  have hi := hx.sumElim hy hxy
  have hn : ∀ i, s i ≠ 0 := by rintro (i|j); exact hx0 i; exact hy0 j
  have he : Function.Injective (fun i : Option (Fin k ⊕ Fin l) => i.elim 0 s) := by
    rintro (_|i) (_|j) e
    · rfl
    · exact (hn j e.symm).elim
    · exact (hn i e).elim
    · exact congrArg some (hi e)
  refine eq_of_natDegree_lt_card_of_eval_eq P Q he ?_ (by simpa using max_le hp hq)
  rintro (_|i|j)
  · exact h0
  · exact h₁ i
  · exact h₂ j

theorem eq_alphabets {f g : (Fin k → ℂ) → (Fin l → ℂ) → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ x y, Function.Injective x → Function.Injective y →
      (∀ i j, x i ≠ -y j) → (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) → f x y = g x y)
    (x : Fin k → ℂ) (y : Fin l → ℂ) : f x y = g x y := by
  let a (z : Fin k ⊕ Fin l → ℂ) := (fun i => z (.inl i), fun j => -z (.inr j))
  have ha : Continuous a := by unfold a; fun_prop
  have he := eq_of_regular (hf.comp ha) (hg.comp ha) (fun z hi hn =>
    h _ _ (hi.comp Sum.inl_injective) (neg_injective.comp (hi.comp Sum.inr_injective))
      (fun i j => by simp [a, hi.eq_iff]) (fun i => hn (.inl i))
      (fun j => neg_ne_zero.mpr (hn (.inr j)))) (Sum.elim x (-y))
  simpa [Function.comp_def, a] using he

private theorem degree_prod (x : Fin k → ℂ) (b : Polynomial ℂ) (hb : b.natDegree ≤ 1) :
    (∏ i, (C (x i) - b)).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ((sum_le_sum (fun i _ =>
    (natDegree_sub_le (C (x i)) b).trans (max_le (by simp) hb))).trans (by simp))

private theorem numerator_snoc_zero (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    numerator μ x (Fin.snoc y (0 : ℂ)) = (∏ j, y j) * numerator μ x y := by
  rw [numerator_swap, numerator_zero, ← numerator_swap]

private theorem repeat_snoc (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) (i : Fin k) :
    numerator μ (Fin.snoc x (x i)) y = 0 :=
  numerator_repeat μ y (Fin.castSucc_ne_last i) (by simp)

private theorem continuous_snoc {m : ℕ} (b : ℂ) :
    Continuous (fun z : Fin m → ℂ => (Fin.snoc z b : Fin (m + 1) → ℂ)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop

/-- At opposite entries, only the new Vandermonde factors remain. -/
theorem numerator_cancel (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) (t : ℂ) :
    numerator μ (Fin.snoc x t) (Fin.snoc y (-t)) =
      (∏ i, (x i - t)) * (∏ j, (y j - -t)) * numerator μ x y := by
  refine eq_alphabets (k := k) (l := l)
    (f := fun x y => numerator μ (Fin.snoc x t) (Fin.snoc y (-t)))
    (g := fun x y => (∏ i, (x i - t)) * (∏ j, (y j - -t)) * numerator μ x y)
    ?_ ?_ ?_ x y
  · let A (z : (Fin k → ℂ) × (Fin l → ℂ)) : (Fin (k+1) → ℂ) × (Fin (l+1) → ℂ) :=
      (Fin.snoc z.1 t, Fin.snoc z.2 (-t))
    have hA : Continuous A :=
      ((continuous_snoc (m := k) t).comp continuous_fst).prodMk
        ((continuous_snoc (m := l) (-t)).comp continuous_snd)
    have he := (continuous_numerator (k := k+1) (l := l+1) μ).comp hA
    simp only [Function.comp_def, A] at he
    exact he
  · exact Continuous.mul (by fun_prop) (continuous_numerator μ)
  intro a b ha hb hab ha0 hb0
  obtain ⟨P, hp, ep⟩ := numerator_pair_poly μ a b
  let Q := C (numerator μ a b) * ((∏ i, (C (a i) - X)) * ∏ j, (C (b j) - -X))
  have hq : Q.natDegree ≤ k + l :=
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
      (Nat.add_le_add (degree_prod a X (by simp)) (degree_prod b (-X) (by simp))))
  have eq (u) : Q.eval u = (∏ i, (a i - u)) * (∏ j, (b j - -u)) * numerator μ a b := by
    simp only [Q, eval_mul, eval_prod, eval_sub, eval_neg, eval_X, eval_C]; ring
  rw [← ep, ← eq]
  congr 1
  apply interpolate a (-b) ha (neg_injective.comp hb) hab ha0
    (fun j => neg_ne_zero.mpr (hb0 j)) hp hq
  · simp [ep, eq, numerator_zero, numerator_snoc_zero, mul_assoc, mul_left_comm]
  · intro i
    rw [ep, eq, repeat_snoc, prod_eq_zero (mem_univ i) (sub_self _), zero_mul, zero_mul]
  · intro j
    rw [ep, eq, Pi.neg_apply, neg_neg, numerator_swap, repeat_snoc,
      prod_eq_zero (mem_univ j) (sub_self _), mul_zero, zero_mul]

theorem HookSchurFormula.of_regular (h : ∀ (p : Nat.Partition n) (x : Fin k → ℂ)
    (y : Fin l → ℂ), Function.Injective x → Function.Injective y →
    (∀ i j, x i ≠ -y j) → (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
    HS χ p x y * (vand x * vand y) = numerator (ofPartition p) x y) :
    HookSchurFormula χ k l := by
  intro p
  refine eq_alphabets (k := k) (l := l) (f := fun a b => HS χ p a b * (vand a * vand b))
    (g := fun a b => numerator (ofPartition p) a b) ?_ (continuous_numerator (ofPartition p)) (h p)
  · exact (continuous_HS χ p).mul ((continuous_vand.comp continuous_fst).mul
      (continuous_vand.comp continuous_snd))

/-- A zero coordinate reduces the first alphabet, even outside the hook. -/
theorem HookSchurFormula.of_succ (h : HookSchurFormula χ (k + 1) l) : HookSchurFormula χ k l := by
  apply HookSchurFormula.of_regular
  intro p a y _ _ _ ha _
  have hp : HS χ p (Fin.snoc a (0 : ℂ)) y = HS χ p a y := by
    refine sum_congr rfl fun σ _ => congrArg ((n.factorial : ℂ)⁻¹ * χ p σ * ·) ?_
    unfold powers
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
    simp [Fin.sum_univ_castSucc, zero_pow (σ.partition.parts_pos hr).ne']
  have he := h p (Fin.snoc a (0 : ℂ)) y
  simp only [hp, vand_snoc, numerator_zero, sub_zero] at he
  apply mul_left_cancel₀ (show (∏ i, a i) ≠ 0 from prod_ne_zero_iff.mpr fun i _ => ha i)
  rw [← he]
  ring

private theorem at_opposite (h : HookSchurFormula χ k l) (p : Nat.Partition n)
    (x : Fin (k + 1) → ℂ) (y : Fin l → ℂ) (i : Fin (k + 1)) :
    HS χ p x (Fin.snoc y (-x i)) * (vand x * vand (Fin.snoc y (-x i))) =
      numerator (ofPartition p) x (Fin.snoc y (-x i)) := by
  have he (a : Fin k → ℂ) (t : ℂ) :
      HS χ p (Fin.snoc a t) (Fin.snoc y (-t)) *
        (vand (Fin.snoc a t) * vand (Fin.snoc y (-t))) =
        numerator (ofPartition p) (Fin.snoc a t) (Fin.snoc y (-t)) := by
    have hc : HS χ p (Fin.snoc a t) (Fin.snoc y (-t)) = HS χ p a y := by
      simp only [HS, powers, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        neg_neg, add_sub_add_right_eq_sub]
    rw [hc, vand_snoc, vand_snoc, numerator_cancel, ← h]
    ring
  let σ := swap i (Fin.last k)
  have hs : Fin.snoc (Fin.init (x ∘ σ)) (x i) = x ∘ σ := by
    simpa [σ] using Fin.snoc_init_self (x ∘ σ)
  have H := he (Fin.init (x ∘ σ)) (x i)
  rw [hs, HS_perm, vand_perm, numerator_perm] at H
  have hn : (σ.sign : ℤ) ≠ (0 : ℂ) := Int.cast_ne_zero.mpr (Units.ne_zero _)
  apply mul_left_cancel₀ hn
  rw [← H]
  ring

/-- Interpolate in the last variable of the second alphabet. The degree bound
uses only that the first alphabet has at least as many entries as the degree. -/
theorem HookSchurFormula.add_variable (hn : n ≤ k + 1)
    (h : HookSchurFormula χ (k + 1) l) : HookSchurFormula χ (k + 1) (l + 1) := by
  apply HookSchurFormula.of_regular
  intro p x y
  induction y using Fin.snocCases with
  | snoc y t =>
    intro hx hy hxy hx0 hy0
    have hy' : Function.Injective y := fun i j he => Fin.castSucc_injective _ (hy (by
      simp only [Fin.snoc_castSucc, he]))
    have hxy' (i j) : -x i ≠ y j := by
      simpa only [Fin.snoc_castSucc, neg_eq_iff_eq_neg, ne_eq] using hxy i j.castSucc
    have hy0' (j : Fin l) : y j ≠ 0 := by simpa only [Fin.snoc_castSucc] using hy0 j.castSucc
    obtain ⟨P, hp, ep⟩ := hs_snoc_poly χ p x y
    obtain ⟨Q, hq, eq⟩ := numerator_snoc_poly (ofPartition p) x y ((height_le p).trans hn)
    let F := C (vand x * vand y) * (P * ∏ j, (C (y j) - X))
    have hf : F.natDegree ≤ k + 1 + l := (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add (hp.trans hn) (degree_prod y X (by simp))))
    have ef (u : ℂ) : F.eval u = HS χ p x (Fin.snoc y u) * (vand x * vand (Fin.snoc y u)) := by
      simp only [F, eval_mul, eval_C, ep, eval_prod, eval_sub, eval_X, vand_snoc]
      ring
    rw [← ef, ← eq]
    congr 1
    apply interpolate (-x) y (neg_injective.comp hx) hy' hxy'
      (fun i => neg_ne_zero.mpr (hx0 i)) hy0' hf hq
    · have hs : HS χ p x (Fin.snoc y (0 : ℂ)) = HS χ p x y := by
        refine sum_congr rfl fun σ _ => congrArg ((n.factorial : ℂ)⁻¹ * χ p σ * ·) ?_
        unfold powers
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
        simp [Fin.sum_univ_castSucc, zero_pow (σ.partition.parts_pos hr).ne']
      rw [ef, hs, eq, numerator_snoc_zero, ← h, vand_snoc]
      simp only [sub_zero]
      ring
    · intro i
      rw [ef, eq]
      exact at_opposite h.of_succ p x y i
    · intro j
      rw [ef, eq, numerator_swap, repeat_snoc, vand_snoc,
        prod_eq_zero (mem_univ j) (sub_self _), zero_mul, mul_zero, mul_zero]

/-- A sufficiently large ordinary alphabet determines all hook specializations. -/
theorem HookSchurFormula.of_ordinary (h : ∀ m, n ≤ m → HookSchurFormula χ m 0)
    (k l : ℕ) : HookSchurFormula χ k l := by
  have hk : n ≤ k + n + 1 := by omega
  have hl : HookSchurFormula χ (k + n + 1) l := by
    induction l with
    | zero => exact h _ hk
    | succ l ih => exact ih.add_variable hk
  exact Nat.decreasingInduction (motive := fun m _ => HookSchurFormula χ m l)
    (fun _ _ ih => ih.of_succ) hl (by omega)

end Berele
