import Alternant

/-! Orthogonality on the typical hook and the radical of Berele's pairing. -/

noncomputable section
namespace Berele
open Finset YoungDiagram
open scoped Classical

variable {k l : ℕ} {R : ℝ} {μ ν : YoungDiagram}

/-- Signed alternant divided by the full rectangle. -/
def alt (μ : YoungDiagram) (a : Fin k → ℂ) (b : Fin l → ℂ) : ℂ :=
  ∑ p : Perms k l, sign p * term μ p a b

theorem continuous_alt {T : Type} [TopologicalSpace T] (μ : YoungDiagram)
    {a : T → Fin k → ℂ} {b : T → Fin l → ℂ}
    (ha : ∀ i, Continuous fun z => a z i) (hb : ∀ j, Continuous fun z => b z j)
    (hn : ∀ z i, a z i ≠ 0) (hlt : ∀ z i j, ‖a z i * b z j‖ < 1) :
    Continuous fun z => alt μ (a z) (b z) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_term μ p ha hb hn hlt)

private theorem avg_term (hR : 1 < R) (hμ : InHook μ k l) (hν : InHook ν k l)
    (p q : Perms k l) :
    avg (fun z : Angles k l =>
      term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z)) =
      if μ = ν ∧ Typical μ k l ∧ p = q then 1 else 0 := by
  by_cases tμ : Typical μ k l
  · by_cases tν : Typical ν k l
    · simp only [typical_term tμ, typical_term tν.transpose, Prod.fst_swap, Prod.snd_swap,
        transpose_transpose, avg_mono hR]
      congr 1
      apply propext
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨hm, h₁, h₂⟩ := weight_ext hμ hν tμ tν (congrFun hx) (congrFun hy)
        exact ⟨hm, tμ, Prod.ext h₁ h₂⟩
      · rintro ⟨rfl, _, rfl⟩
        exact ⟨rfl, rfl⟩
    · rw [atypical_right hR tν]
      split
      · next h => exact (tν (h.1 ▸ tμ)).elim
      · rfl
  · simp [atypical_left hR tμ, tμ]

/-- The two alternants pair to the factorial normalization on the typical
diagonal. Neither orthogonality nor atypical vanishing is an assumption. -/
theorem avg_alt (hR : 1 < R) (hμ : InHook μ k l) (hν : InHook ν k l) :
    avg (fun z : Angles k l =>
      alt μ (u R z) (v z) * alt ν.transpose (v z) (u R z)) =
    if μ = ν ∧ Typical μ k l then (k.factorial : ℂ) * l.factorial else 0 := by
  have he (z : Angles k l) :
      alt μ (u R z) (v z) * alt ν.transpose (v z) (u R z) =
      ∑ p : Perms k l, ∑ q : Perms k l, (sign p * sign q) *
        (term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z)) := by
    unfold alt
    rw [← Equiv.sum_comp (Equiv.prodComm (Equiv.Perm (Fin k)) (Equiv.Perm (Fin l)))
      (fun q => sign q * term ν.transpose q (v z) (u R z)), sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    have hs : sign q.swap = sign q := by simp [sign, mul_comm]
    rw [Equiv.prodComm_apply, hs, mul_mul_mul_comm]
  simp_rw [he]
  have hc (p q : Perms k l) : Continuous (fun z : Angles k l => (sign p * sign q) *
      (term μ p (u R z) (v z) * term ν.transpose q.swap (v z) (u R z))) :=
    continuous_const.mul (continuous_pair hR μ ν p q)
  rw [avg_sum _ (fun p _ => continuous_finsetSum _ (fun q _ => hc p q))]
  simp_rw [avg_sum _ (fun q _ => hc _ q), avg_const_mul, avg_term hR hμ hν]
  by_cases h : μ = ν ∧ Typical μ k l
  · simp [h.2, ← h.1, mul_ite, sign_sq, Perms, Fintype.card_perm]
  · simp only [← and_assoc, h, false_and, ↓reduceIte, mul_zero, sum_const_zero]

end Berele
