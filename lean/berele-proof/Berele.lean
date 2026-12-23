import JozefiakPragacz

/-! Berele, §4. Budzik's conjecture and the diagonal sum, equations (1)–(3). -/

noncomputable section
namespace Berele
open YoungDiagram Finset
open scoped Classical

variable {n k l : ℕ} {R : ℝ} {χ : Characters n}

/-- Lemma 7 and the typical diagonal for the Frobenius rows. -/
theorem hook_pairing_frobenius (hR : 1 < R) (a b : Nat.Partition n) (k l : ℕ) :
    contour 1 (fun y : Fin l → ℂ => contour R (fun x : Fin k → ℂ =>
      HS (frobenius n) a x y * HS (frobenius n) b x⁻¹ y⁻¹ * delta x y)) /
      ((k.factorial : ℂ) * l.factorial) =
    if a = b ∧ InHook (ofPartition a) k l ∧ Typical (ofPartition a) k l then 1 else 0 :=
  hook_pairing hR (jozefiak_pragacz n k l) a b

/-- Equation (1). -/
def m (χ : Characters n) (p : Nat.Partition n) (k l : ℕ) : ℂ :=
  ∑ a, if InHook (ofPartition a) k l then gamma χ p a a else 0

/-- The hook Schur integrand in equation (2). -/
def integrand (χ : Characters n) (p : Nat.Partition n) (x : Fin k → ℂ) (y : Fin l → ℂ) : ℂ :=
  HS χ p (Z₀ x y x⁻¹ y⁻¹) (Z₁ x y x⁻¹ y⁻¹) * delta x y

/-- Equation (2). Each counterclockwise contour includes its logarithmic
differential and angular normalization. The outer radius is R. -/
def m' (χ : Characters n) (p : Nat.Partition n) (R : ℝ) (k l : ℕ) : ℂ :=
  contour 1 (fun y : Fin l → ℂ => contour R (fun x : Fin k → ℂ => integrand χ p x y)) /
    ((k.factorial : ℂ) * l.factorial)

theorem integrand_eq (hR : 1 < R) (ht : CharacterTable χ) (hj : HookSchurFormula χ k l)
    (p : Nat.Partition n) (z : Angles k l) :
    integrand χ p (u R z)⁻¹ (v z) = ∑ a, ∑ b, gamma χ p a b * kernel a b R z := by
  simp only [integrand, inv_inv]
  rw [rosas χ p _ _ _ _ (ht.powers_eq _ _) (ht.powers_eq _ _)]
  simp only [sum_mul, mul_assoc (gamma χ p _ _), kernel_of_HS hR hj]

theorem continuous_integrand (hR : 1 < R) (ht : CharacterTable χ)
    (hj : HookSchurFormula χ k l) (p : Nat.Partition n) :
    Continuous (fun z : Angles k l => integrand χ p (u R z)⁻¹ (v z)) := by
  rw [funext (integrand_eq hR ht hj p)]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (continuous_kernel hR a b)

/-- Integration of the expanded alternants picks out exactly the typical
diagonal, for arbitrary coefficients. -/
theorem typical_diagonal (hR : 1 < R) (c : Nat.Partition n → Nat.Partition n → ℂ) :
    avg (fun z : Angles k l => ∑ a, ∑ b, c a b * kernel a b R z) /
      ((k.factorial : ℂ) * l.factorial) =
    ∑ a, if InHook (ofPartition a) k l ∧ Typical (ofPartition a) k l then c a a else 0 := by
  have hc (a b) : Continuous (fun z : Angles k l => c a b * kernel a b R z) :=
    continuous_const.mul (continuous_kernel hR a b)
  rw [avg_sum _ fun a _ => continuous_finsetSum _ fun b _ => hc a b]
  simp_rw [avg_sum _ fun b _ => hc _ b, avg_const_mul, avg_kernel hR]
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · have hn : (k.factorial : ℂ) * l.factorial ≠ 0 := by positivity
    simp only [true_and, eq_self]
    split
    · exact mul_div_cancel_right₀ _ hn
    · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem m'_typical (hR : 1 < R) (ht : CharacterTable χ) (hj : HookSchurFormula χ k l)
    (p : Nat.Partition n) :
    m' χ p R k l =
      ∑ a, if InHook (ofPartition a) k l ∧ Typical (ofPartition a) k l
        then gamma χ p a a else 0 := by
  rw [m', ← avg_eq_contour hR (integrand χ p) (continuous_integrand hR ht hj p),
    funext (integrand_eq hR ht hj p)]
  exact typical_diagonal hR (gamma χ p)

/-- Budzik's conjecture for two positive dimensions. Successor indices avoid
truncating subtraction at the axes. -/
theorem budzik (hR : 1 < R) (ht : CharacterTable χ)
    (hj : HookSchurFormula χ (k + 1) (l + 1)) (p : Nat.Partition n) :
    m' χ p R (k + 1) (l + 1) = m χ p (k + 1) (l + 1) - m χ p k l := by
  rw [m'_typical hR ht hj, m, m, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [typical_iff]
  by_cases h : InHook (ofPartition a) k l
  · simp [h, inHook_mono h]
  · simp [h]

theorem m'_axis (hR : 1 < R) (ht : CharacterTable χ) (hj : HookSchurFormula χ k l)
    (h : k = 0 ∨ l = 0) (p : Nat.Partition n) : m' χ p R k l = m χ p k l := by
  rw [m'_typical hR ht hj, m]
  rcases h with rfl | rfl
  · simp [typical_zero_left]
  · simp [typical_zero_right]

/-- Equation (3), including the final one-alphabet or empty-alphabet term. -/
theorem multiplicity_sum (hR : 1 < R) (ht : CharacterTable χ)
    (hj : ∀ k l, HookSchurFormula χ k l) (p : Nat.Partition n) (k l : ℕ) :
    m χ p k l = ∑ i ∈ range (min k l + 1), m' χ p R (k - i) (l - i) :=
  telescope (m χ p) (m' χ p R) (fun _ _ => budzik hR ht (hj _ _) p)
    (fun _ => m'_axis hR ht (hj _ _) (.inl rfl) p)
    (fun _ => m'_axis hR ht (hj _ _) (.inr rfl) p) k l

/-- Budzik's conjecture with the partition labels fixed by Frobenius's formula. -/
theorem budzik_frobenius (hR : 1 < R) (p : Nat.Partition n) (k l : ℕ) :
    m' (frobenius n) p R (k + 1) (l + 1) =
      m (frobenius n) p (k + 1) (l + 1) - m (frobenius n) p k l :=
  budzik hR (characterTable_frobenius n) (jozefiak_pragacz n _ _) p

/-- Equation (3) for the Frobenius character table, including both axes. -/
theorem multiplicity_sum_frobenius (hR : 1 < R) (p : Nat.Partition n) (k l : ℕ) :
    m (frobenius n) p k l =
      ∑ i ∈ range (min k l + 1), m' (frobenius n) p R (k - i) (l - i) :=
  multiplicity_sum hR (characterTable_frobenius n) (jozefiak_pragacz n) p k l

end Berele
