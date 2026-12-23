import Pairing
import Contour
import Delta
import Rosas

/-!
Berele's Theorems 2 and 3 and Lemma 7. The polynomial identity proved in
JozefiakPragacz.lean is valid also at repeated coordinates.
The proof only divides by the rectangle, which is nonzero on the chosen tori.
-/

noncomputable section
namespace Berele
open YoungDiagram Finset
open scoped Classical

variable {n k l : ℕ} {R : ℝ} {χ : Characters n}

/-- Numerator in the Józefiak–Pragacz formula. A cell outside both alphabets
makes the full cell product zero. The shifted weights include the cells
to the right of and below the rectangle. -/
def numerator (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) : ℂ :=
  if InHook μ k l then
    ∑ p : Perms k l, sign p * (mono x (weight μ k l ∘ p.1) *
      mono y (weight μ.transpose l k ∘ p.2) *
      ∏ i, ∏ j, if ((p.1 i).val, (p.2 j).val) ∈ μ then x i + y j else 1)
  else 0

/-- Theorems 2–3 with both Vandermondes cleared. See `jozefiak_pragacz`. -/
def HookSchurFormula (χ : Characters n) (k l : ℕ) : Prop :=
  ∀ (p : Nat.Partition n) (x : Fin k → ℂ) (y : Fin l → ℂ),
    HS χ p x y * (vand x * vand y) = numerator (ofPartition p) x y

theorem numerator_swap (μ : YoungDiagram) (x : Fin k → ℂ) (y : Fin l → ℂ) :
    numerator μ x y = numerator μ.transpose y x := by
  have hh : InHook μ.transpose l k ↔ InHook μ k l := by simp [InHook]
  unfold numerator
  simp only [hh, transpose_transpose]
  split
  · refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    have hs : sign p.swap = sign p := by simp [sign, mul_comm]
    rw [Equiv.prodComm_apply, hs, Prod.fst_swap, Prod.snd_swap, mul_comm (mono x _),
      prod_comm (f := fun j i => if ((p.2 j).val, (p.1 i).val) ∈ μ.transpose
        then y j + x i else 1)]
    simp only [mem_transpose, Prod.swap_prod_mk, add_comm]
  · rfl

theorem numerator_div (μ : YoungDiagram) {a : Fin k → ℂ} {b : Fin l → ℂ}
    (ha : ∀ i, a i ≠ 0) (hlt : ∀ i j, ‖a i * b j‖ < 1) :
    numerator μ a⁻¹ b / rect a⁻¹ b =
    if InHook μ k l then alt μ a b else 0 := by
  unfold numerator
  split
  · rw [sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_div_assoc, mul_div_assoc]
    unfold term rect
    simp only [Pi.inv_apply, ← prod_div_distrib]
    congr 2
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    have hd := denom_ne (hlt i j)
    have he : (a i)⁻¹ + b j = (1 + a i * b j) / a i := by field_simp [ha]
    split
    · exact div_self (he ▸ div_ne_zero hd (ha i))
    · rw [he, one_div, inv_div]
  · exact zero_div _

/-- The integrand with the two ordinary Vandermondes already absorbed. -/
def kernel (a b : Nat.Partition n) (R : ℝ) (z : Angles k l) : ℂ :=
  (numerator (ofPartition a) (u R z)⁻¹ (v z) / rect (u R z)⁻¹ (v z)) *
  (numerator (ofPartition b).transpose (v z)⁻¹ (u R z) / rect (v z)⁻¹ (u R z))

theorem kernel_eq (hR : 1 < R) (a b : Nat.Partition n) (z : Angles k l) :
    kernel a b R z =
      (if InHook (ofPartition a) k l then alt (ofPartition a) (u R z) (v z) else 0) *
      (if InHook (ofPartition b) k l then alt (ofPartition b).transpose (v z) (u R z) else 0) := by
  have hs (j i) : ‖v z j * u R z i‖ < 1 := by rw [mul_comm]; exact uv_lt hR z i j
  rw [kernel, numerator_div _ (u_ne hR z) (uv_lt hR z), numerator_div _ (v_ne z) hs]
  simp only [InHook, mem_transpose, Prod.swap_prod_mk]
  congr 2

theorem continuous_kernel (hR : 1 < R) (a b : Nat.Partition n) :
    Continuous (kernel (k := k) (l := l) a b R) := by
  change Continuous (fun z : Angles k l => kernel a b R z)
  simp_rw [kernel_eq hR]
  apply Continuous.mul
  · split
    · exact continuous_alt _ (continuous_u R) continuous_v (u_ne hR) (uv_lt hR)
    · exact continuous_const
  · split
    · exact continuous_alt _ continuous_v (continuous_u R) v_ne
        fun z j i => by rw [mul_comm]; exact uv_lt hR z i j
    · exact continuous_const

/-- Lemma 7 and the typical diagonal, in explicit alternant form. -/
theorem avg_kernel (hR : 1 < R) (a b : Nat.Partition n) :
    avg (kernel (k := k) (l := l) a b R) =
      if a = b ∧ InHook (ofPartition a) k l ∧ Typical (ofPartition a) k l
      then (k.factorial : ℂ) * l.factorial else 0 := by
  have he : ofPartition a = ofPartition b ↔ a = b := by
    refine ⟨fun h => ?_, congrArg _⟩
    exact equivPartition.symm.injective (Subtype.ext h)
  change avg (fun z : Angles k l => kernel a b R z) = _
  simp_rw [kernel_eq hR]
  by_cases ha : InHook (ofPartition a) k l
  · by_cases hb : InHook (ofPartition b) k l
    · simp only [ha, hb, ↓reduceIte, avg_alt hR ha hb, he, true_and]
    · have hn : a ≠ b := by rintro rfl; contradiction
      simp [hb, hn]
  · simp [ha]

theorem kernel_of_HS (hR : 1 < R) (h : HookSchurFormula χ k l)
    (a b : Nat.Partition n) (z : Angles k l) :
    HS χ a (u R z)⁻¹ (v z) * HS χ b (u R z) (v z)⁻¹ * delta (u R z)⁻¹ (v z) =
    kernel a b R z := by
  rw [delta_eq (x := (u R z)⁻¹) (fun i => inv_ne_zero (u_ne hR z i)) (v_ne z), inv_inv,
    kernel, ← numerator_swap (ofPartition b) (u R z) (v z)⁻¹, ← h, ← h]
  ring

/-- Section 3, Lemma 7 together with orthonormality of the typical shapes. -/
theorem hook_pairing (hR : 1 < R) (hj : HookSchurFormula χ k l) (a b : Nat.Partition n) :
    contour 1 (fun y : Fin l → ℂ => contour R (fun x : Fin k → ℂ =>
      HS χ a x y * HS χ b x⁻¹ y⁻¹ * delta x y)) / ((k.factorial : ℂ) * l.factorial) =
    if a = b ∧ InHook (ofPartition a) k l ∧ Typical (ofPartition a) k l then 1 else 0 := by
  let f (x : Fin k → ℂ) (y : Fin l → ℂ) := HS χ a x y * HS χ b x⁻¹ y⁻¹ * delta x y
  have he : (fun z : Angles k l => f (u R z)⁻¹ (v z)) = kernel a b R := by
    funext z
    unfold f
    rw [inv_inv, kernel_of_HS hR hj]
  have hc : Continuous (fun z : Angles k l => f (u R z)⁻¹ (v z)) :=
    he.symm ▸ continuous_kernel hR a b
  change contour 1 (fun y => contour R (fun x => f x y)) / _ = _
  rw [← avg_eq_contour hR f hc, he, avg_kernel hR]
  split
  · exact div_self (by positivity)
  · exact zero_div _

end Berele
