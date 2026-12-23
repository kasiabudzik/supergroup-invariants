import Stability

/-! Frobenius's coefficient formula for the labels of the symmetric group. -/

noncomputable section
namespace Berele
open YoungDiagram Equiv Finset MvPolynomial
open scoped Classical

variable {n k : ℕ}

/-- Pointwise evaluation is injective over the infinite field of complex numbers. -/
private theorem polynomial_retraction (k : ℕ) :
    ∃ L : ((Fin k → ℂ) → ℂ) →ₗ[ℂ] MvPolynomial (Fin k) ℂ,
      ∀ P, L (fun x => eval x P) = P := by
  let E : MvPolynomial (Fin k) ℂ →ₗ[ℂ] ((Fin k → ℂ) → ℂ) :=
    LinearMap.pi fun x => (aeval x).toLinearMap
  have he (P) : E P = fun x => eval x P := by
    funext x
    exact congrFun (aeval_eq_eval x) P
  have hi : Function.Injective E := by
    intro P Q h
    rw [he, he] at h
    exact MvPolynomial.funext (congrFun h)
  obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L, fun P => by rw [← he]; exact LinearMap.congr_fun hL P⟩

/-- The linear functional extracting the coefficient with shifted row lengths.
Only its values on polynomial functions will be used. -/
def extract (k : ℕ) (p : Nat.Partition n) : ((Fin k → ℂ) → ℂ) →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (Finsupp.equivFunOnFinite.symm (weight (ofPartition p) k 0))).comp
    (polynomial_retraction k).choose

theorem extract_eval (k : ℕ) (p : Nat.Partition n) (P : MvPolynomial (Fin k) ℂ) :
    extract k p (fun x => eval x P) =
      P.coeff (Finsupp.equivFunOnFinite.symm (weight (ofPartition p) k 0)) := by
  rw [extract, LinearMap.comp_apply, (polynomial_retraction k).choose_spec, lcoeff_apply]

theorem extract_mono (k : ℕ) (p : Nat.Partition n) (a : Fin k → ℕ) :
    extract k p (fun x => mono x a) = if a = weight (ofPartition p) k 0 then 1 else 0 := by
  have he (x : Fin k → ℂ) :
      mono x a = eval x (monomial (Finsupp.equivFunOnFinite.symm a) 1) := by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  simp only [he, extract_eval, coeff_monomial, EmbeddingLike.apply_eq_iff_eq]

/-- Frobenius's formula, using an ordinary alphabet and its Vandermonde. -/
def frobenius (k : ℕ) : Characters n :=
  fun p π => extract k p (fun x => powers π x (0 : Fin 0 → ℂ) * vand x)

theorem inHook_ordinary (hk : n ≤ k) (p : Nat.Partition n) : InHook (ofPartition p) k 0 := by
  have h : (ofPartition p).colLen 0 ≤ (ofPartition p).card := by
    rw [colLen_eq_card]
    exact card_filter_le _ _
  rw [card_ofPartition] at h
  exact fun hc => (not_lt.mpr (h.trans hk)) (mem_iff_lt_colLen.mp hc)

theorem sum_weight (hk : n ≤ k) (p : Nat.Partition n) :
    ∑ i, weight (ofPartition p) k 0 i = n + ∑ i : Fin k, (k - 1 - i.val) := by
  have hf : ∀ c ∈ (ofPartition p).cells, c.1 ∈ range k := by
    intro c hc
    rw [mem_range]
    exact lt_of_not_ge fun h => inHook_ordinary hk p
      ((ofPartition p).up_left_mem h (Nat.zero_le _) hc)
  simp only [weight, Nat.sub_zero, sum_add_distrib]
  congr 1
  refine Eq.trans ?_ (card_ofPartition p)
  rw [Fin.sum_univ_eq_sum_range (ofPartition p).rowLen,
    YoungDiagram.card, card_eq_sum_card_fiberwise hf]
  exact sum_congr rfl fun i _ => rowLen_eq_card _

theorem numerator_ordinary (hk : n ≤ k) (p : Nat.Partition n) (x : Fin k → ℂ) :
    numerator (ofPartition p) x (0 : Fin 0 → ℂ) =
      ∑ σ : Perm (Fin k), (σ.sign : ℤ) * mono x (weight (ofPartition p) k 0 ∘ σ) := by
  have he (σ : Perm (Fin 0)) : σ = 1 := Subsingleton.elim _ _
  simp [numerator, inHook_ordinary hk, Perms, Fintype.sum_prod_type, sign, he, mono]

theorem extract_numerator (hk : n ≤ k) (p q : Nat.Partition n) :
    extract k p (fun x => numerator (ofPartition q) x (0 : Fin 0 → ℂ)) =
      if p = q then 1 else 0 := by
  have he : (fun x : Fin k → ℂ => numerator (ofPartition q) x (0 : Fin 0 → ℂ)) =
      ∑ σ : Perm (Fin k), ((σ.sign : ℤ) : ℂ) •
        (fun x => mono x (weight (ofPartition q) k 0 ∘ σ)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, numerator_ordinary hk]
  have hw (σ : Perm (Fin k)) :
      weight (ofPartition q) k 0 ∘ σ = weight (ofPartition p) k 0 ↔ p = q ∧ σ = 1 := by
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    obtain ⟨heq, hσ, _⟩ := weight_ext (inHook_ordinary hk q) (inHook_ordinary hk p)
      (typical_zero_right _ _) (typical_zero_right _ _)
      (σ := σ) (σ' := 1) (τ := 1) (τ' := 1) (congrFun h) (fun j => Fin.elim0 j)
    exact ⟨equivPartition.symm.injective (Subtype.ext heq.symm), hσ⟩
  rw [he, map_sum]
  simp only [map_smul, extract_mono, hw]
  by_cases h : p = q <;> simp [h]

theorem frobenius_invariant (k : ℕ) (p : Nat.Partition n)
    {σ τ : Perm (Fin n)} (h : IsConj σ τ) : frobenius k p σ = frobenius k p τ := by
  simp only [frobenius, powers, Perm.partition_eq_of_isConj.mp h]

private theorem frobenius_succ (hk : n ≤ k) (p : Nat.Partition n) (π : Perm (Fin n)) :
    frobenius (k + 1) p π = frobenius k p π := by
  let P (r : ℕ) : MvPolynomial (Fin r) ℂ :=
    (π.partition.parts.map fun d => ∑ i : Fin r, (X i : MvPolynomial (Fin r) ℂ) ^ d).prod *
      ∏ i, ∏ j ∈ univ.filter (i < ·), (X i - X j)
  have he (r : ℕ) (x : Fin r → ℂ) : eval x (P r) = powers π x (0 : Fin 0 → ℂ) * vand x := by
    simp [P, map_multiset_prod, Multiset.map_map, powers, vand]
  have hl : Fin.last k ∉ Set.range Fin.castSucc :=
    fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
  have hs (x : Fin k → ℂ) :
      (aeval x).comp (killCompl (R := ℂ) (Fin.castSucc_injective k)) =
        aeval (Fin.snoc x (0 : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    induction i using Fin.lastCases with
    | last => simp [killCompl]
    | cast j =>
      rw [AlgHom.comp_apply, ← rename_X Fin.castSucc, killCompl_rename_app, rename_X, aeval_X, aeval_X,
        Fin.snoc_castSucc]
  let u := Finsupp.equivFunOnFinite.symm (fun _ : Fin k => 1 : Fin k → ℕ)
  have hP : killCompl (Fin.castSucc_injective k) (P (k + 1)) = P k * monomial u 1 := by
    apply MvPolynomial.funext
    intro x
    have hx : powers π (Fin.snoc x (0 : ℂ)) (0 : Fin 0 → ℂ) = powers π x (0 : Fin 0 → ℂ) := by
      apply congrArg Multiset.prod
      refine Multiset.map_congr rfl fun d hd => ?_
      simp [Fin.sum_univ_castSucc, zero_pow (π.partition.parts_pos hd).ne']
    have h := DFunLike.congr_fun (hs x) (P (k + 1))
    simp only [AlgHom.comp_apply, aeval_eq_eval] at h
    rw [h, he, hx, vand_snoc, map_mul, he, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [u, Finsupp.equivFunOnFinite_symm_apply_apply, pow_one, one_mul, sub_zero]
    ring
  have hw : Finsupp.equivFunOnFinite.symm (weight (ofPartition p) (k+1) 0) =
      (Finsupp.equivFunOnFinite.symm (weight (ofPartition p) k 0) + u).mapDomain Fin.castSucc := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      have h := not_lt.mp (mt mem_iff_lt_rowLen.mpr (inHook_ordinary hk p))
      rw [Finsupp.mapDomain_of_notMem_range _ _ hl]
      simp [weight, Nat.eq_zero_of_le_zero h]
    | cast j =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective k)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.add_apply,
        weight, u, Fin.val_castSucc]
      omega
  simp only [frobenius, ← he, extract_eval, hw]
  rw [← coeff_killCompl (Fin.castSucc_injective k), hP, coeff_mul_monomial, mul_one]

/-- Stability of Frobenius's formula once the number of variables reaches the degree. -/
theorem frobenius_eq (hk : n ≤ k) : @frobenius n k = frobenius n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    funext p π
    rw [frobenius_succ hk, ih]

end Berele
