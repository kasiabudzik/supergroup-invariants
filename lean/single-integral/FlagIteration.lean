import FlagOrder

/-! Iterating the two scalar recurrences gives all ranks, with exactly the
two Weyl factorials after normalization. -/

noncomputable section
namespace Interlaced
open Berele Finset

variable {d : ℕ} {ρ : ℕ → ℝ} {R S T : ℝ} {F : Family}

private lemma integrate_steps (a b p q : ℂ) (l m : List ℕ) (hF : Test R d F)
    (h : Radii R S T) (hs : 2 < S) (ht : 2 < T)
    (hpq : (S < T ∧ p = 0) ∨ (T < S ∧ q = -(d : ℂ))) :
    (avg fun w : Circle × Circle =>
      let s := pt S w.2
      let t := pt T w.1
      let G := slice s t F
      M s t * (M t s + (q-p)) *
        (steps a l (ordinary G - omitted G) 0 + steps b m (omitted G) 0)) =
      shift p (steps a l (ordinary F - omitted F)) 0 +
        shift q (steps b m (omitted F)) 0 := by
  let g (w : Circle × Circle) := M (pt S w.2) (pt T w.1) * (M (pt T w.1) (pt S w.2) + (q-p))
  let G (w : Circle × Circle) := slice (pt S w.2) (pt T w.1) F
  let D (w) := ordinary (G w) - omitted (G w)
  let B (w) := omitted (G w)
  have hd (r) : Continuous (fun w => g w * D w r) := by
    simp only [D, Pi.sub_apply, mul_sub]
    exact (addPair_cont (unmarked r) (q-p) hF h hs ht).sub
      (addPair_cont (marked r) (q-p) hF h hs ht)
  have hb (r) : Continuous (fun w => g w * B w r) := addPair_cont (marked r) (q-p) hF h hs ht
  have ed : (fun r => avg fun w => g w * D w r) = shift p (ordinary F - omitted F) := by
    funext r
    simp only [D, Pi.sub_apply, mul_sub]
    exact difference_step r hF h hs ht hpq
  have eb : (fun r => avg fun w => g w * B w r) = shift q (omitted F) :=
    funext fun r => omitted_step r hF h hs ht hpq
  have h1 := steps_integral a l g D hd 0
  have h2 := steps_integral b m g B hb 0
  change avg (fun w => g w * (steps a l (D w) 0 + steps b m (B w) 0)) = _
  simp only [mul_add (g _)]
  rw [avg_add h1.1 h2.1, h1.2, h2.2, ed, eb, steps_comm, steps_comm]

/-- Diagonalize the pair insertion on the difference of the two blocks and on the
omitted block. The two lists record the integer weights of the respective shifts. -/
private theorem iterate (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (rev : Bool) (a b c : ℂ)
    {k : ℕ} (l p q : Fin k → ℕ) (hF : Test (radius ρ true k) d F)
    (hw : ∀ i, c * l i = b * q i - a * p i)
    (ho : ∀ i, (rev = false ∧ a * p i = 0) ∨ (rev = true ∧ b * q i = -(d : ℂ))) :
    flag ρ rev c l F =
      steps a (List.ofFn p) (ordinary F - omitted F) 0 + steps b (List.ofFn q) (omitted F) 0 := by
  induction k generalizing F with
  | zero =>
    have he (x y : Fin 0 → ℂ) : F 0 x y = F 0 Fin.elim0 Fin.elim0 := by
      rw [Subsingleton.elim x Fin.elim0, Subsingleton.elim y Fin.elim0]
    simp only [List.ofFn_zero, steps, Pi.sub_apply, sub_add_cancel, flag, ordinary, block, value, factors,
      term, cauchy, Matrix.det_fin_zero, Fintype.prod_empty, one_mul, he, avg_const]
  | succ k ih =>
    let S := radius ρ rev (k+1)
    let T := radius ρ (!rev) (k+1)
    have h := order_radii hρ h₀ k rev
    have hc : (S < T ∧ a * p 0 = 0) ∨ (T < S ∧ b * q 0 = -(d : ℂ)) := by
      rcases ho 0 with ⟨rfl,hp⟩|⟨rfl,hq⟩
      · exact Or.inl ⟨paired hρ k, hp⟩
      · exact Or.inr ⟨paired hρ k, hq⟩
    rw [flag_succ hρ h₀ rev c l hF, List.ofFn_succ, List.ofFn_succ, steps, steps]
    have he := integrate_steps a b (a * p 0) (b * q 0)
      (List.ofFn (fun i : Fin k => p i.succ)) (List.ofFn (fun i : Fin k => q i.succ))
      hF h (radius_gt hρ h₀ k rev) (radius_gt hρ h₀ k (!rev)) hc
    refine Eq.trans ?_ he
    refine congrArg avg (funext fun w => ?_)
    have hg : Test (radius ρ true k) d (slice (pt S w.2) (pt T w.1) F) :=
      hF.slice (earlier hρ k true).le (by rw [norm_pt (radius_pos hρ h₀ _ _)]; exact earlier hρ k rev)
        (by rw [norm_pt (radius_pos hρ h₀ _ _)]; exact earlier hρ k (!rev))
    dsimp only
    rw [hw 0, ih _ (fun i => p i.succ) (fun i => q i.succ) hg
      (fun i => hw i.succ) (fun i => ho i.succ)]

/-- Each unpaired variable subtracts one from the jump. Offsetting the
labels by d leaves shifts 1,…,k on the difference and −d on the omission. -/
theorem flag_unpaired (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) {k : ℕ}
    (hF : Test (radius ρ true k) d F) :
    flag ρ true (-1) (fun i : Fin k => d + label i) F =
      steps 1 (List.ofFn (@label k)) (ordinary F - omitted F) 0 +
      steps (-1) (List.ofFn (fun _ : Fin k => d)) (omitted F) 0 := by
  refine iterate hρ h₀ true 1 (-1) (-1) _ label (fun _ => d) hF ?_ ?_
  · intro i
    simp only [Nat.cast_add]
    ring
  · exact fun _ => Or.inr ⟨rfl, neg_one_mul _⟩

/-- The balanced specialization. -/
theorem flag_eval (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) (rev : Bool) (p q : ℂ)
    (hpq : (rev = false ∧ p = 0) ∨ (rev = true ∧ q = 0))
    {k : ℕ} (l : Fin k → ℕ) (hF : Test (radius ρ true k) 0 F) :
    flag ρ rev (q-p) l F =
      steps p (List.ofFn l) (ordinary F - omitted F) 0 + steps q (List.ofFn l) (omitted F) 0 := by
  refine iterate hρ h₀ rev p q (q-p) l l l hF (fun _ => sub_mul _ _ _) ?_
  intro i
  rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

/-- Swapping the two radii in *every* pair negates all the shifts. -/
theorem flag_combination (hρ : StrictMono ρ) (h₀ : 2 ≤ ρ 0) {k : ℕ}
    (b : Bool) (l : Fin k → ℕ) (hF : Test (radius ρ true k) 0 F) :
    flag ρ b 1 l F + flag ρ (!b) (-1) l F - flag ρ b 0 l F =
      steps (if b then -1 else 1) (List.ofFn l) (ordinary F) 0 := by
  cases b
  · have ha := flag_eval hρ h₀ false 0 1 (Or.inl ⟨rfl,rfl⟩) l hF
    have hb := flag_eval hρ h₀ true 1 0 (Or.inr ⟨rfl,rfl⟩) l hF
    have hc := flag_eval hρ h₀ false 0 0 (Or.inl ⟨rfl,rfl⟩) l hF
    simp only [sub_zero, zero_sub] at ha hb hc
    have he := steps_add 1 (List.ofFn l) (ordinary F - omitted F) (omitted F)
    rw [sub_add_cancel] at he
    rw [Bool.not_false, ha, hb, hc, ite_eq_right Bool.false_ne_true, he, Pi.add_apply]
    ring
  · have ha := flag_eval hρ h₀ true (-1) 0 (Or.inr ⟨rfl,rfl⟩) l hF
    have hb := flag_eval hρ h₀ false 0 (-1) (Or.inl ⟨rfl,rfl⟩) l hF
    have hc := flag_eval hρ h₀ true 0 0 (Or.inr ⟨rfl,rfl⟩) l hF
    simp only [sub_zero, zero_sub, neg_neg] at ha hb hc
    have he := steps_add (-1) (List.ofFn l) (ordinary F - omitted F) (omitted F)
    rw [sub_add_cancel] at he
    rw [Bool.not_true, ha, hb, hc, ite_eq_left rfl, he, Pi.add_apply]
    ring

end Interlaced
