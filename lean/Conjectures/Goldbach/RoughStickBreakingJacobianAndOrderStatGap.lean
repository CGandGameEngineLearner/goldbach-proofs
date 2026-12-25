import Mathlib

/-!
# Stick-breaking, coordinate derivatives and order statistics

Original formalization of the supplied Poisson–Dirichlet statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
Products of the remaining proportions give the inverse and the diagonal
of the lower triangular derivative matrix.
-/

namespace JTwo

lemma prefix_eq (d : ℕ) (A : Fin d → ℝ) (i : Fin d) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)) =
      1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i),
        A r * ∏ k ∈ Finset.univ.filter (fun k : Fin d => k < r), (1 - A k) := by
  rw [Finset.prod_one_sub_ordered]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hri := (Finset.mem_filter.mp hr).2
  rw [Finset.filter_filter]
  have h : Finset.univ.filter (fun k : Fin d => k < i ∧ k < r) =
      Finset.univ.filter (fun k : Fin d => k < r) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hk => ⟨hk.trans hri, hk⟩⟩
  rw [h]

theorem invs :
    (∀ d : ℕ, 1 ≤ d →
      let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun A i =>
        A i * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)
      let Ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun t i =>
        t i / (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), t r)
      (∀ A : Fin d → ℝ, (∀ i, 0 < A i ∧ A i < 1) →
        (∀ i, 0 < Φ A i) ∧
        (∑ i : Fin d, Φ A i) = 1 - ∏ i : Fin d, (1 - A i) ∧
        (∑ i : Fin d, Φ A i) < 1 ∧
        (∀ i, Ψ (Φ A) i = A i)) ∧
      (∀ t : Fin d → ℝ, (∀ i, 0 < t i) → (∑ i : Fin d, t i) < 1 →
        (∀ i, 0 < Ψ t i ∧ Ψ t i < 1) ∧
        (∀ i, Φ (Ψ t) i = t i))) := by
  intro d _ Φ Ψ
  have hp (A : Fin d → ℝ) (i : Fin d) :
      (∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)) =
        1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), Φ A r :=
    JTwo.prefix_eq d A i
  constructor
  · intro A hA
    have hpos (s : Finset (Fin d)) : 0 < ∏ r ∈ s, (1 - A r) :=
      Finset.prod_pos fun r _ => sub_pos.mpr (hA r).2
    have hs : (∑ i : Fin d, Φ A i) = 1 - ∏ i : Fin d, (1 - A i) := by
      rw [Finset.prod_one_sub_ordered, sub_sub_cancel]
    refine ⟨fun i => mul_pos (hA i).1 (hpos _), hs, ?_, ?_⟩
    · rw [hs]
      exact sub_lt_self _ (hpos _)
    · intro i
      dsimp only [Ψ]
      rw [← hp]
      exact mul_div_cancel_right₀ _ (hpos _).ne'
  · intro t ht hsum
    have hlt (i : Fin d) :
        t i < 1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), t r := by
      let s := Finset.univ.filter (fun r : Fin d => r < i)
      have hle : ∑ r ∈ insert i s, t r ≤ ∑ r : Fin d, t r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => (ht r).le)
      rw [Finset.sum_insert (by simp [s] : i ∉ s)] at hle
      exact lt_sub_iff_add_lt.mpr (hle.trans_lt hsum)
    constructor
    · intro i
      have hpos := (ht i).trans (hlt i)
      exact ⟨div_pos (ht i) hpos, (div_lt_one hpos).mpr (hlt i)⟩
    · intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have hs : (∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), Φ (Ψ t) r) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), t r :=
          Finset.sum_congr rfl fun r hr => ih r (Finset.mem_filter.mp hr).2
        change Ψ t i * (∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i),
          (1 - Ψ t r)) = t i
        rw [hp, hs]
        exact div_mul_cancel₀ _ ((ht i).trans (hlt i)).ne'

end JTwo

namespace JTwo
open Finset

theorem jac : (∀ d : ℕ, 1 ≤ d →
      let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun A i =>
        A i * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)
      (∀ A : Fin d → ℝ, (∀ i, 0 < A i ∧ A i < 1) →
        let J : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k =>
          if k = i then ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)
          else if k < i then -(A i) * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i ∧ r ≠ k), (1 - A r)
          else 0
        (∀ i k : Fin d, HasDerivAt (fun s : ℝ => Φ (Function.update A k s) i) (J i k) (A k)) ∧
        J.det = ∏ i : Fin d, ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r) ∧
        J.det = ∏ i : Fin d, (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), Φ A r) ∧
        0 < J.det)) := by
  classical
  intro d _ Φ A ha J
  have ht : J.IsLowerTriangular := by
    intro i k h
    change i < k at h
    simp [J, h.ne', not_lt.mpr h.le]
  have hd : J.det = ∏ i : Fin d, ∏ r ∈ univ.filter (fun r : Fin d => r < i), (1 - A r) := by
    rw [Matrix.det_of_isLowerTriangular _ ht]
    simp [J]
  refine ⟨?_, hd, hd.trans (prod_congr rfl fun i _ => JTwo.prefix_eq d A i), ?_⟩
  · intro i k
    let S := univ.filter (fun r : Fin d => r < i)
    have stable (T : Finset (Fin d)) (hk : k ∉ T) (s : ℝ) :
        (∏ r ∈ T, (1 - Function.update A k s r)) = ∏ r ∈ T, (1 - A r) := by
      refine prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (show r ≠ k by rintro rfl; contradiction)]
    by_cases he : k = i
    · subst k
      have hi : i ∉ S := by simp [S]
      have heq : (fun s : ℝ => Φ (Function.update A i s) i) =
          fun s => s * ∏ r ∈ S, (1-A r) := by
        funext s
        change Function.update A i s i * (∏ r ∈ S, (1 - Function.update A i s r)) = _
        rw [Function.update_self, stable S hi]
      rw [heq]
      simpa [J,S] using (hasDerivAt_id' (A i)).mul_const (∏ r ∈ S, (1-A r))
    by_cases hk : k < i
    · let T := univ.filter (fun r => r < i ∧ r ≠ k)
      have hT : k ∉ T := by simp [T]
      have hS : S = insert k T := by ext r; simp [S,T]; by_cases h : r = k <;> simp [h,hk]
      have heq : (fun s : ℝ => Φ (Function.update A k s) i) =
          fun s => A i * ((1-s) * ∏ r ∈ T, (1-A r)) := by
        funext s
        change Function.update A k s i * (∏ r ∈ S, (1 - Function.update A k s r)) = _
        rw [Function.update_of_ne (Ne.symm he), hS, prod_insert hT, Function.update_self,stable T hT]
      rw [heq]
      simpa [J,he,hk,T] using (((hasDerivAt_id' (A k)).const_sub 1).mul_const
        (∏ r ∈ T, (1-A r))).const_mul (A i)
    · have hn : k ∉ S := by simp [S,hk]
      have heq : (fun s : ℝ => Φ (Function.update A k s) i) =
          fun _ => A i * ∏ r ∈ S, (1-A r) := by
        funext s
        change Function.update A k s i * (∏ r ∈ S, (1 - Function.update A k s r)) = _
        rw [Function.update_of_ne (Ne.symm he),stable S hn]
      rw [heq]
      simpa [J,he,hk] using hasDerivAt_const (A k) (A i * ∏ r ∈ S, (1-A r))
  · rw [hd]
    exact prod_pos fun i _ => prod_pos fun r _ => sub_pos.mpr (ha r).2
end JTwo

namespace JTwo

theorem sortgap :
    (∀ (m : ℕ) (x : Fin m → ℝ) (S : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)),
      1 ≤ m → (∀ i, 0 ≤ x i) →
      let y : Fin m → ℝ := fun i => if i ∈ S then x i else 0
      let r : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ S), x i
      (∀ i j : Fin m, i ≤ j → x (σ j) ≤ x (σ i)) →
      (∀ i j : Fin m, i ≤ j → y (τ j) ≤ y (τ i)) →
      ∀ i : Fin m, 0 ≤ x (σ i) - y (τ i) ∧ x (σ i) - y (τ i) ≤ r)
    := by
  intro m x S σ τ _ hx y r hσ hτ i
  have pigeon (π : Equiv.Perm (Fin m)) : ∃ j, j ≤ i ∧ i ≤ π j := by
    by_contra! h
    have hc : (Finset.Iic i).card ≤ (Finset.Iio i).card := by
      refine Finset.card_le_card_of_injOn π ?_ π.injective.injOn
      intro j hj
      exact Finset.mem_Iio.mpr (h j (Finset.mem_Iic.mp hj))
    rw [Fin.card_Iic, Fin.card_Iio] at hc
    omega
  have lo (j : Fin m) : y j ≤ x j := by
    unfold y
    split
    · exact le_rfl
    · exact hx j
  have hi (j : Fin m) : x j - y j ≤ r := by
    unfold y r
    split
    · rw [sub_self]
      exact Finset.sum_nonneg fun k _ => hx k
    · rename_i hj
      rw [sub_zero]
      exact Finset.single_le_sum (fun k _ => hx k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  constructor
  · obtain ⟨j,hj,hij⟩ := pigeon (τ.trans σ.symm)
    have h := hσ _ _ hij
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact sub_nonneg.mpr ((hτ j i hj).trans ((lo _).trans h))
  · obtain ⟨j,hj,hij⟩ := pigeon (σ.trans τ.symm)
    have h := hτ _ _ hij
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact (sub_le_sub (hσ j i hj) h).trans (hi _)

end JTwo

namespace JTwo

open Finset

theorem gap : (∀ (n k : ℕ) (Ω : Finset (Fin n)) (w r : Fin n → ℝ) (V W : Fin n → Fin k → ℝ)
        (F : (Fin k → ℝ) → ℝ) (M η ωF : ℝ),
      (∀ ω ∈ Ω, 0 ≤ w ω) → (∑ ω ∈ Ω, w ω) = 1 →
      (∀ ω ∈ Ω, 0 ≤ r ω ∧ ∀ j : Fin k, |V ω j - W ω j| ≤ r ω) →
      0 ≤ M → 0 < η → 0 ≤ ωF →
      (∀ u : Fin k → ℝ, |F u| ≤ M) →
      (∀ u v : Fin k → ℝ, (∀ j : Fin k, |u j - v j| ≤ η) → |F u - F v| ≤ ωF) →
      |(∑ ω ∈ Ω, w ω * F (V ω)) - (∑ ω ∈ Ω, w ω * F (W ω))| ≤
        ωF + 2 * M * (∑ ω ∈ Ω, w ω * r ω) / η) := by
  intro n k Ω w r V W F M η ωF hw hw1 hr hM hη hω hF hmod
  have hb (i : Fin n) (hi : i ∈ Ω) :
      |F (V i) - F (W i)| ≤ ωF + 2 * M * r i / η := by
    rcases le_total (r i) η with h|h
    · have hc := hmod (V i) (W i) (fun j => ((hr i hi).2 j).trans h)
      have ht := (hr i hi).1
      exact hc.trans (le_add_of_nonneg_right (by positivity))
    · have hc : |F (V i) - F (W i)| ≤ 2 * M := by
        linarith [abs_sub (F (V i)) (F (W i)), hF (V i), hF (W i)]
      exact hc.trans ((le_div_iff₀ hη |>.mpr
        (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * M by positivity))).trans
        (le_add_of_nonneg_left hω))
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Ω, |w i * F (V i) - w i * F (W i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ω, (w i * ωF + 2 * M * (w i * r i) / η) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
      exact (mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hw1, one_mul, ← sum_div, ← mul_sum]

end JTwo

theorem Conjectures.Goldbach.RoughStickBreakingJacobianAndOrderStatGap : (by
  classical
  exact
    (∀ d : ℕ, 1 ≤ d →
      let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun A i =>
        A i * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)
      let Ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun t i =>
        t i / (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), t r)
      (∀ A : Fin d → ℝ, (∀ i, 0 < A i ∧ A i < 1) →
        (∀ i, 0 < Φ A i) ∧
        (∑ i : Fin d, Φ A i) = 1 - ∏ i : Fin d, (1 - A i) ∧
        (∑ i : Fin d, Φ A i) < 1 ∧
        (∀ i, Ψ (Φ A) i = A i)) ∧
      (∀ t : Fin d → ℝ, (∀ i, 0 < t i) → (∑ i : Fin d, t i) < 1 →
        (∀ i, 0 < Ψ t i ∧ Ψ t i < 1) ∧
        (∀ i, Φ (Ψ t) i = t i)) ∧
      (∀ A : Fin d → ℝ, (∀ i, 0 < A i ∧ A i < 1) →
        let J : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k =>
          if k = i then ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r)
          else if k < i then -(A i) * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i ∧ r ≠ k), (1 - A r)
          else 0
        (∀ i k : Fin d, HasDerivAt (fun s : ℝ => Φ (Function.update A k s) i) (J i k) (A k)) ∧
        J.det = ∏ i : Fin d, ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < i), (1 - A r) ∧
        J.det = ∏ i : Fin d, (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin d => r < i), Φ A r) ∧
        0 < J.det)) ∧
    (∀ (m : ℕ) (x : Fin m → ℝ) (S : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)),
      1 ≤ m → (∀ i, 0 ≤ x i) →
      let y : Fin m → ℝ := fun i => if i ∈ S then x i else 0
      let r : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ S), x i
      (∀ i j : Fin m, i ≤ j → x (σ j) ≤ x (σ i)) →
      (∀ i j : Fin m, i ≤ j → y (τ j) ≤ y (τ i)) →
      ∀ i : Fin m, 0 ≤ x (σ i) - y (τ i) ∧ x (σ i) - y (τ i) ≤ r) ∧
    (∀ (n k : ℕ) (Ω : Finset (Fin n)) (w r : Fin n → ℝ) (V W : Fin n → Fin k → ℝ)
        (F : (Fin k → ℝ) → ℝ) (M η ωF : ℝ),
      (∀ ω ∈ Ω, 0 ≤ w ω) → (∑ ω ∈ Ω, w ω) = 1 →
      (∀ ω ∈ Ω, 0 ≤ r ω ∧ ∀ j : Fin k, |V ω j - W ω j| ≤ r ω) →
      0 ≤ M → 0 < η → 0 ≤ ωF →
      (∀ u : Fin k → ℝ, |F u| ≤ M) →
      (∀ u v : Fin k → ℝ, (∀ j : Fin k, |u j - v j| ≤ η) → |F u - F v| ≤ ωF) →
      |(∑ ω ∈ Ω, w ω * F (V ω)) - (∑ ω ∈ Ω, w ω * F (W ω))| ≤
        ωF + 2 * M * (∑ ω ∈ Ω, w ω * r ω) / η)) := by
  refine ⟨?_,JTwo.sortgap,JTwo.gap⟩
  intro d hd Φ Ψ
  have hc := JTwo.invs d hd
  exact ⟨hc.1,hc.2,JTwo.jac d hd⟩
