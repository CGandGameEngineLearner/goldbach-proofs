import Mathlib

/- Adapted for the hidden-clock criterion from Usha414.cubeApprox
   in Conjectures.EdgePublic.TothCoupledClockSkeleton, Goldbach Proofs.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/EdgePublic/TothCoupledClockSkeleton.lean
   SPDX-License-Identifier: Apache-2.0
   https://www.apache.org/licenses/LICENSE-2.0
   This form gives a continuous approximation on the ambient space.
-/
namespace Hide801
lemma testApprox (f : (ℕ → ℝ) → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : (ℕ → ℝ) → ℝ) (L : ℝ), 0 ≤ L ∧ Continuous g ∧ (∀ x, |g x| ≤ M) ∧
      (∀ x y (r : ℝ), (∀ i, |x i - y i| ≤ r) → |g x - g y| ≤ L * r) ∧
      ∀ x : ℕ → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → |f x - g x| ≤ ε := by
  let S := {x : ℕ → ℝ | ∀ i, x i ∈ Set.Icc (0:ℝ) 1}
  have hc : IsCompact S := isCompact_pi_infinite (s := fun _ : ℕ => Set.Icc (0:ℝ) 1)
    (fun _ => isCompact_Icc)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let A : Set C(S, ℝ) := {F | ∃ (g : (ℕ → ℝ) → ℝ) (L : ℝ),
    Continuous g ∧ 0 ≤ L ∧ (∀ x : S, F x = g x.val) ∧
      ∀ x y : ℕ → ℝ, ∀ r : ℝ, (∀ i, |x i-y i| ≤ r) → |g x-g y| ≤ L*r}
  have cst (c : ℝ) : ContinuousMap.const S c ∈ A :=
    ⟨fun _ => c, 0, continuous_const, le_rfl, fun _ => rfl, by simp⟩
  have sep : A.SeparatesPointsStrongly := by
    intro v x y
    by_cases he : x = y
    · subst y
      exact ⟨_, cst (v x), rfl, rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h => he (Subtype.ext h))
    let a := (v x - v y) / (x.val i - y.val i)
    let g (t : ℕ → ℝ) := v y + a * (t i - y.val i)
    have hg : Continuous g := by unfold g; fun_prop
    refine ⟨⟨fun t => g t.val, hg.comp continuous_subtype_val⟩,
      ⟨g, |a|, hg, abs_nonneg _, fun _ => rfl, ?_⟩, ?_, ?_⟩
    · intro s t r hr
      rw [show g s - g t = a * (s i - t i) by unfold g; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
    · change g x.val = v x
      unfold g a
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
      ring
    · change g y.val = v y
      simp [g]
  have hmin : ∀ F ∈ A, ∀ G ∈ A, F ⊓ G ∈ A := by
    rintro F ⟨u,L,hu,hL,hF,bu⟩ G ⟨v,K,hv,hK,hG,bv⟩
    refine ⟨fun t => min (u t) (v t), max L K, hu.min hv, hL.trans (le_max_left _ _), ?_, ?_⟩
    · intro t
      change min (F t) (G t) = _
      rw [hF,hG]
    · intro s t r hr
      have h := (abs_nonneg _).trans (hr 0)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
        ((bu s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h))
        ((bv s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)))
  have hmax : ∀ F ∈ A, ∀ G ∈ A, F ⊔ G ∈ A := by
    rintro F ⟨u,L,hu,hL,hF,bu⟩ G ⟨v,K,hv,hK,hG,bv⟩
    refine ⟨fun t => max (u t) (v t), max L K, hu.max hv, hL.trans (le_max_left _ _), ?_, ?_⟩
    · intro t
      change max (F t) (G t) = _
      rw [hF,hG]
    · intro s t r hr
      have h := (abs_nonneg _).trans (hr 0)
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        ((bu s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h))
        ((bv s t r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)))
  let F : C(S, ℝ) := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  have hd : F ∈ closure A := by
    rw [ContinuousMap.sublattice_closure_eq_top A ⟨_,cst 0⟩ hmin hmax sep]
    exact Set.mem_univ _
  obtain ⟨G,⟨g,L,hg,hL,hG,hb⟩,hdist⟩ := Metric.mem_closure_iff.mp hd ε hε
  let clamp (v : ℝ) := max (min v M) (-M)
  have hcl (a b : ℝ) : |clamp a-clamp b| ≤ |a-b| :=
    (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_min_sub_min_le_max a M b M).trans (by simp))
  refine ⟨fun t => clamp (g t), L, hL, ?_, ?_, ?_, ?_⟩
  · exact (hg.min continuous_const).max continuous_const
  · intro x
    have hm := (abs_nonneg _).trans (hM x)
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  · exact fun x y r hr => (hcl _ _).trans (hb x y r hr)
  · intro x hx
    have hfix : clamp (f x) = f x :=
      (congrArg (fun y => max y (-M)) (min_eq_left (abs_le.mp (hM x)).2)).trans
        (max_eq_left (abs_le.mp (hM x)).1)
    rw [← hfix]
    refine (hcl _ _).trans ?_
    have hs := (ContinuousMap.dist_lt_iff hε).mp hdist ⟨x,hx⟩
    rw [hG, Real.dist_eq] at hs
    exact hs.le

end Hide801
