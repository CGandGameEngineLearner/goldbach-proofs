import Mathlib

private theorem lattice_bound (i j : ℤ) :
    |(i : ℝ)| ≤ (i : ℝ)^2 - (i : ℝ) * j + (j : ℝ)^2 := by
  have h (t : ℤ) : (t : ℝ) ≤ (t : ℝ)^2 := by exact_mod_cast Int.le_self_sq t
  have h₁ := h (i-j)
  have h₂ := h (j-i)
  have h₃ := h (-i)
  have h₄ := h (-j)
  push_cast at h₁ h₂ h₃ h₄
  exact abs_le.mpr ⟨by linarith only [h₂, h₃, h₄], by linarith only [h₁, h i, h j]⟩

private theorem hex_split (x y : ℝ) :
    let c := max |x| (max |y| |x-y|)
    |x| + |y| = c ∨ |x-y| + |y| = c ∨ |x| + |y-x| = c := by
  rw [abs_sub_comm y x]
  simp only [abs_eq_max_neg]
  grind

set_option maxHeartbeats 900000 in
theorem Conjectures.EdgePublic.TypeiiHexagonalFiniteModeEnergyCost : (by
  classical
  exact (let D := fun k : ℤ × ℤ => (k.1 : ℝ)^2 - (k.1 : ℝ) * k.2 + (k.2 : ℝ)^2
let ok := fun S : Finset (ℤ × ℤ) => ∀ k ∈ S, 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)
let det := fun a : Fin 4 → ℝ => a 0 * a 3 - a 1 * a 2
let cost := fun (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 4 → ℝ) =>
  ∑ k ∈ S, (∑ j : Fin 4, (A k j)^2) / 2
let shift := fun (p : ℤ × ℤ → ℤ) (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 4 → ℝ) =>
  ∑ k ∈ S, (p k : ℝ) * det (A k) / D k
let H := fun x y : ℝ => max |x| (max |y| |x-y|)
(∀ S A, ok S → H (shift Prod.fst S A) (shift Prod.snd S A) ≤ cost S A) ∧
  ∀ x y : ℝ, ∃ (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 4 → ℝ),
    ok S ∧ S.card ≤ 2 ∧ (∀ k ∈ S, D k = 1) ∧
    shift Prod.fst S A = x ∧ shift Prod.snd S A = y ∧ cost S A = H x y)) := by
  intro D ok det cost shift H
  have db (k : ℤ × ℤ) : |(k.1 : ℝ)| ≤ D k ∧ |(k.2 : ℝ)| ≤ D k ∧
      |(k.1 : ℝ) - k.2| ≤ D k := by
    refine ⟨lattice_bound k.1 k.2, ?_, ?_⟩
    · dsimp [D]
      linarith only [lattice_bound k.2 k.1]
    · have h := lattice_bound (k.1-k.2) k.1
      push_cast at h
      dsimp [D]
      linarith only [h]
  constructor
  · intro S A hs
    have hdet (a : Fin 4 → ℝ) : |det a| ≤ (∑ j : Fin 4, (a j)^2) / 2 := by
      simp only [det, Fin.sum_univ_four]
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (a 0 + a 3), sq_nonneg (a 1 - a 2)],
        by linarith only [sq_nonneg (a 0 - a 3), sq_nonneg (a 1 + a 2)]⟩
    have bound (p : ℤ × ℤ → ℝ) (hp : ∀ k, |p k| ≤ D k) :
        |∑ k ∈ S, p k * det (A k) / D k| ≤ cost S A := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k hk
      have hd : 0 < D k := by
        rcases hs k hk with h | h
        · exact (abs_pos.mpr (ne_of_gt (show 0 < (k.1 : ℝ) by exact_mod_cast h))).trans_le
            (db k).1
        · exact (abs_pos.mpr (ne_of_gt (show 0 < (k.2 : ℝ) by exact_mod_cast h.2))).trans_le
            (db k).2.1
      rw [abs_div, abs_mul, abs_of_pos hd]
      apply le_trans _ (hdet (A k))
      rw [div_le_iff₀ hd, mul_comm |det (A k)|]
      exact mul_le_mul_of_nonneg_right (hp k) (abs_nonneg _)
    refine max_le (bound (fun k => k.1) fun k => (db k).1)
      (max_le (bound (fun k => k.2) fun k => (db k).2.1) ?_)
    dsimp only [shift]
    simp_rw [← Finset.sum_sub_distrib, ← sub_div, ← sub_mul]
    exact bound (fun k => (k.1 : ℝ) - k.2) fun k => (db k).2.2
  intro x y
  let B := fun t : ℝ => ![Real.sqrt |t|, 0, 0, if 0 ≤ t then Real.sqrt |t| else -Real.sqrt |t|]
  have detB (t : ℝ) : det (B t) = t := by
    by_cases ht : 0 ≤ t
    · simp [det, B, ht, Real.mul_self_sqrt, abs_of_nonneg ht]
    · have ht' := lt_of_not_ge ht
      simp [det, B, ht, Real.mul_self_sqrt, abs_of_neg ht', ht'.le]
  have costB (t : ℝ) : (∑ j : Fin 4, (B t j)^2) / 2 = |t| := by
    have h := Real.sq_sqrt (abs_nonneg t)
    by_cases ht : 0 ≤ t <;> simp [B, Fin.sum_univ_four, ht, h]
  have build (u v : ℤ × ℤ) (s t : ℝ) (hne : v ≠ u) (ho : ok {u,v})
      (hu : D u = 1) (hv : D v = 1)
      (hx : (u.1 : ℝ) * s + (v.1 : ℝ) * t = x)
      (hy : (u.2 : ℝ) * s + (v.2 : ℝ) * t = y)
      (hc : |s| + |t| = H x y) :
      ∃ (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 4 → ℝ), ok S ∧ S.card ≤ 2 ∧
        (∀ k ∈ S, D k = 1) ∧ shift Prod.fst S A = x ∧ shift Prod.snd S A = y ∧
        cost S A = H x y := by
    let A := fun k : ℤ × ℤ => if k = u then B s else B t
    refine ⟨{u,v}, A, ho, by simp [hne.symm], ?_, ?_, ?_, ?_⟩
    · simp [hu, hv]
    · simpa [shift, A, hne, hne.symm, hu, hv, detB] using hx
    · simpa [shift, A, hne, hne.symm, hu, hv, detB] using hy
    · simpa [cost, A, hne, hne.symm, costB] using hc
  rcases hex_split x y with hc | hc | hc
  · exact build (1,0) (0,1) x y (by decide) (by simp [ok]; omega) (by norm_num [D])
      (by norm_num [D]) (by simp) (by simp) hc
  · exact build (1,0) (1,1) (x-y) y (by decide) (by simp [ok]; omega) (by norm_num [D])
      (by norm_num [D]) (by simp) (by simp) hc
  · exact build (1,1) (0,1) x (y-x) (by decide) (by simp [ok]; omega) (by norm_num [D])
      (by norm_num [D]) (by simp) (by simp) hc
