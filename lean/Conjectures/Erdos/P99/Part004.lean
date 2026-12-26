import Mathlib
import Conjectures.Erdos.P99.Part001

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Poly.Runs
open scoped Classical
namespace E99Hoop
theorem exists_disjoint_third (S : Finset (ℤ × ℤ)) (hS : ∀ Q ∈ S, Q.1 ≤ Q.2) :
    ∃ T ⊆ S, (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint (Finset.Icc P.1 P.2) (Finset.Icc Q.1 Q.2)) ∧
      ((S.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) ≤ 3 * ∑ Q ∈ T, (Q.2 - Q.1 + 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun Q => Q.2 - Q.1) hne
    set S' := S.filter fun Q => Disjoint (Finset.Icc M.1 M.2) (Finset.Icc Q.1 Q.2) with hS'
    have hMM := hS M hM
    have hMS' : M ∉ S' := by
      intro h
      have h1 := (Finset.mem_filter.1 h).2
      rw [disjoint_self, Finset.bot_eq_empty, Finset.Icc_eq_empty_iff] at h1
      exact h1 hMM
    have hss : S' ⊂ S := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨M, hM, hMS'⟩
    obtain ⟨T, hTS, hTd, hTc⟩ := ih S' hss fun Q hQ => hS Q (Finset.mem_filter.1 hQ).1
    have hMT : M ∉ T := fun h => hMS' (hTS h)
    refine ⟨insert M T, ?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact hM
      · exact (Finset.mem_filter.1 (hTS hQ)).1
    · intro P hP Q hQ hPQ
      rcases Finset.mem_insert.1 hP with hP' | hP' <;> rcases Finset.mem_insert.1 hQ with hQ' | hQ'
      · exact absurd (hP'.trans hQ'.symm) hPQ
      · rw [hP']
        exact (Finset.mem_filter.1 (hTS hQ')).2
      · rw [hQ']
        exact (Finset.mem_filter.1 (hTS hP')).2.symm
      · exact hTd P hP' Q hQ' hPQ
    · have hcov : (S.biUnion fun Q => Finset.Icc Q.1 Q.2) ⊆
          (S'.biUnion fun Q => Finset.Icc Q.1 Q.2) ∪ Finset.Icc (M.1 - (M.2 - M.1)) (M.2 + (M.2 - M.1)) := by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hx
        by_cases hd : Disjoint (Finset.Icc M.1 M.2) (Finset.Icc Q.1 Q.2)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, hd⟩, hxQ⟩)
        · apply Finset.mem_union_right
          obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.1 hd
          have hl := hmax Q hQ
          simp only [Finset.mem_Icc] at hxQ hy1 hy2 ⊢
          constructor <;> omega
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rw [Int.card_Icc] at h1
      rw [Finset.sum_insert hMT]
      have h2 : (((M.2 + (M.2 - M.1) + 1 - (M.1 - (M.2 - M.1))).toNat : ℕ) : ℤ) = 3 * (M.2 - M.1) + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      have h3 : ((S.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) ≤
          ((S'.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) + (3 * (M.2 - M.1) + 1) := by
        rw [← h2]
        exact_mod_cast h1
      linarith
theorem sum_Ico_steps (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) : ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have h1 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h1, Finset.sum_insert (by simp), ih]
    ring
theorem sum_turn_le {f : ℤ → ℝ} (hf : Monotone f) {A B : ℤ} (hAB : A ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ Q ∈ T, A ≤ Q.1 ∧ Q.1 ≤ Q.2 ∧ Q.2 ≤ B)
    (hd : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint (Finset.Icc P.1 P.2) (Finset.Icc Q.1 Q.2)) :
    ∑ Q ∈ T, (f Q.2 - f Q.1) ≤ f B - f A := by
  have h1 : ∑ Q ∈ T, (f Q.2 - f Q.1) = ∑ Q ∈ T, ∑ i ∈ Finset.Ico Q.1 Q.2, (f (i + 1) - f i) :=
    Finset.sum_congr rfl fun Q hQ => (sum_Ico_steps f (hT Q hQ).2.1).symm
  rw [h1, ← sum_Ico_steps f hAB, ← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨Q, hQ, hiQ⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨h2, h3, h4⟩ := hT Q hQ
      rw [Finset.mem_Ico] at hiQ ⊢
      omega
    · intro i _ _
      exact sub_nonneg.2 (hf (by omega))
  · intro P hP Q hQ hPQ
    exact (hd P hP Q hQ hPQ).mono Finset.Ico_subset_Icc_self Finset.Ico_subset_Icc_self
noncomputable def sharpSides (f : ℤ → ℝ) (c : ℝ) (A B : ℤ) : Finset ℤ :=
  (Finset.Icc A B).filter fun i => ∃ a b, A ≤ a ∧ a ≤ i ∧ i ≤ b ∧ b ≤ B ∧ c * ((b : ℝ) - a + 1) < f b - f a
theorem mem_sharpSides {f : ℤ → ℝ} {c : ℝ} {A B i : ℤ} :
    i ∈ sharpSides f c A B ↔ ∃ a b, A ≤ a ∧ a ≤ i ∧ i ≤ b ∧ b ≤ B ∧ c * ((b : ℝ) - a + 1) < f b - f a := by
  unfold sharpSides
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    exact ⟨⟨by omega, by omega⟩, a, b, h1, h2, h3, h4, h5⟩
theorem card_sharp_le {f : ℤ → ℝ} (hf : Monotone f) {c : ℝ} (hc : 0 ≤ c) {A B : ℤ} (hAB : A ≤ B) :
    c * ((sharpSides f c A B).card : ℝ) ≤ 3 * (f B - f A) := by
  set S : Finset (ℤ × ℤ) := (Finset.Icc A B ×ˢ Finset.Icc A B).filter
    fun Q => Q.1 ≤ Q.2 ∧ c * ((Q.2 : ℝ) - Q.1 + 1) < f Q.2 - f Q.1 with hS
  have hSm : ∀ Q ∈ S, A ≤ Q.1 ∧ Q.1 ≤ Q.2 ∧ Q.2 ≤ B ∧ c * ((Q.2 : ℝ) - Q.1 + 1) < f Q.2 - f Q.1 := by
    intro Q hQ
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hQ
    exact ⟨hQ.1.1.1, hQ.2.1, hQ.1.2.2, hQ.2.2⟩
  obtain ⟨T, hTS, hTd, hTc⟩ := exists_disjoint_third S fun Q hQ => (hSm Q hQ).2.1
  have h1 : (sharpSides f c A B).card ≤ (S.biUnion fun Q => Finset.Icc Q.1 Q.2).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := mem_sharpSides.1 hi
    refine Finset.mem_biUnion.2 ⟨(a, b), ?_, Finset.mem_Icc.2 ⟨h2, h3⟩⟩
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨h1, by simp only; omega⟩, ⟨by simp only; omega, h4⟩⟩, by simp only; omega, h5⟩
  have h2 : ((sharpSides f c A B).card : ℝ) ≤ 3 * ∑ Q ∈ T, ((Q.2 : ℝ) - Q.1 + 1) := by
    have h3 : ((sharpSides f c A B).card : ℤ) ≤ 3 * ∑ Q ∈ T, (Q.2 - Q.1 + 1) := le_trans (by exact_mod_cast h1) hTc
    exact_mod_cast h3
  have h3 : c * ∑ Q ∈ T, ((Q.2 : ℝ) - Q.1 + 1) ≤ ∑ Q ∈ T, (f Q.2 - f Q.1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Q hQ => (hSm Q (hTS hQ)).2.2.2.le
  have h4 := sum_turn_le hf hAB T (fun Q hQ => ⟨(hSm Q (hTS hQ)).1, (hSm Q (hTS hQ)).2.1, (hSm Q (hTS hQ)).2.2.1⟩) hTd
  have h5 := mul_le_mul_of_nonneg_left h2 hc
  linarith
end E99Hoop
end

section -- E99Hoop.SecOne.OppositeRoom
namespace E99Hoop.SecOne
open MeasureTheory Set Filter Topology
noncomputable section
theorem h_sq : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith
theorem h_gt : (0.86602 : ℝ) < Real.sqrt 3 / 2 := by
  have : (1.73204 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith
theorem h_lt : Real.sqrt 3 / 2 < (0.86603 : ℝ) := by
  have : Real.sqrt 3 < (1.73206 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith
theorem G_ge {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ Real.pi / 6) :
    0.1183 * l - 0.0174 ≤ (1 - Real.cos l) / 2 - Real.sqrt 3 / 2 * (l - Real.sin l) := by
  have hl : l ≤ 0.5236 := by linarith [Real.pi_lt_d4]
  have hc := (abs_le.1 (Real.cos_bound (x := l) (by rw [abs_of_nonneg h0]; linarith))).2
  rw [abs_of_nonneg h0] at hc
  have hs := Real.sin_ge_sub_cube h0
  have hs1 := Real.sin_le h0
  have h3 : Real.sqrt 3 / 2 * (l - Real.sin l) ≤ 0.86603 * (l ^ 3 / 6) :=
    mul_le_mul h_lt.le (by linarith) (by linarith) (by norm_num)
  have hB : 0 ≤ 1 / 4 - 0.86603 / 6 * (l + 0.7) - 5 / 192 * (l ^ 2 + 0.7 * l + 0.3675) := by nlinarith
  have := mul_nonneg (sq_nonneg (l - 0.35)) hB
  nlinarith
theorem sin_sub_ge {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) (hul : u + l ≤ Real.pi / 6) :
    (1 - Real.cos l) / 2 + Real.sqrt 3 / 2 * Real.sin l ≤ Real.sin (u + l) - Real.sin u := by
  have e1 : Real.sin (u + l) - Real.sin u = 2 * Real.sin (l / 2) * Real.cos (u + l / 2) := by
    have h := Real.sin_sub_sin (u + l) u
    have a1 : (u + l - u) / 2 = l / 2 := by ring
    have a2 : (u + l + u) / 2 = u + l / 2 := by ring
    rw [a1, a2] at h
    linarith
  have e2 : (1 - Real.cos l) / 2 + Real.sqrt 3 / 2 * Real.sin l =
      2 * Real.sin (l / 2) * Real.cos (Real.pi / 6 - l / 2) := by
    have h := Real.sin_sub_sin (Real.pi / 6) (Real.pi / 6 - l)
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
    have a1 : (Real.pi / 6 - (Real.pi / 6 - l)) / 2 = l / 2 := by ring
    have a2 : (Real.pi / 6 + (Real.pi / 6 - l)) / 2 = Real.pi / 6 - l / 2 := by ring
    rw [a1, a2] at h
    ring_nf at h ⊢
    linarith
  rw [e1, e2]
  have hp := Real.pi_pos
  apply mul_le_mul_of_nonneg_left
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := l / 2) (by linarith) (by linarith)
    linarith
theorem arc_ge {α a b : ℝ} (hab : a < b) (hlo : α - Real.pi / 6 ≤ a) (hhi : b ≤ α + Real.pi / 6)
    (hside : α ≤ a ∨ b ≤ α) :
    0.1183 * (b - a) - 0.0174 ≤ ∫ θ in a..b, (Real.cos (θ - α) - Real.sqrt 3 / 2) := by
  have hI : ∫ θ in a..b, (Real.cos (θ - α) - Real.sqrt 3 / 2) =
      Real.sin (b - α) - Real.sin (a - α) - Real.sqrt 3 / 2 * (b - a) := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => Real.cos (θ - α)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right (fun x => Real.cos x), integral_cos,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hI]
  rcases hside with hs | hs
  · have h1 := sin_sub_ge (u := a - α) (l := b - a) (by linarith) (by linarith) (by linarith)
    have h2 := G_ge (l := b - a) (by linarith) (by linarith)
    rw [show a - α + (b - a) = b - α by ring] at h1
    linarith
  · have h1 := sin_sub_ge (u := α - b) (l := b - a) (by linarith) (by linarith) (by linarith)
    have h2 := G_ge (l := b - a) (by linarith) (by linarith)
    rw [show α - b + (b - a) = -(a - α) by ring, show α - b = -(b - α) by ring, Real.sin_neg,
      Real.sin_neg] at h1
    linarith
def arc (a b : ℝ) : Set ℝ := {θ | ∃ k : ℤ, a ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b}
theorem measurableSet_arc (a b : ℝ) : MeasurableSet (arc a b) := by
  have : arc a b = ⋃ k : ℤ, {θ : ℝ | a ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b} := by
    ext θ; simp [arc]
  rw [this]
  refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  have hc : Continuous fun θ : ℝ => θ + k * (2 * Real.pi) := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
theorem arc_add_two_pi (a b θ : ℝ) : θ + 2 * Real.pi ∈ arc a b ↔ θ ∈ arc a b := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨k + 1, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - 1, ?_, ?_⟩ <;> push_cast <;> linarith
theorem intervalIntegrable_arc {g : ℝ → ℝ} (hg : Continuous g) (a b c d : ℝ) :
    IntervalIntegrable ((arc a b).indicator g) volume c d :=
  ⟨(hg.intervalIntegrable c d).1.indicator (measurableSet_arc a b),
    (hg.intervalIntegrable c d).2.indicator (measurableSet_arc a b)⟩
theorem integral_arc {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ a + 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (arc a b).indicator g θ = ∫ θ in a..b, g θ := by
  have hp := Real.pi_pos
  have hP : Function.Periodic ((arc a b).indicator g) (2 * Real.pi) := by
    intro θ
    by_cases h : θ ∈ arc a b
    · rw [indicator_of_mem h, indicator_of_mem ((arc_add_two_pi a b θ).2 h), hper]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((arc_add_two_pi a b θ).1 h'))]
  have h1 := hP.intervalIntegral_add_eq 0 a
  rw [zero_add] at h1
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_arc hg a b a b)
    (intervalIntegrable_arc hg a b b (a + 2 * Real.pi))]
  have h2 : ∫ θ in b..(a + 2 * Real.pi), (arc a b).indicator g θ = 0 := by
    apply intervalIntegral.integral_zero_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a + 2 * Real.pi := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le hb] at hxI
    have hlt : x < a + 2 * Real.pi := lt_of_le_of_ne hxI.2 hx
    apply indicator_of_notMem
    rintro ⟨k, k1, k2⟩
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [hxI.1]
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
  rw [h2, add_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hm : x ∈ arc a b := ⟨0, by simpa using hx.1, by simpa using hx.2⟩
  exact indicator_of_mem hm g
theorem le_of_dense {D : Set ℝ} (hD : Dense D) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ D, f x ≤ g x) (x : ℝ) : f x ≤ g x :=
  (isClosed_le hf hg).closure_subset_iff.2 (fun y hy => h y hy) (hD x)
theorem card_const_of_gap {D : Set ℝ} (hD : Dense D) {H : ℝ → ℝ} (hH : Continuous H) (c : ℝ → ℕ)
    (h1 : ∀ θ ∈ D, Real.sqrt 3 / 2 * c θ ≤ H θ)
    (h2 : ∀ θ ∈ D, H θ ≤ Real.sqrt 3 / 2 * c θ + (1 - Real.sqrt 3 / 2)) :
    ∀ θ ∈ D, ∀ θ' ∈ D, c θ ≤ c θ' := by
  intro θ hθ θ' hθ'
  by_contra hlt
  have hc : (c θ' : ℝ) + 1 ≤ c θ := by exact_mod_cast (by omega : c θ' + 1 ≤ c θ)
  have hh := h_gt
  set h := Real.sqrt 3 / 2
  have a1 := h1 θ hθ
  have a2 := h2 θ' hθ'
  have a3 : h * (c θ' + 1) ≤ h * c θ := mul_le_mul_of_nonneg_left hc (by linarith)
  obtain ⟨t, ht⟩ : h * c θ' + 1 / 2 ∈ range H :=
    mem_range_of_exists_le_of_exists_ge hH ⟨θ', by linarith⟩ ⟨θ, by linarith⟩
  have hO : IsOpen (H ⁻¹' Ioo (h * c θ' + (1 - h)) (h * (c θ' + 1))) := isOpen_Ioo.preimage hH
  obtain ⟨u, hu, huD⟩ := hD.inter_open_nonempty _ hO
    ⟨t, by simp only [mem_preimage, mem_Ioo, ht]; constructor <;> linarith⟩
  have b1 := h1 u huD
  have b2 := h2 u huD
  obtain ⟨u1, u2⟩ := hu
  rcases le_or_gt (c u) (c θ') with hk | hk
  · have : (c u : ℝ) ≤ c θ' := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ h)
    linarith
  · have : (c θ' : ℝ) + 1 ≤ c u := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ h)
    linarith
theorem eventually_not_small (c : ℝ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ¬ (Real.sqrt 3 / 2 < Real.cos (c + x) ∧
      Real.cos (c + x) - Real.sqrt 3 / 2 ≤ 1 - Real.cos x) := by
  have hh := h_gt
  have hh' := h_lt
  have hq := h_sq
  set h := Real.sqrt 3 / 2
  rcases lt_trichotomy (Real.cos c) h with hc | hc | hc
  · have hcont : Continuous fun x => Real.cos (c + x) := by fun_prop
    have : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos (c + x) < h :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hc)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx h2
    linarith [h2.1]
  · have hs : (Real.sin c - 1 / 2) * (Real.sin c + 1 / 2) = 0 := by
      have := Real.sin_sq_add_cos_sq c
      rw [hc] at this
      nlinarith
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 0.1 by norm_num)] with x hx
    rintro ⟨h2, h3⟩
    obtain ⟨x0, x1⟩ := hx
    rw [Real.cos_add, hc] at h2 h3
    have k1 := Real.cos_le_one x
    have k2 := Real.one_sub_sq_div_two_le_cos (x := x)
    have k3 := Real.sin_ge_sub_cube x0.le
    have k4 : 0 < x - x ^ 3 / 6 := by nlinarith [mul_pos x0 x0]
    rcases mul_eq_zero.1 hs with h4 | h4
    · have h5 : Real.sin c = 1 / 2 := by linarith
      rw [h5] at h2
      nlinarith
    · have h5 : Real.sin c = -(1 / 2) := by linarith
      rw [h5] at h3
      have k5 : (1 + h) * (1 - Real.cos x) ≤ 2 * (x ^ 2 / 2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith [mul_pos x0 x0]
  · have hcont : Continuous fun x => Real.cos (c + x) - h - (1 - Real.cos x) := by fun_prop
    have : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Real.cos (c + x) - h - (1 - Real.cos x) :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hc)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx h2
    linarith [h2.2]
theorem periodic_int {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (k : ℤ) (θ : ℝ) :
    θ ∈ Z ↔ θ + k * (2 * Real.pi) ∈ Z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [ih, hZper]; push_cast; ring_nf
  | pred n ih =>
    rw [ih, hZper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))]; push_cast; ring_nf
theorem countable_of_periodic {Z : Set ℝ} (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) : Z.Countable := by
  have hsub : Z ⊆ ⋃ k : ℤ, (fun x : ℝ => x - k * (2 * Real.pi)) '' (Z ∩ Icc 0 (2 * Real.pi)) := by
    intro θ hθ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
    rw [zsmul_eq_mul, zero_add] at hk
    exact mem_iUnion.2 ⟨k, θ + k * (2 * Real.pi), ⟨(periodic_int hZper k θ).1 hθ, hk.1, hk.2.le⟩, by simp⟩
  exact (countable_iUnion fun k => (hZ.countable.image _)).mono hsub
theorem cos_gt_of_mem_arc {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) {α a b θ : ℝ}
    (hlo : α - Real.pi / 6 ≤ a) (hhi : b ≤ α + Real.pi / 6) (ha : a ∈ Z) (hb : b ∈ Z) (hθ : θ ∉ Z)
    (h : θ ∈ arc a b) : Real.sqrt 3 / 2 < Real.cos (θ - α) := by
  obtain ⟨k, k1, k2⟩ := h
  have hk := mt (periodic_int hZper k θ).2 hθ
  have l1 : a < θ + k * (2 * Real.pi) := lt_of_le_of_ne k1 fun h => hk (h ▸ ha)
  have l2 : θ + k * (2 * Real.pi) < b := lt_of_le_of_ne k2 fun h => hk (h ▸ hb)
  have e1 : Real.cos (θ - α) = Real.cos (θ + k * (2 * Real.pi) - α) := by
    rw [← Real.cos_add_int_mul_two_pi (θ - α) k]; congr 1; ring
  rw [e1, ← Real.cos_abs, ← Real.cos_pi_div_six]
  have hp := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
theorem exists_opposite_room (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N))
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hab : ∀ j, a j < b j) (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z) (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j))
    (hN : (N : ℤ) ≤ 2 * m + 7) (hm : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) :
    ∃ θ, θ ∉ Z ∧ θ + Real.pi ∉ Z ∧
      1 - Real.sqrt 3 / 2 < (H θ - Real.sqrt 3 / 2 * (S θ).card) +
        (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) := by
  by_contra hcon
  push Not at hcon
  have hp := Real.pi_pos
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hh := h_gt
  have hh' := h_lt
  have hterm : ∀ θ ∉ Z, ∀ j ∈ S θ, Real.sqrt 3 / 2 < Real.cos (θ - α j) := fun θ hθ j hj =>
    cos_gt_of_mem_arc hZper (hlo j) (hhi j) (hends j).1 (hends j).2 hθ ((hS θ hθ j).1 hj)
  have hs_sum : ∀ θ ∉ Z, H θ - Real.sqrt 3 / 2 * (S θ).card =
      ∑ j ∈ S θ, (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    intro θ hθ
    rw [hH θ hθ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hs_ge : ∀ θ ∉ Z, ∀ j ∈ S θ, Real.cos (θ - α j) - Real.sqrt 3 / 2 ≤
      H θ - Real.sqrt 3 / 2 * (S θ).card := by
    intro θ hθ j hj
    rw [hs_sum θ hθ]
    exact Finset.single_le_sum (f := fun j => Real.cos (θ - α j) - Real.sqrt 3 / 2)
      (fun i hi => (sub_pos.2 (hterm θ hθ i hi)).le) hj
  have hs_pos : ∀ θ ∉ Z, 0 < H θ - Real.sqrt 3 / 2 * (S θ).card := by
    intro θ hθ
    obtain ⟨j, hj⟩ := hne θ hθ
    exact lt_of_lt_of_le (sub_pos.2 (hterm θ hθ j hj)) (hs_ge θ hθ j hj)
  have hZc := countable_of_periodic hZ hZper
  set W : Set ℝ := Z ∪ (fun x => x + Real.pi) ⁻¹' Z with hW
  have hWc : W.Countable := hZc.union (hZc.preimage (add_left_injective Real.pi))
  have hD : Dense Wᶜ := hWc.dense_compl ℝ
  have hD1 : ∀ θ ∈ Wᶜ, θ ∉ Z := fun θ hθ h => hθ (Or.inl h)
  have hD2 : ∀ θ ∈ Wᶜ, θ + Real.pi ∉ Z := fun θ hθ h => hθ (Or.inr h)
  have hD3 : ∀ θ ∈ Wᶜ, θ + Real.pi ∈ Wᶜ := by
    rintro θ hθ (h | h)
    · exact hD2 θ hθ h
    · refine hD1 θ hθ ((hZper θ).2 ?_)
      have h' : θ + Real.pi + Real.pi ∈ Z := h
      rwa [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring]
  have hconst := card_const_of_gap hD hHc (fun θ => (S θ).card)
    (fun θ hθ => by linarith [hs_pos θ (hD1 θ hθ)])
    (fun θ hθ => by linarith [hs_pos _ (hD2 θ hθ), hcon θ (hD1 θ hθ) (hD2 θ hθ)])
  obtain ⟨θ₀, hθ₀⟩ := hD.nonempty
  obtain ⟨r, hr⟩ : ∃ r, r = (S θ₀).card := ⟨_, rfl⟩
  have hcard : ∀ θ ∈ Wᶜ, (S θ).card = r := fun θ hθ =>
    hr ▸ le_antisymm (hconst θ hθ θ₀ hθ₀) (hconst θ₀ hθ₀ θ hθ)
  have hr1 : 1 ≤ r := hr ▸ Finset.card_pos.2 (hne θ₀ (hD1 θ₀ hθ₀))
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hup : ∀ θ, H θ + H (θ + Real.pi) ≤ 2 * (Real.sqrt 3 / 2) * r + (1 - Real.sqrt 3 / 2) := by
    refine le_of_dense hD (by fun_prop) (by fun_prop) fun θ hθ => ?_
    have := hcon θ (hD1 θ hθ) (hD2 θ hθ)
    rw [hcard θ hθ, hcard _ (hD3 θ hθ)] at this
    linarith
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ ≤
      Real.pi * (2 * (Real.sqrt 3 / 2) * r + (1 - Real.sqrt 3 / 2)) := by
    have e1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ = ∫ θ in (0 : ℝ)..Real.pi, (H θ + H (θ + Real.pi)) := by
      rw [intervalIntegral.integral_add (hHc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => H (θ + Real.pi)).intervalIntegrable _ _),
        intervalIntegral.integral_comp_add_right H, zero_add, ← two_mul,
        intervalIntegral.integral_add_adjacent_intervals (hHc.intervalIntegrable _ _)
          (hHc.intervalIntegrable _ _)]
    rw [e1]
    have c1 : Continuous fun θ => H θ + H (θ + Real.pi) := by fun_prop
    have c2 : Continuous fun _ : ℝ => 2 * (Real.sqrt 3 / 2) * (r : ℝ) + (1 - Real.sqrt 3 / 2) := continuous_const
    have := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := Real.pi) hp.le
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) (fun θ _ => hup θ)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have hN18 : (N : ℝ) ≤ 18 * r := by
    have hNr : (N : ℝ) ≤ 2 * m + 7 := by exact_mod_cast hN
    have hmr := hm.trans hint
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · have hr' : r = 1 := by omega
      subst hr'
      have : (m : ℝ) < 6 := by push_cast at hmr; nlinarith
      have hm5 : m < 6 := by exact_mod_cast this
      have : (N : ℤ) ≤ 18 := by omega
      have : (N : ℝ) ≤ 18 := by exact_mod_cast this
      simpa using this
    · have h2' : (2 : ℝ) ≤ r := by exact_mod_cast h2
      have k1 : Real.pi * (Real.sqrt 3 / 2) ≤ 2.7208 := by nlinarith
      have k2 : Real.pi * (1 - Real.sqrt 3 / 2) ≤ 0.43 := by nlinarith
      have k3 := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ r)
      nlinarith
  have hside : ∀ j, α j ≤ a j ∨ b j ≤ α j := by
    intro j
    by_contra hj
    push Not at hj
    obtain ⟨j1, j2⟩ := hj
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < b j - α j ∧ ∀ i, ¬ (Real.sqrt 3 / 2 < Real.cos (α j + Real.pi - α i + x) ∧
        Real.cos (α j + Real.pi - α i + x) - Real.sqrt 3 / 2 ≤ 1 - Real.cos x) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 j2), eventually_all.2 fun i : Fin N =>
        eventually_not_small (α j + Real.pi - α i)] with x h1 h2
      exact ⟨h1.2, h2⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨θ, hθI, hθ⟩ := hD.inter_open_nonempty (Ioo (α j) (α j + u)) isOpen_Ioo
      (nonempty_Ioo.2 (by linarith [mem_Ioi.1 hu]))
    obtain ⟨g1, g2⟩ := hsub (show θ - α j ∈ Ioo 0 u from ⟨by linarith [hθI.1], by linarith [hθI.2]⟩)
    have hjS : j ∈ S θ := (hS θ (hD1 θ hθ) j).2 ⟨0, by push_cast; linarith [hθI.1], by push_cast; linarith⟩
    obtain ⟨i, hi⟩ := hne _ (hD2 θ hθ)
    have t1 := hs_ge θ (hD1 θ hθ) j hjS
    have t2 := hs_ge _ (hD2 θ hθ) i hi
    have t3 := hterm _ (hD2 θ hθ) i hi
    have t4 := hcon θ (hD1 θ hθ) (hD2 θ hθ)
    have e1 : α j + Real.pi - α i + (θ - α j) = θ + Real.pi - α i := by ring
    refine g2 i ?_
    rw [e1]
    exact ⟨t3, by linarith⟩
  have hae : ∀ᵐ θ : ℝ ∂volume, θ ∈ Wᶜ := by
    rw [ae_iff]
    simpa using hWc.measure_zero volume
  have hind : ∀ θ ∈ Wᶜ, ∀ g : Fin N → ℝ → ℝ, ∑ j, (arc (a j) (b j)).indicator (g j) θ = ∑ j ∈ S θ, g j θ := by
    intro θ hθ g
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S θ)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ S θ), add_zero]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : θ ∈ arc (a j) (b j) := (hS θ (hD1 θ hθ) j).1 hj
      exact indicator_of_mem hj' _
    · intro j hj
      have hj' : θ ∉ arc (a j) (b j) := fun h' => (Finset.mem_filter.1 hj).2 ((hS θ (hD1 θ hθ) j).2 h')
      exact indicator_of_notMem hj' _
  have hlen : ∑ j, (b j - a j) = 2 * Real.pi * r := by
    have e1 : ∀ j, b j - a j = ∫ θ in (0 : ℝ)..(2 * Real.pi), (arc (a j) (b j)).indicator (fun _ => (1 : ℝ)) θ := by
      intro j
      rw [integral_arc continuous_const (fun _ => rfl) (hab j).le (by linarith [hlo j, hhi j])]
      simp
    rw [Finset.sum_congr rfl fun j _ => e1 j,
      ← intervalIntegral.integral_finsetSum fun j _ => intervalIntegrable_arc continuous_const _ _ _ _]
    have e2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j, (arc (a j) (b j)).indicator (fun _ => (1 : ℝ)) θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (r : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with θ hθ _
      rw [hind θ hθ fun _ _ => 1, Finset.sum_const, hcard θ hθ]
      simp
    rw [e2, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hHint : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ = 2 * Real.pi * (Real.sqrt 3 / 2 * r) +
      ∑ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    have hc : ∀ j, Continuous fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2 := fun j => by fun_prop
    have e1 : ∀ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2) θ := by
      intro j
      refine (integral_arc (hc j) (fun θ => ?_) (hab j).le (by linarith [hlo j, hhi j])).symm
      rw [show θ + 2 * Real.pi - α j = θ - α j + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hii : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        ((arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2)) volume 0 (2 * Real.pi) :=
      fun j _ => intervalIntegrable_arc (hc j) _ _ _ _
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← intervalIntegral.integral_finsetSum hii]
    have e2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j,
        (arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2) θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (H θ - Real.sqrt 3 / 2 * r) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with θ hθ _
      rw [hind θ hθ fun j θ => Real.cos (θ - α j) - Real.sqrt 3 / 2, ← hs_sum θ (hD1 θ hθ), hcard θ hθ]
    rw [e2, intervalIntegral.integral_sub (hHc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hlow : 0.1183 * (2 * Real.pi * r) - 0.0174 * N ≤
      ∑ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    calc 0.1183 * (2 * Real.pi * r) - 0.0174 * N = ∑ j, (0.1183 * (b j - a j) - 0.0174) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlen]
          simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => arc_ge (hab j) (hlo j) (hhi j) (hside j)
  have f1 : Real.pi * (1 - Real.sqrt 3 / 2) ≤ 0.4211 := by nlinarith
  have f2 : (0.43 : ℝ) * r ≤ 0.1183 * (2 * Real.pi * r) - 0.0174 * (18 * r) := by nlinarith
  nlinarith
theorem opposite_room_instance : ∃ (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ)
    (S : ℝ → Finset (Fin N)), 0 < N ∧ (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite ∧ (∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) ∧
    (∀ j, a j < b j) ∧ (∀ j, α j - Real.pi / 6 ≤ a j) ∧ (∀ j, b j ≤ α j + Real.pi / 6) ∧
    (∀ j, a j ∈ Z ∧ b j ∈ Z) ∧ Continuous H ∧ Function.Periodic H (2 * Real.pi) ∧
    (∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j) ∧
    (∀ θ ∉ Z, (S θ).Nonempty) ∧ (∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) ∧
    (N : ℤ) ≤ 2 * m + 7 ∧ (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := by
  classical
  have hp := Real.pi_pos
  let Z : Set ℝ := {θ | ∃ n : ℤ, θ = Real.pi / 6 + n * (Real.pi / 3)}
  let α : Fin 6 → ℝ := fun j => ((j : ℕ) : ℝ) * (Real.pi / 3)
  let S : ℝ → Finset (Fin 6) := fun θ => Finset.univ.filter fun j =>
    ∃ k : ℤ, α j - Real.pi / 6 ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ α j + Real.pi / 6
  let H : ℝ → ℝ := fun θ => Real.cos (Real.arccos (Real.cos (6 * θ)) / 6)
  have hnear : ∀ θ : ℝ, ∃ n : ℤ, n * (Real.pi / 3) - Real.pi / 6 ≤ θ ∧ θ ≤ n * (Real.pi / 3) + Real.pi / 6 := by
    intro θ
    have h := abs_le.1 (abs_sub_round (θ / (Real.pi / 3)))
    have e : θ = θ / (Real.pi / 3) * (Real.pi / 3) := by field_simp
    refine ⟨round (θ / (Real.pi / 3)), ?_, ?_⟩ <;> nlinarith [h.1, h.2]
  have hstrict : ∀ θ ∉ Z, ∀ n : ℤ, n * (Real.pi / 3) - Real.pi / 6 ≤ θ → θ ≤ n * (Real.pi / 3) + Real.pi / 6 →
      n * (Real.pi / 3) - Real.pi / 6 < θ ∧ θ < n * (Real.pi / 3) + Real.pi / 6 := by
    intro θ hθ n h1 h2
    refine ⟨lt_of_le_of_ne h1 fun h => hθ ⟨n - 1, ?_⟩, lt_of_le_of_ne h2 fun h => hθ ⟨n, ?_⟩⟩
    · push_cast; linarith
    · linarith
  have hkey : ∀ θ ∉ Z, ∃ j : Fin 6, S θ = {j} ∧ H θ = Real.cos (θ - α j) := by
    intro θ hθ
    obtain ⟨n, n1, n2⟩ := hnear θ
    obtain ⟨s1, s2⟩ := hstrict θ hθ n n1 n2
    have hlt : (n % 6).toNat < 6 := by omega
    have hdec : n = 6 * (n / 6) + (((n % 6).toNat : ℕ) : ℤ) := by omega
    have hdecR : (n : ℝ) = 6 * ((n / 6 : ℤ) : ℝ) + (((n % 6).toNat : ℕ) : ℝ) := by exact_mod_cast hdec
    refine ⟨⟨(n % 6).toNat, hlt⟩, ?_, ?_⟩
    · ext i
      simp only [S, α, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨k, k1, k2⟩
        obtain ⟨t1, t2⟩ := hstrict θ hθ ((i : ℕ) - 6 * k) (by push_cast; linarith) (by push_cast; linarith)
        push_cast at t1 t2
        have u1 : (n : ℝ) < ((i : ℕ) : ℝ) - 6 * k + 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have u2 : ((i : ℕ) : ℝ) - 6 * k < (n : ℝ) + 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have v1 : n < ((i : ℕ) : ℤ) - 6 * k + 1 := by exact_mod_cast u1
        have v2 : ((i : ℕ) : ℤ) - 6 * k < n + 1 := by exact_mod_cast u2
        have := i.2
        apply Fin.ext
        simp only
        omega
      · rintro rfl
        refine ⟨-(n / 6), ?_, ?_⟩ <;> simp only <;> push_cast at hdecR ⊢ <;> rw [hdecR] at n1 n2 <;> linarith
    · have e1 : Real.cos (6 * θ) = Real.cos |6 * θ - n * (2 * Real.pi)| := by
        rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
      have e2 : θ - ((n % 6).toNat : ℝ) * (Real.pi / 3) =
          (6 * θ - n * (2 * Real.pi)) / 6 + ((n / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hdecR]; ring
      simp only [H, α]
      rw [e1, Real.arccos_cos (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩), e2,
        Real.cos_add_int_mul_two_pi, ← Real.cos_abs ((6 * θ - n * (2 * Real.pi)) / 6), abs_div,
        abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  refine ⟨6, 0, α, fun j => α j - Real.pi / 6, fun j => α j + Real.pi / 6, H, Z, S, by norm_num, ?_, ?_,
    fun j => by linarith, fun j => le_rfl, fun j => le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · refine ((Set.finite_Icc (-1 : ℤ) 6).image fun n : ℤ => Real.pi / 6 + n * (Real.pi / 3)).subset ?_
    rintro θ ⟨⟨n, rfl⟩, h0, h1⟩
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · have : (-1 : ℝ) < n := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast this.le
    · have : (n : ℝ) < 6 := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast this.le
  · intro θ
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 6, by push_cast; ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨n - 6, by push_cast; linarith⟩
  · intro j
    exact ⟨⟨(j : ℕ) - 1, by simp only [α]; push_cast; ring⟩, ⟨(j : ℕ), by simp only [α]; push_cast; ring⟩⟩
  · exact Real.continuous_cos.comp ((Real.continuous_arccos.comp (by fun_prop)).div_const 6)
  · intro θ
    simp only [H]
    have : Real.cos (6 * (θ + 2 * Real.pi)) = Real.cos (6 * θ) := by
      rw [← Real.cos_add_int_mul_two_pi (6 * θ) 6]; congr 1; push_cast; ring
    rw [this]
  · intro θ _ j
    simp [S]
  · intro θ hθ
    obtain ⟨j, hj, -⟩ := hkey θ hθ
    rw [hj]
    exact Finset.singleton_nonempty j
  · intro θ hθ
    obtain ⟨j, hj, hj'⟩ := hkey θ hθ
    rw [hj, Finset.sum_singleton, hj']
  · rw [Int.cast_zero]
    refine intervalIntegral.integral_nonneg (by linarith) fun θ _ => ?_
    have h1 := Real.arccos_nonneg (Real.cos (6 * θ))
    have h2 := Real.arccos_le_pi (Real.cos (6 * θ))
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
end
end E99Hoop.SecOne
end

section -- E99Hoop.ShortRun.ColumnReal
open MeasureTheory Filter Set
open scoped Topology Convolution ContDiff
namespace E99Hoop.ShortRun.Bk
noncomputable section
def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem rad_pos (n : ℕ) : 0 < rad n := Nat.one_div_pos_of_nat
theorem rad_le_one (n : ℕ) : rad n ≤ 1 := by
  rw [rad, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
theorem tendsto_rad : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
def bmp (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := rad n / 2
  rOut := rad n
  rIn_pos := half_pos (rad_pos n)
  rIn_lt_rOut := half_lt_self (rad_pos n)
def ker (n : ℕ) : ℝ → ℝ := (bmp n).normed volume
theorem ker_nonneg (n : ℕ) (x : ℝ) : 0 ≤ ker n x := (bmp n).nonneg_normed x
theorem ker_contDiff (n : ℕ) : ContDiff ℝ 1 (ker n) := (bmp n).contDiff_normed
theorem ker_continuous (n : ℕ) : Continuous (ker n) := (ker_contDiff n).continuous
theorem ker_compact (n : ℕ) : HasCompactSupport (ker n) := (bmp n).hasCompactSupport_normed
theorem ker_integrable (n : ℕ) : Integrable (ker n) := (bmp n).integrable_normed
theorem ker_integral (n : ℕ) : ∫ x, ker n x = 1 := (bmp n).integral_normed
theorem ker_zero {n : ℕ} {x : ℝ} (hx : rad n ≤ |x|) : ker n x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support (ker n) := h
  rw [ker, (bmp n).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
  exact absurd h1 (not_lt.2 hx)
def prim (n : ℕ) (x : ℝ) : ℝ := ∫ u in (-2 : ℝ)..x, ker n u
theorem prim_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (prim n) (ker n x) x :=
  ((ker_continuous n).integral_hasStrictDerivAt (-2) x).hasDerivAt
theorem prim_contDiff (n : ℕ) : ContDiff ℝ 1 (prim n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (prim_hasDerivAt n x).differentiableAt, ?_⟩
  rw [show deriv (prim n) = ker n from funext fun x => (prim_hasDerivAt n x).deriv]
  exact ker_continuous n
theorem prim_mono (n : ℕ) : Monotone (prim n) :=
  monotone_of_deriv_nonneg (fun x => (prim_hasDerivAt n x).differentiableAt) fun x => by
    rw [(prim_hasDerivAt n x).deriv]
    exact ker_nonneg n x
theorem prim_low {n : ℕ} {x : ℝ} (hx : x ≤ -rad n) : prim n x = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ker_zero ?_)
  have h1 := rad_le_one n
  have h2 : u ≤ max (-2) x := hu.2
  have h3 : u ≤ -rad n := h2.trans (max_le (by linarith) hx)
  rw [abs_of_nonpos (by linarith [rad_pos n])]
  linarith
theorem prim_high {n : ℕ} {x : ℝ} (hx : rad n ≤ x) : prim n x = 1 := by
  have h1 := rad_le_one n
  have h2 := rad_pos n
  rw [prim, intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero, ker_integral]
  intro u hu
  apply ker_zero
  by_contra hcon
  rw [not_le, abs_lt] at hcon
  exact hu ⟨by linarith, by linarith⟩
theorem prim_nonneg (n : ℕ) (x : ℝ) : 0 ≤ prim n x := by
  have h := prim_mono n (min_le_left x (-rad n))
  rwa [prim_low (min_le_right _ _)] at h
theorem prim_le_one (n : ℕ) (x : ℝ) : prim n x ≤ 1 := by
  have h := prim_mono n (le_max_left x (rad n))
  rwa [prim_high (le_max_right _ _)] at h
def avg (n : ℕ) (A : Set ℝ) (p : ℝ) : ℝ := ∫ y in A, ker n (p - y)
theorem avg_eq (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (p : ℝ) :
    avg n A p = ((ker n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (A.indicator fun _ => (1 : ℝ))) p := by
  rw [convolution_lsmul_swap, avg, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ A <;> simp [hy]
theorem locallyIntegrable_ind {A : Set ℝ} (hA : MeasurableSet A) : LocallyIntegrable (A.indicator fun _ => (1 : ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator hA
theorem avg_continuous (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : Continuous (avg n A) := by
  rw [show avg n A = _ from funext fun p => avg_eq n hA p]
  exact (ker_compact n).continuous_convolution_left _ (ker_continuous n) (locallyIntegrable_ind hA)
theorem avg_tendsto {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ p : ℝ, Tendsto (fun n => avg n A p) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) p)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℝ)) (φ := bmp) (l := atTop) (K := 2)
    tendsto_rad (Eventually.of_forall fun n => by simp only [bmp]; linarith) (locallyIntegrable_ind hA)
  filter_upwards [h] with p hp
  exact hp.congr fun n => (avg_eq n hA p).symm
theorem ker_shift_integrable (n : ℕ) (p : ℝ) : Integrable fun y => ker n (p - y) := (ker_integrable n).comp_sub_left p
theorem avg_nonneg (n : ℕ) (A : Set ℝ) (p : ℝ) : 0 ≤ avg n A p := integral_nonneg fun _ => ker_nonneg n _
theorem avg_le_one (n : ℕ) (A : Set ℝ) (p : ℝ) : avg n A p ≤ 1 := by
  refine (setIntegral_le_integral (ker_shift_integrable n p) (Eventually.of_forall fun _ => ker_nonneg n _)).trans (le_of_eq ?_)
  rw [integral_sub_left_eq_self (fun y => ker n y) volume p, ker_integral]
def tst (n : ℕ) (p q : ℝ) (y : ℝ) : ℝ := prim n (q - y) - prim n (p - y)
theorem tst_hasDerivAt (n : ℕ) (p q y : ℝ) : HasDerivAt (tst n p q) (ker n (p - y) - ker n (q - y)) y := by
  have h : ∀ a : ℝ, HasDerivAt (fun y => prim n (a - y)) (-ker n (a - y)) y := fun a => by
    have h1 : HasDerivAt (fun y : ℝ => a - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub a
    have h2 := (prim_hasDerivAt n (a - y)).comp y h1
    exact h2.congr_deriv (by ring)
  refine ((h q).sub (h p)).congr_deriv ?_
  ring
theorem tst_contDiff (n : ℕ) (p q : ℝ) : ContDiff ℝ 1 (tst n p q) :=
  ((prim_contDiff n).comp (contDiff_const.sub contDiff_id)).sub ((prim_contDiff n).comp (contDiff_const.sub contDiff_id))
theorem tst_mem {n : ℕ} {p q : ℝ} (hpq : p ≤ q) (y : ℝ) : 0 ≤ tst n p q y ∧ tst n p q y ≤ 1 := by
  have h1 := prim_mono n (sub_le_sub_right hpq y)
  have h2 := prim_nonneg n (p - y)
  have h3 := prim_le_one n (q - y)
  unfold tst
  exact ⟨by linarith, by linarith⟩
theorem tst_tsupport {n : ℕ} {p q : ℝ} (hpq : p ≤ q) : tsupport (tst n p q) ⊆ Icc (p - rad n) (q + rad n) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  by_contra hcon
  apply hy
  rw [mem_Icc, not_and_or, not_le, not_le] at hcon
  unfold tst
  rcases hcon with h | h
  · rw [prim_high (by linarith), prim_high (by linarith), sub_self]
  · rw [prim_low (by linarith), prim_low (by linarith), sub_self]
theorem integral_deriv_tst (n : ℕ) (p q : ℝ) (A : Set ℝ) : ∫ y in A, deriv (tst n p q) y = avg n A p - avg n A q := by
  simp only [(tst_hasDerivAt n p q _).deriv]
  exact integral_sub (ker_shift_integrable n p).integrableOn (ker_shift_integrable n q).integrableOn
theorem exists_index {A : Set ℝ} (hA : MeasurableSet A) {y₁ y₂ : ℝ} (h1 : volume {y ∈ Ioo y₁ y₂ | y ∈ A} ≠ 0) (h2 : volume {y ∈ Ioo y₁ y₂ | y ∉ A} ≠ 0)
    {c : ℝ} (hc : c < 1) : ∃ (n : ℕ) (p q : ℚ), (y₁ < p - rad n ∧ (p : ℝ) + rad n < y₂) ∧ (y₁ < q - rad n ∧ (q : ℝ) + rad n < y₂) ∧ c < avg n A p - avg n A q := by
  have hpt : ∀ S : Set ℝ, volume S ≠ 0 → ∃ x ∈ S, Tendsto (fun n => avg n A x) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) x)) := by
    intro S hS
    by_contra hcon
    push Not at hcon
    refine hS (measure_mono_null (fun x hx => ?_) (ae_iff.1 (avg_tendsto hA)))
    exact hcon x hx
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hpt _ h1
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hpt _ h2
  rw [indicator_of_mem hx2] at hx3
  rw [indicator_of_notMem hz2] at hz3
  have e1 := hx3.eventually_const_lt (show (1 + c) / 2 < 1 by linarith)
  have e2 := hz3.eventually_lt_const (show 0 < (1 - c) / 2 by linarith)
  have e3 : ∀ᶠ n in atTop, rad n < min (min (x - y₁) (y₂ - x)) (min (z - y₁) (y₂ - z)) :=
    tendsto_rad.eventually_lt_const (lt_min (lt_min (by linarith [hx1.1]) (by linarith [hx1.2])) (lt_min (by linarith [hz1.1]) (by linarith [hz1.2])))
  obtain ⟨n, e1, e2, e3⟩ := (e1.and (e2.and e3)).exists
  simp only [lt_min_iff] at e3
  obtain ⟨⟨e3, e4⟩, e5, e6⟩ := e3
  have hcA := avg_continuous n hA
  have s1 : Continuous fun p : ℝ => p - rad n := by fun_prop
  have s2 : Continuous fun p : ℝ => p + rad n := by fun_prop
  have o1 : IsOpen {p : ℝ | (1 + c) / 2 < avg n A p ∧ y₁ < p - rad n ∧ p + rad n < y₂} :=
    (isOpen_lt continuous_const hcA).inter ((isOpen_lt continuous_const s1).inter (isOpen_lt s2 continuous_const))
  have o2 : IsOpen {p : ℝ | avg n A p < (1 - c) / 2 ∧ y₁ < p - rad n ∧ p + rad n < y₂} :=
    (isOpen_lt hcA continuous_const).inter ((isOpen_lt continuous_const s1).inter (isOpen_lt s2 continuous_const))
  obtain ⟨p, p1, p2⟩ := Rat.denseRange_cast.exists_mem_open o1 ⟨x, e1, by linarith, by linarith⟩
  obtain ⟨q, q1, q2⟩ := Rat.denseRange_cast.exists_mem_open o2 ⟨z, e2, by linarith, by linarith⟩
  exact ⟨n, p, q, p2, q2, by linarith⟩
theorem exists_between {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ HasCompactSupport α ∧ tsupport α ⊆ U ∧ (∀ t, 0 ≤ α t) ∧ (∀ t, α t ≤ 1) ∧ ∀ t ∈ K, α t = 1 := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) (modelWithCornersSelf ℝ ℝ) hV.isClosed_compl hK.isClosed
    (Set.disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  have hts : tsupport f ⊆ closure V := closure_mono fun x hx => by
    by_contra hcon
    exact hx (hf0 hcon)
  exact ⟨f, f.contMDiff.contDiff, hVc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hVU, fun t => (hf t).1, fun t => (hf t).2, fun t ht => hf1 ht⟩
theorem le_of_test {b M c t₁ t₂ : ℝ} (hb : 0 < b) (hc : 0 ≤ c) {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hFm : Measurable F) (hF : ∀ t, |F t| ≤ M)
    (H : ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) → |∫ t, α t * F t| ≤ 1 / b * ∫ t, α t ∂ν)
    {D : Set ℝ} (hD : MeasurableSet D) (hDs : D ⊆ Ioo t₁ t₂) (hDF : ∀ t ∈ D, c ≤ F t) : c * volume.real D ≤ 1 / b * ν.real D := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF 0)
  have hDfin : volume D ≠ ⊤ := ((measure_mono hDs).trans_lt measure_Ioo_lt_top).ne
  have key : ∀ ε > 0, c * volume.real D ≤ 1 / b * ν.real D + (1 / b + c + M) * ε := by
    intro ε hε
    obtain ⟨K, hKD, hK, hK1⟩ := hD.exists_isCompact_sdiff_lt hDfin (ENNReal.ofReal_pos.2 hε).ne'
    have hloc : IsLocallyFiniteMeasure (volume + ν) := ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨measure_Ioo_lt_top, measure_lt_top _ _⟩⟩⟩
    obtain ⟨U, hKU, hU, hU1⟩ := hK.exists_isOpen_lt_add (μ := volume + ν) (ENNReal.ofReal_pos.2 hε).ne'
    let V := U ∩ Ioo t₁ t₂
    have hV : IsOpen V := hU.inter isOpen_Ioo
    have hKV : K ⊆ V := subset_inter hKU (hKD.trans hDs)
    have hKfin : ((volume : Measure ℝ) + ν) K ≠ ⊤ := hK.measure_lt_top.ne
    have hVK : ((volume : Measure ℝ) + ν) (V \ K) ≤ ENNReal.ofReal ε := by
      rw [measure_sdiff hKV hK.measurableSet.nullMeasurableSet hKfin, tsub_le_iff_left]
      exact (measure_mono inter_subset_left).trans hU1.le
    have hVK1 : volume.real (V \ K) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hVK)
      rw [Measure.add_apply]
      exact le_self_add
    have hVK2 : ν.real (V \ K) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hVK)
      rw [Measure.add_apply]
      exact le_add_self
    have hVfin : volume V ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top).ne
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := exists_between hK hV hKV
    have h1 := (le_abs_self _).trans (H α a1 a2 (a3.trans inter_subset_right) a4 a5)
    have hα0 : ∀ t ∉ V, α t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (a3 h)
    have h2 : ∫ t, α t ∂ν ≤ ν.real D + ε := by
      have h3 : ∫ t, α t ∂ν ≤ ν.real V := by
        rw [← integral_indicator_one hV.measurableSet]
        refine integral_mono (a1.continuous.integrable_of_hasCompactSupport a2) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun t => ?_
        by_cases ht : t ∈ V
        · rw [indicator_of_mem ht]
          exact a5 t
        · rw [indicator_of_notMem ht, hα0 t ht]
      have h4 : ν.real V ≤ ν.real K + ν.real (V \ K) := by
        have h5 := measureReal_union_le (μ := ν) K (V \ K)
        rwa [union_sdiff_cancel hKV] at h5
      have h6 : ν.real K ≤ ν.real D := measureReal_mono hKD
      linarith
    have h3 : c * volume.real K - M * ε ≤ ∫ t, α t * F t := by
      have hint : IntegrableOn (fun t => α t * F t) V := by
        refine Measure.integrableOn_of_bounded (M := M) hVfin (a1.continuous.measurable.mul hFm).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a4 t)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (a5 t)).trans (hF t)
      have h4 : ∫ t, α t * F t = ∫ t in V, α t * F t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hα0 t ht, zero_mul]).symm
      have h5 : ∫ t in V, α t * F t = (∫ t in K, α t * F t) + ∫ t in V \ K, α t * F t := by
        have h6 := setIntegral_union (μ := (volume : Measure ℝ)) (f := fun t => α t * F t) disjoint_sdiff_right (hV.measurableSet.diff hK.measurableSet)
          (hint.mono_set hKV) (hint.mono_set Set.sdiff_subset)
        rwa [union_sdiff_cancel hKV] at h6
      have h7 : c * volume.real K ≤ ∫ t in K, α t * F t := by
        have h8 := setIntegral_mono_on (integrableOn_const (C := c) (hs := hK.measure_lt_top.ne)) (hint.mono_set hKV) hK.measurableSet fun t ht => by
          show c ≤ α t * F t
          rw [a6 t ht, one_mul]
          exact hDF t (hKD ht)
        rw [setIntegral_const, smul_eq_mul] at h8
        linarith
      have h9 : ‖∫ t in V \ K, α t * F t‖ ≤ M * volume.real (V \ K) :=
        norm_setIntegral_le_of_norm_le_const ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.2 hVfin)) fun t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a4 t)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (a5 t)).trans (hF t)
      have h10 := neg_abs_le (∫ t in V \ K, α t * F t)
      rw [Real.norm_eq_abs] at h9
      have h11 := mul_le_mul_of_nonneg_left hVK1 hM
      rw [h4, h5]
      linarith
    have h4 : volume.real D ≤ volume.real K + ε := by
      have h5 := measureReal_union_le (μ := (volume : Measure ℝ)) K (D \ K)
      rw [union_sdiff_cancel hKD] at h5
      have h6 : volume.real (D \ K) ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hK1.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / b by positivity)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hS : 0 < 1 / b + c + M := by positivity
  refine (key (δ / (1 / b + c + M)) (by positivity)).trans (le_of_eq ?_)
  rw [mul_div_cancel₀ _ hS.ne']
theorem column_core {b t₁ t₂ y₁ y₂ : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsFiniteMeasure ν] {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (H : ∀ α β : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) → ContDiff ℝ 1 β → HasCompactSupport β →
      tsupport β ⊆ Ioo y₁ y₂ → (∀ y, 0 ≤ β y ∧ β y ≤ 1) → |∫ t, α t * ∫ y in {y | (t, y) ∈ E}, deriv β y| ≤ 1 / b * ∫ t, α t ∂ν)
    {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo t₁ t₂)
    (h : ∀ᵐ t, t ∈ T → volume {y ∈ Ioo y₁ y₂ | (t, y) ∈ E} ≠ 0 ∧ volume {y ∈ Ioo y₁ y₂ | (t, y) ∉ E} ≠ 0) : b * volume.real T ≤ ν.real univ := by
  have hsec : ∀ t, MeasurableSet {y | (t, y) ∈ E} := fun t => measurable_prodMk_left hE
  let F : ℕ × ℚ × ℚ → ℝ → ℝ := fun k t => avg k.1 {y | (t, y) ∈ E} k.2.1 - avg k.1 {y | (t, y) ∈ E} k.2.2
  have hFm : ∀ k, Measurable (F k) := by
    have h1 : ∀ (n : ℕ) (p : ℝ), Measurable fun t => avg n {y | (t, y) ∈ E} p := by
      intro n p
      have h2 : StronglyMeasurable (Function.uncurry fun t y => E.indicator (fun z : ℝ × ℝ => ker n (p - z.2)) (t, y)) := by
        refine ((Measurable.indicator ?_ hE)).stronglyMeasurable
        exact (ker_continuous n).measurable.comp (measurable_const.sub measurable_snd)
      have h3 := (h2.integral_prod_right (ν := (volume : Measure ℝ))).measurable
      have h4 : (fun t => avg n {y | (t, y) ∈ E} p) = fun t => ∫ y, Function.uncurry (fun t y => E.indicator (fun z : ℝ × ℝ => ker n (p - z.2)) (t, y)) (t, y) := by
        funext t
        rw [avg, ← integral_indicator (hsec t)]
        rfl
      rw [h4]
      exact h3
    exact fun k => (h1 _ _).sub (h1 _ _)
  have hFb : ∀ k t, |F k t| ≤ 1 := fun k t => by
    have a1 := avg_nonneg k.1 {y | (t, y) ∈ E} k.2.1
    have a2 := avg_nonneg k.1 {y | (t, y) ∈ E} k.2.2
    have a3 := avg_le_one k.1 {y | (t, y) ∈ E} k.2.1
    have a4 := avg_le_one k.1 {y | (t, y) ∈ E} k.2.2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let V : ℕ × ℚ × ℚ → Prop := fun k => (y₁ < k.2.1 - rad k.1 ∧ (k.2.1 : ℝ) + rad k.1 < y₂) ∧ (y₁ < k.2.2 - rad k.1 ∧ (k.2.2 : ℝ) + rad k.1 < y₂)
  have hFH : ∀ k, V k → ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) →
      |∫ t, α t * F k t| ≤ 1 / b * ∫ t, α t ∂ν := by
    rintro ⟨n, p, q⟩ ⟨hp, hq⟩ α a1 a2 a3 a4 a5
    have one : ∀ p q : ℝ, p ≤ q → y₁ < p - rad n → q + rad n < y₂ →
        |∫ t, α t * (avg n {y | (t, y) ∈ E} p - avg n {y | (t, y) ∈ E} q)| ≤ 1 / b * ∫ t, α t ∂ν := by
      intro p q hpq h1 h2
      have h3 := tst_tsupport (n := n) hpq
      have h4 := H α (tst n p q) a1 a2 a3 a4 a5 (tst_contDiff n p q) (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h3)
        (h3.trans fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h2⟩) (tst_mem hpq)
      simpa only [integral_deriv_tst] using h4
    rcases le_total (p : ℝ) q with hpq | hpq
    · exact one p q hpq hp.1 hq.2
    · have h1 := one q p hpq hq.1 hp.2
      rw [← abs_neg, ← integral_neg] at h1
      refine le_trans (le_of_eq ?_) h1
      congr 2
      funext t
      simp only [F]
      ring
  have key : ∀ c : ℝ, 0 < c → c < 1 → c * volume.real T ≤ 1 / b * ν.real univ := by
    intro c hc0 hc
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × ℚ × ℚ)
    let S : ℕ → Set ℝ := fun i => {t | (t ∈ T ∧ V (f i)) ∧ c < F (f i) t}
    have hSm : ∀ i, MeasurableSet (S i) := fun i => (hT.inter (MeasurableSet.const _)).inter (measurableSet_lt measurable_const (hFm _))
    have hDm : ∀ i, MeasurableSet (disjointed S i) := fun i => MeasurableSet.disjointed hSm i
    have h1 : ∀ i, ENNReal.ofReal c * volume (disjointed S i) ≤ ENNReal.ofReal (1 / b) * ν (disjointed S i) := by
      intro i
      have hsub : disjointed S i ⊆ S i := disjointed_subset S i
      by_cases hv : V (f i)
      · have h2 := le_of_test hb hc0.le (hFm (f i)) (hFb (f i)) (hFH (f i) hv) (hDm i) (fun t ht => hTs (hsub ht).1.1) fun t ht => (hsub ht).2.le
        have h3 : volume (disjointed S i) ≠ ⊤ := ((measure_mono fun t ht => hTs (hsub ht).1.1).trans_lt measure_Ioo_lt_top).ne
        rw [← ofReal_measureReal h3, ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h2
      · have h2 : disjointed S i = ∅ := eq_empty_of_forall_notMem fun t ht => hv (hsub ht).1.2
        rw [h2, measure_empty, mul_zero]
        exact bot_le
    have h2 : volume T ≤ volume (⋃ i, disjointed S i) := by
      rw [iUnion_disjointed]
      refine measure_mono_ae ?_
      filter_upwards [h] with t ht htT
      obtain ⟨n, p, q, h3, h4, h5⟩ := exists_index (hsec t) (ht htT).1 (ht htT).2 hc
      obtain ⟨i, hi⟩ := hf (n, p, q)
      refine mem_iUnion.2 ⟨i, ⟨htT, ?_⟩, ?_⟩
      · rw [hi]
        exact ⟨h3, h4⟩
      · rw [hi]
        exact h5
    have h3 : ENNReal.ofReal c * volume T ≤ ENNReal.ofReal (1 / b) * ν univ := by
      calc ENNReal.ofReal c * volume T ≤ ENNReal.ofReal c * volume (⋃ i, disjointed S i) := by gcongr
        _ = ∑' i, ENNReal.ofReal c * volume (disjointed S i) := by
          rw [measure_iUnion (disjoint_disjointed S) hDm, ENNReal.tsum_mul_left]
        _ ≤ ∑' i, ENNReal.ofReal (1 / b) * ν (disjointed S i) := ENNReal.tsum_le_tsum h1
        _ = ENNReal.ofReal (1 / b) * ν (⋃ i, disjointed S i) := by
          rw [measure_iUnion (disjoint_disjointed S) hDm, ENNReal.tsum_mul_left]
        _ ≤ ENNReal.ofReal (1 / b) * ν univ := by
          gcongr
          exact subset_univ _
    have h4 : volume T ≠ ⊤ := ((measure_mono hTs).trans_lt measure_Ioo_lt_top).ne
    rw [← ofReal_measureReal h4, ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h1 : volume.real T ≤ 1 / b * ν.real univ := by
    have h2 : Tendsto (fun c : ℝ => c * volume.real T) (𝓝[<] 1) (𝓝 (1 * volume.real T)) :=
      ((continuous_id.mul continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h2
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one' ℝ))] with c h3 h4
    exact key c h4 h3
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hb] at h1
  linarith
end
end E99Hoop.ShortRun.Bk
end

section -- E99Hoop.Wall.Checker
namespace E99Hoop.WallChk
structure Win where
  lo : Nat
  hi : Nat
  xf : Nat
  xl : Nat
  Z : List (Nat × Nat × Nat)
  P : List Nat
structure Cell where
  r0 : Nat
  r1 : Nat
  val : Nat
  W : List Win
set_option maxRecDepth 100000 in
def px (p : Nat) : Nat := Nat.div p 262144
set_option maxRecDepth 100000 in
def py (p : Nat) : Nat := Nat.mod p 262144
set_option maxRecDepth 100000 in
def ds (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
set_option maxRecDepth 100000 in
def far (q x y u v : Nat) : Bool := Nat.ble q (Nat.add (Nat.pow (ds x u) 2) (Nat.mul 3 (Nat.pow (ds y v) 2)))
set_option maxRecDepth 100000 in
def sepL (q : Nat) : List Nat → Bool
  | [] => true
  | p :: t => (t.all fun u => far q (px p) (py p) (px u) (py u)) && sepL q t
set_option maxRecDepth 100000 in
def up (K R r0 r1 d0 d1 s j : Nat) : Bool :=
  Nat.ble d0 (Nat.mul (Nat.add (Nat.mul r0 s) (Nat.mul R j)) K) && Nat.ble d1 (Nat.mul (Nat.add (Nat.mul r1 s) (Nat.mul R j)) K)
set_option maxRecDepth 100000 in
def dn (K R r0 r1 d0 d1 s j : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.add (Nat.mul r0 s) (Nat.mul R j)) K) d0 && Nat.ble (Nat.mul (Nat.add (Nat.mul r1 s) (Nat.mul R j)) K) d1
set_option maxRecDepth 100000 in
def inZ (Z : List (Nat × Nat × Nat)) (s j : Nat) : Bool := Z.any fun z => Nat.beq z.1 j && (Nat.ble z.2.1 s && Nat.ble s z.2.2)
set_option maxRecDepth 100000 in
def site (K q R r0 r1 c0 c1 : Nat) (Z : List (Nat × Nat × Nat)) (x y s j : Nat) : Bool :=
  far q x y (Nat.mul s K) (Nat.mul j K) || (inZ Z s j || up K R r0 r1 c0 c1 s j)
set_option maxRecDepth 100000 in
def beside (a j : Nat) : Nat := Nat.sub a (Nat.mod (Nat.add a j) 2)
set_option maxRecDepth 100000 in
def rowPt (K q R r0 r1 c0 c1 : Nat) (Z : List (Nat × Nat × Nat)) (x y j : Nat) : Bool :=
  Nat.ble q (Nat.mul 3 (Nat.pow (ds y (Nat.mul j K)) 2)) ||
    (site K q R r0 r1 c0 c1 Z x y (beside (Nat.div x K) j) j && site K q R r0 r1 c0 c1 Z x y (Nat.add (beside (Nat.div x K) j) 2) j)
set_option maxRecDepth 100000 in
def ptOK (K q R r0 r1 b0 b1 c0 c1 xf xl : Nat) (Z : List (Nat × Nat × Nat)) (x y : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul r0 x) (Nat.mul R y)) b0 && (Nat.ble (Nat.add (Nat.mul r1 x) (Nat.mul R y)) b1 && (Nat.ble xf x && (Nat.ble x xl &&
    (Nat.ble K x && (Nat.ble K y && (rowPt K q R r0 r1 c0 c1 Z x y (Nat.sub (Nat.div y K) 1) && (rowPt K q R r0 r1 c0 c1 Z x y (Nat.div y K) &&
      (rowPt K q R r0 r1 c0 c1 Z x y (Nat.add (Nat.div y K) 1) && rowPt K q R r0 r1 c0 c1 Z x y (Nat.add (Nat.div y K) 2)))))))))
set_option maxRecDepth 100000 in
def cnt : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | z :: t => Nat.add (Nat.add (Nat.div (Nat.sub z.2.2 z.2.1) 2) 1) (cnt t)
set_option maxRecDepth 100000 in
def lev (K R r d a b : Nat) : Nat := Nat.add (Nat.mul R d) (Nat.mul (Nat.add (Nat.mul a r) (Nat.mul b R)) K)
set_option maxRecDepth 100000 in
def winOK (K R r0 r1 : Nat) (w : Win) : Bool :=
  Nat.ble w.lo w.hi && (Nat.ble (cnt w.Z) w.P.length && (sepL (Nat.mul 4 (Nat.mul K K)) w.P && w.P.all fun p =>
    ptOK K (Nat.mul 4 (Nat.mul K K)) R r0 r1 (lev K R r0 w.lo 32 8) (lev K R r1 w.lo 32 8) (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.xf w.xl w.Z (px p) (py p)))
set_option maxRecDepth 100000 in
def pairAll (K q : Nat) (P Q : List Nat) (s j : Nat) : Bool :=
  P.all fun p => Q.all fun u =>
    far q (Nat.add (px p) (Nat.mul 64 K)) (Nat.add (py p) (Nat.mul 32 K)) (Nat.add (px u) (Nat.mul s K)) (Nat.add (py u) (Nat.mul j K))
set_option maxRecDepth 100000 in
def scan (K q R r0 r1 n0 n1 m0 m1 : Nat) (P Q : List Nat) (s : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, j => up K R r0 r1 n0 n1 s j ||
      ((Nat.beq (Nat.mod (Nat.add s j) 2) 1 || (dn K R r0 r1 m0 m1 s j || pairAll K q P Q s j)) && scan K q R r0 r1 n0 n1 m0 m1 P Q s f (Nat.add j 1))
set_option maxRecDepth 100000 in
def lowJ (K R r0 r1 m0 m1 s : Nat) : Nat :=
  Nat.min (Nat.div (Nat.sub m0 (Nat.mul (Nat.mul r0 s) K)) (Nat.mul R K)) (Nat.div (Nat.sub m1 (Nat.mul (Nat.mul r1 s) K)) (Nat.mul R K))
set_option maxRecDepth 100000 in
def col (K q R r0 r1 n0 n1 m0 m1 : Nat) (P Q : List Nat) (s : Nat) : Bool :=
  dn K R r0 r1 m0 m1 s (lowJ K R r0 r1 m0 m1 s) && scan K q R r0 r1 n0 n1 m0 m1 P Q s 12 (Nat.add (lowJ K R r0 r1 m0 m1 s) 1)
set_option maxRecDepth 100000 in
def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && below f n
set_option maxRecDepth 100000 in
def rightEnd (K : Nat) (v w : Win) : Nat := Nat.add (Nat.div (Nat.sub (Nat.add v.xl (Nat.mul 66 K)) w.xf) K) 1
set_option maxRecDepth 100000 in
def leftEnd (K : Nat) (v w : Win) : Nat := Nat.div (Nat.sub (Nat.add v.xf (Nat.mul 62 K)) w.xl) K
set_option maxRecDepth 100000 in
def selfOK (K R r0 r1 : Nat) (w : Win) : Bool :=
  Nat.ble (Nat.mul R w.hi) (lev K R r0 w.lo 64 32) && (Nat.ble (Nat.mul R w.hi) (lev K R r1 w.lo 64 32) &&
    (Nat.ble (Nat.add w.xl (Nat.mul 66 K)) (Nat.add (Nat.mul (rightEnd K w w) K) w.xf) &&
      (fun q n0 n1 m0 m1 => scan K q R r0 r1 n0 n1 m0 m1 w.P w.P 64 12 33 &&
          below (fun t => col K q R r0 r1 n0 n1 m0 m1 w.P w.P (Nat.add 65 t)) (Nat.sub (rightEnd K w w) 65))
        (Nat.mul 4 (Nat.mul K K))
        (Nat.sub (lev K R r0 w.hi 64 32) (Nat.mul R w.lo)) (Nat.sub (lev K R r1 w.hi 64 32) (Nat.mul R w.lo))
        (Nat.sub (lev K R r0 w.lo 64 32) (Nat.mul R w.hi)) (Nat.sub (lev K R r1 w.lo 64 32) (Nat.mul R w.hi))))
set_option maxRecDepth 100000 in
def twoOK (K R r0 r1 : Nat) (v w : Win) : Bool :=
  Nat.ble (Nat.mul R w.hi) (lev K R r0 v.lo 64 32) && (Nat.ble (Nat.mul R w.hi) (lev K R r1 v.lo 64 32) &&
    (Nat.ble (Nat.add v.xl (Nat.mul 66 K)) (Nat.add (Nat.mul (rightEnd K v w) K) w.xf) &&
      (Nat.ble (Nat.add (Nat.mul (leftEnd K v w) K) w.xl) (Nat.add v.xf (Nat.mul 62 K)) &&
        (fun q n0 n1 m0 m1 =>
            below (fun t => col K q R r0 r1 n0 n1 m0 m1 v.P w.P (Nat.add (leftEnd K v w) t)) (Nat.sub (rightEnd K v w) (leftEnd K v w)))
          (Nat.mul 4 (Nat.mul K K))
          (Nat.sub (lev K R r0 v.hi 64 32) (Nat.mul R w.lo)) (Nat.sub (lev K R r1 v.hi 64 32) (Nat.mul R w.lo))
          (Nat.sub (lev K R r0 v.lo 64 32) (Nat.mul R w.hi)) (Nat.sub (lev K R r1 v.lo 64 32) (Nat.mul R w.hi)))))
set_option maxRecDepth 100000 in
def winsOK (K R r0 r1 : Nat) : List Win → Bool
  | [] => true
  | w :: t => winOK K R r0 r1 w && (selfOK K R r0 r1 w && ((t.all fun u => twoOK K R r0 r1 w u) && winsOK K R r0 r1 t))
set_option maxRecDepth 100000 in
def value : List Win → Nat
  | [] => 0
  | w :: t => Nat.add (Nat.mul (Nat.sub w.P.length (cnt w.Z)) (Nat.sub w.hi w.lo)) (value t)
set_option maxRecDepth 100000 in
def checkCell (K R : Nat) (c : Cell) : Bool :=
  Nat.ble 1 K && (Nat.ble 1 R && (Nat.ble c.val (value c.W) && winsOK K R c.r0 c.r1 c.W))
set_option maxRecDepth 100000 in
def checkAll (K R : Nat) : List Cell → Bool
  | [] => true
  | c :: t => checkCell K R c && checkAll K R t
set_option maxRecDepth 100000 in
theorem checkAll_append {K R : Nat} : ∀ {a b : List Cell}, checkAll K R a = true → checkAll K R b = true → checkAll K R (a ++ b) = true
  | [], _, _, hb => hb
  | c :: t, b, ha, hb => by
    have h := Bool.and_eq_true_iff.1 ha
    exact Bool.and_eq_true_iff.2 ⟨h.1, checkAll_append (a := t) h.2 hb⟩
end E99Hoop.WallChk
end

section -- E99Hoop.Wall.FamilyCheck
namespace E99Hoop
namespace Fam
structure FWin where
  k : ℕ
  E : List (ℤ × ℤ)
  A : List (ℤ × ℤ)
  F : List (ℤ × ℤ)
  ZE : List (ℤ × ℤ)
  ZA : List (ℤ × ℤ)
  ZF : List (ℤ × ℤ)
  lam : ℤ
  mu : ℤ
  lo : ℤ
  hi : ℤ
def nm (a b : ℤ) : ℤ := a * a + a * b + b * b
def lev2 (a b : ℤ) (p : ℤ × ℤ) : ℤ := (2 * a + b) * p.2 - b * p.1
def pl4 (a b : ℤ) (p : ℤ × ℤ) : ℤ := (2 * a + b) * p.1 + 3 * b * p.2
def sh (u : ℤ × ℤ) (j : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + j * u.1, p.2 + j * u.2)
def far (K : ℤ) (d : ℤ × ℤ) : Bool := decide (4 * (K * K) ≤ d.1 * d.1 + 3 * (d.2 * d.2))
def tail (a b K : ℤ) (d : ℤ × ℤ) : Bool := decide (0 ≤ pl4 a b d) && decide (16 * nm a b * (K * K) ≤ pl4 a b d * pl4 a b d)
def farAll (a b K : ℤ) (u : ℤ × ℤ) : ℕ → ℤ × ℤ → Bool
  | 0, _ => false
  | n + 1, d => tail a b K d || (far K d && farAll a b K u n (d.1 + u.1, d.2 + u.2))
def pw {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | p :: l => l.all (r p) && pw r l
def all2 (r : ℤ × ℤ → ℤ × ℤ → Bool) (l l' : List (ℤ × ℤ)) : Bool := l.all fun p => l'.all (r p)
def cand (K : ℤ) (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [-1, 0, 1, 2].flatMap fun t => [((p.1 - (p.2 / K + t) * K) / (2 * K), p.2 / K + t), ((p.1 - (p.2 / K + t) * K) / (2 * K) + 1, p.2 / K + t)]
def up (Z : List (ℤ × ℤ)) (P : ℤ × ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => false
  | n + 1, c, z => Z.contains z && (c == z || up Z P n c (z.1 + P.1, z.2 + P.2))
def dn (Z : List (ℤ × ℤ)) (P : ℤ × ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => false
  | n + 1, c, z => Z.contains (z.1 - P.1, z.2 - P.2) && (c == (z.1 - P.1, z.2 - P.2) || dn Z P n c (z.1 - P.1, z.2 - P.2))
def covE (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZE.contains c || w.ZA.any (up w.ZF P 9 c)
def covF (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZF.contains c || w.ZA.any (dn w.ZE P 9 c)
def covA (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZA.any fun z => c == z || up w.ZF P 9 (c.1 - P.1, c.2 - P.2) z || dn w.ZE P 9 c z
def nearOK (a b K : ℤ) (cov : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  (cand K p).all fun c => decide (0 < a * c.2 - b * c.1) || far K (p.1 - (2 * c.1 + c.2) * K, p.2 - c.2 * K) || cov c
def checkWin (a b K : ℤ) (w : FWin) : Bool :=
  let P : ℤ × ℤ := (w.k * a, w.k * b)
  let u : ℤ × ℤ := (w.k * (2 * a + b) * K, w.k * b * K)
  let f := fun p q : ℤ × ℤ => far K (q.1 - p.1, q.2 - p.2)
  let g := fun p q : ℤ × ℤ => farAll a b K u 20 (q.1 - p.1, q.2 - p.2)
  let g' := fun p q : ℤ × ℤ => farAll a b K u 20 (q.1 - p.1 + u.1, q.2 - p.2 + u.2)
  let c := 4 * w.k * nm a b * K
  pw f w.E && pw f w.A && pw f w.F && all2 g w.E w.A && all2 g w.E w.F && all2 g' w.A w.A && all2 g' w.A w.F &&
  w.E.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi) && nearOK a b K (covE w P) p) &&
  w.F.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi) && nearOK a b K (covF w P) p) &&
  w.A.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi + c) && nearOK a b K (covA w P) p)
def numWin (a b K L Xn Xd : ℤ) (w : FWin) : Bool :=
  decide (1 ≤ w.k) && decide (w.ZA.length ≤ w.A.length) && decide (0 ≤ w.lam) && decide (w.lam ≤ w.mu) &&
  decide (w.lo * Xn ≤ 3 * w.lam * Xd) && decide (-w.hi * Xn ≤ 3 * w.lam * Xd) &&
  decide (((w.hi - w.lo) * 1000 + 4 * K * (1000 * nm a b + L)) * Xn ≤ 3464 * (w.mu - w.lam) * Xd) &&
  decide (2 * w.mu * (Xd * Xd) ≤ K * (2 * (Xd * Xd) - Xn * Xn))
def checkFam (a b K L Xn Xd : ℤ) (W : List FWin) : Bool :=
  decide (0 < K) && decide (0 < nm a b) && decide (0 ≤ L) && decide (1000000 * nm a b ≤ L * L) && decide (0 < Xn) && decide (2 * Xn ≤ Xd) &&
  pw (fun w w' => decide (w.mu ≤ w'.lam)) W && W.all (fun w => numWin a b K L Xn Xd w && checkWin a b K w)
end Fam
end E99Hoop
end

section -- E99Hoop.Wall.Near30Mean
namespace E99Hoop.Near30
noncomputable section
def sv (a φ : ℝ) : ℝ := max 0 (a - φ / 2)
theorem sv_nonneg (a φ : ℝ) : 0 ≤ sv a φ := le_max_left _ _
theorem sv_sq (a : ℝ) {t u : ℝ} (h : t ≤ u) : sv a t ^ 2 - sv a u ^ 2 ≤ (u - t) * sv a t := by
  have h1 : sv a u ≤ sv a t := max_le_max le_rfl (by linarith)
  have h2 : sv a t ≤ sv a u + (u - t) / 2 := by
    refine max_le (add_nonneg (sv_nonneg _ _) (by linarith)) ?_
    have := le_max_right 0 (a - u / 2)
    unfold sv
    linarith
  nlinarith [sv_nonneg a u, sv_nonneg a t, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1),
    mul_nonneg (sv_nonneg a t) (show 0 ≤ sv a u + (u - t) / 2 - sv a t by linarith), mul_nonneg (sv_nonneg a u) (show 0 ≤ sv a u + (u - t) / 2 - sv a t by linarith),
    mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]
def pot (a y : ℝ) : ℝ := ⌊y⌋ * a ^ 2 - sv a (Int.fract y) ^ 2
theorem pot_step {a ω : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 < ω) (h1 : ω < 1) (y : ℝ) :
    pot a (y + ω) - pot a y ≤ ω * sv a (Int.fract y) + ω * a * ((⌊y + ω⌋ : ℝ) - ⌊y⌋) := by
  have f0 := Int.fract_nonneg y
  have f1 := Int.fract_lt_one y
  have e1 := Int.floor_add_fract y
  by_cases h : Int.fract y + ω < 1
  · have hfl : ⌊y + ω⌋ = ⌊y⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfr : Int.fract (y + ω) = Int.fract y + ω := by
      rw [Int.fract, hfl]
      linarith
    unfold pot
    rw [hfl, hfr]
    have := sv_sq a (show Int.fract y ≤ Int.fract y + ω by linarith)
    rw [add_sub_cancel_left] at this
    linarith
  · rw [not_lt] at h
    have hfl : ⌊y + ω⌋ = ⌊y⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (y + ω) = Int.fract y + ω - 1 := by
      rw [Int.fract, hfl]
      push_cast
      linarith
    unfold pot
    rw [hfl, hfr]
    push_cast
    have a1 := sv_sq a f1.le
    have a2 := sv_sq a (show 0 ≤ Int.fract y + ω - 1 by linarith)
    have a3 : sv a 1 = 0 := max_eq_left (by linarith)
    have a4 : sv a 0 = a := by
      unfold sv
      rw [zero_div, sub_zero, max_eq_right ha0]
    rw [a3] at a1
    rw [a4] at a2
    have a5 := mul_le_mul_of_nonneg_right (show 1 - Int.fract y ≤ ω by linarith) (sv_nonneg a (Int.fract y))
    have a6 := mul_le_mul_of_nonneg_right (show Int.fract y + ω - 1 - 0 ≤ ω by linarith) ha0
    linarith
theorem sum_sv {a ω : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 < ω) (h1 : ω < 1) (y : ℝ) (B : ℕ) :
    B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2 ≤ ∑ i ∈ Finset.range B, sv a (Int.fract (y + i * ω)) := by
  have h2 : ∀ n : ℕ, pot a (y + n * ω) - pot a y ≤ ω * ∑ i ∈ Finset.range n, sv a (Int.fract (y + i * ω)) + ω * a * ((⌊y + n * ω⌋ : ℝ) - ⌊y⌋) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := pot_step ha0 ha h0 h1 (y + n * ω)
      rw [show y + (n : ℝ) * ω + ω = y + ((n + 1 : ℕ) : ℝ) * ω by push_cast; ring] at h3
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have h3 := h2 B
  have a1 := Int.lt_floor_add_one (y + B * ω)
  have a2 := Int.floor_le (y + B * ω)
  have a3 := Int.lt_floor_add_one y
  have a4 := Int.floor_le y
  have a5 : a ^ 2 ≤ 1 / 4 := by nlinarith
  have b1 : sv a (Int.fract (y + B * ω)) ^ 2 ≤ a ^ 2 := by
    refine pow_le_pow_left₀ (sv_nonneg _ _) (max_le ha0 ?_) 2
    linarith [Int.fract_nonneg (y + B * ω)]
  have b2 : (B * ω - 1) * a ^ 2 ≤ ((⌊y + B * ω⌋ : ℝ) - ⌊y⌋) * a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
  have b3 : ω * a * ((⌊y + B * ω⌋ : ℝ) - ⌊y⌋) ≤ ω * (1 / 2) * (B * ω + 1) := by
    have hB : 0 ≤ (B : ℝ) * ω := by positivity
    calc _ ≤ ω * a * (B * ω + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h0.le) (by linarith)
  unfold pot at h3
  have h4 : ω * (B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2) ≤ ω * ∑ i ∈ Finset.range B, sv a (Int.fract (y + i * ω)) := by
    have e1 : ω * (B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2) = B * ω * a ^ 2 - 1 / 2 - ω * (1 / 2) * (B * ω + 1) := by
      field_simp
    rw [e1]
    nlinarith [sq_nonneg (sv a (Int.fract y))]
  exact le_of_mul_le_mul_left h4 h0
theorem mean_saving {a θ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : θ ≠ 0) (h1 : |θ| < 1) (y : ℝ) (M : ℕ) :
    ∃ (b : ℤ) (B : ℕ), M ≤ B ∧ B * (a ^ 2 - |θ|) ≤ ∑ i ∈ Finset.range B, sv a (Int.fract (y + θ * (b + i))) := by
  have hω : 0 < |θ| := abs_pos.2 h0
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (1 / |θ| ^ 2 + 1 / |θ|)
  set B := max M B₀ with hB
  have hB1 : 1 / |θ| ^ 2 + 1 / |θ| ≤ B := hB₀.trans (by exact_mod_cast le_max_right M B₀)
  have key : B * (a ^ 2 - |θ|) ≤ B * a ^ 2 - 1 / (2 * |θ|) - (B * |θ| + 1) / 2 := by
    have h2 := mul_le_mul_of_nonneg_right hB1 hω.le
    have e1 : (1 / |θ| ^ 2 + 1 / |θ|) * |θ| = 1 / |θ| + 1 := by field_simp
    have e2 : 1 / (2 * |θ|) = 1 / |θ| / 2 := by field_simp
    rw [e1] at h2
    rw [e2]
    linarith
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨-B, B, le_max_left _ _, (key.trans (sum_sv ha0 ha hω h1 (y - θ) B)).trans (le_of_eq ?_)⟩
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ B := Finset.mem_range.1 hi
    have e1 : ((B - 1 - i : ℕ) : ℝ) = B - 1 - i := by
      rw [Nat.sub_sub, Nat.cast_sub (by linarith)]
      push_cast
      ring
    rw [e1, abs_of_neg hneg]
    congr 2
    push_cast
    ring
  · refine ⟨0, B, le_max_left _ _, (key.trans (sum_sv ha0 ha hω h1 y B)).trans (le_of_eq ?_)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_pos hpos]
    congr 2
    push_cast
    ring
end
end E99Hoop.Near30
end

section -- E99Hoop.Slim.S08.Check
namespace E99Hoop.Slim.S08
open Nat (add sub mul div mod land beq ble succ)
noncomputable section
def K : ℕ := 1048576
def R : ℕ := 196608
structure Pk where
  o : ℕ
  x : ℕ
  y : ℕ
  q : ℕ
def pk (l : List (ℕ × ℕ)) : Pk :=
  @List.rec (ℕ × ℕ) (fun _ => Pk) ⟨0, 0, 0, 0⟩ (fun p _ a => ⟨succ (mul 18446744073709551616 a.o), add p.1 (mul 18446744073709551616 a.x),
    add p.2 (mul 18446744073709551616 a.y), add (add (mul p.1 p.1) (mul 3 (mul p.2 p.2))) (mul 18446744073709551616 a.q)⟩) l
def leq (o u v : ℕ) : Bool := beq (land (sub (add u (mul 9223372036854775808 o)) v) (mul 9223372036854775808 o)) (mul 9223372036854775808 o)
def far (a : Pk) (x y : ℕ) : Bool :=
  ble x 536870912 && (ble y 536870912 && leq a.o (add a.q (mul (add (mul x x) (mul 3 (mul y y))) a.o))
    (add (mul 4398046511104 a.o) (add (mul (mul 2 x) a.x) (mul (mul 6 y) a.y))))
def sep (l : List (ℕ × ℕ)) : Bool :=
  @List.rec (ℕ × ℕ) (fun _ => Bool) true (fun p t ih => ble p.1 134217728 && (ble p.2 134217728 && (far (pk t) p.1 p.2 && ih))) l
structure Win where
  lo0 : ℕ
  lo1 : ℕ
  hi0 : ℕ
  hi1 : ℕ
  g : ℕ
  xa : ℕ
  xb : ℕ
  ya : ℕ
  yb : ℕ
  P : List (ℕ × ℕ)
structure Cell where
  r0 : ℕ
  r1 : ℕ
  M : ℕ
  G : ℕ
  W : List Win
def row (r0 r1 a0 a1 d0 d1 M b : ℕ) (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih s => bif ble a0 (add (mul r0 s) b) && ble a1 (add (mul r1 s) b) then 0 else
    add (bif (ble (add (mul r0 s) b) d0 && ble (add (mul r1 s) b) d1) || f s then 0 else 1) (ih (add s M))) n
def rowAt (r0 r1 a0 a1 d0 d1 M G l r : ℕ) (f : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (fun b => (fun t => (fun s => row r0 r1 a0 a1 d0 d1 M b (fun s => f s j) (div (sub (add r (sub M 1)) s) M) s)
      (sub (add t M) (mod (add t (mul G j)) M)))
    ((fun u v => bif ble u v then (bif ble l u then u else l) else (bif ble l v then v else l)) (div (sub d0 b) r0) (div (sub d1 b) r1))) (mul R j)
def rows (r0 r1 a0 a1 d0 d1 M G l r : ℕ) (f : ℕ → ℕ → Bool) (j n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun k ih => add (rowAt r0 r1 a0 a1 d0 d1 M G l r f (add j k)) ih) n
def near (r0 r1 : ℕ) (w : Win) (a : Pk) : ℕ :=
  rows r0 r1 (add (div (add (mul R w.hi0) 1048575) K) (mul 64 (add r0 R))) (add (div (add (mul R w.hi1) 1048575) K) (mul 64 (add r1 R))) 0 0 2 1
    (sub w.xa 2) (add w.xb 2) (fun s j => far a (mul s K) (mul j K)) (sub w.ya 1) (sub (add w.yb 3) w.ya)
def winOK (r0 r1 : ℕ) (w : Win) (a : Pk) : Bool :=
  ble w.lo0 w.hi0 && (ble w.lo1 w.hi1 && (ble w.hi0 134217728 && (ble w.hi1 134217728 && (ble 2 w.xa && (ble w.xb 126 && (ble 2 w.ya && (ble w.yb 126 &&
    (sep w.P && (leq a.o a.x (mul (mul w.xa K) a.o) && (leq a.o (mul (mul w.xb K) a.o) a.x && (leq a.o a.y (mul (mul w.ya K) a.o) && (leq a.o (mul (mul w.yb K) a.o) a.y &&
      (leq a.o (mul (add (mul R w.lo0) (mul (mul 64 (add r0 R)) K)) a.o) (add (mul r0 a.x) (mul R a.y)) &&
        (leq a.o (mul (add (mul R w.lo1) (mul (mul 64 (add r1 R)) K)) a.o) (add (mul r1 a.x) (mul R a.y)) &&
          ble (add w.g (near r0 r1 w a)) w.P.length))))))))))))))
def pair (r0 r1 M G : ℕ) (v w : Win) (a : Pk) (l j n : ℕ) : ℕ :=
  (fun u0 u1 => rows r0 r1 (div (add (sub (add (mul R v.hi0) u0) (mul R w.lo0)) 1048575) K) (div (add (sub (add (mul R v.hi1) u1) (mul R w.lo1)) 1048575) K)
      (div (sub (add (mul R v.lo0) u0) (mul R w.hi0)) K) (div (sub (add (mul R v.lo1) u1) (mul R w.hi1)) K) M G l (sub (add (add (mul 64 M) v.xb) 2) w.xa)
      (fun s j => v.P.all fun p => ble (mul s K) (add p.1 (mul (mul 64 M) K)) && (ble (mul j K) (add p.2 (mul (mul 64 M) K)) &&
        far a (sub (add p.1 (mul (mul 64 M) K)) (mul s K)) (sub (add p.2 (mul (mul 64 M) K)) (mul j K)))) j n)
    (mul (mul (add r0 R) (mul 64 M)) K) (mul (mul (add r1 R) (mul 64 M)) K)
def selfOK (r0 r1 M G : ℕ) (w : Win) (a : Pk) : Bool :=
  beq (add (pair r0 r1 M G w w a (mul 64 M) (mul 64 M) 1)
    (pair r0 r1 M G w w a (sub (add (mul 64 M) w.xa) (add w.xb 2)) (succ (mul 64 M)) (sub (add w.yb 1) w.ya))) 0
def twoOK (r0 r1 M G : ℕ) (v w : Win) (a : Pk) : Bool :=
  beq (pair r0 r1 M G v w a (sub (add (mul 64 M) v.xa) (add w.xb 2)) (sub (add (mul 64 M) v.ya) (succ w.yb))
    (sub (add (add v.yb w.yb) 3) (add v.ya w.ya))) 0
def winsOK (r0 r1 M G : ℕ) (W : List Win) : Bool :=
  @List.rec Win (fun _ => Bool) true (fun w t ih => (fun a => winOK r0 r1 w a && (selfOK r0 r1 M G w a && (t.all (fun v => twoOK r0 r1 M G v w a) && ih))) (pk w.P)) W
def cellOK (c : Cell) : Bool :=
  ble c.r0 c.r1 && (ble c.r1 R && (ble 2 c.M && (beq (mod c.M 2) 0 && (beq (mod c.G 2) 1 && winsOK c.r0 c.r1 c.M c.G c.W))))
def val0 (W : List Win) : ℕ := @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => add (mul w.g (sub w.hi0 w.lo0)) ih) W
def val1 (W : List Win) : ℕ := @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => add (mul w.g (sub w.hi1 w.lo1)) ih) W
end
end E99Hoop.Slim.S08
end

section -- E99Hoop.Delaunay.Tri
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
def ori (a b z : R2d) : ℝ := cross (b - a) (z - a)
theorem ori_eq (a b z : R2d) : ori a b z = (b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0) := rfl
theorem ccw_iff_ori {a b c : R2d} : Ccw a b c ↔ 0 < ori a b c := Iff.rfl
theorem triArea_eq_ori (a b c : R2d) : triArea a b c = |ori a b c| / 2 := rfl
theorem ori_rotate (a b c : R2d) : ori b c a = ori a b c := by
  simp only [ori_eq]
  ring
theorem ori_rotate' (a b c : R2d) : ori c a b = ori a b c := by
  simp only [ori_eq]
  ring
theorem ori_swap (a b z : R2d) : ori b a z = -ori a b z := by
  simp only [ori_eq]
  ring
@[simp] theorem ori_left (a b : R2d) : ori a b a = 0 := by
  simp only [ori_eq]
  ring
@[simp] theorem ori_right (a b : R2d) : ori a b b = 0 := by
  simp only [ori_eq]
  ring
@[simp] theorem ori_same (a z : R2d) : ori a a z = 0 := by
  simp only [ori_eq]
  ring
theorem ori_sum (a b c z : R2d) : ori a b z + ori b c z + ori c a z = ori a b c := by
  simp only [ori_eq]
  ring
theorem ne_of_ori_ne {a b z : R2d} (h : ori a b z ≠ 0) : a ≠ b := by
  rintro rfl
  exact h (ori_same a z)
theorem ori_comb2 (a b p q : R2d) {s t : ℝ} (h : s + t = 1) : ori a b (s • p + t • q) = s * ori a b p + t * ori a b q := by
  obtain rfl : s = 1 - t := by linarith
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem ori_comb3 (a b p q r : R2d) {s t u : ℝ} (h : s + t + u = 1) :
    ori a b (s • p + t • q + u • r) = s * ori a b p + t * ori a b q + u * ori a b r := by
  obtain rfl : s = 1 - t - u := by linarith
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem ori_add_smul (a b z v : R2d) (t : ℝ) : ori a b (z + t • v) = ori a b z + t * cross (b - a) v := by
  simp only [ori_eq, cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring
theorem ori_toward (a b z w : R2d) (t : ℝ) : ori a b (z + t • (w - z)) = (1 - t) * ori a b z + t * ori a b w := by
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring
theorem cross_sub_J {a b : R2d} : cross (b - a) (J (b - a)) = ‖b - a‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [cross, J_zero_coord, J_one_coord]
  ring
theorem cross_sub_J_pos {a b : R2d} (h : a ≠ b) : 0 < cross (b - a) (J (b - a)) := by
  rw [cross_sub_J]
  have : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  positivity
theorem ori_bary (a b c z : R2d) : ori a b c • z = ori b c z • a + ori c a z • b + ori a b z • c := by
  apply ext2 <;> simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
theorem eq_bary {a b c : R2d} (h : ori a b c ≠ 0) (z : R2d) :
    z = (ori b c z / ori a b c) • a + (ori c a z / ori a b c) • b + (ori a b z / ori a b c) • c ∧
      ori b c z / ori a b c + ori c a z / ori a b c + ori a b z / ori a b c = 1 := by
  constructor
  · have h1 := congrArg (fun v => (ori a b c)⁻¹ • v) (ori_bary a b c z)
    simp only [smul_smul, inv_mul_cancel₀ h, one_smul, smul_add] at h1
    simpa only [div_eq_inv_mul] using h1
  · rw [← add_div, ← add_div, div_eq_one_iff_eq h, ← ori_sum a b c z]
    ring
theorem continuous_ori (a b : R2d) : Continuous fun z => ori a b z := by
  simp only [ori_eq]
  fun_prop
theorem isOpen_ori_pos (a b : R2d) : IsOpen {z | 0 < ori a b z} := isOpen_lt continuous_const (continuous_ori a b)
theorem isClosed_ori_nonneg (a b : R2d) : IsClosed {z | 0 ≤ ori a b z} := isClosed_le continuous_const (continuous_ori a b)
theorem convex_ori_nonneg (a b : R2d) : Convex ℝ {z | 0 ≤ ori a b z} := by
  intro x hx y hy s t hs ht hst
  rw [mem_ofPred_eq] at *
  rw [ori_comb2 a b x y hst]
  positivity
theorem convex_ori_nonpos (a b : R2d) : Convex ℝ {z | ori a b z ≤ 0} := by
  have h := convex_ori_nonneg b a
  have h2 : {z | 0 ≤ ori b a z} = {z | ori a b z ≤ 0} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, ori_swap, neg_nonneg]
  rwa [h2] at h
theorem convex_ori_pos (a b : R2d) : Convex ℝ {z | 0 < ori a b z} := by
  intro x hx y hy s t hs ht hst
  rw [mem_ofPred_eq] at *
  rw [ori_comb2 a b x y hst]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    rw [hst]
    linarith
  · have := mul_pos hs' hx
    have := mul_nonneg ht hy.le
    linarith
theorem comb3_mem {S : Set R2d} (hS : Convex ℝ S) {a b c : R2d} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : s + t + u = 1) : s • a + t • b + u • c ∈ S := by
  have := hS.sum_mem (t := Finset.univ) (w := ![s, t, u]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h]) (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this
theorem mem_convexHull_tri {a b c : R2d} (h : 0 < ori a b c) {z : R2d} :
    z ∈ convexHull ℝ ({a, b, c} : Set R2d) ↔ 0 ≤ ori a b z ∧ 0 ≤ ori b c z ∧ 0 ≤ ori c a z := by
  constructor
  · intro hz
    have hsub : convexHull ℝ ({a, b, c} : Set R2d) ⊆ {z | 0 ≤ ori a b z} ∩ ({z | 0 ≤ ori b c z} ∩ {z | 0 ≤ ori c a z}) := by
      refine convexHull_min ?_ ((convex_ori_nonneg a b).inter ((convex_ori_nonneg b c).inter (convex_ori_nonneg c a)))
      rintro x (rfl | rfl | rfl)
      · exact ⟨by simp, by simpa [ori_rotate] using h.le, by simp⟩
      · exact ⟨by simp, by simp, by simpa [ori_rotate'] using h.le⟩
      · exact ⟨h.le, by simp, by simp⟩
    exact hsub hz
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hz, hs⟩ := eq_bary h.ne' z
    rw [hz]
    have hsub := subset_convexHull ℝ ({a, b, c} : Set R2d)
    exact comb3_mem (convex_convexHull ℝ _) (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
      (by positivity) (by positivity) (by positivity) hs
theorem exists_move {U : Set R2d} (hU : IsOpen U) {z : R2d} (hz : z ∈ U) (v : R2d) :
    ∃ η > 0, ∀ t : ℝ, |t| ≤ η → z + t • v ∈ U := by
  have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h0 : (fun t : ℝ => z + t • v) ⁻¹' U ∈ nhds (0 : ℝ) :=
    (hU.preimage hc).mem_nhds (by simpa using hz)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  exact hb (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
theorem ori_pos_of_mem_interior {a b : R2d} (hab : a ≠ b) {S : Set R2d} (hS : ∀ z ∈ S, 0 ≤ ori a b z) {z : R2d}
    (hz : z ∈ interior S) : 0 < ori a b z := by
  obtain ⟨η, hη, h⟩ := exists_move isOpen_interior hz (J (b - a))
  have h1 := hS _ (interior_subset (h (-η) (by rw [abs_neg, abs_of_pos hη])))
  rw [ori_add_smul] at h1
  have := mul_pos hη (cross_sub_J_pos hab)
  linarith
theorem ne_of_ori_pos {a b c : R2d} (h : 0 < ori a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  ⟨ne_of_ori_ne h.ne', ne_of_ori_ne (z := a) (by rw [ori_rotate]; exact h.ne'), ne_of_ori_ne (z := b) (by rw [ori_rotate']; exact h.ne')⟩
theorem mem_interior_tri {a b c : R2d} (h : 0 < ori a b c) {z : R2d} :
    z ∈ interior (convexHull ℝ ({a, b, c} : Set R2d)) ↔ 0 < ori a b z ∧ 0 < ori b c z ∧ 0 < ori c a z := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h
  constructor
  · intro hz
    exact ⟨ori_pos_of_mem_interior hab (fun w hw => ((mem_convexHull_tri h).1 hw).1) hz,
      ori_pos_of_mem_interior hbc (fun w hw => ((mem_convexHull_tri h).1 hw).2.1) hz,
      ori_pos_of_mem_interior hca (fun w hw => ((mem_convexHull_tri h).1 hw).2.2) hz⟩
  · intro hz
    have ho : IsOpen ({z | 0 < ori a b z} ∩ ({z | 0 < ori b c z} ∩ {z | 0 < ori c a z})) :=
      (isOpen_ori_pos a b).inter ((isOpen_ori_pos b c).inter (isOpen_ori_pos c a))
    refine interior_maximal ?_ ho hz
    rintro w ⟨h1, h2, h3⟩
    exact (mem_convexHull_tri h).2 ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
theorem interior_tri_nonempty {a b c : R2d} (h : 0 < ori a b c) : (interior (convexHull ℝ ({a, b, c} : Set R2d))).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c, (mem_interior_tri h).2 ?_⟩
  rw [ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num)]
  simp only [ori_left, ori_right, ori_rotate]
  refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem interior_inter_of_mem {A B : Set R2d} (hB : Convex ℝ B) (hBi : (interior B).Nonempty) {w : R2d} (hA : w ∈ interior A)
    (hw : w ∈ B) : (interior A ∩ interior B).Nonempty := by
  have h : w ∈ closure (interior B) := by
    rw [hB.closure_interior_eq_closure_of_nonempty_interior hBi]
    exact subset_closure hw
  exact mem_closure_iff.1 h _ isOpen_interior hA
theorem exists_param {a b x : R2d} (hab : a ≠ b) (h : ori a b x = 0) : ∃ m : ℝ, x = (1 - m) • a + m • b := by
  have hn : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have := cross_sub_J_pos hab
    rw [cross_sub_J, norm_sq_eq] at this
    simpa using this
  refine ⟨((x 0 - a 0) * (b 0 - a 0) + (x 1 - a 1) * (b 1 - a 1)) / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
  rw [ori_eq] at h
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp
  · linear_combination (-(b 1 - a 1)) * h
  · linear_combination (b 0 - a 0) * h
def TriOf (T : Finset R2d) (a b c : R2d) : Prop := (T : Set R2d) = {a, b, c} ∧ 0 < ori a b c
namespace TriOf
variable {T T' : Finset R2d} {a b c : R2d}
theorem mem_iff (h : TriOf T a b c) {t : R2d} : t ∈ T ↔ t = a ∨ t = b ∨ t = c := by
  rw [← Finset.mem_coe, h.1]
  rfl
theorem rotate (h : TriOf T a b c) : TriOf T b c a := by
  refine ⟨?_, by rw [ori_rotate]; exact h.2⟩
  rw [h.1]
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto
theorem ha (h : TriOf T a b c) : a ∈ T := h.mem_iff.2 (Or.inl rfl)
theorem hb (h : TriOf T a b c) : b ∈ T := h.mem_iff.2 (Or.inr (Or.inl rfl))
theorem hc (h : TriOf T a b c) : c ∈ T := h.mem_iff.2 (Or.inr (Or.inr rfl))
theorem eq (h : TriOf T a b c) (h' : TriOf T' a b c) : T = T' := by
  apply Finset.coe_injective
  rw [h.1, h'.1]
theorem mem_hull (h : TriOf T a b c) {z : R2d} :
    z ∈ convexHull ℝ (T : Set R2d) ↔ 0 ≤ ori a b z ∧ 0 ≤ ori b c z ∧ 0 ≤ ori c a z := by
  rw [h.1]
  exact mem_convexHull_tri h.2
theorem mem_int (h : TriOf T a b c) {z : R2d} :
    z ∈ interior (convexHull ℝ (T : Set R2d)) ↔ 0 < ori a b z ∧ 0 < ori b c z ∧ 0 < ori c a z := by
  rw [h.1]
  exact mem_interior_tri h.2
theorem int_nonempty (h : TriOf T a b c) : (interior (convexHull ℝ (T : Set R2d))).Nonempty := by
  rw [h.1]
  exact interior_tri_nonempty h.2
theorem card (h : TriOf T a b c) : T.card = 3 := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have : T = {a, b, c} := by
    apply Finset.coe_injective
    rw [h.1]
    simp
  rw [this, Finset.card_eq_three]
  exact ⟨a, b, c, hab, hca.symm, hbc, rfl⟩
end TriOf
theorem exists_triOf_of_ori {a b c : R2d} (h : 0 < ori a b c) : ∃ T : Finset R2d, TriOf T a b c := by
  classical
  exact ⟨{a, b, c}, by simp, h⟩
theorem exists_triOf {T : Finset R2d} (hc : T.card = 3) (hi : (interior (convexHull ℝ (T : Set R2d))).Nonempty) :
    ∃ a b c, TriOf T a b c := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
  have hne : ori a b c ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hi
    have hsub : ∀ w ∈ convexHull ℝ ((({a, b, c} : Finset R2d)) : Set R2d), 0 ≤ ori a b w ∧ ori a b w ≤ 0 := by
      intro w hw
      have h2 : convexHull ℝ ((({a, b, c} : Finset R2d)) : Set R2d) ⊆ {z | 0 ≤ ori a b z} ∩ {z | ori a b z ≤ 0} := by
        refine convexHull_min ?_ ((convex_ori_nonneg a b).inter (convex_ori_nonpos a b))
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp
        · simp
        · simp [h0]
      exact h2 hw
    have h1 := ori_pos_of_mem_interior hab (fun w hw => (hsub w hw).1) hz
    linarith [(hsub z (interior_subset hz)).2]
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b, a, c, ?_, by rw [ori_swap]; linarith⟩
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    tauto
  · exact ⟨a, b, c, by simp, h⟩
theorem exists_triOf_first {T : Finset R2d} {a b c p : R2d} (h : TriOf T a b c) (hp : p ∈ T) : ∃ q r, TriOf T p q r := by
  rcases h.mem_iff.1 hp with rfl | rfl | rfl
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h.rotate⟩
  · exact ⟨_, _, h.rotate.rotate⟩
theorem exists_triOf_edge {T : Finset R2d} {a b c p q : R2d} (h : TriOf T a b c) (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) :
    ∃ r, TriOf T p q r ∨ TriOf T q p r := by
  obtain ⟨x, y, h1⟩ := exists_triOf_first h hp
  rcases h1.mem_iff.1 hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨_, Or.inl h1⟩
  · exact ⟨_, Or.inr h1.rotate.rotate⟩
end
end E99Hoop
end

section -- E99Hoop.Interfaces.Circle
open scoped Topology
open Real MeasureTheory intervalIntegral
namespace E99Hoop
noncomputable section
def prim (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, p u
theorem ii_of_bdd {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (a b : ℝ) : IntervalIntegrable p volume a b := by
  refine (intervalIntegrable_const (c := L)).mono_fun hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (hL x).trans (le_abs_self L)
theorem prim_sub {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (x y : ℝ) : prim p x - prim p y = ∫ u in y..x, p u :=
  integral_interval_sub_left (ii_of_bdd hm hL _ _) (ii_of_bdd hm hL _ _)
theorem abs_prim_sub_le {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (x y : ℝ) : |prim p x - prim p y| ≤ L * |x - y| := by
  rw [prim_sub hm hL, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const fun u _ => hL u
theorem prim_periodic {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hp : Function.Periodic p T)
    (h0 : ∫ u in (0 : ℝ)..T, p u = 0) : Function.Periodic (prim p) T := by
  intro x
  have h1 := prim_sub hm hL (x + T) x
  have h2 := hp.intervalIntegral_add_eq x 0
  rw [zero_add, h0] at h2
  rw [h2] at h1
  linarith
theorem ae_hasDerivAt_prim {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) : ∀ᵐ x, HasDerivAt (prim p) (p x) x := by
  have hl : LocallyIntegrable p volume := by
    refine (locallyIntegrable_const L).mono hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => (hL x).trans (le_abs_self L)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with x hx using hx 0
theorem abs_prim_sub_le_of_short {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic p T)
    (h0 : ∫ u in (0 : ℝ)..T, p u = 0) {ω : ℝ} (hω : ∀ s t, s ≤ t → t ≤ s + T → |∫ u in s..t, p u| ≤ ω) (x y : ℝ) :
    |prim p x - prim p y| ≤ ω := by
  have hper := prim_periodic hm hL hp h0
  have h1 := toIcoMod_mem_Ico hT y x
  have h2 : prim p (toIcoMod hT y x) = prim p x := by
    rw [toIcoMod, zsmul_eq_mul, hper.sub_int_mul_eq]
  rw [← h2, prim_sub hm hL]
  exact hω y _ h1.1 h1.2.le
theorem integral_split {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hp : Function.Periodic p T) (s t : ℝ) :
    (∫ u in s..t, p u) + ∫ u in t..(s + T), p u = ∫ u in (0 : ℝ)..T, p u := by
  rw [integral_add_adjacent_intervals (ii_of_bdd hm hL _ _) (ii_of_bdd hm hL _ _), hp.intervalIntegral_add_eq s 0, zero_add]
theorem integral_bounds {g : ℝ → ℝ} (hm : Measurable g) {c₀ F : ℝ} (h1 : ∀ x, c₀ ≤ g x) (h2 : ∀ x, g x ≤ F) {s t : ℝ} (hst : s ≤ t) :
    c₀ * (t - s) ≤ ∫ u in s..t, g u ∧ (∫ u in s..t, g u) ≤ F * (t - s) := by
  have hL : ∀ x, |g x| ≤ max |c₀| |F| := fun x => abs_le_max_abs_abs (h1 x) (h2 x)
  constructor
  · have := integral_mono_on hst intervalIntegrable_const (ii_of_bdd hm hL s t) fun x _ => h1 x
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := integral_mono_on hst (ii_of_bdd hm hL s t) intervalIntegrable_const fun x _ => h2 x
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
theorem abs_integral_mean_sub_le {g : ℝ → ℝ} (hm : Measurable g) {c₀ F P M : ℝ} (hP : 0 < P) (h1 : ∀ x, c₀ ≤ g x) (h2 : ∀ x, g x ≤ F)
    (hp : Function.Periodic g P) (hM : ∫ u in (0 : ℝ)..P, g u = P * M) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + P) :
    |∫ u in s..t, (M - g u)| ≤ P / 4 * (F - c₀) := by
  have hL : ∀ x, |g x| ≤ max |c₀| |F| := fun x => abs_le_max_abs_abs (h1 x) (h2 x)
  have hcF : c₀ ≤ F := (h1 0).trans (h2 0)
  have e1 := integral_split hm hL hp s t
  rw [hM] at e1
  have b1 := integral_bounds hm h1 h2 hst
  have b2 := integral_bounds hm h1 h2 hts
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hm hL s t), intervalIntegral.integral_const, smul_eq_mul]
  set I := ∫ u in s..t, g u
  set I' := ∫ u in t..(s + P), g u
  set l := t - s with hl
  have hl0 : 0 ≤ l := sub_nonneg.2 hst
  have hl1 : 0 ≤ P - l := by linarith
  have b2' : c₀ * (P - l) ≤ I' ∧ I' ≤ F * (P - l) := by
    constructor
    · linarith [b2.1]
    · linarith [b2.2]
  have hq : l * (P - l) ≤ P ^ 2 / 4 := by nlinarith [sq_nonneg (P - 2 * l)]
  have hq' : l * (P - l) * (F - c₀) ≤ P ^ 2 / 4 * (F - c₀) := mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hcF)
  have key : P * (l * M - I) = l * I' - (P - l) * I := by linear_combination l * (-e1)
  have m1 := mul_le_mul_of_nonneg_left b2'.2 hl0
  have m2 := mul_le_mul_of_nonneg_left b2'.1 hl0
  have m3 := mul_le_mul_of_nonneg_left b1.1 hl1
  have m4 := mul_le_mul_of_nonneg_left b1.2 hl1
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hP
    rw [key]
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hP
    rw [key]
    nlinarith
open Classical in
def stepFun (Z : Set ℝ) (z : ℝ) (x : ℝ) : ℝ := if x ∈ Z then 1 else -(z / (2 * π - z))
section stepFun
variable {Z : Set ℝ} {z : ℝ}
theorem stepFun_meas (hZ : MeasurableSet Z) : Measurable (stepFun Z z) := by
  unfold stepFun
  exact Measurable.ite hZ measurable_const measurable_const
theorem ratio_mem (h0 : 0 ≤ z) (h1 : z ≤ π) : 0 ≤ z / (2 * π - z) ∧ z / (2 * π - z) ≤ 1 := by
  have hp := Real.pi_pos
  have h : 0 < 2 * π - z := by linarith
  exact ⟨by positivity, (div_le_one h).2 (by linarith)⟩
theorem abs_stepFun_le (h0 : 0 ≤ z) (h1 : z ≤ π) (x : ℝ) : |stepFun Z z x| ≤ 1 := by
  have h := ratio_mem h0 h1
  unfold stepFun
  split_ifs
  · simp
  · rw [abs_neg, abs_of_nonneg h.1]
    exact h.2
theorem stepFun_periodic (hZ : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) : Function.Periodic (stepFun Z z) (2 * π) := by
  intro x
  unfold stepFun
  by_cases h : x ∈ Z
  · rw [if_pos h, if_pos ((hZ x).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((hZ x).1 h')]
theorem stepFun_eq (x : ℝ) : stepFun Z z x = (1 + z / (2 * π - z)) * Z.indicator 1 x - z / (2 * π - z) := by
  classical
  unfold stepFun
  by_cases h : x ∈ Z
  · rw [if_pos h, Set.indicator_of_mem h]
    simp
  · rw [if_neg h, Set.indicator_of_notMem h]
    ring
theorem integral_indicator_one (hZ : MeasurableSet Z) {s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, Z.indicator (1 : ℝ → ℝ) u = volume.real (Z ∩ Set.Ioc s t) := by
  rw [integral_of_le hst, MeasureTheory.integral_indicator hZ, Measure.restrict_restrict hZ]
  simp
theorem indicator_bound (x : ℝ) : |Z.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Z
  · rw [Set.indicator_of_mem h]
    simp
  · rw [Set.indicator_of_notMem h]
    simp
theorem integral_stepFun (hZ : MeasurableSet Z) {s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, stepFun Z z u = (1 + z / (2 * π - z)) * volume.real (Z ∩ Set.Ioc s t) - z / (2 * π - z) * (t - s) := by
  have hi : IntervalIntegrable (Z.indicator (1 : ℝ → ℝ)) volume s t := ii_of_bdd (measurable_one.indicator hZ) indicator_bound s t
  simp_rw [stepFun_eq]
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_indicator_one hZ hst, intervalIntegral.integral_const, smul_eq_mul]
  ring
theorem vol_period (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) (s : ℝ) :
    volume.real (Z ∩ Set.Ioc s (s + 2 * π)) = volume.real (Z ∩ Set.Ioc 0 (2 * π)) := by
  have hp : Function.Periodic (Z.indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro x
    by_cases h : x ∈ Z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hper x).2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hper x).1 h'))]
  have h := hp.intervalIntegral_add_eq s 0
  have hπ := Real.two_pi_pos
  rwa [zero_add, integral_indicator_one hZ (by linarith), integral_indicator_one hZ hπ.le] at h
theorem integral_stepFun_period (hZ : MeasurableSet Z) (hz : volume.real (Z ∩ Set.Ioc 0 (2 * π)) = z) (h1 : z ≤ π) :
    ∫ u in (0 : ℝ)..(2 * π), stepFun Z z u = 0 := by
  have hp := Real.pi_pos
  have h : 2 * π - z ≠ 0 := by linarith
  rw [integral_stepFun hZ (by positivity), hz]
  field_simp
  ring
theorem abs_integral_stepFun_le (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) (hz : volume.real (Z ∩ Set.Ioc 0 (2 * π)) = z)
    (h1 : z ≤ π) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + 2 * π) : |∫ u in s..t, stepFun Z z u| ≤ z := by
  have hp := Real.pi_pos
  have hz0 : 0 ≤ z := hz ▸ measureReal_nonneg
  obtain ⟨r0, r1⟩ := ratio_mem hz0 h1
  have hd : 0 < 2 * π - z := by linarith
  have hr : z / (2 * π - z) * (2 * π - z) = z := div_mul_cancel₀ _ hd.ne'
  have hfin : ∀ a b : ℝ, volume (Z ∩ Set.Ioc a b) ≠ ⊤ := fun a b =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have v1 : volume.real (Z ∩ Set.Ioc s t) ≤ z := by
    rw [← hz, ← vol_period hZ hper s]
    exact measureReal_mono (Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right hts)) (hfin _ _)
  have v2 : volume.real (Z ∩ Set.Ioc s t) ≤ t - s := by
    have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := Z) (t := Set.Ioc s t)) measure_Ioc_lt_top.ne
    rwa [Real.volume_real_Ioc_of_le hst] at this
  have v3 : z ≤ volume.real (Z ∩ Set.Ioc s t) + (2 * π - (t - s)) := by
    rw [← hz, ← vol_period hZ hper s, ← Set.Ioc_union_Ioc_eq_Ioc hst hts, Set.inter_union_distrib_left]
    refine (measureReal_union_le _ _).trans ?_
    have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := Z) (t := Set.Ioc t (s + 2 * π))) measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc_of_le hts] at this
    linarith
  have v0 : 0 ≤ volume.real (Z ∩ Set.Ioc s t) := measureReal_nonneg
  rw [integral_stepFun hZ hst, abs_le]
  set v := volume.real (Z ∩ Set.Ioc s t)
  set r := z / (2 * π - z)
  constructor <;> nlinarith
end stepFun
theorem exists_center {f : ℝ → ℝ} {x : ℝ} (h : ∀ s t, |f s - f t| ≤ x) : ∃ c, ∀ s, |f s - c| ≤ x / 2 := by
  have hb : BddAbove (Set.range f) := ⟨f 0 + x, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (h s 0)).2]⟩
  have hb' : BddBelow (Set.range f) := ⟨f 0 - x, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (h s 0)).1]⟩
  refine ⟨((⨆ s, f s) + ⨅ s, f s) / 2, fun s => ?_⟩
  have h1 : (⨆ t, f t) - x ≤ ⨅ s, f s := le_ciInf fun s => by
    have : (⨆ t, f t) ≤ f s + x := ciSup_le fun t => by linarith [(abs_le.1 (h t s)).2]
    linarith
  have h2 := le_ciSup hb s
  have h3 := ciInf_le hb' s
  rw [abs_le]
  constructor <;> linarith
end
end E99Hoop
end

section -- E99Hoop.Interfaces.Cone
open scoped EuclideanGeometry Topology
open Real Filter
namespace E99Hoop
noncomputable section
def cone (G : ℝ → ℝ) (z : R2d) : ℝ := ‖z‖ * G (Complex.arg ⟨z 0, z 1⟩)
theorem cone_smul_e {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) {r : ℝ} (hr : 0 ≤ r) (α : ℝ) : cone G (r • e α) = r * G α := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [cone]
  have h1 : ‖r • e α‖ = r := by rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hr.le]
  have h2 : (⟨(r • e α) 0, (r • e α) 1⟩ : ℂ) = (r : ℂ) * (Real.cos α + Real.sin α * Complex.I) := by
    apply Complex.ext <;> simp
    · exact Or.inl (Complex.cos_ofReal_re α).symm
    · exact Or.inl (Complex.sin_ofReal_re α).symm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (⟨(r • e α) 0, (r • e α) 1⟩ : ℂ) = α - k * (2 * π) := by
    rw [h2, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hr]
    refine ⟨toIocDiv Real.two_pi_pos (-π) α, ?_⟩
    rw [toIocMod, zsmul_eq_mul]
  rw [cone, h1, hk, hG.sub_int_mul_eq]
theorem cone_e {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) (α : ℝ) : cone G (e α) = G α := by
  have := cone_smul_e hG zero_le_one α
  rwa [one_smul, one_mul] at this
theorem cone_sub (G H : ℝ → ℝ) (z : R2d) : cone (fun α => G α - H α) z = cone G z - cone H z := by
  simp only [cone]
  ring
theorem line_polar (β u : ℝ) {d : ℝ} (hd : 0 < d) :
    d • e β + u • e (β + π / 2) = √(d ^ 2 + u ^ 2) • e (β + Real.arctan (u / d)) := by
  have hs : 0 < d ^ 2 + u ^ 2 := by positivity
  have h1 : √(1 + (u / d) ^ 2) = √(d ^ 2 + u ^ 2) / d := by
    rw [show 1 + (u / d) ^ 2 = (d ^ 2 + u ^ 2) / d ^ 2 by field_simp, Real.sqrt_div hs.le, Real.sqrt_sq hd.le]
  have h0 : √(d ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hc : √(d ^ 2 + u ^ 2) * Real.cos (Real.arctan (u / d)) = d := by
    rw [Real.cos_arctan, h1]
    field_simp
  have hs' : √(d ^ 2 + u ^ 2) * Real.sin (Real.arctan (u / d)) = u := by
    rw [Real.sin_arctan, h1]
    field_simp
  rw [← J_e]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, J_zero_coord, smul_eq_mul, Real.cos_add]
    linear_combination (-(Real.cos β)) * hc + Real.sin β * hs'
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, J_one_coord, smul_eq_mul, Real.sin_add]
    linear_combination (-(Real.sin β)) * hc - Real.cos β * hs'
theorem slope_bound {ω L d x : ℝ} (hd : 0 < d) :
    |x / √(d ^ 2 + x ^ 2)| * ω + √(d ^ 2 + x ^ 2) * L * |1 / d / (1 + (x / d) ^ 2)| ≤ √(ω ^ 2 + L ^ 2) := by
  have hs : 0 < d ^ 2 + x ^ 2 := by positivity
  set r := √(d ^ 2 + x ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r ^ 2 = d ^ 2 + x ^ 2 := Real.sq_sqrt hs.le
  have h1 : |1 / d / (1 + (x / d) ^ 2)| = d / r ^ 2 := by
    rw [hr2, abs_of_pos (by positivity)]
    field_simp
  rw [h1, abs_div, abs_of_pos hr0]
  apply Real.le_sqrt_of_sq_le
  have h2 : |x| / r * ω + r * L * (d / r ^ 2) = (|x| * ω + d * L) / r := by
    field_simp
  rw [h2, div_pow, div_le_iff₀ (by positivity), hr2]
  nlinarith [sq_nonneg (|x| * L - d * ω), sq_abs x]
theorem line_le {G : ℝ → ℝ} {ω L : ℝ} (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|) (hL0 : 0 ≤ L) (β : ℝ) {d : ℝ} (hd : 0 < d)
    {a b : ℝ} (hab : a ≤ b) :
    √(d ^ 2 + b ^ 2) * G (β + Real.arctan (b / d)) ≤ √(d ^ 2 + a ^ 2) * G (β + Real.arctan (a / d)) + √(ω ^ 2 + L ^ 2) * (b - a) := by
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0)
  have hGc : Continuous G := by
    have : LipschitzWith L.toNNReal G := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
      exact hL x y
    exact this.continuous
  set r : ℝ → ℝ := fun u => √(d ^ 2 + u ^ 2) with hrdef
  set A : ℝ → ℝ := fun u => β + Real.arctan (u / d) with hAdef
  have hpos : ∀ u, 0 < d ^ 2 + u ^ 2 := fun u => by positivity
  have hrc : Continuous r := by fun_prop
  have hAc : Continuous A := by fun_prop
  have hdr : ∀ x, HasDerivAt r (x / √(d ^ 2 + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => d ^ 2 + u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (d ^ 2)
    convert h1.sqrt (hpos x).ne' using 1
    field_simp
  have hdA : ∀ x, HasDerivAt A (1 / d / (1 + (x / d) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u / d) (1 / d) x := (hasDerivAt_id x).div_const d
    refine (h1.arctan.const_add β).congr_deriv ?_
    rw [mul_comm, ← div_eq_mul_one_div]
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun u => r u * G (A u)) (a := a) (b := b)
    (hrc.mul (hGc.comp hAc)).continuousOn (B := fun u => r a * G (A a) + √(ω ^ 2 + L ^ 2) * (u - a)) (B' := fun _ => √(ω ^ 2 + L ^ 2))
    (by simp) (by fun_prop) ?_ ?_ (Set.right_mem_Icc.2 hab)
  · exact key
  · intro x _
    have h1 : HasDerivAt (fun u => r a * G (A a) + √(ω ^ 2 + L ^ 2) * (u - a)) (√(ω ^ 2 + L ^ 2)) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (√(ω ^ 2 + L ^ 2))).const_add (r a * G (A a))
    exact h1.hasDerivWithinAt
  · intro x _ c hc
    apply Eventually.frequently
    have hlim : Tendsto (fun z => |slope r x z| * ω + r x * L * |slope A x z|) (𝓝[>] x)
        (𝓝 (|x / √(d ^ 2 + x ^ 2)| * ω + r x * L * |1 / d / (1 + (x / d) ^ 2)|)) := by
      have t1 := ((hasDerivAt_iff_tendsto_slope.1 (hdr x)).mono_left (nhdsWithin_mono x (fun _ hz => ne_of_gt hz : Set.Ioi x ⊆ {x}ᶜ))).abs
      have t2 := ((hasDerivAt_iff_tendsto_slope.1 (hdA x)).mono_left (nhdsWithin_mono x (fun _ hz => ne_of_gt hz : Set.Ioi x ⊆ {x}ᶜ))).abs
      exact (t1.mul_const ω).add (t2.const_mul (r x * L))
    have hlt := lt_of_le_of_lt (slope_bound (ω := ω) (L := L) (x := x) hd) hc
    filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with z hz hxz
    have hxz : 0 < z - x := sub_pos.2 hxz
    refine lt_of_le_of_lt ?_ hz
    rw [slope_def_field, slope_def_field, slope_def_field, abs_div, abs_div, abs_of_pos hxz, div_le_iff₀ hxz]
    have e1 : (|r z - r x| / (z - x) * ω + r x * L * (|A z - A x| / (z - x))) * (z - x) = |r z - r x| * ω + r x * (L * |A z - A x|) := by
      field_simp
    rw [e1]
    have hrx : 0 ≤ r x := Real.sqrt_nonneg _
    have b1 : (r z - r x) * G (A z) ≤ |r z - r x| * ω :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hω _) (abs_nonneg _))
    have b2 : r x * (G (A z) - G (A x)) ≤ r x * (L * |A z - A x|) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL _ _)) hrx
    calc r z * G (A z) - r x * G (A x) = (r z - r x) * G (A z) + r x * (G (A z) - G (A x)) := by ring
      _ ≤ _ := add_le_add b1 b2
theorem line_abs_le {G : ℝ → ℝ} {ω L : ℝ} (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|) (hL0 : 0 ≤ L) (β : ℝ) {d : ℝ} (hd : 0 < d)
    (a b : ℝ) :
    |√(d ^ 2 + b ^ 2) * G (β + Real.arctan (b / d)) - √(d ^ 2 + a ^ 2) * G (β + Real.arctan (a / d))| ≤ √(ω ^ 2 + L ^ 2) * |b - a| := by
  have hω' : ∀ x, |(fun t => -G t) x| ≤ ω := fun x => by rw [abs_neg]; exact hω x
  have hL' : ∀ x y, |(fun t => -G t) x - (fun t => -G t) y| ≤ L * |x - y| := fun x y => by
    rw [show (fun t => -G t) x - (fun t => -G t) y = -(G x - G y) by ring, abs_neg]
    exact hL x y
  rcases le_total a b with h | h
  · have h1 := line_le hω hL hL0 β hd h
    have h2 := line_le hω' hL' hL0 β hd h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith
  · have h1 := line_le hω hL hL0 β hd h
    have h2 := line_le hω' hL' hL0 β hd h
    rw [abs_sub_comm b a, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith
theorem decompose (β : ℝ) (v : R2d) : v = (inner ℝ v (e β) : ℝ) • e β + (inner ℝ v (e (β + π / 2)) : ℝ) • e (β + π / 2) := by
  have h := Real.sin_sq_add_cos_sq β
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(v 0)) * h
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(v 1)) * h
theorem abs_cone_sub_le {G : ℝ → ℝ} {ω L : ℝ} (hG : Function.Periodic G (2 * π)) (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|)
    (hL0 : 0 ≤ L) (p q : R2d) : |cone G p - cone G q| ≤ √(ω ^ 2 + L ^ 2) * dist p q := by
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0)
  by_cases hpq : p = q
  · simp [hpq]
  have hn : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hpq)
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖p - q‖⁻¹ • (p - q)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have hd1 : p - q = ‖p - q‖ • e γ := by rw [← hγ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have main : ∀ β : ℝ, ∀ s : ℝ, p - q = s • e (β + π / 2) → 0 ≤ (inner ℝ p (e β) : ℝ) → |cone G p - cone G q| ≤ √(ω ^ 2 + L ^ 2) * dist p q := by
    intro β s hs h0
    have hsd : dist p q = |s| := by rw [dist_eq_norm, hs, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    have hdq : (inner ℝ q (e β) : ℝ) = inner ℝ p (e β) := by
      have h1 : (inner ℝ (p - q) (e β) : ℝ) = 0 := by
        rw [hs, inner_smul_left, inner_e_e, show β + π / 2 - β = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
      rw [inner_sub_left] at h1
      linarith
    have hdu : (inner ℝ p (e (β + π / 2)) : ℝ) - inner ℝ q (e (β + π / 2)) = s := by
      rw [← inner_sub_left, hs, inner_smul_left, inner_e_e, sub_self, Real.cos_zero]
      simp
    have hp := decompose β p
    have hq := decompose β q
    rw [hdq] at hq
    set d : ℝ := inner ℝ p (e β)
    set a : ℝ := inner ℝ p (e (β + π / 2))
    set b : ℝ := inner ℝ q (e (β + π / 2))
    rcases h0.eq_or_lt with h0 | h0
    ·
      rw [← h0, zero_smul, zero_add] at hp hq
      have hle : ω ≤ √(ω ^ 2 + L ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg L])
      have hval : ∀ t : ℝ, ∃ x, |x| ≤ ω ∧ ∃ y, |y| ≤ ω ∧ cone G (t • e (β + π / 2)) = if 0 ≤ t then t * x else -t * y := by
        intro t
        refine ⟨G (β + π / 2), hω _, G (β + π / 2 + π), hω _, ?_⟩
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show t • e (β + π / 2) = (-t) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      have hcp : cone G (a • e (β + π / 2)) = if 0 ≤ a then a * G (β + π / 2) else -a * G (β + π / 2 + π) := by
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show a • e (β + π / 2) = (-a) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      have hcq : cone G (b • e (β + π / 2)) = if 0 ≤ b then b * G (β + π / 2) else -b * G (β + π / 2 + π) := by
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show b • e (β + π / 2) = (-b) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      clear hval
      rw [hsd, hp, hq, hcp, hcq, ← hdu]
      have g1 := abs_le.1 (hω (β + π / 2))
      have g2 := abs_le.1 (hω (β + π / 2 + π))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      split_ifs with h1 h2 h2
      · rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hω _) (abs_nonneg _)
      · rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_le]
        constructor <;> nlinarith
      · rw [abs_of_nonpos (by linarith : a - b ≤ 0), abs_le]
        constructor <;> nlinarith
      · rw [show -a * G (β + π / 2 + π) - -b * G (β + π / 2 + π) = -((a - b) * G (β + π / 2 + π)) by ring, abs_neg, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hω _) (abs_nonneg _)
    · rw [hsd, ← hdu, hp, hq, line_polar β a h0, line_polar β b h0, cone_smul_e hG (Real.sqrt_nonneg _), cone_smul_e hG (Real.sqrt_nonneg _)]
      exact line_abs_le hω hL hL0 β h0 b a
  rcases le_total 0 (inner ℝ p (e (γ - π / 2)) : ℝ) with h | h
  · exact main (γ - π / 2) ‖p - q‖ (by rw [sub_add_cancel]; exact hd1) h
  · refine main (γ - π / 2 + π) (-‖p - q‖) ?_ ?_
    · rw [show γ - π / 2 + π + π / 2 = γ + π by ring, e_add_pi, smul_neg, neg_smul, neg_neg]
      exact hd1
    · rw [e_add_pi, inner_neg_right]
      linarith
theorem lipschitz_cone {G : ℝ → ℝ} {ω L : ℝ} (hG : Function.Periodic G (2 * π)) (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|)
    (hL0 : 0 ≤ L) : LipschitzWith (√(ω ^ 2 + L ^ 2)).toNNReal (cone G) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact abs_cone_sub_le hG hω hL hL0 p q
end
end E99Hoop
end

section -- E99Hoop.Interfaces.OneLattice
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
abbrev hull (T : Finset R2d) : Set R2d := convexHull ℝ (T : Set R2d)
def CleanOn (𝒯 : Finset (Finset R2d)) (U : Set R2d) : Prop :=
  (∀ T ∈ 𝒯, (hull T ∩ U).Nonempty → AdmissibleF T) ∧ U ⊆ ⋃ T ∈ 𝒯, hull T
open Classical in
def exMeet (𝒯 : Finset (Finset R2d)) (U : Set R2d) : ℝ := ∑ T ∈ 𝒯 with (hull T ∩ U).Nonempty, exF T
def OneLatticeDisk : Prop :=
  ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H : ℝ), 10 ≤ H → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
    ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (ε * H ^ 2)
def LatticeUnique : Prop :=
  ∃ σa > 0, ∃ Ha C : ℝ, ∀ (Y : Set R2d) (c : R2d) (H σ θ θ' : ℝ) (o o' : R2d), Ha ≤ H → 0 < H → 0 ≤ σ → σ ≤ σa → Sep Y →
    Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (H ^ 2 / 100) → Fits (unitLattice θ' o') Y (Metric.closedBall c H) σ (H ^ 2 / 100) →
    tiltDist θ θ' ≤ C * σ / H
def OneLatticeChain : Prop :=
  ∀ σ > 0, ∀ ε > 0, ∀ κ₀ > 0, ∀ N : ℕ, ∃ ϑ > 0, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : ℕ → R2d) (r : ℕ → ℝ) (H : ℝ), 1 / ϑ ≤ H →
    Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → (∀ j < N, κ₀ * H ≤ r j ∧ r j ≤ H) →
    (∀ j < N, 0 < j → ∃ i < j, ∃ z, Metric.closedBall z (κ₀ * H) ⊆ Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)) →
    (∀ j < N, CleanOn 𝒯 (Metric.closedBall (c j) (r j)) ∧ exMeet 𝒯 (Metric.closedBall (c j) (r j)) ≤ ϑ * H) →
    ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (⋃ j < N, Metric.closedBall (c j) (r j)) σ (ε * H ^ 2)
end
end E99Hoop
end

section -- E99Hoop.Interfaces.Walls
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def WallBasics : Prop := Measurable w ∧ ∀ τ, 0 ≤ w τ ∧ w τ ≤ √3 / 4
def WallCert : Prop :=
  ∃ f : ℝ → ℝ, Measurable f ∧ Function.Periodic f (π / 3) ∧ (∀ᵐ τ, w τ ≤ f τ) ∧ (∀ τ, 0 ≤ f τ ∧ f τ ≤ 0.393059) ∧
    (∫ τ in Set.Ioc 0 (π / 3), max (f τ - 0.3540) 0) ≤ 0.01272 * (π / 3) ∧
    (∫ τ in Set.Ioc 0 (π / 3), max (f τ - 0.3750) 0) ≤ 0.00211 * (π / 3)
def WallFinite : Prop := ∀ τ, GoodTilt τ → WallBound τ (w τ)
def RowFinite : Prop := RowBound (π / 6) cStar
def C0 : ℝ := (√3 - 1) / 4
def CStarFloor (b : ℝ) : Prop := b ≤ cStar
def CStarUpper : Prop := cStar ≤ (3 - √3) / 4
def WallNear30 : Prop :=
  ∀ ε > 0, ∃ x₀ > 0, ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ → w (π / 6 + x) ≤ cStar - (cStar - C0) ^ 2 + ε
theorem C0_lt : C0 < 0.18302 := by
  have h : √3 < 1.73208 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold C0
  linarith
theorem C0_lt_cStar (h : CStarFloor 0.2044) : C0 < cStar := by
  have := C0_lt
  unfold CStarFloor at h
  linarith
end
end E99Hoop
end

section -- E99Hoop.Interfaces.Wave
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
def CondC (Φ : R2d → R2d → ℝ) : Prop :=
  ∀ p q r : R2d, Admissible p q r → Ccw p q r → Φ p q + Φ q r + Φ r p ≤ ex p q r
structure Wave (θ : ℝ) (o : R2d) (Φ : R2d → R2d → ℝ) (P : R2d) (C : ℝ) : Prop where
  odd : ∀ p q, Φ q p = -Φ p q
  bdd : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C
  lip : ∀ p q p' q', dist p q ∈ Set.Icc (3 / 4) (5 / 4) → dist p' q' ∈ Set.Icc (3 / 4) (5 / 4) →
    |Φ p q - Φ p' q'| ≤ C * (dist p p' + dist q q')
  cond : CondC Φ
  frame : ∀ p ∈ unitLattice θ o, ∀ q ∈ unitLattice θ o, dist p q = 1 → Φ p q = inner ℝ P (J (q - p))
  turned : ∀ (θ' : ℝ) (o' : R2d), 0 < tiltDist θ' θ →
    ∃ f : R2d → ℝ, (∀ z, |f z| ≤ C / tiltDist θ' θ) ∧
      ∀ p ∈ unitLattice θ' o', ∀ q ∈ unitLattice θ' o', dist p q = 1 → Φ p q = f q - f p
  chain : ∀ (z : ℕ → R2d) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ), 0 < ζ → (∀ j < m, z (j + 1) = z j + e (t j)) →
    (∀ i j, i ≤ j → j < m → t i ≤ t j) → (∀ j < m, t j ≤ t 0 + 2 * π) → (∀ j < m, ζ ≤ tiltDist (t j) θ) →
    ∀ ψ : ℕ → ℝ, |∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1))| ≤
      C / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|)
def ExistsWave (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (θ : ℝ) (o ν : R2d), ‖ν‖ = 1 → ∃ (Φ : R2d → R2d → ℝ) (P : R2d), Wave θ o Φ P C ∧ b ≤ inner ℝ P ν
theorem Wave.path {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (h : Wave θ o Φ P C) (z : ℕ → R2d) (m : ℕ)
    (hz : ∀ j ≤ m, z j ∈ unitLattice θ o) (h1 : ∀ j < m, dist (z j) (z (j + 1)) = 1) :
    ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) = inner ℝ P (J (z m - z 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hz j (by omega)) (fun j hj => h1 j (by omega)),
      h.frame _ (hz m (by omega)) _ (hz (m + 1) le_rfl) (h1 m (by omega)), ← inner_add_right, ← J_add]
    congr 2
    abel
theorem Wave.turned_path {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (h : Wave θ o Φ P C) (θ' : ℝ) (o' : R2d)
    (hω : 0 < tiltDist θ' θ) (z : ℕ → R2d) (m : ℕ) (hz : ∀ j ≤ m, z j ∈ unitLattice θ' o')
    (h1 : ∀ j < m, dist (z j) (z (j + 1)) = 1) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ 2 * (C / tiltDist θ' θ) := by
  obtain ⟨f, hf, hΦ⟩ := h.turned θ' o' hω
  have hs : ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) = f (z m) - f (z 0) := by
    rw [← Finset.sum_range_sub (fun j => f (z j))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    exact hΦ _ (hz j hj'.le) _ (hz (j + 1) hj') (h1 j hj')
  rw [hs]
  have h2 := abs_sub (f (z m)) (f (z 0))
  linarith [hf (z m), hf (z 0)]
theorem ExistsWave.mono {b b' : ℝ} (h : ExistsWave b) (hb : b' ≤ b) : ExistsWave b' := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun θ o ν hν => ?_⟩
  obtain ⟨Φ, P, h1, h2⟩ := h θ o ν hν
  exact ⟨Φ, P, h1, hb.trans h2⟩
end
end E99Hoop
end
