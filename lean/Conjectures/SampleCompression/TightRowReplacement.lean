import Mathlib

theorem Conjectures.SampleCompression.TightRowReplacement : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ k),
        ∑ h, if fit s h then w V h else 0
    let W := fun w : Y → F → ℝ =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ score w s
    let tight := fun s => real s ∧ ∀ w, W w → score w s = 1
    ∀ (U : Y), U.card ≤ k → ∀ h g : F,
      (∃ w, W w ∧ 0 < w U h) →
      (∀ s, tight s → U ⊆ s → fit s h → fit s g) →
      ∃ v, W v ∧ 0 < v U g) := by
  classical
  intro X inst H k Y F fit real score W tight U _ h g hex keep
  obtain ⟨a, ha, pa⟩ := hex
  by_cases eq : g = h
  · exact ⟨a, ha, eq.symm ▸ pa⟩
  let bad := fun s : Y => real s ∧ U ⊆ s ∧ fit s h ∧ ¬ fit s g
  have build (S : Finset Y) : ∃ w, W w ∧ ∃ d : ℝ, 0 < d ∧ d ≤ w U h ∧
      ∀ s ∈ S, bad s → 1 + d ≤ score w s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨a, ha, a U h, pa, le_rfl, by simp⟩
    | @insert t S _ ih =>
      obtain ⟨w, hw, d, pd, hd, hs⟩ := ih
      by_cases bt : bad t
      · have ex : ∃ z, W z ∧ score z t ≠ 1 := by
          by_contra! no
          exact bt.2.2.2 (keep t ⟨bt.1, no⟩ bt.2.1 bt.2.2.1)
        obtain ⟨z, hz, ne⟩ := ex
        have gt := lt_of_le_of_ne (hz.2.2 t bt.1) (Ne.symm ne)
        let m := fun V f => (w V f + z V f) / 2
        have avg (s : Y) : score m s = (score w s + score z s) / 2 := by
          simp only [score, Finset.sum_div, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro V _
          apply Finset.sum_congr rfl
          intro f _
          by_cases hf : fit s f <;> simp [hf, m]
        have hm : W m := by
          refine ⟨fun V f => div_nonneg (add_nonneg (hw.1 V f) (hz.1 V f)) (by norm_num), ?_, ?_⟩
          · intro V
            simp only [m, ← Finset.sum_div, Finset.sum_add_distrib, hw.2.1, hz.2.1]
            norm_num
          · intro s r
            rw [avg]
            linarith [hw.2.2 s r, hz.2.2 s r]
        let e := min d (score z t - 1)
        have ed : e ≤ d := min_le_left _ _
        have et : e ≤ score z t - 1 := min_le_right _ _
        refine ⟨m, hm, e / 2, div_pos (lt_min pd (sub_pos.mpr gt)) (by norm_num), ?_, ?_⟩
        · change e / 2 ≤ (w U h + z U h) / 2
          linarith [hz.1 U h]
        · intro s mem b
          rw [avg]
          rcases Finset.mem_insert.mp mem with rfl | mem
          · linarith [hw.2.2 s b.1]
          · linarith [hs s mem b, hz.2.2 s b.1]
      · refine ⟨w, hw, d, pd, hd, ?_⟩
        intro s mem b
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact (bt b).elim
        · exact hs s mem b
  obtain ⟨w, hw, d, pd, hd, hs⟩ := build Finset.univ
  let delta := fun (f : F) (V : Y) (j : F) => if V = U then (if j = f then d else 0) else 0
  let v := fun V j => w V j - delta h V j + delta g V j
  have mass (V : Y) (B : Finset F) :
      ∑ j ∈ B, v V j = (∑ j ∈ B, w V j) - (if V = U then (if h ∈ B then d else 0) else 0) +
        (if V = U then (if g ∈ B then d else 0) else 0) := by
    by_cases e : V = U <;> simp [v, delta, e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V j
    refine add_nonneg (sub_nonneg.mpr ?_) ?_
    · by_cases e : V = U
      · subst V
        by_cases q : j = h
        · subst j
          simpa [delta] using hd
        · simpa [delta, q] using hw.1 U j
      · simpa [delta, e] using hw.1 V j
    · unfold delta
      split_ifs <;> first | exact pd.le | exact le_rfl
  · intro V
    rw [mass, hw.2.1]
    simp
  · intro s r
    let A := s.powerset.filter (fun V => V.card ≤ k)
    let B := Finset.univ.filter (fun j : F => fit s j)
    have form (u : Y → F → ℝ) : score u s = ∑ V ∈ A, ∑ j ∈ B, u V j := by
      simp only [score, A, B, Finset.sum_filter]
    have diff : score v s = score w s - (if U ∈ A then (if h ∈ B then d else 0) else 0) +
        (if U ∈ A then (if g ∈ B then d else 0) else 0) := by
      rw [form, form]
      simp only [mass, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [diff]
    have base := hw.2.2 s r
    by_cases u : U ∈ A
    · by_cases p : h ∈ B
      · by_cases q : g ∈ B
        · simpa [u, p, q] using base
        · have b : bad s := ⟨r, Finset.mem_powerset.mp (Finset.mem_filter.mp u).1,
            (Finset.mem_filter.mp p).2, fun x => q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x⟩)⟩
          simp only [u, p, q, ↓reduceIte]
          linarith [hs s (Finset.mem_univ _) b]
      · by_cases q : g ∈ B <;> simp [u, p, q] <;> linarith
    · simpa [u] using base
  · simp [v, delta, eq]
    exact add_pos_of_nonneg_of_pos (hw.1 U g) pd
