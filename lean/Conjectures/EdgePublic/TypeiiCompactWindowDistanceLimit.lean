import Mathlib

open Filter

theorem Conjectures.EdgePublic.TypeiiCompactWindowDistanceLimit : (by
  classical
  exact (∀ (K Z : Type) [MetricSpace K] [CompactSpace K] [MetricSpace Z]
    (Y : ℕ → Type) (d : ∀ n, Y n → Y n → ℝ) (f : ∀ n, Y n → K) (B : K → Z),
  Continuous B →
  (∀ a : K, ∃ x : ∀ n, Y n, Filter.Tendsto (fun n => f n (x n)) Filter.atTop (nhds a)) →
  (∀ u : ℕ → ℕ, StrictMono u → ∀ (x y : ∀ k, Y (u k)) (a b : K),
    Filter.Tendsto (fun k => f (u k) (x k)) Filter.atTop (nhds a) →
    Filter.Tendsto (fun k => f (u k) (y k)) Filter.atTop (nhds b) →
    Filter.Tendsto (fun k => d (u k) (x k) (y k)) Filter.atTop (nhds (dist (B a) (B b)))) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
    (∀ x y : Y n, |d n x y - dist (B (f n x)) (B (f n y))| < ε) ∧
    (∀ a : K, ∃ x : Y n, dist (B a) (B (f n x)) < ε))) := by
  intro K Z _ _ _ Y d f B hB hrec hlim ε hε
  apply Eventually.and
  · by_contra h
    obtain ⟨u, hu, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    push Not at hbad
    choose x y hxy using hbad
    obtain ⟨⟨a, b⟩, w, hw, hab⟩ := CompactSpace.tendsto_subseq
      (fun i => (f (u i) (x i), f (u i) (y i)))
    have hx : Tendsto (fun k => f (u (w k)) (x (w k))) atTop (nhds a) := hab.fst_nhds
    have hy : Tendsto (fun k => f (u (w k)) (y (w k))) atTop (nhds b) := hab.snd_nhds
    have hd := hlim (u ∘ w) (hu.comp hw) (fun k => x (w k)) (fun k => y (w k)) a b hx hy
    have hb := (hB.continuousAt.tendsto.comp hx).dist (hB.continuousAt.tendsto.comp hy)
    have ht := (hd.sub hb).abs
    rw [sub_self, abs_zero] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact (hxy (w k)).not_gt hk
  · by_contra h
    obtain ⟨u, hu, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    push Not at hbad
    choose a ha using hbad
    obtain ⟨b, w, hw, hb⟩ := CompactSpace.tendsto_subseq a
    obtain ⟨x, hx⟩ := hrec b
    have hy := hx.comp (hu.comp hw).tendsto_atTop
    have ht := (hB.continuousAt.tendsto.comp hb).dist (hB.continuousAt.tendsto.comp hy)
    rw [dist_self] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact (ha (w k) (x (u (w k)))).not_gt hk
