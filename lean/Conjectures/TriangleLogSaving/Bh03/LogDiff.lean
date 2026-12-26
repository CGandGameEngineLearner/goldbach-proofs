import Conjectures.TriangleLogSaving.Bh03.Disk

noncomputable section
open scoped Classical
open Finset Metric
namespace BH26

private theorem extend_zeros {c : ℂ} {q : ℝ} {f : ℂ → ℂ} {s t : Finset ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c q))
    (hs : ∀ z, z ∈ s ↔ z ∈ closedBall c q ∧ f z = 0)
    (hst : s ⊆ t) (ht : ∀ z ∈ t, z ∈ closedBall c q)
    {A : Type} [AddCommMonoid A] (v : ℂ → ℕ → A) (hv : ∀ z, v z 0 = 0) :
    (∑ z ∈ s, v z (analyticOrderNatAt f z)) = ∑ z ∈ t, v z (analyticOrderNatAt f z) := by
  apply Finset.sum_subset hst
  intro z hz hn
  have hne : f z ≠ 0 := fun h => hn ((hs z).mpr ⟨ht z hz, h⟩)
  simp [analyticOrderNatAt, (hf z (ht z hz)).analyticOrderAt_eq_zero.mpr hne, hv]

theorem disk_logDiff {r q R : ℝ} (hr : 0 < r) (hrq : r < q) (hqR : q < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℂ) (M : ℝ) (f g : ℂ → ℂ),
      1 ≤ M → AnalyticOnNhd ℂ f (closedBall c R) → AnalyticOnNhd ℂ g (closedBall c R) →
      1 ≤ ‖f c‖ → 1 ≤ ‖g c‖ →
      (∀ z ∈ closedBall c R, ‖f z‖ ≤ M ∧ ‖g z‖ ≤ M) →
      ∃ (E : Finset ℂ) (b H : ℂ → ℂ),
        (∀ z, z ∈ E ↔ z ∈ closedBall c q ∧ analyticOrderAt f z ≠ analyticOrderAt g z) ∧
        AnalyticOnNhd ℂ H (closedBall c r) ∧
        (∑ z ∈ E, ‖b z‖) ≤ K * (1 + Real.log M) ∧
        (∀ z ∈ closedBall c r, ‖H z‖ ≤ K * (1 + Real.log M)) ∧
        (∀ z ∈ closedBall c r, f z ≠ 0 → g z ≠ 0 →
          deriv g z / g z - deriv f z / f z = H z + ∑ a ∈ E, b a / (z - a)) := by
  obtain ⟨K, hK, hd⟩ := disk_single hr hrq hqR
  refine ⟨K+K, by positivity, ?_⟩
  intro c M f g hM hf hg hc hc' hb
  obtain ⟨s, A, hs, _, ha, hns, hA, he⟩ := hd c M f hM hf hc (fun z hz => (hb z hz).1)
  obtain ⟨t, B, ht, _, hbb, hnt, hB, he'⟩ := hd c M g hM hg hc' (fun z hz => (hb z hz).2)
  let u := s ∪ t
  let E := u.filter (fun z => analyticOrderAt f z ≠ analyticOrderAt g z)
  let b := fun z : ℂ => (analyticOrderNatAt g z : ℂ) - (analyticOrderNatAt f z : ℂ)
  have hu (z : ℂ) (hz : z ∈ u) : z ∈ closedBall c q := by
    rcases Finset.mem_union.mp hz with h|h
    · exact ((hs z).mp h).1
    · exact ((ht z).mp h).1
  have hsf : s ⊆ u := Finset.subset_union_left
  have hsg : t ⊆ u := Finset.subset_union_right
  have hsu : E ⊆ u := Finset.filter_subset _ _
  have had := hf.mono (closedBall_subset_closedBall hqR.le)
  have hbd := hg.mono (closedBall_subset_closedBall hqR.le)
  refine ⟨E, b, fun z => B z - A z, ?_, fun z h => (hbb z h).sub (ha z h), ?_, ?_, ?_⟩
  · intro z
    unfold E
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨hu z hz, h⟩
    rintro ⟨hz,h⟩
    refine ⟨?_,h⟩
    by_contra hn
    have hf0 : f z ≠ 0 := fun h => hn (hsf ((hs z).mpr ⟨hz,h⟩))
    have hg0 : g z ≠ 0 := fun h => hn (hsg ((ht z).mpr ⟨hz,h⟩))
    apply h
    rw [(had z hz).analyticOrderAt_eq_zero.mpr hf0, (hbd z hz).analyticOrderAt_eq_zero.mpr hg0]
  · calc
      _ ≤ ∑ z ∈ u, ‖b z‖ := Finset.sum_le_sum_of_subset_of_nonneg hsu (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ z ∈ u, ((analyticOrderNatAt g z : ℝ) + (analyticOrderNatAt f z : ℝ)) := by
        apply Finset.sum_le_sum
        intro z _
        exact (norm_sub_le _ _).trans_eq (by simp)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,
          ← extend_zeros hbd ht hsg hu (fun _ n => (n:ℝ)) (by simp),
          ← extend_zeros had hs hsf hu (fun _ n => (n:ℝ)) (by simp), add_mul]
        exact add_le_add hnt hns
  · intro z hz
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB z hz) (hA z hz))
  · intro z hz hfz hgz
    have hsum : (∑ a ∈ E, b a / (z-a)) = ∑ a ∈ u, b a / (z-a) := by
      apply Finset.sum_subset hsu
      intro a has hne
      have heq : analyticOrderAt f a = analyticOrderAt g a := by
        by_contra h
        exact hne (Finset.mem_filter.mpr ⟨has,h⟩)
      simp [b, analyticOrderNatAt, heq]
    rw [he z hz hfz, he' z hz hgz, hsum,
      extend_zeros had hs hsf hu (fun a n => (n:ℂ)/(z-a)) (by simp),
      extend_zeros hbd ht hsg hu (fun a n => (n:ℂ)/(z-a)) (by simp)]
    simp only [b, sub_div, Finset.sum_sub_distrib]
    ring

end BH26
