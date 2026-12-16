module

public import EHP.RootDiskCover
public import EHP.CoefficientSpace

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

theorem root_norm_le_of_centered_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (D : ℝ)
    (hD : ∀ a ∈ p.roots, ∀ b ∈ p.roots, ‖a - b‖ ≤ D) :
    ∀ a ∈ p.roots, ‖a‖ ≤ D := by
  intro a ha
  have hsum := (isCentered_iff_sum_roots p hp hn).mp hc
  have he : (p.roots.map (fun b => a - b)).sum = (p.natDegree : ℂ) * a := by
    change (p.roots.map (fun b => (fun _ : ℂ => a) b - id b)).sum = _
    rw [Multiset.sum_map_sub]
    simp only [id_eq, Multiset.map_const', Multiset.sum_replicate,
      Multiset.map_id', hsum, sub_zero, nsmul_eq_mul,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hle := (norm_multiset_sum_le (p.roots.map (fun b => a - b))).trans
    (Multiset.sum_le_card_nsmul _ D (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
      exact hD a ha c hc))
  rw [he] at hle
  simp only [norm_mul, norm_natCast, Multiset.card_map,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < p.natDegree := by exact_mod_cast hn
  nlinarith

/-- Every positive length superlevel in centered coefficient space is
bounded. This is the compactness-at-infinity part of the existence argument;
upper semicontinuity is a separate obligation. -/
theorem length_superlevel_bounded (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) →
      ENNReal.ofReal δ ≤ length (monicFromCoefficients n a) → ‖a‖ ≤ B := by
  let r := δ / (4 * Real.pi * (n : ℝ) ^ 2)
  let D := 2 / r ^ (n - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; positivity
  have he : 2 * Real.pi * (n : ℝ) ^ 2 * r = δ / 2 := by
    dsimp [r]
    field_simp
    ring
  refine ⟨max D 1 ^ n * n.choose (n / 2), ?_⟩
  intro a hc hlen
  let p := monicFromCoefficients n a
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hdiam : ∀ z ∈ p.roots, ∀ w ∈ p.roots, ‖z - w‖ ≤ D := by
    intro z hz w hw
    by_contra hnot
    have hlarge : 2 / r ^ (p.natDegree - 1) < ‖z - w‖ := by
      simpa only [hd] using lt_of_not_ge hnot
    have hle := length_le_of_separated_roots p hp (by omega) r hr z w hz hw hlarge
    rw [hd, he] at hle
    have hbad := hlen.trans hle
    have hreal : δ ≤ δ / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbad
    linarith
  have hroots := root_norm_le_of_centered_diameter p hp (by omega) hc D hdiam
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hb := coeff_bdd_of_roots_le (RingHom.id ℂ) hp
    (by simpa only [Polynomial.map_id] using IsAlgClosed.splits p)
    (show p.natDegree ≤ n by omega)
    (by simpa only [Polynomial.map_id] using hroots) j.val
  simpa only [p, Polynomial.map_id, monicFromCoefficients_coeff_low] using hb

end EHP
