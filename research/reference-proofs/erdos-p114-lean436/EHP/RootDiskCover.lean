module

public import EHP.CircleLocalLength

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

theorem norm_eval_eq_root_distance_product (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    ‖p.eval z‖ = (p.roots.map (fun a => ‖z - a‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
  have he := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map (z - ·))
  simpa only [Multiset.map_map, Function.comp_def, normHom_apply] using he

theorem pow_le_root_distance_product (s : Multiset ℂ) (z : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hs : ∀ a ∈ s, r ≤ ‖z - a‖) :
    r ^ s.card ≤ (s.map (fun a => ‖z - a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [mul_comm (r ^ s.card) r]
    exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
      (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)))
      (pow_nonneg hr _) (norm_nonneg _)

/-- If two zeros are far apart, the entire unit lemniscate lies in
small disks around the zeros. Multiplicities enter the product estimate. -/
theorem lemniscate_root_disk_cover_of_separated_roots
    (p : ℂ[X]) (hp : p.Monic) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r := by
  classical
  intro z hz
  by_contra hnot
  have hdist (c : ℂ) (hc : c ∈ p.roots) : r < ‖z - c‖ := by
    apply lt_of_not_ge
    intro hd
    apply hnot
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr
      ⟨Multiset.mem_toFinset.mpr hc, by simpa only [mem_closedBall, dist_eq_norm] using hd⟩⟩
  have hpow : 0 < r ^ (p.natDegree - 1) := pow_pos hr _
  have hfar : ∃ c ∈ p.roots, (r ^ (p.natDegree - 1))⁻¹ < ‖z - c‖ := by
    by_contra H
    push Not at H
    have htriangle : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle a z b
    have ha' := H a ha
    have hb' := H b hb
    rw [div_eq_mul_inv] at hab
    linarith
  obtain ⟨c, hc, hfar⟩ := hfar
  have hrest := pow_le_root_distance_product (p.roots.erase c) z r hr.le
    (fun d hd => (hdist d (Multiset.mem_of_mem_erase hd)).le)
  rw [Multiset.card_erase_of_mem hc,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hrest
  have hprod : ‖p.eval z‖ = ‖z - c‖ *
      ((p.roots.erase c).map (fun d => ‖z - d‖)).prod := by
    rw [norm_eval_eq_root_distance_product p hp]
    conv_lhs => rw [← Multiset.cons_erase hc, Multiset.map_cons, Multiset.prod_cons]
  have hlarge : 1 < ‖z - c‖ * r ^ (p.natDegree - 1) := by
    have H := (mul_lt_mul_iff_right₀ hpow).mpr hfar
    simpa only [mul_inv_cancel₀ hpow.ne', mul_comm] using H
  have hle := mul_le_mul_of_nonneg_left hrest (norm_nonneg (z - c))
  have hz' : ‖p.eval z‖ = 1 := hz
  rw [← hprod, hz'] at hle
  exact (not_lt_of_ge hle) hlarge

/-- A finite disk cover gives a global length estimate by the local
Crofton bound. Repeated zeros need not be counted twice in the cover. -/
theorem length_le_of_root_disk_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 ≤ r)
    (hcover : lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r) :
    length p ≤ ENNReal.ofReal (2 * Real.pi * p.natDegree ^ 2 * r) := by
  classical
  have hcover' : lemniscate p ⊆
      ⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hz)
    obtain ⟨hc, hzball⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hz, hzball⟩⟩
  have hcard : p.roots.toFinset.card ≤ p.natDegree := by
    exact (Multiset.toFinset_card_le _).trans (card_roots' p)
  calc
    length p ≤ μH[1] (⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r) :=
      measure_mono hcover'
    _ ≤ ∑ c ∈ p.roots.toFinset, μH[1] (lemniscate p ∩ closedBall c r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ p.roots.toFinset, ENNReal.ofReal (2 * Real.pi * p.natDegree * r) :=
      Finset.sum_le_sum (fun c _ => lemniscate_length_in_closedBall p hp hn c r hr)
    _ ≤ (p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = _ := by
      rw [show (p.natDegree : ℝ≥0∞) = ENNReal.ofReal (p.natDegree : ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem length_le_of_separated_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    length p ≤ ENNReal.ofReal (2 * Real.pi * p.natDegree ^ 2 * r) :=
  length_le_of_root_disk_cover p hp hn r hr.le
    (lemniscate_root_disk_cover_of_separated_roots p hp r hr a b ha hb hab)

end EHP
