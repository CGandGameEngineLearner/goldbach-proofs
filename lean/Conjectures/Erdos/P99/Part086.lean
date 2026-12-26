import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part084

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

section -- E99Hoop.Lattice.Net
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem card_le_of_sep {s : Finset R2d} (hs : Sep (s : Set R2d)) {z : R2d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ p ∈ s, dist p z ≤ ρ) :
    (s.card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  have hd : Set.PairwiseDisjoint (s : Set R2d) fun p => Metric.ball p (1 / 2 : ℝ) := by
    intro p hp q hq hne
    refine Metric.ball_disjoint_ball ?_
    have := hs p hp q hq hne
    linarith
  have h1 := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hd (fun p _ => Metric.isOpen_ball.measurableSet)
  have h2 : (⋃ p ∈ s, Metric.ball p (1 / 2 : ℝ)) ⊆ Metric.ball z (ρ + 1 / 2) := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.1 hw
    rw [Metric.mem_ball] at hwp ⊢
    linarith [dist_triangle w p z, h p hp]
  have h3 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h2
  rw [h1] at h3
  simp only [EuclideanSpace.volume_ball_fin_two] at h3
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : ((s.card : ℝ) * (1 / 2) ^ 2) * π ≤ (ρ + 1 / 2) ^ 2 * π := by linarith
  have h5 := le_of_mul_le_mul_right h4 Real.pi_pos
  nlinarith
theorem dv_zero (θ : ℝ) : dv θ 0 = e (θ + π / 2) := by
  rw [dv]
  congr 1
  simp
theorem dv_one (θ : ℝ) : dv θ 1 = e (θ + π / 2 + π / 3) - e (θ + π / 2) := by
  rw [← e_add_two_pi_div_three, dv]
  congr 1
  simp
  ring
theorem nd_sub (θ : ℝ) (x : R2d) (n m : G) : nd θ x n - nd θ x m =
    ((n.1 : ℝ) - m.1 - (n.2 - m.2)) • e (θ + π / 2) + ((n.2 : ℝ) - m.2) • e (θ + π / 2 + π / 3) := by
  rw [nd, nd, dv_zero, dv_one]
  module
theorem nd_sub_center (θ : ℝ) (x : R2d) (n : G) : nd θ x n - x =
    ((n.1 : ℝ) - n.2) • e (θ + π / 2) + (n.2 : ℝ) • e (θ + π / 2 + π / 3) := by
  rw [nd, dv_zero, dv_one]
  module
theorem dist_nd_sq (θ : ℝ) (x : R2d) (n : G) : dist (nd θ x n) x ^ 2 = (n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 := by
  rw [dist_eq_norm, nd_sub_center, norm_sq_lat]
  ring
theorem nd_mem (θ : ℝ) (x : R2d) (n : G) : nd θ x n ∈ unitLattice (θ + π / 2) x := by
  refine ⟨n.1 - n.2, n.2, ?_⟩
  rw [← sub_eq_iff_eq_add', nd_sub_center]
  push_cast
  rfl
theorem exists_nd_of_mem {θ : ℝ} {x p : R2d} (hp : p ∈ unitLattice (θ + π / 2) x) : ∃ n : G, nd θ x n = p := by
  obtain ⟨a, b, rfl⟩ := hp
  refine ⟨(a + b, b), ?_⟩
  rw [← sub_eq_iff_eq_add', nd_sub_center]
  push_cast
  module
theorem nd_injective (θ : ℝ) (x : R2d) : Function.Injective (nd θ x) := by
  intro n m h
  have h1 := nd_sub_center θ x n
  rw [h, nd_sub_center] at h1
  obtain ⟨h2, h3⟩ := lat_coord_unique h1
  have h4 : (m.1 : ℝ) = n.1 := by linarith
  exact Prod.ext (by exact_mod_cast h4.symm) (by exact_mod_cast h3.symm)
theorem hN_le_dist (θ : ℝ) (x : R2d) (n : G) : (hN n : ℝ) ≤ 2 * dist (nd θ x n) x := by
  have h := dist_nd_sq θ x n
  have h0 : 0 ≤ 2 * dist (nd θ x n) x := by positivity
  have key : ∀ y : ℝ, y ^ 2 ≤ 4 * dist (nd θ x n) x ^ 2 → |y| ≤ 2 * dist (nd θ x n) x := by
    intro y hy
    refine abs_le_of_sq_le_sq ?_ h0
    linarith
  rw [← mem_HX, mem_HX_iff]
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;> rw [h]
  · nlinarith [sq_nonneg (n.2 : ℝ)]
  · nlinarith [sq_nonneg (n.1 : ℝ)]
  · nlinarith [sq_nonneg ((n.1 : ℝ) - n.2)]
theorem sq_add_le {p q m : ℝ} (hp : |p| ≤ m) (hq : |q| ≤ m) (hs : |p + q| ≤ m) : p ^ 2 + p * q + q ^ 2 ≤ m ^ 2 := by
  have h1 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  have h2 := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
  have h3 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  rcases le_total 0 (p * q) with h | h
  · nlinarith
  · rcases le_total 0 (p * (p + q)) with h' | h'
    · nlinarith
    · nlinarith
theorem dist_nd_le_hN (θ : ℝ) (x : R2d) (n : G) : dist (nd θ x n) x ≤ 3 / 5 * hN n := by
  have h := dist_nd_sq θ x n
  have h0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  obtain ⟨a1, a2, a3⟩ := mem_HX_iff.1 (mem_HX.2 (le_refl (hN n : ℝ)))
  have h1 := sq_add_le a1 a2 (by rwa [show 2 * (n.1 : ℝ) - n.2 + (2 * n.2 - n.1) = n.1 + n.2 by ring])
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  nlinarith
theorem mem_net {θ : ℝ} {x : R2d} {r : ℝ} {p : R2d} : p ∈ net θ x r ↔ ∃ n ∈ HX r, nd θ x n = p := by
  classical
  rw [net]
  exact Finset.mem_image
theorem card_net (θ : ℝ) (x : R2d) (r : ℝ) : (net θ x r).card = (HX r).card := by
  classical
  rw [net]
  exact Finset.card_image_of_injective _ (nd_injective θ x)
theorem sep_net (θ : ℝ) (x : R2d) (r : ℝ) : Sep (net θ x r : Set R2d) := by
  refine (sep_unitLattice (θ + π / 2) x).mono ?_
  intro p hp
  obtain ⟨n, -, rfl⟩ := mem_net.1 (Finset.mem_coe.1 hp)
  exact nd_mem θ x n
theorem sep_image_nd [DecidableEq R2d] (θ : ℝ) (x : R2d) (s : Finset G) : Sep ((s.image (nd θ x) : Finset R2d) : Set R2d) := by
  refine (sep_unitLattice (θ + π / 2) x).mono ?_
  intro p hp
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  exact nd_mem θ x n
theorem netFacts : NetFacts := by
  intro θ x r
  refine ⟨sep_net θ x r, ?_, ?_, nd_injective θ x⟩
  · intro w hw
    obtain ⟨s, hs, hd⟩ := unitLattice_cover (θ + π / 2) x w
    obtain ⟨n, rfl⟩ := exists_nd_of_mem hs
    refine ⟨_, mem_net.2 ⟨n, mem_HX.2 ?_, rfl⟩, hd⟩
    have h1 := hN_le_dist θ x n
    have h2 := dist_triangle_left (nd θ x n) x w
    linarith
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_net.1 ha
    have h1 := dist_nd_le_hN θ x n
    have h2 := mem_HX.1 hn
    linarith
theorem transfer : Transfer := by
  classical
  refine ⟨225, by norm_num, ?_⟩
  rintro Y θ o A B m - hB hcov ⟨D, hD, hm⟩
  refine ⟨fun z => ∑ a ∈ A with dist a z ≤ 7, D a, ?_, ?_⟩
  · intro z hz
    have hnn : ∀ a ∈ A.filter (fun a => dist a z ≤ 7), 0 ≤ D a := fun a ha => (hD a (Finset.mem_filter.1 ha).1).1
    have hsub : ∀ w : R2d, dist w z ≤ 5 → ∃ a ∈ A, dist w a ≤ 5 ∧ D a ≤ ∑ a ∈ A with dist a z ≤ 7, D a := by
      intro w hw
      obtain ⟨a, ha, hwa⟩ := hcov z hz w (by linarith)
      refine ⟨a, ha, by linarith, Finset.single_le_sum (f := D) hnn (Finset.mem_filter.2 ⟨ha, ?_⟩)⟩
      linarith [dist_triangle_left a z w]
    refine ⟨Finset.sum_nonneg hnn, ?_, ?_⟩
    · intro y hy hyz
      obtain ⟨a, ha, h5, hle⟩ := hsub y hyz
      obtain ⟨p, hp, hd⟩ := (hD a ha).2.1 y hy h5
      exact ⟨p, hp, hd.trans hle⟩
    · intro p hp hpz
      obtain ⟨a, ha, h5, hle⟩ := hsub p hpz
      obtain ⟨y, hy, hd⟩ := (hD a ha).2.2 p hp h5
      exact ⟨y, hy, hd.trans hle⟩
  · simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ a ∈ A, ∑ z ∈ B, (if dist a z ≤ 7 then D a else 0) ≤ 225 * D a := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hD a ha).1
      have h2 := card_le_of_sep (s := B.filter fun z => dist a z ≤ 7) (z := a) (ρ := 7)
        (hB.mono (by exact_mod_cast Finset.filter_subset _ B)) (by norm_num)
        (fun p hp => by rw [dist_comm]; exact (Finset.mem_filter.1 hp).2)
      norm_num at h2 ⊢
      exact h2
    calc _ ≤ ∑ a ∈ A, 225 * D a := Finset.sum_le_sum h1
      _ = 225 * ∑ a ∈ A, D a := by rw [Finset.mul_sum]
      _ ≤ 225 * m := by linarith
theorem exists_bad_net {X : Set R2d} (hX : Sep X) {N : Finset R2d} {D : R2d → ℝ} (hD : ∀ a ∈ N, 0 ≤ D a) {m σ ρ : ℝ} (hσ : 0 < σ)
    (hm : ∑ a ∈ N, D a ≤ m) {x : R2d} (hcov : ∀ w : R2d, dist w x ≤ ρ → ∃ a ∈ N, dist w a ≤ 1) :
    ∃ B : Finset R2d, (B.card : ℝ) ≤ 9 * m / σ ∧ ∀ y ∈ X ∩ Metric.closedBall x ρ, y ∉ B → ∃ a ∈ N, dist y a ≤ 1 ∧ D a ≤ σ := by
  classical
  have hfin : (X ∩ Metric.closedBall x ρ).Finite := hX.finite_inter Metric.isBounded_closedBall
  set F := hfin.toFinset with hF
  set Bd := N.filter fun a => σ < D a with hBd
  have hFX : (F : Set R2d) ⊆ X := by
    rw [hF, hfin.coe_toFinset]
    exact Set.inter_subset_left
  refine ⟨Bd.biUnion fun a => F.filter fun y => dist y a ≤ 1, ?_, ?_⟩
  · have h1 : ((Bd.biUnion fun a => F.filter fun y => dist y a ≤ 1).card : ℝ) ≤ ∑ a ∈ Bd, ((F.filter fun y => dist y a ≤ 1).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ a ∈ Bd, ((F.filter fun y => dist y a ≤ 1).card : ℝ) ≤ 9 := by
      intro a _
      have h3 := card_le_of_sep (s := F.filter fun y => dist y a ≤ 1) (z := a) (ρ := 1)
        (hX.mono (fun y hy => hFX (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1))) (by norm_num)
        (fun p hp => (Finset.mem_filter.1 hp).2)
      norm_num at h3 ⊢
      exact h3
    have h4 : (Bd.card : ℝ) * σ ≤ m := by
      calc (Bd.card : ℝ) * σ = ∑ a ∈ Bd, σ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Bd, D a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2.le
        _ ≤ ∑ a ∈ N, D a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ => hD a ha
        _ ≤ m := hm
    have h5 := Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul] at h5
    rw [le_div_iff₀ hσ]
    have h6 := mul_le_mul_of_nonneg_right (h1.trans h5) hσ.le
    linarith
  · intro y hy hyB
    obtain ⟨a, ha, hya⟩ := hcov y (Metric.mem_closedBall.1 hy.2)
    refine ⟨a, ha, hya, ?_⟩
    by_contra hlt
    exact hyB (Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, not_le.1 hlt⟩, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy, hya⟩⟩)
theorem fitsOfGood : FitsOfGood := by
  refine ⟨9, by norm_num, ?_⟩
  rintro Y θ₁ θ o x r ρ m σ hY hσ hρ ⟨D, hD, hm⟩
  have hcov : ∀ w : R2d, dist w x ≤ ρ → ∃ a ∈ net θ₁ x r, dist w a ≤ 1 := fun w hw => (netFacts θ₁ x r).2.1 w (by linarith)
  obtain ⟨B, hB, h1⟩ := exists_bad_net hY (fun a ha => (hD a ha).1) hσ hm hcov
  obtain ⟨B', hB', h2⟩ := exists_bad_net (sep_unitLattice θ o) (fun a ha => (hD a ha).1) hσ hm hcov
  refine ⟨B, B', hB, hB', fun y hy hyB => ?_, fun p hp hpB => ?_⟩
  · obtain ⟨a, ha, hya, hle⟩ := h1 y hy hyB
    obtain ⟨p, hp, hd⟩ := (hD a ha).2.1 y hy.1 (by linarith)
    exact ⟨p, hp, hd.trans hle⟩
  · obtain ⟨a, ha, hya, hle⟩ := h2 p hp hpB
    obtain ⟨y, hy, hd⟩ := (hD a ha).2.2 p hp.1 (by linarith)
    exact ⟨y, hy, hd.trans hle⟩
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Rigid0
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem adm_of_triOf {T : Finset R2d} {a b c : R2d} (hA : AdmissibleF T) (h : TriOf T a b c) :
    1 ≤ dist a b ∧ 1 ≤ dist b c ∧ 1 ≤ dist c a ∧ ∃ (O : R2d) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧ dist a O = r ∧ dist b O = r ∧ dist c O = r := by
  obtain ⟨p, q, s, hT, h1, h2, h3, O, r, hr, hp, hq, hs⟩ := hA
  have hm : ∀ t ∈ T, t = p ∨ t = q ∨ t = s := by
    intro t ht
    have h4 : t ∈ (T : Set R2d) := ht
    rw [hT] at h4
    simpa using h4
  have hO : ∀ t ∈ T, dist t O = r := by
    intro t ht
    rcases hm t ht with rfl | rfl | rfl <;> assumption
  have hd : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 1 ≤ dist t u := by
    intro t ht u hu hne
    rcases hm t ht with rfl | rfl | rfl <;> rcases hm u hu with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | assumption | (rw [dist_comm]; assumption)
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  exact ⟨hd a h.ha b h.hb hab, hd b h.hb c h.hc hbc, hd c h.hc a h.ha hca, O, r, by rw [← hp]; exact dist_nonneg, hr,
    hO a h.ha, hO b h.hb, hO c h.hc⟩
theorem no_mean {s t u A B C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : s + t + u = 1) (hm : s * A + t * B + u * C ≤ 1)
    (hA : 1 < A) (hB : 1 < B) (hC : 1 < C) : False := by
  have i1 := mul_nonneg hs (sub_nonneg.2 hA.le)
  have i2 := mul_nonneg ht (sub_nonneg.2 hB.le)
  have i3 := mul_nonneg hu (sub_nonneg.2 hC.le)
  have e : s * (A - 1) + t * (B - 1) + u * (C - 1) = s * A + t * B + u * C - (s + t + u) := by ring
  have k1 : s = 0 := (mul_eq_zero.1 (by linarith : s * (A - 1) = 0)).resolve_right (by linarith)
  have k2 : t = 0 := (mul_eq_zero.1 (by linarith : t * (B - 1) = 0)).resolve_right (by linarith)
  have k3 : u = 0 := (mul_eq_zero.1 (by linarith : u * (C - 1) = 0)).resolve_right (by linarith)
  linarith
theorem coverOfClean : CoverOfClean := by
  intro Y 𝒯 U z h hc hz
  obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hc.2 hz)
  have hA := hc.1 T hT ⟨z, hzT, hz⟩
  obtain ⟨a, b, c, h1⟩ := h.exists_triOf hT
  obtain ⟨-, -, -, O, r, hr0, hr, ha, hb, hc'⟩ := adm_of_triOf hA h1
  have hY := (h.triple T hT).1
  have hzT' : z ∈ convexHull ℝ (T : Set R2d) := hzT
  rw [h1.mem_hull] at hzT'
  obtain ⟨p1, p2, p3⟩ := hzT'
  obtain ⟨hz1, hsum⟩ := eq_bary h1.2.ne' z
  have s0 : 0 ≤ ori b c z / ori a b c := div_nonneg p2 h1.2.le
  have t0 : 0 ≤ ori c a z / ori a b c := div_nonneg p3 h1.2.le
  have u0 : 0 ≤ ori a b z / ori a b c := div_nonneg p1 h1.2.le
  set s := ori b c z / ori a b c
  set t := ori c a z / ori a b c
  set u := ori a b z / ori a b c
  have e1 := dist_sq_comb3 O a b c hsum
  have e2 := dist_sq_comb3 z a b c hsum
  rw [← hz1, dist_self] at e2
  rw [← hz1, ha, hb, hc'] at e1
  have h5 : s * dist a z ^ 2 + t * dist b z ^ 2 + u * dist c z ^ 2 ≤ 1 := by
    have h6 : s * r ^ 2 + t * r ^ 2 + u * r ^ 2 = r ^ 2 := by rw [← add_mul, ← add_mul, hsum, one_mul]
    have h7 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
    have h8 := sq_nonneg (dist z O)
    linarith
  by_contra hcon
  push Not at hcon
  have hsq : ∀ y ∈ Y, 1 < dist y z ^ 2 := fun y hy => one_lt_pow₀ (hcon y hy) two_ne_zero
  exact no_mean s0 t0 u0 hsum h5 (hsq a (hY h1.ha)) (hsq b (hY h1.hb)) (hsq c (hY h1.hc))
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Unique
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem p882_exists_bad {L L' Y : Set R2d} {z : R2d} {ρ σ m m' : ℝ} (hL : Sep L) (hσ1 : σ ≤ 1 / 4)
    (h : Fits L Y (Metric.closedBall z ρ) σ m) (h' : Fits L' Y (Metric.closedBall z ρ) σ m') :
    ∃ A : Finset R2d, (A.card : ℝ) ≤ m + m' ∧ ∀ p ∈ L, dist p z ≤ ρ - 1 → p ∉ A → ∃ p' ∈ L', dist p p' ≤ 2 * σ := by
  classical
  obtain ⟨B, B', -, hB', -, h4⟩ := h
  obtain ⟨C, C', hC, -, h3, -⟩ := h'
  have hg : ∀ y : R2d, ∃ q, (∃ p ∈ L, dist p y ≤ σ) → q ∈ L ∧ dist q y ≤ σ := by
    intro y
    by_cases hy : ∃ p ∈ L, dist p y ≤ σ
    · obtain ⟨p, hp, hd⟩ := hy
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hg
  refine ⟨B' ∪ C.image g, ?_, ?_⟩
  · have h1 : ((B' ∪ C.image g).card : ℝ) ≤ B'.card + C.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    linarith
  · intro p hp hd hA
    rw [Finset.mem_union, not_or] at hA
    obtain ⟨y, hy, hpy⟩ := h4 p ⟨hp, by rw [Metric.mem_closedBall]; linarith⟩ hA.1
    have hyz : y ∈ Metric.closedBall z ρ := by
      rw [Metric.mem_closedBall]
      have := dist_triangle_left y z p
      linarith
    by_cases hyC : y ∈ C
    · exfalso
      obtain ⟨hq, hqy⟩ := hg y ⟨p, hp, hpy⟩
      have h5 : p = g y := by
        refine hL.eq_of_dist_lt hp hq ?_
        have := dist_triangle_right p (g y) y
        linarith
      exact hA.2 (Finset.mem_image.2 ⟨y, hyC, h5.symm⟩)
    · obtain ⟨p', hp', hq⟩ := h3 y ⟨hy, hyz⟩ hyC
      refine ⟨p', hp', ?_⟩
      have := dist_triangle p y p'
      linarith
theorem p882_exists_shift {θ : ℝ} {o z : R2d} {ρ : ℝ} {A : Finset R2d} {M : ℕ} (hA : 2 * A.card < M ^ 2) (hM : 3 * (M : ℝ) + 2 ≤ ρ)
    {u : R2d} (hu : u ∈ latVec θ) (hu1 : ‖u‖ = 1) {d : ℕ} (hd : d ≤ M) :
    ∃ p ∈ unitLattice θ o, dist p z ≤ ρ - 1 ∧ p ∉ A ∧ p + (d : ℝ) • u ∈ unitLattice θ o ∧ dist (p + (d : ℝ) • u) z ≤ ρ - 1 ∧ p + (d : ℝ) • u ∉ A := by
  classical
  obtain ⟨s, hs, hsz⟩ := unitLattice_cover θ o z
  set F : ℕ × ℕ → R2d := fun q => s + (((q.1 : ℝ)) • e θ + ((q.2 : ℝ)) • e (θ + π / 3)) with hF
  have hFinj : Function.Injective F := by
    intro q q' h
    have h1 := lat_coord_unique (add_left_cancel h)
    exact Prod.ext (by exact_mod_cast h1.1) (by exact_mod_cast h1.2)
  have hFL : ∀ q, F q ∈ unitLattice θ o := fun q => add_mem_unitLattice hs ⟨q.1, q.2, by push_cast; rfl⟩
  have hdu : (d : ℝ) • u ∈ latVec θ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hu d
  have hdn : ‖(d : ℝ) • u‖ ≤ M := by
    rw [norm_smul, hu1, mul_one, Real.norm_natCast]
    exact_mod_cast hd
  have hex : ∃ q ∈ Finset.range M ×ˢ Finset.range M, F q ∉ A ∧ F q + (d : ℝ) • u ∉ A := by
    by_contra hno
    push Not at hno
    have hsub : Finset.range M ×ˢ Finset.range M ⊆ (Finset.range M ×ˢ Finset.range M).filter (fun q => F q ∈ A) ∪
        (Finset.range M ×ˢ Finset.range M).filter (fun q => F q + (d : ℝ) • u ∈ A) := by
      intro q hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : F q ∈ A
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, hno q hq h1⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.range M ×ˢ Finset.range M).filter (fun q => F q ∈ A)).card ≤ A.card :=
      Finset.card_le_card_of_injOn F (fun q hq => (Finset.mem_filter.1 hq).2) (hFinj.injOn)
    have h3 : ((Finset.range M ×ˢ Finset.range M).filter (fun q => F q + (d : ℝ) • u ∈ A)).card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun q => F q + (d : ℝ) • u) (fun q hq => (Finset.mem_filter.1 hq).2)
        (fun a _ b _ hab => hFinj (add_right_cancel hab))
    rw [Finset.card_product, Finset.card_range] at h1
    nlinarith
  obtain ⟨q, hq, h1, h2⟩ := hex
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  have hq1 : (q.1 : ℝ) ≤ M := by exact_mod_cast hq.1.le
  have hq2 : (q.2 : ℝ) ≤ M := by exact_mod_cast hq.2.le
  have hds : dist (F q) z ≤ 2 * M + 1 := by
    have h3 : dist (F q) s ≤ 2 * M := by
      rw [dist_eq_norm, hF]
      simp only [add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_natCast, Real.norm_natCast]
      linarith
    have := dist_triangle (F q) s z
    rw [dist_comm] at hsz
    linarith
  refine ⟨F q, hFL q, by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)], h1, add_mem_unitLattice (hFL q) hdu, ?_, h2⟩
  have h4 : dist (F q + (d : ℝ) • u) (F q) ≤ M := by rw [dist_eq_norm, add_sub_cancel_left]; exact hdn
  have := dist_triangle (F q + (d : ℝ) • u) (F q) z
  linarith
theorem p882_norm_eq_one_of_near {θ : ℝ} {v : R2d} (hv : v ∈ latVec θ) (h1 : 9 / 10 ≤ ‖v‖) (h2 : ‖v‖ ≤ 11 / 10) : ‖v‖ = 1 := by
  obtain ⟨a, b, rfl⟩ := hv
  have h := norm_sq_lat θ a b
  set n := ‖(a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)‖
  have h3 : (0 : ℝ) < ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by push_cast; nlinarith
  have h4 : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
  have h5 : a ^ 2 + a * b + b ^ 2 = 1 := by
    have h3' : 0 < a ^ 2 + a * b + b ^ 2 := by exact_mod_cast h3
    have h4' : a ^ 2 + a * b + b ^ 2 < 2 := by exact_mod_cast h4
    linarith [Int.add_one_le_iff.2 h3', Int.lt_add_one_iff.1 (show a ^ 2 + a * b + b ^ 2 < 1 + 1 by linarith)]
  have h6 : (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 = 1 := by exact_mod_cast h5
  rw [h6] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
theorem p882_slope {θ' σ : ℝ} {u : R2d} {M : ℕ} (hσ : σ ≤ 1 / 100) (hM : 1 ≤ M) (hu : ‖u‖ = 1)
    (h : ∀ d : ℕ, d ≤ M → ∃ v ∈ latVec θ', ‖(d : ℝ) • u - v‖ ≤ 4 * σ) :
    ∃ w ∈ latVec θ', ‖w‖ = 1 ∧ ‖u - w‖ ≤ 4 * σ / M := by
  obtain ⟨w, hw, hw1⟩ := h 1 hM
  rw [Nat.cast_one, one_smul] at hw1
  have hind : ∀ d : ℕ, d ≤ M → ‖(d : ℝ) • u - (d : ℝ) • w‖ ≤ 4 * σ := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using (norm_nonneg _).trans hw1
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      obtain ⟨v, hv, hv1⟩ := h (d + 1) hd
      have h2 : ((d + 1 : ℕ) : ℝ) • w ∈ latVec θ' := by
        rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem hw _
      have h3 : ((d + 1 : ℕ) : ℝ) • w = v := by
        by_contra hne
        have h4 := one_le_norm_of_mem_latVec (sub_mem h2 hv) (sub_ne_zero.2 hne)
        have h5 : ((d + 1 : ℕ) : ℝ) • w - v = (((d + 1 : ℕ) : ℝ) • u - v) - ((d : ℝ) • u - (d : ℝ) • w) - (u - w) := by
          push_cast
          module
        have h6 : ‖((d + 1 : ℕ) : ℝ) • w - v‖ ≤ 4 * σ + 4 * σ + 4 * σ := by
          rw [h5]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hv1 h1)) hw1)
        linarith
      rw [h3]
      exact hv1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨w, hw, p882_norm_eq_one_of_near hw ?_ ?_, ?_⟩
  · have := norm_sub_norm_le u w
    linarith
  · have := norm_sub_norm_le w u
    rw [norm_sub_rev] at this
    linarith
  · have h1 := hind M le_rfl
    rw [← smul_sub, norm_smul, Real.norm_natCast] at h1
    rw [le_div_iff₀ hM0]
    linarith
section two
variable {Y : Set R2d} {z o o' : R2d} {ρ σ θ θ' : ℝ}
theorem p882_setup (hρ : 100 ≤ ρ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∃ (A : Finset R2d) (M : ℕ), 2 * A.card < M ^ 2 ∧ 3 * (M : ℝ) + 2 ≤ ρ ∧ 24 / 100 * ρ ≤ M ∧
      ∀ p ∈ unitLattice θ o, dist p z ≤ ρ - 1 → p ∉ A → ∃ p' ∈ unitLattice θ' o', dist p p' ≤ 2 * σ := by
  obtain ⟨A, hA, hg⟩ := p882_exists_bad (sep_unitLattice θ o) (by linarith) h h'
  have h1 : (⌊ρ / 4⌋₊ : ℝ) ≤ ρ / 4 := Nat.floor_le (by linarith)
  have h2 : ρ / 4 < ⌊ρ / 4⌋₊ + 1 := Nat.lt_floor_add_one _
  refine ⟨A, ⌊ρ / 4⌋₊, ?_, by linarith, by linarith, hg⟩
  have h3 : (2 : ℝ) * A.card < (⌊ρ / 4⌋₊ : ℝ) ^ 2 := by nlinarith
  exact_mod_cast h3
theorem dir_close (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) {u : R2d} (hu : u ∈ latVec θ) (hu1 : ‖u‖ = 1) :
    ∃ w ∈ latVec θ', ‖w‖ = 1 ∧ ‖u - w‖ ≤ 17 * σ / ρ := by
  obtain ⟨A, M, hA, hM, hM1, hg⟩ := p882_setup hρ hσ1 h h'
  have hM0 : (0 : ℝ) < M := by linarith
  have hM2 : 1 ≤ M := by exact_mod_cast hM0
  obtain ⟨w, hw, hw1, hw2⟩ := p882_slope (θ' := θ') hσ1 hM2 hu1 (by
    intro d hd
    obtain ⟨p, hp, hpz, hpA, hq, hqz, hqA⟩ := p882_exists_shift (o := o) (z := z) hA hM hu hu1 hd
    obtain ⟨p', hp', h1⟩ := hg p hp hpz hpA
    obtain ⟨q', hq', h2⟩ := hg _ hq hqz hqA
    refine ⟨q' - p', sub_mem_latVec hq' hp', ?_⟩
    rw [dist_eq_norm] at h1 h2
    have h3 : (d : ℝ) • u - (q' - p') = (p + (d : ℝ) • u - q') - (p - p') := by module
    rw [h3]
    have := norm_sub_le (p + (d : ℝ) • u - q') (p - p')
    linarith)
  refine ⟨w, hw, hw1, hw2.trans ?_⟩
  rw [div_le_div_iff₀ hM0 (by linarith)]
  nlinarith
theorem site_close (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∀ p ∈ unitLattice θ o, ∃ p' ∈ unitLattice θ' o', dist p p' ≤ 36 * σ / ρ * (ρ + dist p z) := by
  have hu1 : e θ ∈ latVec θ := ⟨1, 0, by simp⟩
  have hu2 : e (θ + π / 3) ∈ latVec θ := ⟨0, 1, by simp⟩
  obtain ⟨w₁, hw₁, -, h1⟩ := dir_close hρ hσ hσ1 h h' hu1 (norm_e _)
  obtain ⟨w₂, hw₂, -, h2⟩ := dir_close hρ hσ hσ1 h h' hu2 (norm_e _)
  obtain ⟨A, M, hA, hM, hM1, hg⟩ := p882_setup hρ hσ1 h h'
  obtain ⟨q, hq, hqz, hqA, -⟩ := p882_exists_shift (o := o) (z := z) hA hM hu1 (norm_e _) (Nat.zero_le _)
  obtain ⟨q', hq', h3⟩ := hg q hq hqz hqA
  intro p hp
  obtain ⟨a, b, hab⟩ := sub_mem_latVec hp hq
  have hv : (a : ℝ) • w₁ + (b : ℝ) • w₂ ∈ latVec θ' := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact add_mem (zsmul_mem hw₁ a) (zsmul_mem hw₂ b)
  refine ⟨q' + ((a : ℝ) • w₁ + (b : ℝ) • w₂), add_mem_unitLattice hq' hv, ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 ≤ σ / ρ := by positivity
  have h4 : |(a : ℝ)| + |(b : ℝ)| ≤ 2 * ‖p - q‖ := by
    have h5 := norm_sq_lat θ a b
    rw [← hab] at h5
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 : 2 * (|(a : ℝ)| * |(b : ℝ)|) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (|(a : ℝ)| - |(b : ℝ)|), sq_abs (a : ℝ), sq_abs (b : ℝ)]
    have h7 : -(|(a : ℝ)| * |(b : ℝ)|) ≤ a * b := by
      rw [← abs_mul]
      exact neg_abs_le _
    nlinarith [sq_abs (a : ℝ), sq_abs (b : ℝ)]
  have h8 : ‖p - q‖ ≤ dist p z + ρ := by
    rw [← dist_eq_norm]
    have := dist_triangle_right p q z
    linarith
  have h9 : p - (q' + ((a : ℝ) • w₁ + (b : ℝ) • w₂)) = (q - q') + ((a : ℝ) • (e θ - w₁) + (b : ℝ) • (e (θ + π / 3) - w₂)) := by
    have : p = q + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)) := by rw [← hab]; abel
    rw [this]
    module
  rw [dist_eq_norm, h9]
  have h10 : ‖(a : ℝ) • (e θ - w₁)‖ ≤ |(a : ℝ)| * (17 * σ / ρ) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have h11 : ‖(b : ℝ) • (e (θ + π / 3) - w₂)‖ ≤ |(b : ℝ)| * (17 * σ / ρ) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  rw [dist_eq_norm] at h3
  have h12 := norm_add_le (q - q') ((a : ℝ) • (e θ - w₁) + (b : ℝ) • (e (θ + π / 3) - w₂))
  have h13 := norm_add_le ((a : ℝ) • (e θ - w₁)) ((b : ℝ) • (e (θ + π / 3) - w₂))
  have h14 : (|(a : ℝ)| + |(b : ℝ)|) * (17 * σ / ρ) ≤ 2 * (dist p z + ρ) * (17 * σ / ρ) := by
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    positivity
  have h15 : 2 * σ ≤ 2 * (σ / ρ) * (ρ + dist p z) := by
    have : 2 * (σ / ρ) * (ρ + dist p z) = 2 * σ + 2 * (σ / ρ) * dist p z := by field_simp
    rw [this]
    have : 0 ≤ 2 * (σ / ρ) * dist p z := by positivity
    linarith
  have h16 : 36 * σ / ρ * (ρ + dist p z) = 2 * (σ / ρ) * (ρ + dist p z) + 2 * (dist p z + ρ) * (17 * σ / ρ) := by ring
  linarith
end two
theorem p882_tiltDist_add_mul (α β : ℝ) (k : ℤ) : tiltDist (α + k * (π / 3)) β = tiltDist α β := by
  rw [tiltDist, tiltDist, show α + k * (π / 3) - β = α - β + k • (π / 3) by rw [zsmul_eq_mul]; ring, AddCircle.coe_add,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
theorem p882_tiltDist_le_chord (α β : ℝ) : tiltDist α β ≤ π / 2 * ‖e α - e β‖ := by
  set k : ℤ := round ((α - β) / (2 * π)) with hk
  set ψ : ℝ := α - β - k * (2 * π) with hψ
  have hπ := Real.pi_pos
  have h1 : |ψ| ≤ π := by
    have h2 := abs_sub_round ((α - β) / (2 * π))
    have h3 : ψ = ((α - β) / (2 * π) - k) * (2 * π) := by
      rw [hψ]
      field_simp
    rw [h3, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    nlinarith
  have h4 : tiltDist α β ≤ |ψ| := by
    have h5 := p882_tiltDist_add_mul α β (-(6 * k))
    rw [← h5]
    refine (tiltDist_le_abs _ _).trans (le_of_eq ?_)
    congr 1
    rw [hψ]
    push_cast
    ring
  have h6 : ‖e α - e β‖ ^ 2 = (2 * Real.sin (ψ / 2)) ^ 2 := by
    have h7 : Real.cos ψ = Real.cos (α - β) := by rw [hψ, Real.cos_sub_int_mul_two_pi]
    have h8 : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
      have := Real.cos_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
    rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, ← h7, h8]
    ring
  have h9 : ‖e α - e β‖ = 2 * |Real.sin (ψ / 2)| := by
    rw [← abs_of_nonneg (norm_nonneg (e α - e β)), (sq_eq_sq_iff_abs_eq_abs _ _).1 h6, abs_mul, abs_two]
  have h10 := Real.mul_abs_le_abs_sin (x := ψ / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h10
  rw [h9]
  refine h4.trans ?_
  calc |ψ| = π / 2 * (2 * (2 / π * (|ψ| / 2))) := by field_simp
    _ ≤ _ := by gcongr
theorem latticeUnique : LatticeUnique := by
  refine ⟨1 / 100, by norm_num, 100, 34, ?_⟩
  intro Y c H σ θ θ' o o' hH hH0 hσ hσ1 _ h h'
  obtain ⟨w, hw, hw1, hw2⟩ := dir_close hH hσ hσ1 h h' (u := e θ) ⟨1, 0, by simp⟩ (norm_e _)
  obtain ⟨k, -, rfl⟩ := exists_e_of_mem_latVec hw hw1
  have h1 := p882_tiltDist_le_chord θ (θ' + k * (π / 3))
  rw [tiltDist_comm, show ((k : ℕ) : ℝ) = ((k : ℤ) : ℝ) by push_cast; rfl, p882_tiltDist_add_mul, tiltDist_comm] at h1
  refine h1.trans ?_
  have h2 : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have h3 : ((k : ℤ) : ℝ) = ((k : ℕ) : ℝ) := by push_cast; rfl
  rw [h3]
  calc _ ≤ 2 * (17 * σ / H) := mul_le_mul h2 hw2 (norm_nonneg _) (by norm_num)
    _ = 34 * σ / H := by ring
end
end E99Hoop.Lat
end

section -- E99Hoop.Wall.FloorSet
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Floor
noncomputable section
theorem three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem s3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
theorem s3_lo : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem s3_hi : √3 < 1.7321 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem mem_L0 {p : R2d} : p ∈ unitLattice 0 0 ↔ ∃ a b : ℤ, p 0 = a + b / 2 ∧ p 1 = b * (√3 / 2) := by
  rw [mem_unitLattice]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [zero_add, zero_add]
  constructor
  · rintro rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_three, Real.sin_pi_div_three, h0, h1] <;> ring
theorem mem_L1 {o p : R2d} : p ∈ unitLattice (π / 6) o ↔ ∃ a b : ℤ, p 0 = o 0 + a * (√3 / 2) ∧ p 1 = o 1 + a / 2 + b := by
  rw [mem_unitLattice]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [show π / 6 + π / 3 = π / 2 by ring]
  constructor
  · rintro rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two, h0, h1] <;> ring
theorem dist_lt_one {p q : R2d} (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 1) : dist p q < 1 := by
  rw [← dist_sq_eq] at h
  exact (sq_lt_one_iff₀ dist_nonneg).1 h
theorem one_le_dist {p q : R2d} (h : 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : 1 ≤ dist p q := by
  rw [← dist_sq_eq] at h
  exact (one_le_sq_iff₀ dist_nonneg).1 h
theorem abs_sub0_le (p q : R2d) : |p 0 - q 0| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq]
  nlinarith [sq_nonneg (p 1 - q 1)]
theorem abs_sub1_le (p q : R2d) : |p 1 - q 1| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq]
  nlinarith [sq_nonneg (p 0 - q 0)]
theorem exists_site_lt (θ : ℝ) (o x : R2d) : ∃ s ∈ unitLattice θ o, dist x s < 1 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) ^ 2 < 1 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
      sq_nonneg (α - round α - (β - round β))]
  exact (sq_lt_one_iff₀ dist_nonneg).1 h3
theorem exists_upper_site {x : R2d} (hx : 0 ≤ x 1) : ∃ s ∈ unitLattice 0 0, 0 ≤ s 1 ∧ dist x s < 1 := by
  have h3 := s3_pos
  set r := ⌊x 1 / (√3 / 2)⌋ with hr
  have r0 : 0 ≤ r := Int.floor_nonneg.2 (by positivity)
  have r1 : (r : ℝ) * (√3 / 2) ≤ x 1 := (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have r2 : x 1 < (r + 1 : ℝ) * (√3 / 2) := (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  have a1 := abs_le.1 (abs_sub_round (x 0 - (r : ℝ) / 2))
  set a := round (x 0 - (r : ℝ) / 2)
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  refine ⟨!₂[(a : ℝ) + (r : ℝ) / 2, r * (√3 / 2)], mem_L0.2 ⟨a, r, by simp, by simp⟩, ?_, dist_lt_one ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have k1 : (x 0 - (a + (r : ℝ) / 2)) ^ 2 ≤ 1 / 4 := by nlinarith [a1.1, a1.2]
    have k2 : (x 1 - r * (√3 / 2)) ^ 2 < 3 / 4 := by nlinarith [three]
    linarith
structure Filled (M : Set R2d) (o : R2d) (D₁ : ℝ) : Prop where
  sep : Sep M
  cov : ∀ x : R2d, ∃ y ∈ M, dist x y ≤ 1
  up : ∀ p : R2d, 0 ≤ p 1 → (p ∈ M ↔ p ∈ unitLattice 0 0)
  low : ∀ p : R2d, p 1 < -D₁ → (p ∈ M ↔ p ∈ unitLattice (π / 6) o)
  pos : 0 ≤ D₁
theorem one_le_dist_upper {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hr : HasRow X) {p q : R2d} (hp : p ∈ X) (hq : q ∈ unitLattice 0 0)
    (hq1 : 0 < q 1) : 1 ≤ dist p q := by
  have h3 := s3_pos
  have h33 := three
  have hlo := s3_lo
  obtain ⟨a, b, q0, q1⟩ := mem_L0.1 hq
  have hp1 := hy p hp
  apply one_le_dist
  rw [q0, q1]
  have hb : 0 < b := by
    rw [q1] at hq1
    have hb' : (0 : ℝ) < b := pos_of_mul_pos_left hq1 (by positivity)
    exact_mod_cast hb'
  rcases (show 1 ≤ b by omega).eq_or_lt with hb1 | hb2
  · subst hb1
    by_contra hlt
    rw [not_le] at hlt
    push_cast at hlt
    have key : (p 0 - a) ^ 2 + p 1 ^ 2 < p 0 - a := by nlinarith
    have m0 := hr a
    have m1 := hr (a + 1)
    rcases le_total (p 0 - a) (1 / 2) with hu | hu
    · have e1 : p = !₂[(a : ℝ), 0] := by
        refine hs.eq_of_dist_lt hp m0 (dist_lt_one ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
      rw [e1] at key
      simp at key
    · have e1 : p = !₂[((a + 1 : ℤ) : ℝ), 0] := by
        refine hs.eq_of_dist_lt hp m1 (dist_lt_one ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast
        nlinarith
      rw [e1] at key
      simp at key
  · have hb3 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    have : 1 ≤ b * (√3 / 2) - p 1 := by nlinarith
    nlinarith [sq_nonneg (p 0 - (a + b / 2))]
theorem exists_filled {X : Set R2d} {o : R2d} {T : ℝ} (h : IsWallBelow (unitLattice (π / 6) o) X T) (hT : 0 ≤ T) (hr : HasRow X) :
    ∃ M, X ⊆ M ∧ Filled M o (T + 1) := by
  obtain ⟨hs, hy, hl⟩ := h
  set Y : Set R2d := X ∪ {p | p ∈ unitLattice 0 0 ∧ 0 < p 1} with hY
  have hYs : Sep Y := by
    rintro p (hp | ⟨hp, hp1⟩) q (hq | ⟨hq, hq1⟩) hne
    · exact hs p hp q hq hne
    · exact one_le_dist_upper hs hy hr hp hq hq1
    · rw [dist_comm]
      exact one_le_dist_upper hs hy hr hq hp hp1
    · exact sep_unitLattice 0 0 p hp q hq hne
  obtain ⟨M, hYM, hM⟩ := zorn_subset_nonempty {Z : Set R2d | Sep Z} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hsc => Set.subset_sUnion_of_mem hsc⟩
    rintro p ⟨s, hsc, hps⟩ q ⟨t, htc, hqt⟩ hpq
    rcases hchain.total hsc htc with hst | hst
    · exact hc htc p (hst hps) q hqt hpq
    · exact hc hsc p hps q (hst hqt) hpq) Y hYs
  have hMs : Sep M := hM.prop
  have hcov : ∀ x : R2d, ∃ y ∈ M, dist x y < 1 := by
    intro x
    by_contra hcon
    push Not at hcon
    have hins : Sep (insert x M) := by
      rintro p (rfl | hp) q (rfl | hq) hne
      · exact absurd rfl hne
      · exact hcon q hq
      · rw [dist_comm]
        exact hcon p hp
      · exact hMs p hp q hq hne
    have hx : x ∈ M := hM.le_of_ge hins (Set.subset_insert x M) (Set.mem_insert x M)
    have := hcon x hx
    rw [dist_self] at this
    linarith
  have hXM : X ⊆ M := Set.subset_union_left.trans hYM
  have hup : ∀ p : R2d, 0 ≤ p 1 → p ∈ unitLattice 0 0 → p ∈ M := by
    intro p hp1 hp
    rcases hp1.eq_or_lt with h0 | h0
    · obtain ⟨a, b, p0, p1⟩ := mem_L0.1 hp
      have hb : b = 0 := by
        rw [← h0] at p1
        have h3 := s3_pos
        have : (b : ℝ) = 0 := by
          rcases mul_eq_zero.1 p1.symm with h | h
          · exact h
          · linarith
        exact_mod_cast this
      have : p = !₂[(a : ℝ), 0] := by
        apply ext2
        · rw [p0, hb]
          simp
        · rw [← h0]
          simp
      rw [this]
      exact hXM (hr a)
    · exact hYM (Or.inr ⟨hp, h0⟩)
  refine ⟨M, hXM, hMs, fun x => ?_, fun p hp1 => ⟨fun hp => ?_, hup p hp1⟩, fun p hp1 => ⟨fun hp => ?_, fun hp => ?_⟩, by linarith⟩
  · obtain ⟨y, hyM, hd⟩ := hcov x
    exact ⟨y, hyM, hd.le⟩
  · obtain ⟨s, hsL, hs1, hd⟩ := exists_upper_site hp1
    rwa [hMs.eq_of_dist_lt hp (hup s hs1 hsL) hd]
  · obtain ⟨s, hsL, hd⟩ := exists_site_lt (π / 6) o p
    have h1 := (abs_le.1 (abs_sub1_le p s)).1
    rwa [hMs.eq_of_dist_lt hp (hXM ((hl s (by linarith)).2 hsL)) hd]
  · exact hXM ((hl p (by linarith)).2 hp)
theorem card_rect_le {F : Finset R2d} (hs : Sep (F : Set R2d)) {x y a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ p ∈ F, x ≤ p 0 ∧ p 0 ≤ x + a ∧ y ≤ p 1 ∧ p 1 ≤ y + c) : (F.card : ℝ) ≤ (2 * a + 1) * (2 * c + 1) := by
  have h1 : F.card ≤ (Finset.range (⌊2 * a⌋₊ + 1) ×ˢ Finset.range (⌊2 * c⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (⌊2 * (p 0 - x)⌋₊, ⌊2 * (p 1 - y)⌋₊)) ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := h p hp
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))),
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)))⟩)
    · intro p hp q hq hpq
      obtain ⟨h1, -, h3, -⟩ := h p hp
      obtain ⟨g1, -, g3, -⟩ := h q hq
      have e1 : ⌊2 * (p 0 - x)⌋₊ = ⌊2 * (q 0 - x)⌋₊ := congrArg Prod.fst hpq
      have e2 : ⌊2 * (p 1 - y)⌋₊ = ⌊2 * (q 1 - y)⌋₊ := congrArg Prod.snd hpq
      have a1 := Nat.floor_le (show 0 ≤ 2 * (p 0 - x) by linarith)
      have a2 := Nat.lt_floor_add_one (2 * (p 0 - x))
      have a3 := Nat.floor_le (show 0 ≤ 2 * (q 0 - x) by linarith)
      have a4 := Nat.lt_floor_add_one (2 * (q 0 - x))
      have b1 := Nat.floor_le (show 0 ≤ 2 * (p 1 - y) by linarith)
      have b2 := Nat.lt_floor_add_one (2 * (p 1 - y))
      have b3 := Nat.floor_le (show 0 ≤ 2 * (q 1 - y) by linarith)
      have b4 := Nat.lt_floor_add_one (2 * (q 1 - y))
      rw [e1] at a1 a2
      rw [e2] at b1 b2
      refine hs.eq_of_dist_lt hp hq (dist_lt_one ?_)
      have k1 : (p 0 - q 0) ^ 2 ≤ 1 / 4 := by nlinarith
      have k2 : (p 1 - q 1) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ ((⌊2 * a⌋₊ : ℝ) + 1) * ((⌊2 * c⌋₊ : ℝ) + 1) := by exact_mod_cast h1
  have f1 := Nat.floor_le (show 0 ≤ 2 * a by linarith)
  have f2 := Nat.floor_le (show 0 ≤ 2 * c by linarith)
  refine h2.trans ?_
  gcongr
end
end E99Hoop.Floor
end

section -- E99Hoop.Exchange.Geometry
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
theorem blockGeometry : BlockGeometry := by
  intro N B η h1 h2 h3 h4
  obtain ⟨b1, hb1, D1, hD1, H1⟩ := block_below N B η h1 h2 h3 h4
  obtain ⟨b2, hb2, D2, hD2, H2⟩ := block_inside N B η h1 h2 h3 h4
  obtain ⟨b3, hb3, D3, hD3, H3⟩ := block_apart N B η h1 h2 h3 h4
  obtain ⟨b4, hb4, D4, hD4, H4⟩ := block_cover N B η h1 h2 h3 h4
  have hb : 0 < min (min b1 b2) (min b3 b4) := lt_min (lt_min hb1 hb2) (lt_min hb3 hb4)
  refine ⟨min (min b1 b2) (min b3 b4), hb, max (max D1 D2) (max D3 D4), le_max_of_le_left (le_max_of_le_left hD1), ?_⟩
  intro A k v α o φ g1 g2 g3 g4 hD
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ : (D1 ≤ _ ∧ D2 ≤ _) ∧ D3 ≤ _ ∧ D4 ≤ _ := by simpa only [max_le_iff] using hD
  exact ⟨H1 _ hb ((min_le_left _ _).trans (min_le_left _ _)) A k v α o φ g1 g2 g3 g4 d1,
    H2 _ hb ((min_le_left _ _).trans (min_le_right _ _)) A k v α o φ g1 g2 g3 g4 d2,
    H3 _ hb ((min_le_right _ _).trans (min_le_left _ _)) A k v α o φ g1 g2 g3 g4 d3,
    H4 _ hb ((min_le_right _ _).trans (min_le_right _ _)) A k v α o φ g1 g2 g3 g4 d4⟩
end E99Hoop.Exchange
end

section -- E99Hoop.Wall.Near30Block
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Near30
noncomputable section
structure Sm (x R η : ℝ) : Prop where
  half : 1 / 2 ≤ Real.cos x
  sin : |Real.sin x| * R ≤ η / 8
  cos : (1 - Real.cos x) * R ≤ η / 8
  abs : |x| * R ≤ η / 8
theorem sm_of {x R η : ℝ} (hη1 : η ≤ 1) (hR : 1 ≤ R) (hx : |x| ≤ η / (8 * R)) : Sm x R η := by
  have hR0 : 0 < R := by linarith
  have h1 : |x| * R ≤ η / 8 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  have h0 := abs_nonneg x
  have h2 : |x| ≤ 1 / 8 := by nlinarith
  have h3 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h4 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
  have h5 : 1 - Real.cos x ≤ |x| := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, h1⟩
  · exact (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs hR0.le).trans h1
  · exact (mul_le_mul_of_nonneg_right h5 hR0.le).trans h1
theorem cross_e (x : ℝ) (v : R2d) : cross (e x) v = Real.cos x * v 1 - Real.sin x * v 0 := by
  simp [cross]
theorem Sm.height {x R η : ℝ} (h : Sm x R η) (hR : 1 ≤ R) {v : R2d} (h0 : |v 0| ≤ R) (h1 : |cross (e x) v| ≤ R) : |v 1 - cross (e x) v| ≤ η / 2 := by
  have hc := Real.cos_le_one x
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have hη : 0 ≤ η / 8 := (abs_nonneg _).trans h2
  have e1 := cross_e x v
  have e2 : Real.cos x * v 1 = cross (e x) v + Real.sin x * v 0 := by linarith
  have h3 : Real.cos x * |v 1| ≤ R + η / 8 := by
    rw [← abs_of_nonneg (show 0 ≤ Real.cos x by linarith [h.half]), ← abs_mul, e2]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h4 : |v 1| ≤ 2 * R + η / 4 := by nlinarith [h.half, abs_nonneg (v 1)]
  have h5 : (1 - Real.cos x) * |v 1| ≤ (1 - Real.cos x) * (2 * R + η / 4) := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (1 - Real.cos x) * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right (by linarith [h.half]) (by linarith)
  have h7 : |(1 - Real.cos x) * v 1| ≤ 3 * η / 8 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - Real.cos x by linarith)]
    linarith [h.cos]
  have e3 : v 1 - cross (e x) v = (1 - Real.cos x) * v 1 + Real.sin x * v 0 := by linarith
  rw [e3]
  exact (abs_add_le _ _).trans (by linarith)
theorem Sm.low {x R η : ℝ} (h : Sm x R η) {v : R2d} (h0 : |v 0| ≤ R) (h1 : cross (e x) v ≤ 0) : v 1 ≤ η / 4 := by
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have hη : 0 ≤ η / 8 := (abs_nonneg _).trans h2
  have h3 := le_abs_self (Real.sin x * v 0)
  rw [cross_e] at h1
  nlinarith [h.half]
theorem Sm.up {x R η : ℝ} (h : Sm x R η) (hη : η ≤ 1) {v : R2d} (h0 : |v 0| ≤ R) (h1 : 1 / 2 ≤ cross (e x) v) : 0 ≤ v 1 := by
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have h3 := neg_abs_le (Real.sin x * v 0)
  rw [cross_e] at h1
  nlinarith [h.half]
theorem line_site {x : ℝ} (hx : 1 / 2 ≤ Real.cos x) (o : R2d) (k : ℤ) (a : ℝ) :
    ∃ q ∈ unitLattice (π / 6 + x) o, cross (e x) (q - o) = k / 2 ∧ |q 0 - a| ≤ 1 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hr : 0 < √3 * Real.cos x := by positivity
  have hr2 : √3 * Real.cos x ≤ 2 := by nlinarith [Real.cos_le_one x]
  set p := o + (k : ℝ) • e (π / 6 + x) with hp
  set n := round ((a - p 0) / (√3 * Real.cos x)) with hn
  refine ⟨p + ((n : ℤ) : ℝ) • (√3 • e x), ?_, ?_, ?_⟩
  · refine add_mem_unitLattice ⟨k, 0, by rw [hp]; simp⟩ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (along_mem x) n
  · rw [hp, add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, cross_dir, cross_self]
    ring
  · have h1 := abs_sub_round ((a - p 0) / (√3 * Real.cos x))
    rw [← hn] at h1
    have e1 : (p + ((n : ℤ) : ℝ) • (√3 • e x)) 0 - a = -((a - p 0) / (√3 * Real.cos x) - n) * (√3 * Real.cos x) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
      field_simp
      ring
    rw [e1, abs_mul, abs_neg, abs_of_pos hr]
    nlinarith
structure Blk (x T η c W : ℝ) (U : Set R2d) (q : R2d) : Prop where
  site : q ∈ unitLattice (π / 6 + x) 0
  qcol : c ≤ q 0 ∧ q 0 ≤ c + W
  qup : q 1 ≤ -η
  qlow : -T + η ≤ q 1
  fin : U.Finite
  ucol : ∀ u ∈ U, c + 1 ≤ u 0 ∧ u 0 ≤ c + W - 1
  udep : ∀ u ∈ U, -T ≤ u 1 ∧ u 1 ≤ 0
  sep : Sep U
  far : ∀ u ∈ U, ∀ p ∈ unitLattice (π / 6 + x) 0, cross (e x) (p - q) ≤ 0 → 1 ≤ dist u p
theorem Sm.turn {x R η : ℝ} (h : Sm x R η) {v : R2d} (hv : ‖v‖ ≤ R) : ‖rot (-x) v - v‖ ≤ η / 8 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (abs_nonneg x)).trans h.abs)
  refine le_of_sq_le_sq ?_ (by positivity)
  have e1 : ‖rot (-x) v - v‖ ^ 2 = (2 - 2 * Real.cos x) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq x
  rw [e1, mul_pow, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
theorem turn_mem {x : ℝ} {v : R2d} (hv : v ∈ latVec (π / 6 + x)) : rot (-x) v ∈ latVec (π / 6) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, show π / 6 + x + -x = π / 6 by ring, show π / 6 + x + π / 3 + -x = π / 6 + π / 3 by ring]
theorem turn_one (x : ℝ) (v : R2d) : rot (-x) v 1 = cross (e x) v := by
  rw [cross_e]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring
theorem cut_far {x R η δ : ℝ} (h : Sm x R η) (hη : 0 < η) (hδ : 3 * η ≤ δ) {v w : R2d} (hv : v ∈ latVec (π / 6)) (hv0 : 0 < v 1)
    (hw : w ∈ latVec (π / 6 + x)) (hw0 : cross (e x) w ≤ 0) (hwR : ‖w‖ ≤ R) : 1 ≤ ‖v + !₂[0, δ] - w‖ := by
  set z := v - rot (-x) w with hz
  have hzm : z ∈ latVec (π / 6 + 0) := by
    rw [add_zero]
    exact sub_mem hv (turn_mem hw)
  have hz1 : 0 < z 1 := by
    rw [hz, PiLp.sub_apply, turn_one]
    linarith
  obtain ⟨k, hk⟩ := cross_latVec hzm
  rw [cross_e, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero] at hk
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    exact_mod_cast this
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0] at hz1
    simp at hz1
  have hzn := one_le_norm_of_mem_latVec hzm hz0
  have h1 : 1 + δ / 4 ≤ ‖z + !₂[0, δ]‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h2 := norm_sq_eq z
    have h3 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ hzn
    rw [norm_sq_eq]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have h2 := h.turn hwR
  have e1 : z + !₂[0, δ] = (v + !₂[0, δ] - w) - (rot (-x) w - w) := by
    rw [hz]
    abel
  rw [e1] at h1
  have h3 := norm_sub_le (v + !₂[0, δ] - w) (rot (-x) w - w)
  linarith
theorem norm_le_coords {v : R2d} {A B : ℝ} (h0 : |v 0| ≤ A) (h1 : |v 1| ≤ B) : ‖v‖ ≤ A + B := by
  have a0 := abs_nonneg (v 0)
  have a1 := abs_nonneg (v 1)
  refine (?_ : ‖v‖ ≤ |v 0| + |v 1|).trans (add_le_add h0 h1)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq, ← sq_abs (v 0), ← sq_abs (v 1)]
  nlinarith
theorem abs_zero_le (v : R2d) : |v 0| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq]
  linarith [sq_nonneg (v 1)]
theorem abs_one_le (v : R2d) : |v 1| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq]
  linarith [sq_nonneg (v 0)]
theorem rim_far {x R η T N D' : ℝ} (hx : Sm x R η) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hD'T : D' + 1 ≤ T) (hR : N + T + 10 ≤ R) (hN : 1 ≤ N) {P' : Set R2d}
    {o' q t u p : R2d} (hP' : RimSet P' o' D') (hq : q ∈ unitLattice (π / 6 + x) 0) (hq1 : -η ≤ q 1 + D' + 4 * η) (hq2 : q 1 + D' + 4 * η ≤ η)
    (t0 : t 0 = q 0 - o' 0) (t1 : t 1 = 0) (h0 : u ∈ P') (h3 : -D' < u 1) (hu0 : |(u + t) 0 - q 0| ≤ N / 2 + 1)
    (hp : p ∈ unitLattice (π / 6 + x) 0) (hpq : cross (e x) (p - q) ≤ 0) : 1 ≤ dist (u + t) p := by
  by_contra hlt
  rw [not_le, dist_eq_norm] at hlt
  have hun := hP'.neg u h0
  have hu1 : |(u + t) 1 - q 1| ≤ T := by
    rw [PiLp.add_apply, t1, abs_le]
    constructor <;> linarith
  have huq : ‖u + t - q‖ ≤ N / 2 + 1 + T := norm_le_coords hu0 hu1
  have hpqR : ‖p - q‖ ≤ R := by
    have e1 : p - q = (u + t - q) - (u + t - p) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans (by linarith)
  have hp1 := hx.low ((abs_zero_le _).trans hpqR) hpq
  rw [PiLp.sub_apply] at hp1
  by_cases hcase : u 1 < -D' + 2
  · have huL : u ∈ unitLattice (π / 6) o' := (hP'.lat u hcase).1 h0
    have hv : u - o' ∈ latVec (π / 6) := sub_mem_latVec huL (self_mem_unitLattice _ _)
    have hw : p - q ∈ latVec (π / 6 + x) := sub_mem_latVec hp hq
    have h4 := cut_far hx hη (δ := -D' - q 1) (by linarith) hv (by rw [PiLp.sub_apply, hP'.height]; linarith) hw hpq hpqR
    have e1 : u - o' + !₂[0, -D' - q 1] - (p - q) = u + t - p := by
      apply ext2
      · simp only [PiLp.sub_apply, PiLp.add_apply, t0, Matrix.cons_val_zero]
        ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, t1, hP'.height, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    rw [e1] at h4
    linarith
  · rw [not_lt] at hcase
    have h4 := (le_abs_self _).trans (abs_one_le (u + t - p))
    rw [PiLp.sub_apply, PiLp.add_apply, t1] at h4
    linarith
theorem q_height {x R η d a : ℝ} (hx : Sm x R η) (hR : 1 ≤ R) (hd0 : 0 ≤ d) (hd : d ≤ R) {q : R2d} (hqa : |q 0 - a| ≤ 1)
    (hq : cross (e x) q + a * Real.sin x = -d) : |q 1 + d| ≤ η / 2 := by
  have e1 : cross (e x) (q - !₂[a, 0]) = -d := by
    rw [cross_e] at hq ⊢
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have h1 := hx.height hR (v := q - !₂[a, 0]) (by
    simp only [PiLp.sub_apply, Matrix.cons_val_zero]
    exact hqa.trans hR) (by
    rw [e1, abs_neg, abs_of_nonneg hd0]
    exact hd)
  rw [e1] at h1
  simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  rwa [show q 1 + d = q 1 - 0 - -d by ring]
theorem rim_arith {N D j n n' η q1 cs : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hj : 0 ≤ j) (hcs : 0 ≤ cs) (hN : 1 ≤ N)
    (hcount : N * (D + C0 - cs - 4 * η) ≤ √3 / 2 * n) (h1 : n + j * (N - 1) ≤ n') (hq1 : -η ≤ q1 + (D + j * (√3 / 2)) + 4 * η)
    (hNη : 14 * (D + j + 3) + j ≤ N * η) : (N + 14) * (C0 - q1 + η) - √3 / 2 * n' ≤ (cs + 12 * η) * (N + 14) := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
  have h3 : j * (√3 / 2) ≤ j * 1 := mul_le_mul_of_nonneg_left (by linarith) hj
  have hC := C0_lt
  have e1 : √3 / 2 * (n + j * (N - 1)) = √3 / 2 * n + N * (j * (√3 / 2)) - j * (√3 / 2) := by ring
  rw [e1] at h2
  have h4 : (N + 14) * (C0 - q1 + η) ≤ (N + 14) * (C0 + (D + j * (√3 / 2)) + 6 * η) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : (N + 14) * (C0 + (D + j * (√3 / 2)) + 6 * η) =
      N * (D + C0 - cs - 4 * η) + N * (j * (√3 / 2)) + N * cs + 10 * (N * η) + 14 * (C0 + (D + j * (√3 / 2)) + 6 * η) := by ring
  have h6 : (cs + 12 * η) * (N + 14) = N * cs + 12 * (N * η) + 14 * cs + 168 * η := by ring
  have h7 : 0 ≤ N * η := by positivity
  rw [h6]
  linarith
theorem rim_block {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hc0 : 0 ≤ cStar) : ∃ T : ℝ, 10 ≤ T ∧ ∀ M : ℝ, ∃ W : ℝ, M ≤ W ∧ 1 ≤ W ∧
    ∀ x R : ℝ, W + T + 10 ≤ R → Sm x R η → ∀ c : ℝ, ∃ (U : Set R2d) (q : R2d), Blk x T η c W U q ∧
      W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤ (cStar + 12 * η) * W := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  obtain ⟨P, o, D, hP, hD, hlong⟩ := exists_rimSet hη
  obtain ⟨J, hJ⟩ := heights (show 0 < η / 2 by linarith)
  set T : ℝ := D + J + 10 with hT
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨T, by linarith, fun M => ?_⟩
  obtain ⟨s, N, hMN, hcount⟩ := hlong (max (max M 1) ((14 * (T + 2) + J) / η))
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hMN
  have hNM : M ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hMN
  have hNη : 14 * (T + 2) + J ≤ N * η := by
    have := (le_max_right _ _).trans hMN
    rwa [div_le_iff₀ hη] at this
  refine ⟨N + 14, by linarith, by linarith, fun x R hR hx c => ?_⟩
  set a := c + (N + 14) / 2 with ha
  obtain ⟨j, hj, l, hl⟩ := hJ (a * Real.sin x + D + 4 * η)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  obtain ⟨P', o₀, hP', hcard⟩ := rows hP hD j
  set D' := D + j * (√3 / 2) with hD'
  have hD'3 : 3 ≤ D' := by
    have : 0 ≤ (j : ℝ) * (√3 / 2) := by positivity
    linarith
  have hD'T : D' ≤ D + J := by
    have : (j : ℝ) * (√3 / 2) ≤ j * 1 := mul_le_mul_of_nonneg_left (by linarith) hj0
    linarith
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  obtain ⟨q, hq, hql, hqa⟩ := line_site hx.half (0 : R2d) (-l) a
  rw [sub_zero] at hql
  push_cast at hql
  have hqh := q_height (d := -(-(l : ℝ) / 2 + a * Real.sin x)) hx (by linarith) (by linarith) (by linarith) hqa (by rw [hql]; ring)
  obtain ⟨hqa1, hqa2⟩ := abs_le.1 hqa
  obtain ⟨hq1, hq2⟩ := abs_le.1 hqh
  replace hq1 : -η ≤ q 1 + D' + 4 * η := by linarith
  replace hq2 : q 1 + D' + 4 * η ≤ η := by linarith
  obtain ⟨o', ho', hol, hoa⟩ := line_site (x := 0) (by simp; norm_num) o₀ 0 (s + j / 2 + N / 2)
  rw [add_zero] at ho'
  obtain ⟨hoa1, hoa2⟩ := abs_le.1 hoa
  have ho1 : o' 1 = -D' := by
    rw [cross_e, Real.cos_zero, Real.sin_zero, PiLp.sub_apply, hP'.height] at hol
    push_cast at hol
    linarith
  have hP2 : RimSet P' o' D' := ⟨hP'.sep, hP'.neg, hP'.row, ho1, by rw [unitLattice_eq_of_mem ho']; exact hP'.lat⟩
  obtain ⟨t, ht⟩ : ∃ t : R2d, t = !₂[q 0 - o' 0, 0] := ⟨_, rfl⟩
  have t0 : t 0 = q 0 - o' 0 := by rw [ht]; rfl
  have t1 : t 1 = 0 := by rw [ht]; rfl
  have hinj : Function.Injective fun p : R2d => p + t := fun p q h => add_right_cancel h
  refine ⟨(fun p => p + t) '' top P' D' (s + j / 2) N, q, ⟨hq, ⟨by linarith, by linarith⟩, by linarith, by linarith,
    (top_finite hP'.sep hP'.neg D' (s + j / 2) N).image _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, ⟨-, h1, h2, -⟩, rfl⟩
    rw [PiLp.add_apply, t0]
    constructor <;> linarith
  · rintro _ ⟨u, ⟨h0, -, -, h3⟩, rfl⟩
    rw [PiLp.add_apply, t1]
    have := hP'.neg u h0
    constructor <;> linarith
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hne
    rw [dist_add_right]
    exact hP'.sep u hu.1 u' hu'.1 fun h => hne (by rw [h])
  · rintro _ ⟨u, ⟨h0, h1, h2, h3⟩, rfl⟩ p hp hpq
    refine rim_far (N := N) (T := T) hx hη hη1 (by linarith) (by linarith) hN1 hP2 hq hq1 hq2 t0 t1 h0 h3 ?_ hp hpq
    rw [PiLp.add_apply, t0, abs_le]
    constructor <;> linarith
  · rw [Set.ncard_image_of_injective _ hinj]
    exact rim_arith hη hη1 hj0 hc0 hN1 hcount (hcard s N (by linarith)) hq1 (by linarith)
theorem bare_block {η x R T W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 10 ≤ T) (hW : 2 ≤ W) (hR : W + T + 10 ≤ R) (hx : Sm x R η) (c : ℝ) :
    ∃ q : R2d, Blk x T η c W ∅ q ∧ -q 1 ≤ Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η)) / 2 + 3 * η := by
  set a := c + W / 2 with ha
  set y := 2 * a * Real.sin x + 4 * η with hy
  have f0 := Int.fract_nonneg (-y)
  have f1 := Int.fract_lt_one (-y)
  have f2 := Int.floor_add_fract (-y)
  obtain ⟨q, hq, hql, hqa⟩ := line_site hx.half (0 : R2d) ⌊-y⌋ a
  rw [sub_zero] at hql
  obtain ⟨hqa1, hqa2⟩ := abs_le.1 hqa
  have h1 := q_height (d := Int.fract (-y) / 2 + 2 * η) hx (by linarith) (by linarith) (by linarith) hqa (by rw [hql]; linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨q, ⟨hq, ⟨by linarith, by linarith⟩, by linarith, by linarith, Set.finite_empty, by simp, by simp, by intro p hp; simp at hp, by simp⟩, by linarith⟩
end
end E99Hoop.Near30
end

section -- E99Hoop.Wall.CertData
namespace E99Hoop.Cert
set_option maxRecDepth 100000 in
def pieces : List Pc := [
  ⟨3, 3607093, 1, 0⟩, ⟨6, 3616385, 1, 0⟩, ⟨9, 3625678, 1, 0⟩, ⟨12, 3634970, 1, 0⟩, ⟨15, 3644263, 1, 0⟩, ⟨19, 3656653, 1, 0⟩,
  ⟨22, 3665945, 1, 0⟩, ⟨25, 3675237, 1, 0⟩, ⟨28, 3684530, 1, 0⟩, ⟨31, 3693822, 1, 0⟩, ⟨34, 3703115, 1, 0⟩, ⟨37, 3712407, 1, 0⟩,
  ⟨40, 3721700, 1, 0⟩, ⟨43, 3730992, 1, 0⟩, ⟨46, 3740285, 1, 0⟩, ⟨50, 3752674, 1, 0⟩, ⟨53, 3761967, 1, 0⟩, ⟨56, 3771259, 1, 0⟩,
  ⟨59, 3780552, 1, 0⟩, ⟨62, 3789844, 1, 0⟩, ⟨65, 3799137, 1, 0⟩, ⟨68, 3808429, 1, 0⟩, ⟨71, 3817722, 1, 0⟩, ⟨74, 3827014, 1, 0⟩,
  ⟨99, 3619721, 0, 1344⟩, ⟨149, 3749756, 0, 1098⟩, ⟨198, 3604934, 0, 1372⟩, ⟨248, 3502404, 0, 1566⟩, ⟨297, 3546287, 0, 1483⟩, ⟨396, 3500339, 0, 1570⟩,
  ⟨495, 3510954, 0, 1550⟩, ⟨594, 3462390, 0, 1642⟩, ⟨793, 3495298, 0, 1580⟩, ⟨991, 3494953, 0, 1581⟩, ⟨1090, 3444353, 0, 1677⟩, ⟨1189, 3358922, 0, 1839⟩,
  ⟨1388, 3493858, 0, 1584⟩, ⟨1587, 3455110, 0, 1658⟩, ⟨1686, 3442622, 0, 1682⟩, ⟨1785, 3447031, 0, 1674⟩, ⟨1885, 3512104, 0, 1551⟩, ⟨1984, 3538135, 0, 1502⟩,
  ⟨2084, 3549404, 0, 1481⟩, ⟨2134, 3488363, 0, 1597⟩, ⟨2184, 3502178, 0, 1571⟩, ⟨2283, 3454458, 0, 1662⟩, ⟨2383, 3529505, 0, 1520⟩, ⟨2583, 3494726, 0, 1587⟩,
  ⟨2782, 3494222, 0, 1589⟩, ⟨2883, 3486628, 0, 1604⟩, ⟨2983, 3527410, 0, 1527⟩, ⟨3033, 3520200, 0, 1541⟩, ⟨3083, 3539269, 0, 1505⟩, ⟨3183, 3545351, 0, 1494⟩,
  ⟨3233, 3491937, 0, 1596⟩, ⟨3258, 3540857, 0, 1503⟩, ⟨3271, 3540373, 0, 1504⟩, ⟨3283, 3547237, 0, 1491⟩, ⟨3309, 3573571, 0, 1441⟩, ⟨3334, 3504352, 0, 1573⟩,
  ⟨3384, 3488776, 0, 1603⟩, ⟨3434, 3542476, 0, 1501⟩, ⟨3484, 3657014, 0, 1283⟩, ⟨3510, 3601483, 0, 1389⟩, ⟨3535, 3523932, 0, 1537⟩, ⟨3585, 3602245, 0, 1388⟩,
  ⟨3610, 3547268, 0, 1493⟩, ⟨3635, 3515372, 0, 1554⟩, ⟨3660, 3508124, 0, 1568⟩, ⟨3686, 3488825, 0, 1605⟩, ⟨3736, 3573913, 0, 1443⟩, ⟨3761, 3553039, 0, 1483⟩,
  ⟨3774, 3643732, 0, 1310⟩, ⟨3786, 3655297, 0, 1288⟩, ⟨3812, 3671618, 0, 1257⟩, ⟨3837, 3545980, 0, 1497⟩, ⟨3862, 3572259, 0, 1447⟩, ⟨3887, 3528359, 0, 1531⟩,
  ⟨3938, 3512847, 0, 1561⟩, ⟨3988, 3516185, 0, 1555⟩, ⟨4039, 3508015, 0, 1571⟩, ⟨4064, 3556254, 0, 1479⟩, ⟨4089, 3603436, 0, 1389⟩, ⟨4102, 3552738, 0, 1486⟩,
  ⟨4115, 3533957, 0, 1522⟩, ⟨4140, 3500059, 0, 1587⟩, ⟨4190, 3517525, 0, 1554⟩, ⟨4241, 3437230, 0, 1708⟩, ⟨4292, 3546174, 0, 1500⟩, ⟨4317, 3508652, 0, 1572⟩,
  ⟨4342, 3570415, 0, 1454⟩, ⟨4368, 3610223, 0, 1378⟩, ⟨4393, 3603528, 0, 1391⟩, ⟨4418, 3636007, 0, 1329⟩, ⟨4444, 3736892, 0, 1136⟩, ⟨4469, 3826781, 0, 964⟩,
  ⟨4495, 3809101, 0, 998⟩, ⟨4520, 3714691, 0, 1179⟩, ⟨4545, 3625525, 0, 1350⟩, ⟨4571, 3669984, 0, 1265⟩, ⟨4596, 3583460, 0, 1431⟩, ⟨4622, 3610175, 0, 1380⟩,
  ⟨4647, 3624360, 0, 1353⟩, ⟨4672, 3614028, 0, 1373⟩, ⟨4698, 3576587, 0, 1445⟩, ⟨4723, 3572523, 0, 1453⟩, ⟨4749, 3576285, 0, 1446⟩, ⟨4800, 3604129, 0, 1393⟩,
  ⟨4825, 3556293, 0, 1485⟩, ⟨4851, 3546511, 0, 1504⟩, ⟨4876, 3600283, 0, 1401⟩, ⟨4902, 3569664, 0, 1460⟩, ⟨4953, 3577184, 0, 1446⟩, ⟨4978, 3576256, 0, 1448⟩,
  ⟨5004, 3518593, 0, 1559⟩, ⟨5055, 3567239, 0, 1466⟩, ⟨5106, 3573200, 0, 1455⟩, ⟨5157, 3555236, 0, 1490⟩, ⟨5183, 3535602, 0, 1528⟩, ⟨5208, 3551322, 0, 1498⟩,
  ⟨5234, 3623184, 0, 1360⟩, ⟨5260, 3594195, 0, 1416⟩, ⟨5285, 3585997, 0, 1432⟩, ⟨5311, 3604824, 0, 1396⟩, ⟨5324, 3617352, 0, 1372⟩, ⟨5336, 3595070, 0, 1415⟩,
  ⟨5362, 3625317, 0, 1357⟩, ⟨5388, 3703330, 0, 1207⟩, ⟨5413, 3750161, 0, 1117⟩, ⟨5439, 3830205, 0, 963⟩, ⟨5442, 3810391, 2, 0⟩, ⟨5445, 3780833, 2, 0⟩,
  ⟨5449, 3751277, 2, 0⟩, ⟨5452, 3711872, 2, 0⟩, ⟨5455, 3682321, 2, 0⟩, ⟨5458, 3652773, 2, 0⟩, ⟨5462, 3623227, 2, 0⟩, ⟨5465, 3626508, 2, 0⟩,
  ⟨5468, 3656050, 2, 0⟩, ⟨5471, 3685593, 2, 0⟩, ⟨5474, 3715135, 2, 0⟩, ⟨5478, 3754525, 2, 0⟩, ⟨5481, 3784067, 2, 0⟩, ⟨5484, 3813609, 2, 0⟩,
  ⟨5487, 3843152, 2, 0⟩, ⟨5490, 3872694, 2, 0⟩, ⟨5503, 3814329, 0, 994⟩, ⟨5516, 3850175, 0, 925⟩, ⟨5542, 3808755, 0, 1005⟩, ⟨5568, 3782392, 0, 1056⟩,
  ⟨5580, 3670408, 0, 1272⟩, ⟨5593, 3694839, 0, 1225⟩, ⟨5619, 3625469, 0, 1359⟩, ⟨5670, 3651628, 0, 1309⟩, ⟨5722, 3683475, 0, 1248⟩, ⟨5748, 3616761, 0, 1377⟩,
  ⟨5774, 3611190, 0, 1388⟩, ⟨5799, 3610279, 0, 1390⟩, ⟨5825, 3614033, 0, 1383⟩, ⟨5851, 3618304, 0, 1375⟩, ⟨5877, 3636031, 0, 1341⟩, ⟨5903, 3685838, 0, 1245⟩,
  ⟨5928, 3663185, 0, 1289⟩, ⟨5980, 3642225, 0, 1330⟩, ⟨6006, 3628907, 0, 1356⟩, ⟨6032, 3623350, 0, 1367⟩, ⟨6084, 3624648, 0, 1365⟩, ⟨6110, 3650101, 0, 1316⟩,
  ⟨6136, 3745291, 0, 1132⟩, ⟨6161, 3746431, 0, 1130⟩, ⟨6187, 3609683, 0, 1395⟩, ⟨6213, 3547859, 0, 1515⟩, ⟨6239, 3584147, 0, 1445⟩, ⟨6265, 3568289, 0, 1476⟩,
  ⟨6291, 3622106, 0, 1372⟩, ⟨6317, 3653200, 0, 1312⟩, ⟨6343, 3706981, 0, 1208⟩, ⟨6369, 3716902, 0, 1189⟩, ⟨6395, 3711865, 0, 1199⟩, ⟨6421, 3686725, 0, 1248⟩,
  ⟨6447, 3695615, 0, 1231⟩, ⟨6499, 3706687, 0, 1210⟩, ⟨6552, 3703851, 0, 1216⟩, ⟨6578, 3677201, 0, 1268⟩, ⟨6604, 3670640, 0, 1281⟩, ⟨6630, 3685186, 0, 1253⟩,
  ⟨6656, 3678627, 0, 1266⟩, ⟨6682, 3706543, 0, 1212⟩, ⟨6708, 3731362, 0, 1164⟩, ⟨6734, 3715542, 0, 1195⟩, ⟨6761, 3706418, 0, 1213⟩, ⟨6787, 3660280, 0, 1303⟩,
  ⟨6813, 3617759, 0, 1386⟩, ⟨6839, 3675975, 0, 1273⟩, ⟨6865, 3710533, 0, 1206⟩, ⟨6892, 3711696, 0, 1204⟩, ⟨6918, 3711312, 0, 1205⟩, ⟨6944, 3745843, 0, 1138⟩,
  ⟨6970, 3838878, 0, 957⟩, ⟨6997, 3925206, 0, 789⟩, ⟨7000, 3885093, 3, 0⟩, ⟨7003, 3859193, 3, 0⟩, ⟨7006, 3833295, 3, 0⟩, ⟨7010, 3807400, 3, 0⟩,
  ⟨7013, 3772877, 3, 0⟩, ⟨7016, 3746988, 3, 0⟩, ⟨7020, 3721101, 3, 0⟩, ⟨7023, 3686590, 3, 0⟩, ⟨7026, 3708773, 3, 0⟩, ⟨7029, 3734653, 3, 0⟩,
  ⟨7033, 3769161, 3, 0⟩, ⟨7036, 3795041, 3, 0⟩, ⟨7039, 3820922, 3, 0⟩, ⟨7043, 3855429, 3, 0⟩, ⟨7046, 3881309, 3, 0⟩, ⟨7049, 3907190, 3, 0⟩,
  ⟨7062, 3925422, 0, 789⟩, ⟨7075, 3806990, 0, 1020⟩, ⟨7102, 3889150, 0, 860⟩, ⟨7128, 3729809, 0, 1171⟩, ⟨7154, 3787857, 0, 1058⟩, ⟨7181, 3661410, 0, 1305⟩,
  ⟨7207, 3666679, 0, 1295⟩, ⟨7233, 3692946, 0, 1244⟩, ⟨7260, 3732523, 0, 1167⟩, ⟨7286, 3704496, 0, 1222⟩, ⟨7313, 3662155, 0, 1305⟩, ⟨7339, 3636204, 0, 1356⟩,
  ⟨7365, 3633800, 0, 1361⟩, ⟨7392, 3636008, 0, 1357⟩, ⟨7418, 3645880, 0, 1338⟩, ⟨7445, 3726310, 0, 1181⟩, ⟨7471, 3711622, 0, 1210⟩, ⟨7498, 3716878, 0, 1200⟩,
  ⟨7524, 3805918, 0, 1026⟩, ⟨7551, 3805020, 0, 1028⟩, ⟨7577, 3815353, 0, 1008⟩, ⟨7604, 3790458, 0, 1057⟩, ⟨7657, 3745291, 0, 1146⟩, ⟨7710, 3676195, 0, 1282⟩,
  ⟨7737, 3659013, 0, 1316⟩, ⟨7763, 3702507, 0, 1231⟩, ⟨7790, 3669527, 0, 1296⟩, ⟨7817, 3636054, 0, 1362⟩, ⟨7843, 3619404, 0, 1395⟩, ⟨7870, 3604807, 0, 1424⟩,
  ⟨7923, 3597520, 0, 1439⟩, ⟨7977, 3566841, 0, 1500⟩, ⟨8003, 3577199, 0, 1480⟩, ⟨8030, 3640962, 0, 1355⟩, ⟨8057, 3684355, 0, 1270⟩, ⟨8084, 3725694, 0, 1189⟩,
  ⟨8110, 3674508, 0, 1290⟩, ⟨8137, 3769181, 0, 1104⟩, ⟨8164, 3804881, 0, 1034⟩, ⟨8167, 3855640, 4, 0⟩, ⟨8171, 3831357, 4, 0⟩, ⟨8174, 3798983, 4, 0⟩,
  ⟨8177, 3774706, 4, 0⟩, ⟨8181, 3750432, 4, 0⟩, ⟨8184, 3718070, 4, 0⟩, ⟨8188, 3693802, 4, 0⟩, ⟨8191, 3661449, 4, 0⟩, ⟨8194, 3645273, 4, 0⟩,
  ⟨8198, 3677619, 4, 0⟩, ⟨8201, 3701879, 4, 0⟩, ⟨8204, 3726138, 4, 0⟩, ⟨8208, 3758484, 4, 0⟩, ⟨8211, 3782743, 4, 0⟩, ⟨8214, 3807003, 4, 0⟩,
  ⟨8218, 3839348, 4, 0⟩, ⟨8245, 3840304, 0, 965⟩, ⟨8298, 3760391, 0, 1123⟩, ⟨8352, 3700342, 0, 1242⟩, ⟨8379, 3683268, 0, 1276⟩, ⟨8406, 3697626, 0, 1248⟩,
  ⟨8433, 3709951, 0, 1224⟩, ⟨8460, 3767352, 0, 1111⟩, ⟨8487, 3799403, 0, 1048⟩, ⟨8514, 3813212, 0, 1021⟩, ⟨8541, 3758683, 0, 1129⟩, ⟨8568, 3784134, 0, 1079⟩,
  ⟨8595, 3865220, 0, 919⟩, ⟨8622, 3852699, 0, 944⟩, ⟨8649, 3898836, 0, 853⟩, ⟨8662, 3928214, 0, 795⟩, ⟨8666, 3922163, 0, 807⟩, ⟨8669, 3925714, 0, 800⟩,
  ⟨8673, 3930279, 0, 791⟩, ⟨8674, 3929778, 0, 792⟩, ⟨8675, 3929782, 0, 792⟩, ⟨8676, 3914621, 0, 822⟩, ⟨8679, 3925754, 0, 800⟩, ⟨8683, 3928802, 0, 794⟩,
  ⟨8690, 3930346, 0, 791⟩, ⟨8703, 3910689, 0, 830⟩, ⟨8730, 3804201, 0, 1041⟩, ⟨8757, 3810402, 0, 1029⟩, ⟨8784, 3833264, 0, 984⟩, ⟨8812, 3869749, 0, 912⟩,
  ⟨8839, 3866845, 0, 918⟩, ⟨8866, 3791795, 0, 1067⟩, ⟨8893, 3782358, 0, 1086⟩, ⟨8948, 3878443, 0, 896⟩, ⟨9002, 3872644, 0, 908⟩, ⟨9057, 3865850, 0, 922⟩,
  ⟨9084, 3850876, 0, 952⟩, ⟨9111, 3834400, 0, 985⟩, ⟨9138, 3817934, 0, 1018⟩, ⟨9166, 3798968, 0, 1056⟩, ⟨9193, 3803642, 0, 1047⟩, ⟨9221, 3772124, 0, 1110⟩,
  ⟨9248, 3743634, 0, 1167⟩, ⟨9275, 3728725, 0, 1197⟩, ⟨9303, 3706298, 0, 1242⟩, ⟨9330, 3701453, 0, 1252⟩, ⟨9358, 3719207, 0, 1217⟩, ⟨9385, 3743970, 0, 1168⟩,
  ⟨9399, 3725993, 0, 1204⟩, ⟨9413, 3696983, 0, 1262⟩, ⟨9440, 3700173, 0, 1256⟩, ⟨9468, 3664759, 0, 1327⟩, ⟨9495, 3631364, 0, 1394⟩, ⟨9550, 3670348, 0, 1317⟩,
  ⟨9605, 3767867, 0, 1123⟩, ⟨9633, 3725490, 0, 1208⟩, ⟨9661, 3713663, 0, 1232⟩, ⟨9688, 3744857, 0, 1170⟩, ⟨9716, 3762536, 0, 1135⟩, ⟨9744, 3832198, 0, 996⟩,
  ⟨9757, 3906747, 0, 847⟩, ⟨9771, 3842839, 0, 975⟩, ⟨9785, 3811432, 0, 1038⟩, ⟨9789, 3914687, 5, 0⟩, ⟨9792, 3896151, 5, 0⟩, ⟨9796, 3882252, 5, 0⟩,
  ⟨9799, 3863722, 5, 0⟩, ⟨9802, 3849827, 5, 0⟩, ⟨9806, 3835934, 5, 0⟩, ⟨9809, 3817412, 5, 0⟩, ⟨9813, 3803523, 5, 0⟩, ⟨9816, 3785007, 5, 0⟩,
  ⟨9820, 3771123, 5, 0⟩, ⟨9823, 3752612, 5, 0⟩, ⟨9827, 3738732, 5, 0⟩, ⟨9830, 3720227, 5, 0⟩, ⟨9834, 3721151, 5, 0⟩, ⟨9837, 3735026, 5, 0⟩,
  ⟨9841, 3753526, 5, 0⟩, ⟨9844, 3767402, 5, 0⟩, ⟨9848, 3785902, 5, 0⟩, ⟨9851, 3799777, 5, 0⟩, ⟨9854, 3813652, 5, 0⟩, ⟨9858, 3832153, 5, 0⟩,
  ⟨9861, 3846028, 5, 0⟩, ⟨9865, 3864528, 5, 0⟩, ⟨9868, 3878403, 5, 0⟩, ⟨9872, 3896904, 5, 0⟩, ⟨9875, 3910779, 5, 0⟩, ⟨9879, 3929279, 5, 0⟩,
  ⟨9882, 3896341, 0, 869⟩, ⟨9910, 3907453, 0, 847⟩, ⟨9938, 3871664, 0, 919⟩, ⟨9966, 3797496, 0, 1068⟩, ⟨9993, 3791173, 0, 1081⟩, ⟨10021, 3793832, 0, 1076⟩,
  ⟨10049, 3792005, 0, 1080⟩, ⟨10077, 3787690, 0, 1089⟩, ⟨10105, 3732586, 0, 1200⟩, ⟨10133, 3795495, 0, 1074⟩, ⟨10161, 3754358, 0, 1157⟩, ⟨10189, 3782895, 0, 1100⟩,
  ⟨10217, 3736815, 0, 1193⟩, ⟨10245, 3691262, 0, 1285⟩, ⟨10273, 3644744, 0, 1379⟩, ⟨10301, 3677753, 0, 1313⟩, ⟨10329, 3713722, 0, 1241⟩, ⟨10357, 3733780, 0, 1201⟩,
  ⟨10385, 3731984, 0, 1205⟩, ⟨10413, 3727212, 0, 1215⟩, ⟨10441, 3720956, 0, 1228⟩, ⟨10469, 3714208, 0, 1242⟩, ⟨10497, 3729774, 0, 1211⟩, ⟨10554, 3780701, 0, 1109⟩,
  ⟨10582, 3754133, 0, 1163⟩, ⟨10610, 3769173, 0, 1133⟩, ⟨10667, 3783397, 0, 1105⟩, ⟨10695, 3763790, 0, 1145⟩, ⟨10723, 3750624, 0, 1172⟩, ⟨10780, 3735692, 0, 1203⟩,
  ⟨10808, 3729959, 0, 1215⟩, ⟨10836, 3753365, 0, 1168⟩, ⟨10865, 3770345, 0, 1134⟩, ⟨10893, 3769543, 0, 1136⟩, ⟨10922, 3827451, 0, 1019⟩, ⟨10950, 3818248, 0, 1038⟩,
  ⟨11007, 3808738, 0, 1058⟩, ⟨11036, 3793646, 0, 1089⟩, ⟨11064, 3743592, 0, 1191⟩, ⟨11093, 3734934, 0, 1209⟩, ⟨11121, 3727751, 0, 1224⟩, ⟨11178, 3754720, 0, 1170⟩,
  ⟨11207, 3679701, 0, 1323⟩, ⟨11236, 3605718, 0, 1474⟩, ⟨11264, 3660005, 0, 1364⟩, ⟨11293, 3716719, 0, 1249⟩, ⟨11322, 3771921, 0, 1137⟩, ⟨11350, 3808428, 0, 1063⟩,
  ⟨11379, 3801744, 0, 1077⟩, ⟨11408, 3718066, 0, 1248⟩, ⟨11465, 3660661, 0, 1366⟩, ⟨11494, 3693233, 0, 1300⟩, ⟨11523, 3761045, 0, 1162⟩, ⟨11581, 3761451, 0, 1162⟩,
  ⟨11639, 3760391, 0, 1165⟩, ⟨11668, 3745929, 0, 1195⟩, ⟨11697, 3703623, 0, 1282⟩, ⟨11755, 3641567, 0, 1410⟩, ⟨11784, 3621801, 0, 1451⟩, ⟨11813, 3611322, 0, 1473⟩,
  ⟨11842, 3652071, 0, 1390⟩, ⟨11871, 3626961, 0, 1442⟩, ⟨11900, 3650127, 0, 1395⟩, ⟨11929, 3689845, 0, 1314⟩, ⟨11987, 3775524, 0, 1139⟩, ⟨12046, 3820215, 0, 1048⟩,
  ⟨12075, 3778574, 0, 1134⟩, ⟨12104, 3719947, 0, 1255⟩, ⟨12133, 3755652, 0, 1182⟩, ⟨12163, 3806398, 0, 1078⟩, ⟨12192, 3749285, 0, 1196⟩, ⟨12221, 3827176, 0, 1036⟩,
  ⟨12236, 3825331, 0, 1040⟩, ⟨12251, 3905016, 0, 876⟩, ⟨12258, 3922523, 0, 840⟩, ⟨12266, 3915287, 0, 855⟩, ⟨12269, 3916954, 6, 0⟩, ⟨12273, 3885077, 6, 0⟩,
  ⟨12277, 3842581, 6, 0⟩, ⟨12280, 3800095, 6, 0⟩, ⟨12284, 3768235, 6, 0⟩, ⟨12288, 3725763, 6, 0⟩, ⟨12291, 3715144, 6, 0⟩, ⟨12295, 3757603, 6, 0⟩,
  ⟨12299, 3800062, 6, 0⟩, ⟨12302, 3831906, 6, 0⟩, ⟨12306, 3874364, 6, 0⟩, ⟨12310, 3916822, 6, 0⟩, ⟨12317, 3912164, 0, 862⟩, ⟨12324, 3926262, 0, 833⟩,
  ⟨12339, 3913737, 0, 859⟩, ⟨12369, 3914382, 0, 858⟩, ⟨12398, 3843820, 0, 1004⟩, ⟨12428, 3836262, 0, 1020⟩, ⟨12457, 3795791, 0, 1104⟩, ⟨12487, 3821641, 0, 1051⟩,
  ⟨12516, 3821833, 0, 1051⟩, ⟨12546, 3781422, 0, 1135⟩, ⟨12575, 3738620, 0, 1224⟩, ⟨12605, 3789091, 0, 1120⟩, ⟨12635, 3768057, 0, 1164⟩, ⟨12694, 3737611, 0, 1228⟩,
  ⟨12724, 3730610, 0, 1243⟩, ⟨12754, 3779059, 0, 1143⟩, ⟨12813, 3811765, 0, 1076⟩, ⟨12873, 3875236, 0, 945⟩, ⟨12933, 3908305, 0, 877⟩, ⟨12962, 3915680, 0, 862⟩,
  ⟨12992, 3900947, 0, 893⟩, ⟨13022, 3895834, 0, 904⟩, ⟨13052, 3913296, 0, 868⟩, ⟨13082, 3878901, 0, 940⟩, ⟨13112, 3890599, 0, 916⟩, ⟨13143, 3893180, 0, 911⟩,
  ⟨13173, 3923082, 0, 849⟩, ⟨13203, 3841295, 0, 1020⟩, ⟨13233, 3801252, 0, 1104⟩, ⟨13263, 3807691, 0, 1091⟩, ⟨13293, 3844282, 0, 1015⟩, ⟨13323, 3886585, 0, 927⟩,
  ⟨13339, 3870416, 0, 961⟩, ⟨13354, 3835596, 0, 1034⟩, ⟨13369, 3902163, 0, 895⟩, ⟨13384, 3929023, 0, 839⟩, ⟨13388, 3928566, 0, 840⟩, ⟨13391, 3914830, 7, 0⟩,
  ⟨13395, 3891733, 7, 0⟩, ⟨13399, 3860944, 7, 0⟩, ⟨13403, 3830161, 7, 0⟩, ⟨13407, 3799385, 7, 0⟩, ⟨13410, 3821063, 7, 0⟩, ⟨13414, 3851832, 7, 0⟩,
  ⟨13418, 3882601, 7, 0⟩, ⟨13422, 3913370, 7, 0⟩, ⟨13429, 3929268, 0, 839⟩, ⟨13444, 3901167, 0, 898⟩, ⟨13460, 3911767, 0, 876⟩, ⟨13475, 3864582, 0, 975⟩,
  ⟨13505, 3896274, 0, 909⟩, ⟨13536, 3807720, 0, 1095⟩, ⟨13566, 3809365, 0, 1092⟩, ⟨13596, 3818637, 0, 1073⟩, ⟨13627, 3854115, 0, 999⟩, ⟨13657, 3858598, 0, 990⟩,
  ⟨13688, 3830234, 0, 1050⟩, ⟨13718, 3837103, 0, 1036⟩, ⟨13749, 3793075, 0, 1129⟩, ⟨13780, 3766203, 0, 1186⟩, ⟨13810, 3744099, 0, 1233⟩, ⟨13841, 3722497, 0, 1279⟩,
  ⟨13872, 3696165, 0, 1335⟩, ⟨13902, 3671272, 0, 1388⟩, ⟨13933, 3648781, 0, 1436⟩, ⟨13964, 3699349, 0, 1330⟩, ⟨13994, 3752235, 0, 1219⟩, ⟨14025, 3817405, 0, 1082⟩,
  ⟨14087, 3837736, 0, 1040⟩, ⟨14118, 3729103, 0, 1270⟩, ⟨14149, 3678749, 0, 1377⟩, ⟨14211, 3773844, 0, 1177⟩, ⟨14242, 3758970, 0, 1209⟩, ⟨14273, 3743637, 0, 1242⟩,
  ⟨14304, 3681117, 0, 1375⟩, ⟨14335, 3646961, 0, 1448⟩, ⟨14366, 3617551, 0, 1511⟩, ⟨14397, 3621164, 0, 1504⟩, ⟨14428, 3601687, 0, 1546⟩, ⟨14459, 3626970, 0, 1493⟩,
  ⟨14490, 3608921, 0, 1532⟩, ⟨14522, 3589958, 0, 1573⟩, ⟨14553, 3568651, 0, 1619⟩, ⟨14584, 3548773, 0, 1662⟩, ⟨14647, 3548070, 0, 1665⟩, ⟨14710, 3549247, 0, 1664⟩,
  ⟨14773, 3547612, 0, 1669⟩, ⟨14836, 3528182, 0, 1712⟩, ⟨14899, 3502237, 0, 1769⟩, ⟨14962, 3470732, 0, 1838⟩, ⟨15089, 3546994, 0, 1678⟩, ⟨15344, 3463436, 0, 1864⟩,
  ⟨15472, 3484565, 0, 1822⟩, ⟨15536, 3544714, 0, 1694⟩, ⟨15601, 3457465, 0, 1884⟩, ⟨15730, 3530799, 0, 1729⟩, ⟨15795, 3515411, 0, 1764⟩, ⟨15860, 3510667, 0, 1776⟩,
  ⟨15925, 3485654, 0, 1832⟩, ⟨15990, 3519636, 0, 1760⟩, ⟨16023, 3544434, 0, 1707⟩, ⟨16055, 3455102, 0, 1902⟩, ⟨16088, 3517155, 0, 1768⟩, ⟨16121, 3607642, 0, 1572⟩,
  ⟨16154, 3618109, 0, 1550⟩, ⟨16186, 3608353, 0, 1572⟩, ⟨16219, 3652770, 0, 1476⟩, ⟨16252, 3728334, 0, 1312⟩, ⟨16285, 3835914, 0, 1078⟩, ⟨16289, 3905662, 8, 0⟩,
  ⟨16293, 3899111, 8, 0⟩, ⟨16297, 3892562, 8, 0⟩, ⟨16302, 3886015, 8, 0⟩, ⟨16306, 3877833, 8, 0⟩, ⟨16310, 3871289, 8, 0⟩, ⟨16314, 3864747, 8, 0⟩,
  ⟨16318, 3858206, 8, 0⟩, ⟨16322, 3851667, 8, 0⟩, ⟨16326, 3845129, 8, 0⟩, ⟨16330, 3838593, 8, 0⟩, ⟨16335, 3832059, 8, 0⟩, ⟨16339, 3823893, 8, 0⟩,
  ⟨16343, 3817362, 8, 0⟩, ⟨16347, 3810833, 8, 0⟩, ⟨16351, 3804306, 8, 0⟩, ⟨16355, 3797780, 8, 0⟩, ⟨16359, 3791255, 8, 0⟩, ⟨16363, 3784732, 8, 0⟩,
  ⟨16367, 3778211, 8, 0⟩, ⟨16372, 3771691, 8, 0⟩, ⟨16376, 3763544, 8, 0⟩, ⟨16380, 3757028, 8, 0⟩, ⟨16384, 3750513, 8, 0⟩]
set_option maxRecDepth 100000 in
theorem pieces_good : certGood 0 pieces = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_end : endR 0 pieces = 16384 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_top : (pieces.all fun p => Nat.ble p.v 3930590) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_tot1 : tot 3540000 0 pieces ≤ 66599800000000000 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_tot2 : tot 3750000 0 pieces ≤ 11047600000000000 := by decide +kernel
end E99Hoop.Cert
end

section -- E99Hoop.Wall.FamilyCost
open Real
namespace E99Hoop
namespace Fam
noncomputable section
theorem dir_vecAngle {a b : ℕ} (hc : IsCoprime (a : ℤ) (b : ℤ)) (ha : 0 < a) : Dir (a + b) (-b) (Cert.vecAngle a b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by positivity
  have hV : (0 : ℝ) < 2 * a + b := by linarith
  set t : ℝ := √3 * ((b : ℝ) / (2 * a + b)) with ht
  have h1 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hN : √((nrm ((a : ℤ) + b) (-b) : ℤ) : ℝ) = (2 * a + b) / 2 * √(1 + t ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [nrm]; push_cast; nlinarith) (by positivity)]
    have h2 : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
    have h3 : t ^ 2 = 3 * b ^ 2 / (2 * a + b) ^ 2 := by
      rw [ht, mul_pow, sq3, div_pow]
      ring
    symm
    calc (2 * a + b) / 2 * √(1 + t ^ 2) * ((2 * a + b) / 2 * √(1 + t ^ 2)) = ((2 * a + b) / 2) ^ 2 * (√(1 + t ^ 2) * √(1 + t ^ 2)) := by ring
      _ = _ := by
        rw [h2, h3]
        simp only [nrm]
        push_cast
        field_simp
        ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨u, v, h⟩ := hc
    exact ⟨u, u - v, by linear_combination h⟩
  · have : (0 : ℤ) < a := by exact_mod_cast ha
    have hb : (0 : ℤ) ≤ b := by positivity
    simp only [nrm]
    nlinarith [mul_nonneg this.le hb]
  · rw [hN, Cert.vecAngle, ← ht, Real.cos_arctan]
    have h4 : √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) = 1 := mul_one_div_cancel h1.ne'
    push_cast
    linear_combination ((2 * a + b) / 2 : ℝ) * h4
  · rw [hN, Cert.vecAngle, ← ht, Real.sin_arctan]
    have h4 : √(1 + t ^ 2) * (t / √(1 + t ^ 2)) = t := mul_div_cancel₀ _ h1.ne'
    have h5 : (2 * a + b) * t = √3 * b := by
      rw [ht]
      field_simp
    push_cast
    linear_combination ((2 * a + b) / 2 : ℝ) * h4 + h5 / 2
def key (w : FWin) : ℕ × ℤ × ℤ × ℤ × ℤ :=
  (w.k, (w.A.length : ℤ) - w.ZA.length, (w.E.length : ℤ) + w.F.length - w.ZE.length - w.ZF.length, w.mu - w.lam, w.hi - w.lo)
def kOff (K : ℤ) (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1 * ((t.2.2.2.1 : ℝ) / K)
def kA (K N : ℤ) (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1 * ((t.2.2.2.2 : ℝ) / (4 * K) / N + 1) + ((t.2.1 : ℝ) - t.2.2.1)
def kB (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1
theorem off_eq (K : ℤ) (w : FWin) : w.off K = kOff K (key w) := by
  simp only [FWin.off, FWin.G, kOff, key]
  push_cast
  ring
theorem loss_eq {K N : ℤ} {l : ℝ} (hl : 0 < l) (hN : l ^ 2 = N) (w : FWin) : w.loss K l = kA K N (key w) * l + kB (key w) := by
  have h : ((w.hi : ℝ) - w.lo) / (4 * K) / l = ((w.hi : ℝ) - w.lo) / (4 * K) / N * l := by
    rw [← hN]
    field_simp
  simp only [FWin.loss, FWin.G, FWin.e0, kA, kB, key]
  rw [h]
  push_cast
  ring
theorem sum_loss {K N : ℤ} {l : ℝ} (hl : 0 < l) (hN : l ^ 2 = N) (W : List FWin) :
    (W.map (FWin.loss K l)).sum = ((W.map key).map (kA K N)).sum * l + ((W.map key).map kB).sum := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, ih, loss_eq hl hN]
    ring
theorem sum_off (K : ℤ) (W : List FWin) : (W.map (FWin.off K)).sum = ((W.map key).map (kOff K)).sum := by
  induction W with
  | nil => simp
  | cons w W ih => simp only [List.map_cons, List.sum_cons, ih, off_eq]
theorem famCost_of (hB : ListBound) {a b : ℕ} (hc : IsCoprime (a : ℤ) (b : ℤ)) (ha : 0 < a) {a' b' K L Xn Xd N : ℤ} (ha' : a' = a + b) (hb' : b' = -b)
    {W : List FWin} (hW : checkFam a' b' K L Xn Xd W = true) {T : List (ℕ × ℤ × ℤ × ℤ × ℤ)} (hT : W.map key = T) {n F C X : ℝ}
    (hN : nrm a' b' = N) (hn0 : 0 < n) (hn : (N : ℝ) ≤ n ^ 2) (hX : X ≤ (Xn : ℝ) / Xd)
    (hS0 : 0 ≤ (T.map (kOff K)).sum) (hS : (T.map (kOff K)).sum ≤ n / 2) (hF : 1.7320508076 * (1 / 4 - (T.map (kOff K)).sum / (2 * n)) ≤ F)
    (hA : 0 ≤ (T.map (kA K N)).sum) (hC : (T.map (kA K N)).sum * n + (T.map kB).sum ≤ C) (hC0 : 0 ≤ C) : Cert.FamCost a b F C X := by
  intro τ hG h0 h1
  have hD : Dir a' b' (Cert.vecAngle a b) := by
    rw [ha', hb']
    exact dir_vecAngle hc ha
  have hl := hD.len_pos
  have hsq : √(nrm a' b' : ℝ) ^ 2 = (N : ℝ) := by rw [Real.sq_sqrt (by exact_mod_cast hD.pos.le), hN]
  have hln : √(nrm a' b' : ℝ) ≤ n := by
    apply Real.sqrt_le_iff.2 ⟨hn0.le, ?_⟩
    rw [hN]
    exact hn
  have h3 : √3 ≤ 1.7320508076 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine family_bound hB hD hW ?_ ?_ hC0 hG (sub_ne_zero.1 (abs_pos.1 h0)) (h1.trans hX)
  · rw [sum_off, hT]
    generalize (T.map (kOff K)).sum = S at hS0 hS hF
    have e1 : √3 / 4 - √3 / 2 / √(nrm a' b' : ℝ) * S = √3 * (1 / 4 - S / (2 * √(nrm a' b' : ℝ))) := by
      field_simp
    have e2 : S / (2 * n) ≤ S / (2 * √(nrm a' b' : ℝ)) := by gcongr
    have e3 : 0 ≤ 1 / 4 - S / (2 * n) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    rw [e1]
    calc √3 * (1 / 4 - S / (2 * √(nrm a' b' : ℝ))) ≤ √3 * (1 / 4 - S / (2 * n)) := by gcongr
      _ ≤ 1.7320508076 * (1 / 4 - S / (2 * n)) := by gcongr
      _ ≤ F := hF
  · rw [sum_loss hl hsq, hT]
    have := mul_le_mul_of_nonneg_left hln hA
    linarith
end
end Fam
end E99Hoop
end

section -- E99Hoop.Exchange.FiniteWallLat
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
def cellAt (P : Set R2d) (x : R2d) : Set R2d := {z | z - x ∈ P}
namespace Tile
variable {θ : ℝ} {P : Set R2d}
theorem measurableSet_cellAt (h : Tile θ P) (x : R2d) : MeasurableSet (cellAt P x) := by
  have c : Measurable fun z : R2d => z - x := by fun_prop
  exact c h.meas
theorem volume_cellAt (h : Tile θ P) (x : R2d) : volume (cellAt P x) = ENNReal.ofReal (√3 / 2) := by
  rw [← h.vol]
  exact (measurePreserving_sub_right volume x).measure_preimage h.meas.nullMeasurableSet
theorem cellAt_null (h : Tile θ P) {o x y : R2d} (hx : x ∈ unitLattice θ o) (hy : y ∈ unitLattice θ o) (hne : x ≠ y) :
    volume (cellAt P x ∩ cellAt P y) = 0 := by
  have h1 : cellAt P x ∩ cellAt P y = (fun z => z - x) ⁻¹' (P ∩ {z | z - (y - x) ∈ P}) := by
    ext z
    simp only [cellAt, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, sub_sub_sub_cancel_right]
  have c : Measurable fun z : R2d => z - (y - x) := by fun_prop
  have m : MeasurableSet (P ∩ {z | z - (y - x) ∈ P}) := h.meas.inter (c h.meas)
  rw [h1, (measurePreserving_sub_right volume x).measure_preimage m.nullMeasurableSet]
  exact h.null _ (sub_mem_latVec hy hx) (sub_ne_zero.2 hne.symm)
theorem coord_le (h : Tile θ P) {x z : R2d} (hz : z ∈ cellAt P x) : |z 0 - x 0| ≤ 1 ∧ |z 1 - x 1| ≤ 1 := by
  obtain ⟨h1, h2⟩ := LatK.abs_coord_le (z - x)
  rw [PiLp.sub_apply] at h1 h2
  exact ⟨h1.trans (h.small _ hz), h2.trans (h.small _ hz)⟩
theorem integral_height (h : Tile θ P) (a : ℝ) : ∫ w in P, a * w 1 = 0 := by
  rw [← integral_indicator h.meas]
  have h1 := integral_neg_eq_self (P.indicator fun w : R2d => a * w 1) volume
  have h2 : (fun w : R2d => P.indicator (fun w : R2d => a * w 1) (-w)) = fun w => -(P.indicator (fun w : R2d => a * w 1) w) := by
    funext w
    by_cases hw : w ∈ P
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h.symm w hw), PiLp.neg_apply]
      ring
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem fun hw2 => hw (by simpa using h.symm _ hw2), neg_zero]
  rw [h2, integral_neg] at h1
  linarith
theorem integral_cellAt (x : R2d) (φ : ℝ → ℝ) : ∫ z in cellAt P x, φ (z 1) = ∫ w in P, φ (x 1 + w 1) := by
  have h1 := (measurePreserving_sub_right volume x).setIntegral_preimage_emb (Homeomorph.subRight x).measurableEmbedding (fun w : R2d => φ (x 1 + w 1)) P
  rw [← h1]
  change _ = ∫ z in cellAt P x, φ (x 1 + (z - x) 1)
  congr 1
  funext z
  rw [PiLp.sub_apply, add_sub_cancel]
theorem integrableOn_const' (h : Tile θ P) (c : ℝ) : IntegrableOn (fun _ : R2d => c) P := integrableOn_const h.volume_ne_top
theorem integrableOn_height (h : Tile θ P) (a : ℝ) : IntegrableOn (fun w : R2d => a * w 1) P := by
  have c1 : Continuous fun w : R2d => a * w 1 := by fun_prop
  refine Measure.integrableOn_of_bounded (M := |a|) h.volume_ne_top c1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem h.meas] with w hw
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((LatK.abs_coord_le w).2.trans (h.small w hw))
theorem integrableOn_ramp (h : Tile θ P) (T K y : ℝ) : IntegrableOn (fun w : R2d => ramp T K (-(y + w 1))) P := by
  have c1 : Continuous fun w : R2d => ramp T K (-(y + w 1)) := (continuous_ramp T K).comp (by fun_prop)
  refine Measure.integrableOn_of_bounded (M := 1) h.volume_ne_top c1.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
  exact ramp_le_one _ _ _
theorem mean_affine (h : Tile θ P) {T K : ℝ} (hK : 0 < K) {x : R2d} (h1 : 2 < |-x 1 - T|) (h2 : 2 < |-x 1 - (T + K)|) :
    √3 / 2 * ramp T K (-x 1) = ∫ z in cellAt P x, ramp T K (-z 1) := by
  obtain ⟨a, b, hab⟩ := ramp_affine hK h1 h2
  rw [integral_cellAt x fun y => ramp T K (-y)]
  have h3 : ∫ w in P, ramp T K (-(x 1 + w 1)) = ∫ w in P, (ramp T K (-x 1) + -a * w 1) := by
    refine setIntegral_congr_fun h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    change ramp T K (-(x 1 + w 1)) = ramp T K (-x 1) + -a * w 1
    rw [hab (-(x 1 + w 1)) (by
      rw [show -(x 1 + w 1) - -x 1 = -(w 1) by ring, abs_neg]
      linarith), hab (-x 1) (by simp)]
    ring
  rw [h3, integral_add (h.integrableOn_const' _) (h.integrableOn_height _), h.integral_height, setIntegral_const, h.real, smul_eq_mul, add_zero]
theorem mean_any (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : R2d) :
    √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, ramp T K (-z 1)) + √3 / 2 * (1 / K) := by
  rw [integral_cellAt x fun y => ramp T K (-y)]
  have h1 : ∫ _w in P, (ramp T K (-x 1) - 1 / K) ≤ ∫ w in P, ramp T K (-(x 1 + w 1)) := by
    refine setIntegral_mono_on (h.integrableOn_const' _) (h.integrableOn_ramp T K _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).2]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  linarith
end Tile
theorem half_sqrt3_le : √3 / 2 ≤ 1 := by
  have : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith
theorem integral_under_ramp {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : T + K ≤ D) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z : R2d, (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-D) 0).indicator (fun y => ramp T K (-y)) (z 1) = N * (T + K / 2) := by
  have c : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
  rw [integral_stretch _ (c.measurable.indicator measurableSet_Icc) s hN, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_neg (fun d => ramp T K d), neg_neg, neg_zero, integral_ramp hT hK hD]
theorem integrable_rect (x₀ x₁ y₀ y₁ : ℝ) : Integrable ((rect x₀ x₁ y₀ y₁).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_rect _ _ _ _)).2 (integrableOn_const (by
    rw [volume_rect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
theorem integral_rect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    ∫ z, (rect x₀ x₁ y₀ y₁).indicator (fun _ => (1 : ℝ)) z = (x₁ - x₀) * (y₁ - y₀) := by
  rw [integral_indicator (measurableSet_rect _ _ _ _), setIntegral_const, measureReal_def, volume_rect, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
open Classical in
theorem lattice_side {τ : ℝ} {o : R2d} {P : Set R2d} (hP : Tile τ P) {T K : ℝ} (hT : 2 ≤ T) (hK : 1 ≤ K) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) (A : Finset R2d)
    (hA : ∀ x ∈ A, x ∈ unitLattice τ o ∧ (s ≤ x 0 ∧ x 0 ≤ s + N) ∧ -(T + K) ≤ x 1 ∧ x 1 < -T) :
    volume.real (tileArea τ o P s N T) + √3 / 2 * ∑ x ∈ A, ramp T K (-x 1) ≤ N * (T + K / 2) + 15 * (N / K) + 6 * K + 20 := by
  have k0 : 0 < K := by linarith
  have h30 : 0 ≤ √3 / 2 := by positivity
  have h31 := half_sqrt3_le
  have hsep := sep_unitLattice τ o
  have hEfin := rect_finite hsep (s - 1) (s + N + 1) (-T) 1
  set E := hEfin.toFinset with hE
  have mE : ∀ x, x ∈ E ↔ x ∈ unitLattice τ o ∧ (s - 1 ≤ x 0 ∧ x 0 ≤ s + N + 1) ∧ -T ≤ x 1 ∧ x 1 ≤ 1 := fun x => by
    rw [hE, Set.Finite.mem_toFinset]
    rfl
  set A' := A.filter fun x => s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1 with hA'
  set D := T + K + 2 with hD
  set U : Set R2d := rect s (s + N) (-D) 0 ∩ ⋃ x ∈ E, cellAt P x with hU
  have hUm : MeasurableSet U := (measurableSet_rect _ _ _ _).inter (Finset.measurableSet_biUnion E fun x _ => hP.measurableSet_cellAt x)
  have hUfin : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
    rw [volume_rect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsub : tileArea τ o P s N T ⊆ U := by
    rintro z ⟨h1, h2, h3, x, hx, hzx, hx1⟩
    obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
    rw [abs_le] at d0 d1
    exact ⟨⟨⟨h1, h2⟩, by linarith, h3⟩, Set.mem_iUnion₂.2 ⟨x, (mE x).2 ⟨hx, ⟨by linarith, by linarith⟩, hx1, by linarith⟩, hzx⟩⟩
  have hV : volume.real (tileArea τ o P s N T) ≤ volume.real U := measureReal_mono hsub hUfin
  set G : R2d → ℝ := fun z => ramp T K (-z 1) with hG
  have hGc : Continuous G := (continuous_ramp T K).comp (by fun_prop)
  have hG0 : ∀ z, 0 ≤ G z := fun z => ramp_nonneg _ _ _
  set R := rect s (s + N) (-(T + 1)) (-T) with hR
  set H : R2d → ℝ := fun z => (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-D) 0).indicator (fun y => ramp T K (-y)) (z 1) with hH
  have hcell : ∀ x, IntegrableOn G (cellAt P x) := fun x => by
    refine Measure.integrableOn_of_bounded (M := 1) (by rw [hP.volume_cellAt]; exact ENNReal.ofReal_ne_top) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact ramp_le_one _ _ _
  have hUi : Integrable (U.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hUm).2 (integrableOn_const hUfin)
  have hCi : ∀ x, Integrable ((cellAt P x).indicator G) := fun x => (integrable_indicator_iff (hP.measurableSet_cellAt x)).2 (hcell x)
  have hHm : Measurable H := by
    have c0 : Measurable fun z : R2d => z 0 := by fun_prop
    have c1 : Measurable fun z : R2d => z 1 := by fun_prop
    have c : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
    exact ((measurable_const.indicator measurableSet_Ico).comp c0).mul ((c.measurable.indicator measurableSet_Icc).comp c1)
  have hHi : Integrable H := by
    refine (integrable_rect s (s + N) (-D) 0).mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    by_cases h0 : z 0 ∈ Set.Ico s (s + N)
    · by_cases h1 : z 1 ∈ Set.Icc (-D) 0
      · rw [Set.indicator_of_mem (show z ∈ rect s (s + N) (-D) 0 from ⟨⟨h0.1, h0.2.le⟩, h1⟩)]
        simp only [hH, Set.indicator_of_mem h0, Set.indicator_of_mem h1, one_mul]
        rw [abs_of_nonneg (ramp_nonneg _ _ _)]
        exact ramp_le_one _ _ _
      · simp only [hH, Set.indicator_of_notMem h1, mul_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [hH, Set.indicator_of_notMem h0, zero_mul, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hB : ∀ x ∈ E ∪ A', x ∈ unitLattice τ o := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ((mE x).1 hx).1
    · exact (hA x (Finset.mem_filter.1 hx).1).1
  have hone : ∀ᵐ z : R2d, ∀ x ∈ E ∪ A', ∀ y ∈ E ∪ A', x ≠ y → ¬(z ∈ cellAt P x ∧ z ∈ cellAt P y) := by
    refine (Filter.eventually_all_finset _).2 fun x hx => (Filter.eventually_all_finset _).2 fun y hy => ?_
    by_cases hne : x = y
    · exact Filter.Eventually.of_forall fun z h => absurd hne h
    · have h1 := hP.cellAt_null (hB x hx) (hB y hy) hne
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz _ hz2
      exact hz hz2
  have hline : ∀ᵐ z : R2d, z ∉ rect (s + N) (s + N) (-D) 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [volume_rect, sub_self, ENNReal.ofReal_zero, zero_mul]
  have key : ∀ᵐ z : R2d, U.indicator (fun _ => (1 : ℝ)) z + ∑ x ∈ A', (cellAt P x).indicator G z ≤ H z + 1 / K * R.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [hone, hline] with z h1 h2
    have r0 : 0 ≤ 1 / K * R.indicator (fun _ => (1 : ℝ)) z := mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hval : z ∈ rect s (s + N) (-D) 0 → H z = G z := fun hz => by
      have h3 : z 0 ≠ s + N := fun h3 => h2 ⟨⟨h3.ge, h3.le⟩, hz.2⟩
      simp only [hH]
      rw [Set.indicator_of_mem (show z 0 ∈ Set.Ico s (s + N) from ⟨hz.1.1, lt_of_le_of_ne hz.1.2 h3⟩), Set.indicator_of_mem (show z 1 ∈ Set.Icc (-D) 0 from hz.2), one_mul]
    have inR : ∀ x ∈ A', z ∈ cellAt P x → z ∈ rect s (s + N) (-D) 0 := fun x hx hz => by
      obtain ⟨hx, h3, h4⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, -, h5, h6⟩ := hA x hx
      obtain ⟨d0, d1⟩ := hP.coord_le hz
      rw [abs_le] at d0 d1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hH0 : 0 ≤ H z := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _)
    by_cases hzU : z ∈ U
    · obtain ⟨hzr, hz⟩ := hzU
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 hz
      have hz0 : ∑ x ∈ A', (cellAt P x).indicator G z = 0 := by
        refine Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (fun hzx => ?_) _
        have hne : x ≠ y := fun h => by
          have h3 := (hA x (Finset.mem_filter.1 hx).1).2.2.2
          have h4 := ((mE y).1 hy).2.2.1
          rw [h] at h3
          linarith
        exact h1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hne ⟨hzx, hzy⟩
      rw [hz0, add_zero, Set.indicator_of_mem (show z ∈ U from ⟨hzr, hz⟩), hval hzr]
      have h4 := ((mE y).1 hy).2.2.1
      have d1 := abs_le.1 (hP.coord_le hzy).2
      rcases le_or_gt (-z 1) T with h5 | h5
      · have h6 : G z = 1 := ramp_eq_one k0 h5
        linarith
      · rw [Set.indicator_of_mem (show z ∈ R from ⟨hzr.1, by linarith, by linarith⟩), mul_one]
        have h6 := (abs_le.1 (abs_ramp_sub_le (T := T) k0 T (-z 1))).2
        rw [ramp_eq_one k0 le_rfl, abs_of_nonpos (by linarith)] at h6
        have h7 : 1 / K * -(T - -z 1) ≤ 1 / K := mul_le_of_le_one_right (by positivity) (by linarith)
        change 1 ≤ ramp T K (-z 1) + 1 / K
        linarith
    · rw [Set.indicator_of_notMem hzU, zero_add]
      by_cases hex : ∃ x ∈ A', z ∈ cellAt P x
      · obtain ⟨x, hx, hzx⟩ := hex
        rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => Set.indicator_of_notMem (fun hzy =>
          h1 y (Finset.mem_union_right _ hy) x (Finset.mem_union_right _ hx) hne ⟨hzy, hzx⟩) _, Set.indicator_of_mem hzx, hval (inR x hx hzx)]
        linarith
      · push Not at hex
        rw [Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (hex x hx) _]
        linarith
  have hint := integral_mono_ae (hUi.add (integrable_finsetSum A' fun x _ => hCi x)) (hHi.add ((integrable_rect s (s + N) (-(T + 1)) (-T)).const_mul (1 / K))) key
  have e1 : ∫ z, (U.indicator (fun _ => (1 : ℝ)) + fun z => ∑ x ∈ A', (cellAt P x).indicator G z) z = volume.real U + ∑ x ∈ A', ∫ z in cellAt P x, G z := by
    refine (integral_add hUi (integrable_finsetSum A' fun x _ => hCi x)).trans ?_
    rw [integral_finsetSum _ fun x _ => hCi x, integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_indicator (hP.measurableSet_cellAt x)
  have e2 : ∫ z, (H + fun z => 1 / K * (rect s (s + N) (-(T + 1)) (-T)).indicator (fun _ => (1 : ℝ)) z) z = N * (T + K / 2) + N / K := by
    refine (integral_add hHi ((integrable_rect s (s + N) (-(T + 1)) (-T)).const_mul (1 / K))).trans ?_
    rw [integral_const_mul, integral_rect (by linarith) (by linarith), integral_under_ramp (by linarith) k0 (by linarith) s hN]
    ring
  have main : volume.real U + ∑ x ∈ A', ∫ z in cellAt P x, G z ≤ N * (T + K / 2) + N / K := by
    rw [← e1, ← e2]
    exact hint
  have near : ∀ k : ℝ, ((A'.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine card_rect_le (x₀ := s) (y₀ := -k - 2) (hsep.mono fun x hx => ?_) hN (by norm_num) fun x hx => ?_
    · exact (hA x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
    · obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, h1, -⟩ := hA x (Finset.mem_filter.1 hx).1
      rw [abs_le] at hk
      exact ⟨h1, by linarith [hk.2], by linarith [hk.1]⟩
  set j : ℝ → R2d → ℝ := fun k x => if |-x 1 - k| ≤ 2 then 1 else 0 with hj
  have hjs : ∀ k, ∑ x ∈ A', j k x ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine le_trans (le_of_eq ?_) (near k)
    rw [hj, Finset.sum_boole]
  have term : ∀ x ∈ A', √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, G z) + (j T x + j (T + K) x) * (1 / K) := by
    intro x _
    have p0 : 0 ≤ 1 / K := by positivity
    have any := hP.mean_any (T := T) k0 x
    have any' : √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, G z) + 1 / K := by
      have := mul_le_of_le_one_left p0 h31
      linarith
    by_cases c1 : |-x 1 - T| ≤ 2
    · have c2 : 0 ≤ j (T + K) x := by
        simp only [hj]
        split_ifs <;> norm_num
      have c3 : j T x = 1 := if_pos c1
      rw [c3]
      nlinarith
    · by_cases c2 : |-x 1 - (T + K)| ≤ 2
      · have c3 : j T x = 0 := if_neg c1
        have c4 : j (T + K) x = 1 := if_pos c2
        rw [c3, c4]
        linarith
      · have c3 : j T x = 0 := if_neg c1
        have c4 : j (T + K) x = 0 := if_neg c2
        rw [c3, c4, hP.mean_affine k0 (not_le.1 c1) (not_le.1 c2)]
        linarith
  have hsum : √3 / 2 * ∑ x ∈ A', ramp T K (-x 1) ≤ ∑ x ∈ A', (∫ z in cellAt P x, G z) + 14 * (N / K) + 14 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum term).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    have h1 := hjs T
    have h2 := hjs (T + K)
    have h3 : (∑ x ∈ A', j T x + ∑ x ∈ A', j (T + K) x) * (1 / K) ≤ (14 * N + 14) * (1 / K) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : (14 * N + 14) * (1 / K) = 14 * (N / K) + 14 * (1 / K) := by ring
    have h5 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    linarith
  have ends : ∀ (x₀ : ℝ) (B : Finset R2d), B ⊆ A → (∀ x ∈ B, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (B.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (K + 1)) := fun x₀ B hB h => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(T + K)) (hsep.mono fun x hx => (hA x (hB hx)).1) (by norm_num) k0.le fun x hx => ?_
    obtain ⟨-, -, h1, h2⟩ := hA x (hB hx)
    exact ⟨h x hx, h1, by linarith⟩
  have hrest : ∑ x ∈ A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)), ramp T K (-x 1) ≤ 16 / 3 * (K + 1) := by
    set B₁ := A.filter fun x => x 0 < s + 1 with hB₁
    set B₂ := A.filter fun x => s + N - 1 < x 0 with hB₂
    have h1 := ends s B₁ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hA x hx).2.1.1, h2.le⟩
    have h2 := ends (s + N - 1) B₂ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2.le, by linarith [(hA x hx).2.1.2]⟩
    have h3 : A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)) ⊆ B₁ ∪ B₂ := by
      intro x hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      by_cases h5 : x 0 < s + 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h5⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, ?_⟩)
        by_contra h6
        exact h4 ⟨not_lt.1 h5, not_lt.1 h6⟩
    have h4 : ((A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1))).card : ℝ) ≤ B₁.card + B₂.card := by
      exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ramp_le_one _ _ _).trans ?_
    rw [nsmul_eq_mul, mul_one]
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun x => s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1) fun x => ramp T K (-x 1)
  have hr0 : 0 ≤ ∑ x ∈ A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)), ramp T K (-x 1) := Finset.sum_nonneg fun _ _ => ramp_nonneg _ _ _
  have hr1 := mul_le_mul h31 hrest hr0 zero_le_one
  rw [← hsplit, mul_add]
  linarith
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.Bare
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def bare (τ : ℝ) : Set R2d := {p ∈ unitLattice τ 0 | p 1 ≤ 0}
theorem isWall_bare (τ : ℝ) : IsWallBelow (unitLattice τ 0) (bare τ) 0 :=
  ⟨(sep_unitLattice τ 0).mono fun _ hp => hp.1, fun _ hp => hp.2, fun _ hp => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩⟩
theorem stretchCost_add {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s : ℝ) {N N' : ℝ} (hN : 0 ≤ N) (hN' : 0 ≤ N') :
    stretchCost X T K s N + stretchCost X T K (s + N) N' = stretchCost X T K s (N + N') := by
  have hu : strip X s (N + N') (T + K) = strip X s N (T + K) ∪ strip X (s + N) N' (T + K) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_ge (p 0) (s + N) with h | h
      · exact Or.inl ⟨h1, h2, h, h4⟩
      · exact Or.inr ⟨h1, h, by linarith, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, by linarith, h4⟩
      · exact ⟨h1, by linarith, by linarith, h4⟩
  have hd : Disjoint (strip X s N (T + K)) (strip X (s + N) N' (T + K)) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h1, -⟩ ⟨-, h2, -⟩
    linarith
  unfold stretchCost
  rw [hu, finsum_mem_union hd (strip_finite hs hy _ _ _) (strip_finite hs hy _ _ _)]
  ring
theorem integral_ramp_abs {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) : ∫ y, ramp T K |y| = 2 * T + K := by
  have hc : Continuous fun y : ℝ => ramp T K |y| := (continuous_ramp T K).comp continuous_abs
  have hD : 0 ≤ T + K := by linarith
  have hsupp : Function.support (fun y : ℝ => ramp T K |y|) ⊆ Set.Ioc (-(T + K)) (T + K) := by
    intro y hy
    have h : |y| < T + K := by
      by_contra h
      exact hy (ramp_eq_zero hK (not_lt.1 h))
    exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
  have h1 : ∫ y in (0 : ℝ)..(T + K), ramp T K |y| = T + K / 2 := by
    rw [← integral_ramp hT hK le_rfl]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hD] at hy
    rw [abs_of_nonneg hy.1]
  have h2 : ∫ y in (-(T + K))..0, ramp T K |y| = T + K / 2 := by
    have h3 := intervalIntegral.integral_comp_neg (a := -(T + K)) (b := 0) fun y => ramp T K |y|
    rw [neg_neg, neg_zero, h1] at h3
    simpa only [abs_neg] using h3
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), h1, h2]
  ring
theorem ramp_abs_affine {T K y : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (h1 : 2 < |y - T|) (h2 : 2 < |y - -T|) (h3 : 2 < |y - (T + K)|) (h4 : 2 < |y - -(T + K)|) :
    ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → ramp T K |z| = a * z + b := by
  rcases le_or_gt 2 y with hy | hy
  · obtain ⟨a, b, h⟩ := ramp_affine hK h1 h3
    refine ⟨a, b, fun z hz => ?_⟩
    rw [abs_of_nonneg (by linarith [(abs_le.1 hz).1]), h z hz]
  rcases le_or_gt y (-2) with hy' | hy'
  · have q : ∀ t : ℝ, 2 < |y - -t| → 2 < |-y - t| := fun t ht => by
      rw [← abs_neg]
      convert ht using 2
      ring
    obtain ⟨a, b, h⟩ := ramp_affine hK (q _ h2) (q _ h4)
    refine ⟨-a, b, fun z hz => ?_⟩
    have hz' : |-z - -y| ≤ 2 := by
      rw [← abs_neg]
      convert hz using 2
      ring
    rw [abs_of_nonpos (by linarith [(abs_le.1 hz).2]), h _ hz']
    ring
  · refine ⟨0, 1, fun z hz => ?_⟩
    have hz' := abs_le.1 hz
    have e1 : y - T < -2 := by
      rcases lt_abs.1 h1 with h | h <;> linarith
    have e2 : 2 < y - -T := by
      rcases lt_abs.1 h2 with h | h <;> linarith
    rw [ramp_eq_one hK (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
theorem half_sum_ge (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) (Z₀ : Finset R2d)
    (hZ : ∀ p ∈ Z₀, p ∈ unitLattice τ 0 ∧ -N ≤ p 0 ∧ p 0 < N ∧ p 1 = 0) :
    N * (2 * T + K) + √3 / 4 * Z₀.card - 24 * (N / K + T + K + 1) ≤ √3 / 2 * ∑ᶠ p ∈ strip (bare τ) (-N) (2 * N) (T + K), ramp T K (-p 1) := by
  classical
  have k0 : 0 < K := by linarith
  set D := T + K with hD
  have hD0 : 0 < D := by linarith
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set F : R2d → ℝ := fun p => ramp T K |p 1| with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => ramp_nonneg _ _ _
  have hF1 : ∀ p, F p ≤ 1 := fun p => ramp_le_one _ _ _
  have hsep := sep_unitLattice τ 0
  have hfin : {p | p ∈ unitLattice τ 0 ∧ (-N ≤ p 0 ∧ p 0 < N) ∧ -D ≤ p 1 ∧ p 1 ≤ D}.Finite := by
    refine (rect_finite hsep (-N) N (-D) D).subset ?_
    rintro p ⟨hp, ⟨h4, h5⟩, h6⟩
    exact ⟨hp, ⟨h4, h5.le⟩, h6⟩
  set S := hfin.toFinset with hSdef
  have hS : ∀ p, p ∈ S ↔ p ∈ unitLattice τ 0 ∧ (-N ≤ p 0 ∧ p 0 < N) ∧ -D ≤ p 1 ∧ p 1 ≤ D := fun p => by
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  have hall : ∑ᶠ p ∈ latStretch τ 0 (-N) (2 * N), ramp T K |p 1| = ∑ p ∈ S, F p := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support]
    refine and_congr_left fun hp => ?_
    have h : |p 1| < T + K := by
      by_contra h
      exact hp (ramp_eq_zero k0 (not_lt.1 h))
    have h' := abs_lt.1 h
    rw [hS]
    exact ⟨fun h4 => ⟨h4.1, ⟨h4.2.1, by linarith [h4.2.2]⟩, h'.1.le, h'.2.le⟩, fun h4 => ⟨h4.1, h4.2.1.1, by linarith [h4.2.1.2]⟩⟩
  have hlow : ∑ᶠ p ∈ strip (bare τ) (-N) (2 * N) (T + K), ramp T K (-p 1) = ∑ p ∈ S.filter (fun p => p 1 ≤ 0), F p := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (strip_finite (isWall_bare τ).1 (isWall_bare τ).2.1 (-N) (2 * N) (T + K))]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      rw [Set.Finite.mem_toFinset, Finset.mem_filter, hS]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6, h7, h8⟩
        exact ⟨⟨h4, ⟨h6, by linarith⟩, h8, by linarith⟩, h5⟩
      · rintro ⟨⟨h4, ⟨h6, h7⟩, h8, -⟩, h5⟩
        exact ⟨⟨h4, h5⟩, h6, by linarith, h8⟩
    · rw [hF]
      change ramp T K (-p 1) = ramp T K |p 1|
      rw [abs_of_nonpos (Finset.mem_filter.1 hp).2]
  set H := ∑ p ∈ S.filter (fun p => p 1 ≤ 0), F p with hH
  have hneg : ∑ p ∈ S.filter (fun p => p 1 < 0), F p + Z₀.card ≤ H := by
    have hdis : Disjoint (S.filter fun p => p 1 < 0) Z₀ := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have h4 := (Finset.mem_filter.1 hp).2
      rw [(hZ p hp').2.2.2] at h4
      exact lt_irrefl _ h4
    have h5 : (Z₀.card : ℝ) = ∑ p ∈ Z₀, F p := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
      · simp
      · change ramp T K |p 1| = 1
        rw [(hZ p hp).2.2.2, abs_zero, ramp_eq_one k0 hT]
    rw [h5, ← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hF0 p
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.le⟩
    · obtain ⟨h4, h6, h7, h8⟩ := hZ p hp
      exact Finset.mem_filter.2 ⟨(hS p).2 ⟨h4, ⟨h6, h7⟩, by linarith, by linarith⟩, h8.le⟩
  have hEfin := rect_finite hsep N N (-D) 0
  set E := hEfin.toFinset with hE
  have hEcard : (E.card : ℝ) ≤ 4 / 3 * (D + 1) := by
    have h4 := card_rect_le (S := E) (x₀ := N) (y₀ := -D) (a := 0) (b := D) (hsep.mono fun p hp => ((hEfin.mem_toFinset).1 hp).1) le_rfl hD0.le fun p hp => by
      have := ((hEfin.mem_toFinset).1 hp).2
      rwa [add_zero, neg_add_cancel]
    linarith
  have hpos : ∑ p ∈ S.filter (fun p => ¬p 1 ≤ 0), F p ≤ ∑ p ∈ S.filter (fun p => p 1 < 0), F p + E.card := by
    have h4 : ∑ p ∈ S.filter (fun p => ¬p 1 ≤ 0), F p = ∑ p ∈ (S.filter fun p => ¬p 1 ≤ 0).image fun p => -p, F p := by
      rw [Finset.sum_image fun p _ q _ h => neg_injective h]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ramp T K |p 1| = ramp T K |(-p) 1|
      rw [PiLp.neg_apply, abs_neg]
    have h5 : ((S.filter fun p => ¬p 1 ≤ 0).image fun p => -p) ⊆ (S.filter fun p => p 1 < 0) ∪ E := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
      obtain ⟨h6, ⟨h7, h8⟩, h9, h10⟩ := (hS p).1 hp
      have h11 : -p ∈ unitLattice τ 0 := by
        rw [mem_unitLattice_iff_sub, sub_zero] at h6 ⊢
        exact neg_mem h6
      rw [not_le] at hp1
      have e0 : (-p) 0 = -(p 0) := PiLp.neg_apply _ _ _
      have e1 : (-p) 1 = -(p 1) := PiLp.neg_apply _ _ _
      rcases eq_or_lt_of_le h7 with h | h
      · refine Finset.mem_union_right _ ((hEfin.mem_toFinset).2 ⟨h11, ⟨?_, ?_⟩, ?_, ?_⟩) <;> simp only [e0, e1] <;> linarith
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(hS _).2 ⟨h11, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩) <;> simp only [e0, e1] <;> linarith
    rw [h4]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h5 fun p _ _ => hF0 p).trans ?_
    have h6 := Finset.sum_union_inter (s₁ := S.filter fun p => p 1 < 0) (s₂ := E) (f := F)
    have h7 : 0 ≤ ∑ p ∈ (S.filter fun p => p 1 < 0) ∩ E, F p := Finset.sum_nonneg fun p _ => hF0 p
    have h8 : ∑ p ∈ E, F p ≤ E.card := by
      refine (Finset.sum_le_sum fun p _ => hF1 p).trans ?_
      simp
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p 1 ≤ 0) F
  set kinks : Finset ℝ := {T, -T, T + K, -(T + K)} with hkinks
  have hcard : (kinks.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have main := latSum_explicit τ 0 (fun y => ramp T K |y|) (1 / K) (-D) D kinks (-N) (2 * N) (by positivity) (by linarith) (by linarith)
    (fun y z => (abs_ramp_sub_le k0 _ _).trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity)))
    (fun y => by
      rw [abs_of_nonneg (ramp_nonneg _ _ _)]
      exact ramp_le_one _ _ _)
    (fun y hy => by
      refine ramp_eq_zero k0 ?_
      by_contra hc
      have := abs_lt.1 (not_le.1 hc)
      exact hy ⟨this.1.le, this.2.le⟩)
    (fun y hy => ramp_abs_affine hT k0 (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])))
  rw [integral_ramp_abs hT k0, hall] at main
  have h4 := (abs_le.1 main).1
  have h5 : 1 / K * kinks.card * (2 * N + 1) ≤ 8 * (N / K) + 4 := by
    have h6 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    calc 1 / K * kinks.card * (2 * N + 1) ≤ 1 / K * 4 * (2 * N + 1) := by gcongr
      _ = 8 * (N / K) + 4 * (1 / K) := by ring
      _ ≤ _ := by linarith
  have h6 : ∑ p ∈ S, F p ≤ 2 * H - Z₀.card + 4 / 3 * (D + 1) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ √3 / 2)
  have h8 : √3 * (D + 1) ≤ 9 / 5 * (D + 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h9 : 0 ≤ N / K := by positivity
  rw [hlow]
  have h10 : √3 / 2 * (2 * H - Z₀.card + 4 / 3 * (D + 1)) = 2 * (√3 / 2 * H) - 2 * (√3 / 4 * Z₀.card) + 2 / 3 * (√3 * (D + 1)) := by ring
  rw [h10] at h7
  linarith
theorem bare_double (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) :
    stretchCost (bare τ) T K (-N) (2 * N) ≤ √3 / 4 * (2 * N) + 24 * (N / K + T + K + 1) := by
  have h := half_sum_ge τ hT hK hN ∅ (by simp)
  rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h
  unfold stretchCost
  linarith
theorem exists_half {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K : ℝ) {N a : ℝ} (hN : 0 ≤ N) (h : stretchCost X T K (-N) (2 * N) ≤ 2 * a) :
    ∃ s : ℝ, (s = 0 ∨ s = -N) ∧ stretchCost X T K s N ≤ a := by
  have h1 := stretchCost_add hs hy T K (-N) hN hN
  rw [neg_add_cancel, ← two_mul] at h1
  by_cases h2 : stretchCost X T K 0 N ≤ a
  · exact ⟨0, Or.inl rfl, h2⟩
  · exact ⟨-N, Or.inr rfl, by linarith⟩
theorem bare_finite (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) :
    ∃ s : ℝ, (s = 0 ∨ s = -N) ∧ stretchCost (bare τ) T K s N ≤ √3 / 4 * N + 12 * (N / K + T + K + 1) := by
  refine exists_half (isWall_bare τ).1 (isWall_bare τ).2.1 T K hN ((bare_double τ hT hK hN).trans (le_of_eq ?_))
  ring
theorem costLE_of_finite {τ : ℝ} {o : R2d} {X : Set R2d} {T₀ T₁ c C : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀) (hT : T₀ ≤ T₁) (hC : 0 ≤ C)
    (h : ∀ K : ℝ, 1 ≤ K → ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K s N ≤ c * N + C * (N / K + K + 1)) : CostLE (unitLattice τ o) X c := by
  refine costLE_of_forall hX h0 fun ε hε => ?_
  set K := max 1 ((2 * C + 1) / ε) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have k0 : 0 < K := by linarith
  have hKC : (2 * C + 1) / ε ≤ K := le_max_right _ _
  refine ⟨T₁, K, hT, hK1, (div_le_div_of_nonneg_right (by linarith) hε.le).trans hKC, fun M => ?_⟩
  obtain ⟨s, N, hN, hcost⟩ := h K hK1 (max M (max 0 (2 * C * (K + 1) / ε)))
  have hN0 : 0 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 2 * C * (K + 1) / ε ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨s, N, (le_max_left _ _).trans hN, hcost.trans ?_⟩
  rw [div_le_iff₀ hε] at hN1 hKC
  have h1 : C * (N / K) ≤ ε / 2 * N := by
    rw [mul_div_assoc', div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_right (show 2 * C ≤ K * ε by linarith) hN0
    linarith
  linarith
theorem sqrt3_div_four_costLE (τ : ℝ) : CostLE (unitLattice τ 0) (bare τ) (√3 / 4) :=
  costLE_of_finite (T₁ := 0) (C := 12) (isWall_bare τ) le_rfl le_rfl (by norm_num) fun K hK M => by
    obtain ⟨s, -, h⟩ := bare_finite τ le_rfl hK (le_max_right M 0)
    refine ⟨s, max M 0, le_max_left _ _, h.trans (le_of_eq ?_)⟩
    ring
theorem sqrt3_div_four_mem (τ : ℝ) : √3 / 4 ∈ wallCosts τ := ⟨0, bare τ, sqrt3_div_four_costLE τ⟩
theorem w_le_sqrt3_div_four (h : WallPacking) (τ : ℝ) : w τ ≤ √3 / 4 := w_le_of_mem h (sqrt3_div_four_mem τ)
end
end E99Hoop
end

section -- E99Hoop.Slim.S08.Low
open Real MeasureTheory
namespace E99Hoop.Slim.S08
open Nat (add sub mul div pow ble)
noncomputable section
def Sound : Prop := ∀ (c : Cell) (V : ℕ), cellOK c = true → V * (c.M / 2) ≤ val0 c.W → V * (c.M / 2) ≤ val1 c.W → Cert.CellCost K R c.r0 c.r1 V
def val (c : Cell) : ℕ := div (sub (val0 c.W) (sub (val0 c.W) (val1 c.W))) (div c.M 2)
def lowOK (p q : ℕ) (c : Cell) : Bool :=
  cellOK c && ble (mul (pow (mul p 2097152) 2) (add (pow R 2) (mul 3 (pow c.r1 2)))) (pow (mul (mul R q) (val c)) 2)
def run (p q b : ℕ) (C : List Cell) : ℕ → Bool :=
  @List.rec Cell (fun _ => ℕ → Bool) (fun a => ble b a) (fun c _ ih a => ble c.r0 a && (lowOK p q c && ih c.r1)) C
def Low (p q a b : ℕ) : Prop := ∀ τ : ℝ, GoodTilt τ → 0 < τ → τ < π / 6 → (a : ℝ) / R ≤ tan τ / √3 → tan τ / √3 < (b : ℝ) / R → w τ ≤ √3 * (1 / 4 - p / q)
theorem Low.trans {p q a b c : ℕ} (h : Low p q a b) (h' : Low p q b c) : Low p q a c := fun τ g t0 t1 e0 e1 =>
  (lt_or_ge (tan τ / √3) ((b : ℝ) / R)).elim (h τ g t0 t1 e0) fun e => h' τ g t0 t1 e e1
theorem cost_le {p q V r : ℕ} {τ : ℝ} (hq : 0 < q) (t0 : 0 < τ) (t1 : τ < π / 6) (e : tan τ / √3 ≤ (r : ℝ) / R)
    (h : (p * 2097152) ^ 2 * (R ^ 2 + 3 * r ^ 2) ≤ (R * q * V) ^ 2) :
    √3 / 4 - √3 / 2 * cos τ * ((V : ℝ) / K) ≤ √3 * (1 / 4 - p / q) := by
  have c0 : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 < sin τ := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have hR : (R : ℝ) = 196608 := by norm_num [R]
  have h := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h
  rw [hR] at h
  rw [tan_eq_sin_div_cos, div_div, hR, div_le_div_iff₀ (by positivity) (by norm_num)] at e
  have e3 : (196608 : ℝ) ^ 2 ≤ cos τ ^ 2 * (196608 ^ 2 + 3 * r ^ 2) := by
    linear_combination mul_self_le_mul_self (by positivity) e + r ^ 2 * cos τ ^ 2 * mul_self_sqrt (zero_le_three (α := ℝ)) - 196608 ^ 2 * sin_sq_add_cos_sq τ
  have h : p * 2097152 ≤ cos τ * V * q := le_of_sq_le_sq (by
    nlinarith [mul_le_mul_of_nonneg_left e3 (sq_nonneg (p * 2097152 : ℝ)), mul_le_mul_of_nonneg_left h (sq_nonneg (cos τ))]) (by positivity)
  rw [show (K : ℝ) = 1048576 by norm_num [K]]
  linear_combination √3 * (div_le_div_iff₀ (by positivity) (by norm_num)).2 h
theorem low_of_run (hS : Sound) {p q a b : ℕ} {C : List Cell} (hq : 0 < q) (h : run p q b C a = true) : Low p q a b := by
  induction C generalizing a with
  | nil =>
    have h : b ≤ a := Nat.le_of_ble_eq_true h
    exact fun τ _ _ _ e0 e1 => (e0.not_gt (e1.trans_le (by gcongr))).elim
  | cons c t ih =>
    obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
    have h0 : c.r0 ≤ a := Nat.le_of_ble_eq_true h0
    have h3 : val c * (c.M / 2) ≤ val0 c.W - (val0 c.W - val1 c.W) := Nat.div_mul_le_self _ _
    refine Low.trans (b := c.r1) (fun τ g t0 t1 e0 e1 => ?_) (ih h)
    obtain ⟨x, hx, hle⟩ := hS c (val c) h1 (by omega) (by omega) τ g t0 t1 (le_trans (by gcongr) e0) e1.le
    exact (w_le_of_mem wallPacking hx).trans (hle.trans (cost_le hq t0 t1 e1.le (Nat.le_of_ble_eq_true h2)))
theorem ae_w_le_of_low {p q : ℕ} (h : Low p q 0 65536) : ∀ᵐ τ : ℝ, w τ ≤ √3 * (1 / 4 - p / q) := by
  have hp : 0 < π / 6 := by positivity
  have hL : ∀ (τ : ℝ) (k : ℤ), GoodTilt τ → 0 < τ + k * (π / 3) → τ + k * (π / 3) < π / 6 → w τ ≤ √3 * (1 / 4 - p / q) := fun τ k g t0 t1 => by
    rw [← w_add_int τ k]
    have h0 := tan_pos_of_pos_of_lt_pi_div_two t0 (by linarith)
    have h1 := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) t1
    rw [tan_pi_div_six] at h1
    refine h _ (by rwa [GoodTilt, latVec_add_int_mul]) t0 t1 (by rw [Nat.cast_zero, zero_div]; positivity) ?_
    rw [show ((65536 : ℕ) : ℝ) / R = 1 / √3 / √3 by rw [div_div, mul_self_sqrt zero_le_three]; norm_num [R]]
    exact div_lt_div_of_pos_right h1 (by positivity)
  have g : ∀ᵐ τ : ℝ, GoodTilt τ := by simpa using countable_not_goodTilt.ae_notMem volume
  filter_upwards [g, (quasiMeasurePreserving_neg volume).ae g, (Set.countable_range fun n : ℤ => (n : ℝ) * (π / 6)).ae_notMem volume] with τ g1 g2 g3
  have n0 := lt_of_le_of_ne ((le_div_iff₀ hp).1 (Int.floor_le (τ / (π / 6)))) fun e => g3 ⟨_, e⟩
  have n1 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (τ / (π / 6)))
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' ⌊τ / (π / 6)⌋ <;> rw [hk] at n0 n1 <;> push_cast at n0 n1
  · exact hL τ (-k) g1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [← w_neg]
    exact hL (-τ) (k + 1) g2 (by push_cast; linarith) (by push_cast; linarith)
end
end E99Hoop.Slim.S08
end
