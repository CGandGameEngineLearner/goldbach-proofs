import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part079
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part084
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part087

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

section -- E99Hoop.Lattice.Glue
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem ring_card {S : Finset R2d} (hS : Sep (S : Set R2d)) {c : R2d} {ρ R : ℝ} (hρ : 1 / 2 ≤ ρ) (hR : ρ ≤ R)
    (h : ∀ p ∈ S, ρ ≤ dist p c ∧ dist p c ≤ R) : (S.card : ℝ) ≤ 4 * (R + ρ) * (R - ρ + 1) := by
  have hdisj : Set.PairwiseDisjoint (S : Set R2d) (fun p => Metric.ball p (1 / 2)) := by
    intro p hp q hq hne
    refine Metric.ball_disjoint_ball ?_
    have := hS p hp q hq hne
    linarith
  have h1 : MeasureTheory.volume.real (⋃ p ∈ S, Metric.ball p (1 / 2)) = S.card * (π * (1 / 2) ^ 2) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun p _ => measurableSet_ball)]
    rw [Finset.sum_congr rfl (fun p _ => Dens.volume_real_ball p (by norm_num : (0 : ℝ) ≤ 1 / 2)), Finset.sum_const, nsmul_eq_mul]
  have hsub : (⋃ p ∈ S, Metric.ball p (1 / 2)) ⊆ Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp x hx => ?_
    obtain ⟨a1, a2⟩ := h p hp
    rw [Metric.mem_ball] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have := dist_triangle x p c
      linarith
    · rw [Metric.mem_ball, not_lt]
      have := dist_triangle_left p c x
      linarith
  have hfin : MeasureTheory.volume (Metric.closedBall c (R + 1 / 2)) ≠ ⊤ := MeasureTheory.measure_closedBall_lt_top.ne
  have hfin' : MeasureTheory.volume (Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt MeasureTheory.measure_closedBall_lt_top).ne
  have h2 : MeasureTheory.volume.real (Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2)) =
      π * (R + 1 / 2) ^ 2 - π * (ρ - 1 / 2) ^ 2 := by
    rw [MeasureTheory.measureReal_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) measurableSet_ball hfin,
      Dens.volume_real_closedBall _ (by linarith), Dens.volume_real_ball _ (by linarith)]
  have h3 := MeasureTheory.measureReal_mono hsub hfin'
  rw [h1, h2] at h3
  have hπ := Real.pi_pos
  have h4 : π * (S.card : ℝ) ≤ π * (4 * (R + ρ) * (R - ρ + 1)) := by nlinarith
  exact le_of_mul_le_mul_left h4 hπ
def LatRel (L L' : Set R2d) (c : R2d) (H s : ℝ) : Prop := ∀ p ∈ L, ∃ p' ∈ L', dist p p' ≤ s * (H + dist p c)
theorem LatRel.mono {L L' : Set R2d} {c : R2d} {H s t : ℝ} (h : LatRel L L' c H s) (hH : 0 ≤ H) (hst : s ≤ t) : LatRel L L' c H t := fun p hp => by
  obtain ⟨p', hp', hd⟩ := h p hp
  exact ⟨p', hp', hd.trans (mul_le_mul_of_nonneg_right hst (by positivity))⟩
theorem LatRel.refl (L : Set R2d) (c : R2d) (H : ℝ) : LatRel L L c H 0 := fun p hp => ⟨p, hp, by simp⟩
theorem LatRel.trans {L L' L'' : Set R2d} {c : R2d} {H s t : ℝ} (h : LatRel L L' c H s) (h' : LatRel L' L'' c H t) (ht : 0 ≤ t) :
    LatRel L L'' c H (s + t + t * s) := fun p hp => by
  obtain ⟨p', hp', hd⟩ := h p hp
  obtain ⟨p'', hp'', hd'⟩ := h' p' hp'
  refine ⟨p'', hp'', ?_⟩
  have h1 : dist p' c ≤ dist p c + s * (H + dist p c) := by
    have := dist_triangle_left p' c p
    linarith
  have h2 : t * (H + dist p' c) ≤ t * (H + (dist p c + s * (H + dist p c))) := by gcongr
  have h3 := dist_triangle p p' p''
  nlinarith
theorem rel_of_fits {Y : Set R2d} {z o o' c : R2d} {ρ σ θ θ' H D : ℝ} (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100) (hρH : ρ ≤ H) (hD : 0 ≤ D)
    (hz : dist z c ≤ D * H) (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    LatRel (unitLattice θ o) (unitLattice θ' o') c H (36 * σ / ρ * (1 + D)) := fun p hp => by
  obtain ⟨p', hp', hd⟩ := site_close hρ hσ hσ1 h h' p hp
  refine ⟨p', hp', hd.trans ?_⟩
  rw [mul_assoc]
  have hρ0 : 0 < ρ := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := dist_triangle_right p z c
  have h2 : 0 ≤ D * dist p c := by positivity
  nlinarith
theorem rel_chain {Y : Set R2d} {θ : ℕ → ℝ} {o : ℕ → R2d} {c₀ : R2d} {ρ σ H D : ℝ} {N : ℕ} (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (hρH : ρ ≤ H) (hD : 0 ≤ D) (hN : 2 * N * (36 * σ / ρ * (1 + D)) ≤ 1)
    (h : ∀ j < N, 0 < j → ∃ i < j, ∃ z, dist z c₀ ≤ D * H ∧ Fits (unitLattice (θ i) (o i)) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100) ∧
      Fits (unitLattice (θ j) (o j)) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∀ j < N, LatRel (unitLattice (θ 0) (o 0)) (unitLattice (θ j) (o j)) c₀ H (2 * N * (36 * σ / ρ * (1 + D))) ∧
      LatRel (unitLattice (θ j) (o j)) (unitLattice (θ 0) (o 0)) c₀ H (2 * N * (36 * σ / ρ * (1 + D))) := by
  have hρ0 : 0 < ρ := by linarith
  have hH0 : 0 ≤ H := by linarith
  set t := 36 * σ / ρ * (1 + D) with ht
  have ht0 : 0 ≤ t := by positivity
  have key : ∀ j < N, LatRel (unitLattice (θ 0) (o 0)) (unitLattice (θ j) (o j)) c₀ H (2 * j * t) ∧
      LatRel (unitLattice (θ j) (o j)) (unitLattice (θ 0) (o 0)) c₀ H (2 * j * t) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Nat.cast_zero, mul_zero, zero_mul]
        exact ⟨LatRel.refl _ _ _, LatRel.refl _ _ _⟩
      · obtain ⟨i, hi, z, hz, f1, f2⟩ := h j hj hj0
        obtain ⟨r1, r2⟩ := ih i hi (hi.trans hj)
        have s1 := rel_of_fits hρ hσ hσ1 hρH hD hz f1 f2
        have s2 := rel_of_fits hρ hσ hσ1 hρH hD hz f2 f1
        rw [← ht] at s1 s2
        have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
        have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have h3 : 2 * (i : ℝ) * t ≤ 1 := by
          refine le_trans ?_ hN
          gcongr
          linarith
        have h4 : 2 * (i : ℝ) * t + t + t * (2 * i * t) ≤ 2 * j * t := by nlinarith
        refine ⟨(r1.trans s1 ht0).mono hH0 h4, (s2.trans r2 (by positivity)).mono hH0 ?_⟩
        linarith
  intro j hj
  obtain ⟨r1, r2⟩ := key j hj
  have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  have h3 : 2 * (j : ℝ) * t ≤ 2 * N * t := by gcongr
  exact ⟨r1.mono hH0 h3, r2.mono hH0 h3⟩
theorem glue_fits {ι : Type*} {Y L₀ : Set R2d} (hL₀ : Sep L₀) (P : Finset ι) (c : ι → R2d) (r : ι → ℝ) (L : ι → Set R2d)
    {c₀ : R2d} {H D s σ σ' m : ℝ} (hH : 1 ≤ H) (hσ : σ ≤ 1 / 4) (hσ' : σ' ≤ σ / 2) (hs0 : 0 ≤ s)
    (hs : s * (H * (D + 3)) ≤ σ / 2) (hr : ∀ q ∈ P, 2 ≤ r q ∧ r q ≤ H) (hc : ∀ q ∈ P, dist (c q) c₀ ≤ D * H)
    (hfit : ∀ q ∈ P, Fits (L q) Y (Metric.closedBall (c q) (r q)) σ' m)
    (hrel : ∀ q ∈ P, LatRel L₀ (L q) c₀ H s ∧ LatRel (L q) L₀ c₀ H s) :
    Fits L₀ Y (⋃ q ∈ P, Metric.closedBall (c q) (r q)) σ (P.card * (m + 16 * H)) := by
  classical
  have hfit' : ∀ q ∈ P, ∃ B B' : Finset R2d, (B.card : ℝ) ≤ m ∧ (B'.card : ℝ) ≤ m ∧
    (∀ y ∈ Y ∩ Metric.closedBall (c q) (r q), y ∉ B → ∃ x ∈ L q, dist y x ≤ σ') ∧
    (∀ x ∈ L q ∩ Metric.closedBall (c q) (r q), x ∉ B' → ∃ y ∈ Y, dist x y ≤ σ') := hfit
  choose! B B' hB hB' h3 h4 using hfit'
  have hf : ∀ q ∈ P, ∀ p ∈ L₀, ∃ p' ∈ L q, dist p p' ≤ s * (H + dist p c₀) := fun q hq => (hrel q hq).1
  choose! f hfL hfd using hf
  have hbd : ∀ q ∈ P, ∀ x : R2d, dist x (c q) ≤ r q + 1 → s * (H + dist x c₀) ≤ σ / 2 := by
    intro q hq x hx
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs0) hs
    have h5 := dist_triangle x (c q) c₀
    have h6 := hc q hq
    have h7 := (hr q hq).2
    nlinarith
  set S : ι → Finset R2d := fun q => (hL₀.finite_inter (U := Metric.closedBall (c q) (r q)) Metric.isBounded_closedBall).toFinset with hS
  have hmS : ∀ q x, x ∈ S q ↔ x ∈ L₀ ∧ dist x (c q) ≤ r q := by
    intro q x
    rw [hS, Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall]
  set A : ι → Finset R2d := fun q => (S q).filter (fun x => r q - 1 ≤ dist x (c q)) ∪ (S q).filter (fun x => f q x ∈ B' q) with hA
  have hAc : ∀ q ∈ P, ((A q).card : ℝ) ≤ m + 16 * H := by
    intro q hq
    obtain ⟨r1, r2⟩ := hr q hq
    have a1 : (((S q).filter (fun x => r q - 1 ≤ dist x (c q))).card : ℝ) ≤ 16 * H := by
      have h5 := ring_card (S := (S q).filter (fun x => r q - 1 ≤ dist x (c q))) (c := c q) (ρ := r q - 1) (R := r q)
        (hL₀.mono (fun x hx => ((hmS q x).1 (Finset.mem_filter.1 hx).1).1)) (by linarith) (by linarith)
        (fun x hx => ⟨(Finset.mem_filter.1 hx).2, ((hmS q x).1 (Finset.mem_filter.1 hx).1).2⟩)
      refine h5.trans ?_
      nlinarith
    have a2 : (((S q).filter (fun x => f q x ∈ B' q)).card : ℝ) ≤ m := by
      refine le_trans ?_ (hB' q hq)
      have h5 : ((S q).filter (fun x => f q x ∈ B' q)).card ≤ (B' q).card := by
        refine Finset.card_le_card_of_injOn (f q) (fun x hx => (Finset.mem_filter.1 hx).2) ?_
        intro x hx x' hx' hxx
        have b1 := (hmS q x).1 (Finset.mem_filter.1 hx).1
        have b2 := (hmS q x').1 (Finset.mem_filter.1 hx').1
        refine hL₀.eq_of_dist_lt b1.1 b2.1 ?_
        have c1 := (hfd q hq x b1.1).trans (hbd q hq x (by linarith [b1.2]))
        have c2 := (hfd q hq x' b2.1).trans (hbd q hq x' (by linarith [b2.2]))
        rw [← hxx] at c2
        have := dist_triangle_right x x' (f q x)
        linarith
      exact_mod_cast h5
    have a3 : ((A q).card : ℝ) ≤ ((S q).filter (fun x => r q - 1 ≤ dist x (c q))).card + ((S q).filter (fun x => f q x ∈ B' q)).card := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  refine ⟨P.biUnion B, P.biUnion A, ?_, ?_, ?_, ?_⟩
  · have h5 : ((P.biUnion B).card : ℝ) ≤ ∑ q ∈ P, ((B q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h5.trans ((Finset.sum_le_sum fun q hq => (hB q hq).trans (by linarith : m ≤ m + 16 * H)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · have h5 : ((P.biUnion A).card : ℝ) ≤ ∑ q ∈ P, ((A q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h5.trans ((Finset.sum_le_sum fun q hq => hAc q hq).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · rintro y ⟨hy, hyU⟩ hyB
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hyU
    obtain ⟨x, hx, hd⟩ := h3 q hq y ⟨hy, hyq⟩ (fun h => hyB (Finset.mem_biUnion.2 ⟨q, hq, h⟩))
    obtain ⟨x', hx', hd'⟩ := (hrel q hq).2 x hx
    refine ⟨x', hx', ?_⟩
    rw [Metric.mem_closedBall] at hyq
    have h5 := hbd q hq x (by
      have := dist_triangle_left x (c q) y
      linarith)
    have := dist_triangle y x x'
    linarith
  · rintro x ⟨hx, hxU⟩ hxA
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 hxU
    rw [Metric.mem_closedBall] at hxq
    have h5 : x ∉ A q := fun h => hxA (Finset.mem_biUnion.2 ⟨q, hq, h⟩)
    have hxS : x ∈ S q := (hmS q x).2 ⟨hx, hxq⟩
    rw [hA] at h5
    simp only [Finset.mem_union, Finset.mem_filter, hxS, true_and, not_or, not_le] at h5
    have h6 := (hfd q hq x hx).trans (hbd q hq x (by linarith))
    obtain ⟨y, hy, hd⟩ := h4 q hq (f q x) ⟨hfL q hq x hx, by
      rw [Metric.mem_closedBall]
      have := dist_triangle_left (f q x) (c q) x
      linarith [h5.1]⟩ h5.2
    refine ⟨y, hy, ?_⟩
    have := dist_triangle x (f q x) y
    linarith
theorem fits_ring {Y L U : Set R2d} (hY : Sep Y) (hL : Sep L) {c : R2d} {ρ H σ m : ℝ} (hρ : 1 / 2 ≤ ρ) (hρH : ρ ≤ H)
    (hU : Metric.closedBall c ρ ⊆ U) (h : Fits L Y U σ m) : Fits L Y (Metric.closedBall c H) σ (m + 4 * (H + ρ) * (H - ρ + 1)) := by
  classical
  have key : ∀ X : Set R2d, Sep X → ∃ R : Finset R2d, (R.card : ℝ) ≤ 4 * (H + ρ) * (H - ρ + 1) ∧
      ∀ x ∈ X, x ∈ Metric.closedBall c H → x ∉ R → x ∈ U := by
    intro X hX
    have hfin := hX.finite_inter (U := Metric.closedBall c H) Metric.isBounded_closedBall
    refine ⟨hfin.toFinset.filter (fun x => ρ ≤ dist x c), ?_, ?_⟩
    · refine ring_card (c := c) (hX.mono ?_) hρ hρH ?_
      · intro x hx
        exact ((Set.Finite.mem_toFinset hfin).1 (Finset.mem_filter.1 hx).1).1
      · intro x hx
        have h1 := Finset.mem_filter.1 hx
        exact ⟨h1.2, Metric.mem_closedBall.1 ((Set.Finite.mem_toFinset hfin).1 h1.1).2⟩
    · intro x hx hxH hxR
      refine hU ?_
      rw [Metric.mem_closedBall]
      by_contra h1
      exact hxR (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 ⟨hx, hxH⟩, (not_le.1 h1).le⟩)
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  obtain ⟨R, hR, hR'⟩ := key Y hY
  obtain ⟨Q, hQ, hQ'⟩ := key L hL
  refine ⟨B ∪ R, B' ∪ Q, ?_, ?_, ?_, ?_⟩
  · have : ((B ∪ R).card : ℝ) ≤ B.card + R.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  · have : ((B' ∪ Q).card : ℝ) ≤ B'.card + Q.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  · rintro y ⟨hy, hyH⟩ hyB
    rw [Finset.mem_union, not_or] at hyB
    exact h3 y ⟨hy, hR' y hy hyH hyB.2⟩ hyB.1
  · rintro x ⟨hx, hxH⟩ hxB
    rw [Finset.mem_union, not_or] at hxB
    exact h4 x ⟨hx, hQ' x hx hxH hxB.2⟩ hxB.1
end
end E99Hoop.Lat
end

section -- E99Hoop.Wall.FloorTri
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Floor
noncomputable section
def ux : ℕ → ℤ
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | 5 => 1 | _ => 2
def uy : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1 | _ => 0
def lx : ℕ → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 0 | 5 => 1 | _ => 1
def ly : ℕ → ℤ
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => -1 | 4 => -2 | 5 => -1 | _ => 1
theorem e_step (θ : ℝ) {k : ℕ} (hk : k < 7) : e (θ + k * (π / 3)) =
    match k with
    | 0 => e θ | 1 => e (θ + π / 3) | 2 => e (θ + π / 3) - e θ | 3 => -e θ | 4 => -e (θ + π / 3) | 5 => -(e (θ + π / 3) - e θ) | _ => e θ := by
  have e2 := e_add_two_pi_div_three θ
  interval_cases k
  · simp
  · simp
  · push_cast
    rw [show θ + 2 * (π / 3) = θ + π / 3 + π / 3 by ring, e2]
  · push_cast
    rw [show θ + 3 * (π / 3) = θ + π by ring, e_add_pi]
  · push_cast
    rw [show θ + 4 * (π / 3) = θ + π / 3 + π by ring, e_add_pi]
  · push_cast
    rw [show θ + 5 * (π / 3) = θ + π / 3 + π / 3 + π by ring, e_add_pi, e2]
  · push_cast
    rw [show θ + 6 * (π / 3) = θ + 2 * π by ring, e_add_two_pi]
theorem nbr_up (a : R2d) {k : ℕ} (hk : k < 7) : nbr 0 a k 0 = a 0 + ux k / 2 ∧ nbr 0 a k 1 = a 1 + uy k * (√3 / 2) := by
  rw [nbr, e_step 0 hk]
  interval_cases k <;> constructor <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, e_zero_coord, e_one_coord, zero_add, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
      Real.sin_pi_div_three, ux, uy] <;> push_cast <;> ring
theorem nbr_low (a : R2d) {k : ℕ} (hk : k < 7) : nbr (π / 6) a k 0 = a 0 + lx k * (√3 / 2) ∧ nbr (π / 6) a k 1 = a 1 + ly k / 2 := by
  rw [nbr, e_step (π / 6) hk, show π / 6 + π / 3 = π / 2 by ring]
  interval_cases k <;> constructor <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, e_zero_coord, e_one_coord, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two, lx, ly] <;> push_cast <;> ring
theorem centroid_eq {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) :
    centroid T 0 = (a 0 + b 0 + c 0) / 3 ∧ centroid T 1 = (a 1 + b 1 + c 1) / 3 := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have hT : T = {a, b, c} := by
    apply Finset.coe_injective
    rw [h.1]
    simp
  have h1 : ∑ t ∈ T, t = a + (b + c) := by
    rw [hT, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  rw [centroid, h1]
  constructor <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring
theorem centroid_mem {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) : centroid T ∈ convexHull ℝ (T : Set R2d) := by
  obtain ⟨h0, h1⟩ := centroid_eq h
  have h2 : centroid T = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c := by
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1] <;> ring
  rw [h2]
  have hs := subset_convexHull ℝ (T : Set R2d)
  exact comb3_mem (convex_convexHull ℝ _) (hs (Finset.mem_coe.2 h.ha)) (hs (Finset.mem_coe.2 h.hb)) (hs (Finset.mem_coe.2 h.hc))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem cen_near {T : Finset R2d} {a b c v : R2d} (h : TriOf T a b c) (hA : AdmissibleF T) (hv : v ∈ T) :
    |centroid T 0 - v 0| ≤ 4 / 3 ∧ |centroid T 1 - v 1| ≤ 4 / 3 := by
  obtain ⟨p, q, h1⟩ := exists_triOf_first h hv
  obtain ⟨c0, c1⟩ := centroid_eq h1
  have dp := hA.dist_le_two h1.hb hv
  have dq := hA.dist_le_two h1.hc hv
  have p0 := abs_le.1 ((abs_sub0_le p v).trans dp)
  have p1 := abs_le.1 ((abs_sub1_le p v).trans dp)
  have q0 := abs_le.1 ((abs_sub0_le q v).trans dq)
  have q1 := abs_le.1 ((abs_sub1_le q v).trans dq)
  rw [c0, c1]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, q0.1, q0.2, q1.1, q1.2]
theorem cen_up {T : Finset R2d} {v : R2d} {k : ℕ} (hk : k < 6) (h : TriOf T v (nbr 0 v k) (nbr 0 v (k + 1))) :
    centroid T 0 = v 0 + ((ux k + ux (k + 1) : ℤ) : ℝ) / 6 ∧ centroid T 1 = v 1 + ((uy k + uy (k + 1) : ℤ) : ℝ) / 3 * (√3 / 2) := by
  obtain ⟨c0, c1⟩ := centroid_eq h
  rw [c0, c1, (nbr_up v (by omega : k < 7)).1, (nbr_up v (by omega : k < 7)).2, (nbr_up v (by omega : k + 1 < 7)).1,
    (nbr_up v (by omega : k + 1 < 7)).2]
  push_cast
  constructor <;> ring
theorem cen_low {T : Finset R2d} {v : R2d} {k : ℕ} (hk : k < 6) (h : TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1))) :
    centroid T 0 = v 0 + ((lx k + lx (k + 1) : ℤ) : ℝ) / 3 * (√3 / 2) ∧ centroid T 1 = v 1 + ((ly k + ly (k + 1) : ℤ) : ℝ) / 6 := by
  obtain ⟨c0, c1⟩ := centroid_eq h
  rw [c0, c1, (nbr_low v (by omega : k < 7)).1, (nbr_low v (by omega : k < 7)).2, (nbr_low v (by omega : k + 1 < 7)).1,
    (nbr_low v (by omega : k + 1 < 7)).2]
  push_cast
  constructor <;> ring
def box (s N D : ℝ) : Set R2d := {z | s - 10 ≤ z 0 ∧ z 0 ≤ s + N + 10 ∧ -D - 10 ≤ z 1 ∧ z 1 ≤ 20}
structure Tri (M : Set R2d) (s N D : ℝ) (A : Finset R2d) (𝒯 : Finset (Finset R2d)) : Prop where
  del : IsDelaunay A 𝒯
  sub : ∀ y ∈ A, y ∈ M
  near : ∀ z ∈ box s N D, ∀ y ∈ M, dist y z ≤ 3 → y ∈ A
  adm : ∀ T ∈ 𝒯, (convexHull ℝ (T : Set R2d) ∩ box s N D).Nonempty → AdmissibleF T
theorem exists_tri {M : Set R2d} {o : R2d} {D₁ s N D : ℝ} (hF : Filled M o D₁) (hN : 0 ≤ N) (hD : 0 ≤ D) :
    ∃ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), Tri M s N D A 𝒯 := by
  set c : R2d := !₂[s + N / 2, 5 - D / 2] with hc
  have hU : box s N D ⊆ Metric.closedBall c (N / 2 + D / 2 + 25) := by
    rintro z ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have k1 : (z 0 - (s + N / 2)) ^ 2 ≤ (N / 2 + 10) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have k2 : (z 1 - (5 - D / 2)) ^ 2 ≤ (D / 2 + 15) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_nonneg hN hD]
  have hcov : ∀ z ∈ box s N D, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ M, dist x y ≤ 1 := fun _ _ x _ => hF.cov x
  have hne : (box s N D).Nonempty := ⟨!₂[s, 0], by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith⟩
  obtain ⟨A, 𝒯, hA, h⟩ := exists_region (R := N / 2 + D / 2 + 25 + 3) hF.sep hne hU le_rfl hcov
  have hreg := (h.region hF.sep hU le_rfl hcov hA).2
  refine ⟨A, 𝒯, h, fun y hy => ((hA y).1 hy).1, fun z hz y hy hd => (hA y).2 ⟨hy, ?_⟩, fun T hT hm => (hreg T hT hm).1⟩
  have h1 := Metric.mem_closedBall.1 (hU hz)
  linarith [dist_triangle y z c]
variable {M : Set R2d} {o : R2d} {D₁ s N D : ℝ} {A : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem Tri.adm_vertex (ht : Tri M s N D A 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {v : R2d} (hv : v ∈ T) (hb : v ∈ box s N D) : AdmissibleF T :=
  ht.adm T hT ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.2 hv), hb⟩
theorem Tri.mem (ht : Tri M s N D A 𝒯) {v : R2d} (hv : v ∈ M) (hb : v ∈ box s N D) : v ∈ A :=
  ht.near v hb v hv (by rw [dist_self]; norm_num)
theorem Tri.isMatch (ht : Tri M s N D A 𝒯) {θ : ℝ} {o' v : R2d} (hv : v ∈ unitLattice θ o') (hb : v ∈ box s N D)
    (h : ∀ y : R2d, dist y v ≤ 3 → (y ∈ M ↔ y ∈ unitLattice θ o')) : Match A θ v 0 := by
  have he := unitLattice_eq_of_mem hv
  refine ⟨by norm_num, fun y hy hd => ⟨y, ?_, by rw [dist_self]⟩, fun x hx hd => ⟨x, ?_, by rw [dist_self]⟩⟩
  · rw [he]
    exact (h y hd).1 (ht.sub y hy)
  · rw [he] at hx
    exact ht.near v hb x ((h x (by linarith)).2 hx) (by linarith)
theorem struct_of_match (ht : Tri M s N D A 𝒯) {θ : ℝ} {v : R2d} (hm : Match A θ v 0) {T : Finset R2d} (hT : T ∈ 𝒯) (hvT : v ∈ T)
    (hb : v ∈ box s N D) : ∃ k < 6, TriOf T v (nbr θ v k) (nbr θ v (k + 1)) := by
  obtain ⟨k, hk, p, q, h1, h2, h3⟩ := (ht.del.dtri hT).triangle_at_site hm (by rw [dist_self]) hvT (ht.adm_vertex hT hvT hb)
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨k, hk, h1⟩
theorem exists_struct (ht : Tri M s N D A 𝒯) {θ : ℝ} {v : R2d} (hm : Match A θ v 0) (hvM : v ∈ M) (hb : v ∈ box s N D) (k : ℕ) :
    ∃ T ∈ 𝒯, TriOf T v (nbr θ v k) (nbr θ v (k + 1)) := by
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := ht.del.six_triangles hm (ht.mem hvM hb) (by rw [dist_self]) (fun T hT hvT => ht.adm_vertex hT hvT hb) k
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨T, hT, h1⟩
theorem up_match (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {v : R2d} (hvM : v ∈ M) (hb : v ∈ box s N D) (hv : 3 ≤ v 1) : Match A 0 v 0 := by
  refine ht.isMatch ((hF.up v (by linarith)).1 hvM) hb fun y hy => hF.up y ?_
  linarith [(abs_le.1 ((abs_sub1_le y v).trans hy)).1]
theorem low_match (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {v : R2d} (hvM : v ∈ M) (hb : v ∈ box s N D) (hv : v 1 < -(D₁ + 3)) :
    Match A (π / 6) v 0 := by
  refine ht.isMatch ((hF.low v (by linarith)).1 hvM) hb fun y hy => hF.low y ?_
  linarith [(abs_le.1 ((abs_sub1_le y v).trans hy)).2]
theorem up_struct (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {v : R2d} (hvT : v ∈ T) (hb : v ∈ box s N D)
    (hv : 3 ≤ v 1) : ∃ k < 6, TriOf T v (nbr 0 v k) (nbr 0 v (k + 1)) :=
  struct_of_match ht (up_match hF ht (ht.sub v ((ht.del.dtri hT).sub hvT)) hb hv) hT hvT hb
theorem low_struct (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {v : R2d} (hvT : v ∈ T) (hb : v ∈ box s N D)
    (hv : v 1 < -(D₁ + 3)) : ∃ k < 6, TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1)) :=
  struct_of_match ht (low_match hF ht (ht.sub v ((ht.del.dtri hT).sub hvT)) hb hv) hT hvT hb
theorem up_height (hF : Filled M o D₁) {v : R2d} (hvM : v ∈ M) (hv : 0 ≤ v 1) : ∃ j : ℤ, v 1 = j * (√3 / 2) := by
  obtain ⟨a, b, -, h⟩ := mem_L0.1 ((hF.up v hv).1 hvM)
  exact ⟨b, h⟩
def OnLine (o : R2d) (D : ℝ) : Prop := ∃ j : ℤ, -D = o 1 + j / 2
theorem low_height (hF : Filled M o D₁) (hD : OnLine o D) {v : R2d} (hvM : v ∈ M) (hv : v 1 < -D₁) : ∃ j : ℤ, v 1 = -D + j / 2 := by
  obtain ⟨a, b, -, h⟩ := mem_L1.1 ((hF.low v hv).1 hvM)
  obtain ⟨i, hi⟩ := hD
  refine ⟨a + 2 * b - i, ?_⟩
  rw [h, hi]
  push_cast
  ring
open Classical in
def fam (𝒯 : Finset (Finset R2d)) (s N D : ℝ) : Finset (Finset R2d) :=
  𝒯.filter fun T => s ≤ centroid T 0 ∧ centroid T 0 < s + N ∧ -(D + 1 / 4) < centroid T 1 ∧ centroid T 1 < 5 * (√3 / 2)
theorem mem_fam {T : Finset R2d} : T ∈ fam 𝒯 s N D ↔
    T ∈ 𝒯 ∧ s ≤ centroid T 0 ∧ centroid T 0 < s + N ∧ -(D + 1 / 4) < centroid T 1 ∧ centroid T 1 < 5 * (√3 / 2) := by
  classical
  exact Finset.mem_filter
theorem fam_sub : fam 𝒯 s N D ⊆ 𝒯 := fun _ h => (mem_fam.1 h).1
theorem fam_adm (ht : Tri M s N D A 𝒯) (hD : 0 ≤ D) {T : Finset R2d} (hT : T ∈ fam 𝒯 s N D) : AdmissibleF T := by
  obtain ⟨hT1, h1, h2, h3, h4⟩ := mem_fam.1 hT
  obtain ⟨a, b, c, h⟩ := ht.del.exists_triOf hT1
  have := s3_hi
  exact ht.adm T hT1 ⟨_, centroid_mem h, by linarith, by linarith, by linarith, by linarith⟩
theorem fam_vertex (ht : Tri M s N D A 𝒯) (hD : 0 ≤ D) {T : Finset R2d} (hT : T ∈ fam 𝒯 s N D) {v : R2d} (hv : v ∈ T) :
    v ∈ box s N D ∧ v ∈ M ∧ s - 4 / 3 ≤ v 0 ∧ v 0 < s + N + 4 / 3 ∧ -D - 19 / 12 < v 1 ∧ v 1 < 5.67 := by
  obtain ⟨hT1, h1, h2, h3, h4⟩ := mem_fam.1 hT
  obtain ⟨a, b, c, h⟩ := ht.del.exists_triOf hT1
  obtain ⟨n0, n1⟩ := cen_near h (fam_adm ht hD hT) hv
  have := s3_hi
  rw [abs_le] at n0 n1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ht.sub v ((ht.del.dtri hT1).sub hv), ?_, ?_, ?_, ?_⟩ <;> linarith [n0.1, n0.2, n1.1, n1.2]
end
end E99Hoop.Floor
end

section -- E99Hoop.Wall.Near30Sum
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Near30
noncomputable section
theorem cost_arith {W T K D n S : ℝ} (hW : 2 ≤ W) (hK : 1 ≤ K) (hD0 : 0 ≤ D) (hT : 0 ≤ T)
    (h : n + (W / √3 - 1) * (2 * (T - D) + K + 1 / 2 - 1 / (16 * K)) ≤ S) :
    W * (√3 / 4 + T + K / 2) - √3 / 2 * S ≤ W * (C0 + D) - √3 / 2 * n + 2 * (T + K + 1) + W / K := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hK0 : 0 < K := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ √3 / 2 by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (T - D) + K + 1 / 2 - 1 / (16 * K) := ⟨_, rfl⟩
  rw [← hZ] at h1
  have hh : √3 / 2 * (W / √3) = W / 2 := by field_simp
  have e1 : √3 / 2 * (n + (W / √3 - 1) * Z) = √3 / 2 * n + W / 2 * Z - √3 / 2 * Z := by linear_combination Z * hh
  have h2 : 0 ≤ 1 / (16 * K) := by positivity
  have h3 : √3 / 2 * Z ≤ 2 * (T + K + 1) := by
    have a1 := mul_le_mul_of_nonneg_left (show Z ≤ 2 * (T + K + 1) by linarith) (show 0 ≤ √3 / 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_right (show √3 / 2 ≤ 1 by linarith) (show 0 ≤ 2 * (T + K + 1) by linarith)
    linarith
  have e2 : W / 2 * Z = W * T - W * D + W * K / 2 + W / 4 - W / K / 32 := by
    rw [hZ]
    field_simp
    ring
  have h4 : 0 ≤ W / K := by positivity
  rw [e1, e2] at h1
  unfold C0
  linarith
theorem block_cost {x T η c W K R : ℝ} {U : Set R2d} {q : R2d} (hB : Blk x T η c W U q) (hx : Sm x R η) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 0 ≤ T)
    (hR : W + 2 * (T + K) + 10 ≤ R) (hW : 2 ≤ W) (hK : 1 ≤ K) {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hUX : U ⊆ X)
    (hLX : ∀ p ∈ unitLattice (π / 6 + x) 0, c ≤ p 0 → p 0 < c + W → cross (e x) (p - q) ≤ 0 → p ∈ X) :
    stretchCost X T K c W ≤ W * (C0 - q 1 + η) - √3 / 2 * U.ncard + 2 * (T + K + 1) + W / K := by
  classical
  have hK0 : 0 < K := by linarith
  have hcos : 0 < Real.cos x := by linarith [hx.half]
  have hqup := hB.qup
  have hqlow := hB.qlow
  have hfin := strip_finite hs hy c W (T + K)
  obtain ⟨I, hI1, hI2⟩ : ∃ I : ℕ, 2 * (T + K) < I ∧ (I : ℝ) ≤ 2 * (T + K) + 2 := by
    refine ⟨⌈2 * (T + K)⌉₊ + 1, ?_, ?_⟩
    · push_cast
      linarith [Nat.le_ceil (2 * (T + K))]
    · push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (T + K) by linarith)]
  have hlow : ∀ p ∈ low x q c W I, p ∈ unitLattice (π / 6 + x) 0 ∧ c ≤ p 0 ∧ p 0 < c + W ∧ cross (e x) (p - q) ≤ 0 := by
    intro p hp
    obtain ⟨i, -, b, hb, rfl⟩ := mem_low.1 hp
    rw [mem_col hcos] at hb
    refine ⟨?_, hb.1, hb.2, ?_⟩
    · rw [← unitLattice_eq_of_mem hB.site]
      exact pt_mem _ _ _
    · rw [cross_pt]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      simp only
      linarith
  have hsum : (U.ncard : ℝ) + (W / √3 - 1) * (2 * (T - (-q 1 + η)) + K + 1 / 2 - 1 / (16 * K)) ≤ ∑ᶠ p ∈ strip X c W (T + K), ramp T K (-p 1) := by
    have a1 : (U.ncard : ℝ) = ∑ p ∈ hB.fin.toFinset, ramp T K (-p 1) := by
      rw [Set.ncard_eq_toFinset_card _ hB.fin, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Set.Finite.mem_toFinset] at hp
      rw [ramp_eq_one hK0 (by linarith [(hB.udep p hp).1])]
    have a2 := low_sum_ge (q := q) (c := c) (T := T) (D := -q 1 + η) (I := I) hcos hW hK (by linarith) (by linarith) (by
      intro i hi b hb
      rw [mem_col hcos] at hb
      have hi' : (i : ℝ) < I := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 := hx.height (by linarith) (v := pt x q (i, b) - q) (by
        rw [PiLp.sub_apply, abs_le]
        constructor <;> linarith [hB.qcol.1, hB.qcol.2]) (by
        rw [cross_pt, abs_le]
        simp only
        constructor <;> linarith)
      rw [cross_pt, PiLp.sub_apply] at h1
      have h2 := (abs_le.1 h1).1
      simp only at h2
      linarith)
    have hdis : Disjoint hB.fin.toFinset (low x q c W I) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨h1, -, -, h2⟩ := hlow p hp'
      have := hB.far p hp p h1 h2
      rw [dist_self] at this
      linarith
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc _ ≤ ∑ p ∈ hB.fin.toFinset ∪ low x q c W I, ramp T K (-p 1) := by
          rw [Finset.sum_union hdis, ← a1]
          linarith
      _ = ∑ p ∈ (hB.fin.toFinset ∪ low x q c W I).filter (fun p => p ∈ strip X c W (T + K)), ramp T K (-p 1) := by
          refine (Finset.sum_filter_of_ne fun p hp hne => ?_).symm
          have h1 : p ∈ X ∧ c ≤ p 0 ∧ p 0 < c + W := by
            rw [Finset.mem_union, Set.Finite.mem_toFinset] at hp
            rcases hp with hp | hp
            · have := hB.ucol p hp
              exact ⟨hUX hp, by linarith, by linarith⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hlow p hp
              exact ⟨hLX p h1 h2 h3 h4, h2, h3⟩
          refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
          by_contra hlt
          exact hne (ramp_eq_zero hK0 (by linarith))
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
          rw [Set.Finite.mem_toFinset]
          exact (Finset.mem_filter.1 hp).2
  have h1 := cost_arith hW hK (by linarith) hT hsum
  unfold stretchCost
  rw [show C0 - q 1 + η = C0 + (-q 1 + η) by ring]
  exact h1
def glue (x W : ℝ) (U : ℤ → Set R2d) (q : ℤ → R2d) : Set R2d :=
  {p | ∃ β : ℤ, β * W ≤ p 0 ∧ p 0 < β * W + W ∧ (p ∈ U β ∨ (p ∈ unitLattice (π / 6 + x) 0 ∧ cross (e x) (p - q β) ≤ 0))}
theorem block_unique {W t : ℝ} (hW : 0 < W) {β β' : ℤ} (h1 : β * W ≤ t) (h2 : t < β * W + W) (h3 : β' * W ≤ t) (h4 : t < β' * W + W) : β = β' := by
  have a1 : (β : ℝ) < β' + 1 := lt_of_mul_lt_mul_right (by linarith) hW.le
  have a2 : (β' : ℝ) < β + 1 := lt_of_mul_lt_mul_right (by linarith) hW.le
  have b1 : β < β' + 1 := by exact_mod_cast a1
  have b2 : β' < β + 1 := by exact_mod_cast a2
  linarith [Int.lt_add_one_iff.1 b1, Int.lt_add_one_iff.1 b2]
theorem exists_block {W : ℝ} (hW : 0 < W) (t : ℝ) : ∃ β : ℤ, β * W ≤ t ∧ t < β * W + W := by
  have h1 := Int.floor_le (t / W)
  have h2 := Int.lt_floor_add_one (t / W)
  rw [le_div_iff₀ hW] at h1
  rw [div_lt_iff₀ hW] at h2
  exact ⟨⌊t / W⌋, h1, by linarith⟩
theorem glue_wall {x T η W R : ℝ} {U : ℤ → Set R2d} {q : ℤ → R2d} (h : ∀ β : ℤ, Blk x T η (β * W) W (U β) (q β)) (hx : Sm x R η) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hW : 2 ≤ W) (hR : W ≤ R) : IsWallBelow (unitLattice (π / 6 + x) 0) (glue x W U q) T := by
  have hW0 : 0 < W := by linarith
  have side : ∀ β β' : ℤ, β ≠ β' → ∀ u ∈ U β, ∀ p : R2d, β' * W ≤ p 0 → p 0 < β' * W + W → 1 ≤ dist u p := by
    intro β β' hne u hu p h1 h2
    obtain ⟨h3, h4⟩ := (h β).ucol u hu
    have h5 := abs_zero_le (u - p)
    rw [PiLp.sub_apply, ← dist_eq_norm] at h5
    refine le_trans ?_ h5
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((β : ℝ) + 1) * W ≤ β' * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hW0.le
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : ((β' : ℝ) + 1) * W ≤ β * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hW0.le
      exact le_trans (by linarith) (le_abs_self _)
  have hcol : ∀ β : ℤ, ∀ p : R2d, β * W ≤ p 0 → p 0 < β * W + W → |(p - q β) 0| ≤ R := by
    intro β p h1 h2
    obtain ⟨h3, h4⟩ := (h β).qcol
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨β, a1, a2, hp⟩ p' ⟨β', b1, b2, hp'⟩ hne
    by_cases hβ : β = β'
    · subst hβ
      rcases hp with hp | ⟨hp, hpc⟩
      · rcases hp' with hp' | ⟨hp', hpc'⟩
        · exact (h β).sep p hp p' hp' hne
        · exact (h β).far p hp p' hp' hpc'
      · rcases hp' with hp' | ⟨hp', hpc'⟩
        · rw [dist_comm]
          exact (h β).far p' hp' p hp hpc
        · exact sep_unitLattice _ _ p hp p' hp' hne
    · rcases hp with hp | ⟨hp, -⟩
      · exact side β β' hβ p hp p' b1 b2
      · rcases hp' with hp' | ⟨hp', -⟩
        · rw [dist_comm]
          exact side β' β (Ne.symm hβ) p' hp' p a1 a2
        · exact sep_unitLattice _ _ p hp p' hp' hne
  · rintro p ⟨β, a1, a2, hp | ⟨-, hpc⟩⟩
    · exact ((h β).udep p hp).2
    · have h1 := hx.low (hcol β p a1 a2) hpc
      rw [PiLp.sub_apply] at h1
      linarith [(h β).qup]
  · intro p hpT
    constructor
    · rintro ⟨β, a1, a2, hp | ⟨hp, -⟩⟩
      · linarith [((h β).udep p hp).1]
      · exact hp
    · intro hp
      obtain ⟨β, a1, a2⟩ := exists_block hW0 (p 0)
      refine ⟨β, a1, a2, Or.inr ⟨hp, ?_⟩⟩
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨k, hk⟩ := cross_latVec (sub_mem_latVec hp (h β).site)
      rw [hk] at hcon
      have hk1 : (1 : ℝ) ≤ k := by
        have h1 : (0 : ℝ) < k := by linarith
        have h2 : (0 : ℤ) < k := by exact_mod_cast h1
        exact_mod_cast h2
      have h1 := hx.up (by linarith) (hcol β p a1 a2) (by rw [hk]; linarith)
      rw [PiLp.sub_apply] at h1
      linarith [(h β).qlow]
end
end E99Hoop.Near30
end

section -- E99Hoop.Wall.CertAssembly
open Real MeasureTheory
namespace E99Hoop
noncomputable section
open WallMir
theorem GoodTilt.neg {τ : ℝ} (h : GoodTilt τ) : GoodTilt (-τ) := by
  intro v hv h0
  have h1 : WallMir.mir v ∈ latVec τ := by simpa using mir_mem_latVec hv
  have h2 := h _ h1 h0
  have h3 := congrArg WallMir.mir h2
  rw [WallMir.mir_mir] at h3
  rw [h3]
  exact ext2 (by simp [WallMir.mir]) (by simp [WallMir.mir])
theorem GoodTilt.add_int {τ : ℝ} (h : GoodTilt τ) (k : ℤ) : GoodTilt (τ + k * (π / 3)) := by
  intro v hv h0
  rw [latVec_add_int_mul] at hv
  exact h v hv h0
namespace Cert
def fCirc (τ : ℝ) : ℝ := stepA pieces (tiltDist τ 0)
theorem measurable_fCirc : Measurable fCirc := (measurable_stepA pieces).comp (continuous_tiltDist 0).measurable
theorem fCirc_periodic : Function.Periodic fCirc (π / 3) := by
  intro τ
  have h := tiltDist_add_int τ 0 1
  rw [Int.cast_one, one_mul] at h
  rw [fCirc, fCirc, h]
theorem tiltDist_le (τ : ℝ) : tiltDist τ 0 ≤ π / 6 := by
  have h := AddCircle.norm_le_half_period (π / 3) (x := ((τ - 0 : ℝ) : AddCircle (π / 3))) (by positivity)
  rw [abs_of_pos (by positivity)] at h
  rw [tiltDist]
  linarith
theorem tiltDist_of_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ π / 6) : tiltDist τ 0 = τ := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := π / 3) (x := τ) (by positivity)).2 (by
    rw [abs_of_nonneg h0, abs_of_pos (by positivity)]
    linarith)
  rw [tiltDist, sub_zero, h, abs_of_nonneg h0]
theorem tiltDist_reflect (τ : ℝ) : tiltDist (π / 3 - τ) 0 = tiltDist τ 0 := by
  have h := tiltDist_add_int (-τ) 0 1
  rw [Int.cast_one, one_mul] at h
  rw [show π / 3 - τ = -τ + π / 3 by ring, h, tiltDist, tiltDist, sub_zero, sub_zero, AddCircle.coe_neg, norm_neg]
theorem countable_tiltDist_eq (s : ℝ) : {τ | tiltDist τ 0 = s}.Countable := by
  refine ((Set.countable_range fun k : ℤ => 0 + s + k * (π / 3)).union (Set.countable_range fun k : ℤ => 0 + -s + k * (π / 3))).mono ?_
  intro τ hτ
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ 0
  rw [Set.mem_ofPred_eq, h2] at hτ
  rcases abs_choice x with h | h
  · exact Or.inl ⟨k, by rw [h1, ← hτ, h]⟩
  · exact Or.inr ⟨k, by rw [h1, ← hτ, h, neg_neg]⟩
theorem ae_w_le (hb : WallPacking) (hE : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2) (hF : ∀ i, FamOK i) :
    ∀ᵐ τ, w τ ≤ fCirc τ := by
  have h1 := countable_not_goodTilt.ae_notMem volume
  have h2 := (countable_tiltDist_eq 0).ae_notMem volume
  have h3 := (countable_tiltDist_eq (π / 6)).ae_notMem volume
  have h4 : ∀ᵐ τ, ∀ i : ℕ, τ ∉ {τ | tiltDist τ 0 = vecAngle (fam i).1 (fam i).2.1} :=
    ae_all_iff.2 fun i => (countable_tiltDist_eq _).ae_notMem volume
  filter_upwards [h1, h2, h3, h4] with τ g1 g2 g3 g4
  have hG : GoodTilt τ := by
    by_contra h
    exact g1 h
  obtain ⟨x, k, e1, e2⟩ := exists_offset τ 0
  have hx : x = τ + (-k : ℤ) * (π / 3) := by
    rw [e1]
    push_cast
    ring
  have hGx : GoodTilt x := by
    rw [hx]
    exact hG.add_int _
  have hwx : w τ = w x := by rw [hx, w_add_int]
  have hGa : GoodTilt |x| := by
    rcases abs_choice x with h | h <;> rw [h]
    · exact hGx
    · exact hGx.neg
  have hwa : w |x| = w x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact w_neg x
  have h0 : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) fun h => g2 (e2.trans h.symm)
  have h6 : |x| < π / 6 := lt_of_le_of_ne (e2 ▸ tiltDist_le τ) fun h => g3 (e2.trans h)
  obtain ⟨c, hc, hle⟩ := certGood_sound hF hGa h0 h6 (fun i h => g4 i (e2.trans h)) pieces 0 pieces_good hE
    (by rw [ang_zero]; exact h0) (by rw [pieces_end, ang_end]; exact h6.le)
  rw [hwx, ← hwa, fCirc, e2]
  exact (w_le_of_mem hb hc).trans hle
theorem integral_fCirc (c : ℕ) :
    ∫ τ in Set.Ioc 0 (π / 3), max (fCirc τ - (c : ℝ) / 10 ^ 7) 0 ≤ 2 * ((tot c 0 pieces : ℝ) / 10 ^ 19) := by
  obtain ⟨i1, i2⟩ := int_step c pieces 0 pieces_good
  rw [pieces_end, ang_end, ang_zero] at i1 i2
  have hp : 0 < π / 6 := by positivity
  set g : ℝ → ℝ := fun x => max (stepA pieces x - (c : ℝ) / 10 ^ 7) 0 with hg
  set f : ℝ → ℝ := fun τ => max (fCirc τ - (c : ℝ) / 10 ^ 7) 0 with hf
  have e1 : Set.EqOn g f (Set.uIoc 0 (π / 6)) := by
    intro x hx
    rw [Set.uIoc_of_le hp.le] at hx
    simp only [hg, hf, fCirc, tiltDist_of_mem hx.1.le hx.2]
  have hsym : ∀ x, f (π / 3 - x) = f x := by
    intro x
    simp only [hf, fCirc, tiltDist_reflect]
  have j1 : IntervalIntegrable f volume 0 (π / 6) := i1.congr e1
  have a1 : ∫ x in (0 : ℝ)..(π / 6), f x = ∫ x in (0 : ℝ)..(π / 6), g x :=
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e1)).symm
  have a2 : ∫ x in (π / 6)..(π / 3), f x = ∫ x in (0 : ℝ)..(π / 6), f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 6) f (π / 3)
    simp only [hsym] at h
    rw [h]
    congr 1 <;> ring
  have j2 : IntervalIntegrable f volume (π / 6) (π / 3) := by
    have h := j1.comp_sub_left (π / 3)
    simp only [hsym] at h
    rw [show π / 3 - 0 = π / 3 by ring, show π / 3 - π / 6 = π / 6 by ring] at h
    exact h.symm
  rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_add_adjacent_intervals j1 j2, a2, a1]
  linarith
end Cert
open Cert in
theorem wallCert (hb : WallPacking) (hE : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2) (hF : ∀ i, FamOK i) : WallCert := by
  have hpi := Real.pi_gt_d4
  refine ⟨fCirc, measurable_fCirc, fCirc_periodic, ae_w_le hb hE hF, fun τ => ⟨stepA_nonneg _ _, ?_⟩, ?_, ?_⟩
  · refine (stepA_le (V := 3930590) pieces_top _).trans ?_
    norm_num
  · have h := integral_fCirc 3540000
    have h1 : (tot 3540000 0 pieces : ℝ) ≤ 66599800000000000 := by exact_mod_cast pieces_tot1
    have e : ((3540000 : ℕ) : ℝ) / 10 ^ 7 = 0.3540 := by norm_num
    rw [e] at h
    refine h.trans ?_
    generalize (tot 3540000 0 pieces : ℝ) = t at h1
    norm_num at h1 hpi ⊢
    linarith
  · have h := integral_fCirc 3750000
    have h1 : (tot 3750000 0 pieces : ℝ) ≤ 11047600000000000 := by exact_mod_cast pieces_tot2
    have e : ((3750000 : ℕ) : ℝ) / 10 ^ 7 = 0.3750 := by norm_num
    rw [e] at h
    refine h.trans ?_
    generalize (tot 3750000 0 pieces : ℝ) = t at h1
    norm_num at h1 hpi ⊢
    linarith
end
end E99Hoop
end

section -- E99Hoop.Wall.FamilyNumbers
open Real
namespace E99Hoop
namespace Fam
theorem fam10_key : fam10.map key = [(6, 1, 1, 120228722617, 24000000000000), (6, 2, 2, 104104392871, 34465711371060), (6, 3, 5, 59655919148, 39301133266412)] := by decide +kernel
theorem fam10_cost (hB : ListBound) : Cert.FamCost 1 0 0.35978 8.79 0.00262 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam10_check fam10_key (N := 1) (n := 100000000 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam41_key : fam41.map key = [(2, 1, 1, 143243598003, 144519517962663), (3, 2, 2, 176737205661, 229787850742857), (1, 1, 1, 202031597469, 84000000000003)] := by decide +kernel
theorem fam41_cost (hB : ListBound) : Cert.FamCost 4 1 0.35904 28.98 0.00099 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam41_check fam41_key (N := 21) (n := 458257570 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam31_key : fam31.map key = [(3, 1, 1, 121724342030, 140444712302017), (4, 2, 2, 173300753357, 189467329837997), (4, 3, 2, 195844418222, 101098015272585)] := by decide +kernel
theorem fam31_cost (hB : ListBound) : Cert.FamCost 3 1 0.36718 25.98 0.00092 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam31_check fam31_key (N := 13) (n := 360555128 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam52_key : fam52.map key = [(2, 1, 1, 523628902002, 336979992043542), (1, 1, 1, 243774791922, 180979992043548)] := by decide +kernel
theorem fam52_cost (hB : ListBound) : Cert.FamCost 5 2 0.36291 24.86 0.00093 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam52_check fam52_key (N := 39) (n := 624499800 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam21_key : fam21.map key = [(3, 1, 1, 139375935912, 105166010530855), (2, 1, 1, 110221417802, 42478067948920), (3, 2, 3, 134390811222, 104000000039651)] := by decide +kernel
theorem fam21_cost (hB : ListBound) : Cert.FamCost 2 1 0.37045 14.70 0.00154 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam21_check fam21_key (N := 7) (n := 264575132 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam32_key : fam32.map key = [(3, 1, 1, 218680790827, 263263139544460), (2, 1, 1, 242746272093, 204146791137356), (3, 2, 1, 123167092972, 138205237272608), (1, 1, 1, 49257305904, 32000000056616)] := by decide +kernel
theorem fam32_cost (hB : ListBound) : Cert.FamCost 3 2 0.36833 35.77 0.00067 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam32_check fam32_key (N := 19) (n := 435889895 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam43_key : fam43.map key = [(2, 1, 1, 240277862444, 342656261457325), (1, 1, 1, 263969896958, 219735130874215)] := by decide +kernel
theorem fam43_cost (hB : ListBound) : Cert.FamCost 4 3 0.37833 26.70 0.00051 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam43_check fam43_key (N := 37) (n := 608276254 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem fam11_key : fam11.map key = [(7, 3, 0, 1313, -16800)] := by decide +kernel
theorem fam11_cost (hB : ListBound) : Cert.FamCost 1 1 0.37440 6.16 0.00264 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam11_check fam11_key (N := 3) (n := 173205081 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)
theorem families_cost (hB : ListBound) :
    Cert.FamCost 1 0 0.35978 8.79 0.00262 ∧
      Cert.FamCost 4 1 0.35904 28.98 0.00099 ∧
      Cert.FamCost 3 1 0.36718 25.98 0.00092 ∧
      Cert.FamCost 5 2 0.36291 24.86 0.00093 ∧
      Cert.FamCost 2 1 0.37045 14.70 0.00154 ∧
      Cert.FamCost 3 2 0.36833 35.77 0.00067 ∧
      Cert.FamCost 4 3 0.37833 26.70 0.00051 ∧
      Cert.FamCost 1 1 0.37440 6.16 0.00264 :=
  ⟨fam10_cost hB, fam41_cost hB, fam31_cost hB, fam52_cost hB, fam21_cost hB, fam32_cost hB, fam43_cost hB, fam11_cost hB⟩
end Fam
end E99Hoop
end

section -- E99Hoop.Zigzag.CountTile
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Wc
open Exchange
noncomputable section
def low : Set R2d := {z | z 1 < 0}
theorem measurableSet_low : MeasurableSet low := by
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  exact c1 measurableSet_Iio
def rmp (T K : ℝ) (z : R2d) : ℝ := ramp T K (-z 1)
theorem continuous_rmp (T K : ℝ) : Continuous (rmp T K) := (continuous_ramp T K).comp (by fun_prop)
theorem rmp_nonneg (T K : ℝ) (z : R2d) : 0 ≤ rmp T K z := ramp_nonneg _ _ _
theorem rmp_le_one (T K : ℝ) (z : R2d) : rmp T K z ≤ 1 := ramp_le_one _ _ _
theorem integrableOn_rmp (T K : ℝ) {S : Set R2d} (hS : volume S ≠ ⊤) : IntegrableOn (rmp T K) S := by
  refine Measure.integrableOn_of_bounded (M := 1) hS (continuous_rmp T K).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rmp_nonneg T K z)]
  exact rmp_le_one T K z
def kink (k : ℝ) (x : R2d) : ℝ := if |-x 1 - k| ≤ 2 then 1 else 0
theorem kink_nonneg (k : ℝ) (x : R2d) : 0 ≤ kink k x := by
  unfold kink
  split_ifs <;> norm_num
variable {θ : ℝ} {P : Set R2d}
theorem cell_ne_top (h : Tile θ P) (x : R2d) : volume (cellAt P x) ≠ ⊤ := by
  rw [h.volume_cellAt]
  exact ENNReal.ofReal_ne_top
theorem tile_any (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : R2d) :
    ∫ z in cellAt P x, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + 1 / K := by
  have e : ∫ z in cellAt P x, rmp T K z = ∫ w in P, ramp T K (-(x 1 + w 1)) := Tile.integral_cellAt x fun y => ramp T K (-y)
  rw [e]
  have h1 : ∫ w in P, ramp T K (-(x 1 + w 1)) ≤ ∫ _w in P, (ramp T K (-x 1) + 1 / K) := by
    refine setIntegral_mono_on (h.integrableOn_ramp T K _) (h.integrableOn_const' _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).1]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  have h4 : √3 / 2 * (1 / K) ≤ 1 / K := mul_le_of_le_one_left (by positivity) half_sqrt3_le
  linarith
theorem tile_upper (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : R2d) :
    ∫ z in cellAt P x, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + (kink T x + kink (T + K) x) * (1 / K) := by
  have p0 : 0 ≤ 1 / K := by positivity
  have any := tile_any h (T := T) hK x
  by_cases c1 : |-x 1 - T| ≤ 2
  · have c3 : kink T x = 1 := if_pos c1
    have c4 := mul_nonneg (kink_nonneg (T + K) x) p0
    rw [c3, add_mul, one_mul]
    linarith
  · by_cases c2 : |-x 1 - (T + K)| ≤ 2
    · have c3 : kink (T + K) x = 1 := if_pos c2
      have c4 := mul_nonneg (kink_nonneg T x) p0
      rw [c3, add_mul, one_mul]
      linarith
    · have c3 : kink T x = 0 := if_neg c1
      have c4 : kink (T + K) x = 0 := if_neg c2
      rw [c3, c4, h.mean_affine hK (not_le.1 c1) (not_le.1 c2), add_zero, zero_mul, add_zero]
      exact le_rfl
theorem half_tile (h : Tile θ P) {x : R2d} (hx : x 1 = 0) : volume.real (cellAt P x ∩ low) ≤ √3 / 4 := by
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  have m1 : MeasurableSet (P ∩ low) := h.meas.inter measurableSet_low
  have e1 : cellAt P x ∩ low = (fun z => z - x) ⁻¹' (P ∩ low) := by
    ext z
    simp only [cellAt, low, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, PiLp.sub_apply, hx, sub_zero]
  have e2 : volume (cellAt P x ∩ low) = volume (P ∩ low) := by
    rw [e1, (measurePreserving_sub_right volume x).measure_preimage m1.nullMeasurableSet]
  have e3 : volume ((fun z : R2d => -z) ⁻¹' (P ∩ low)) = volume (P ∩ low) :=
    (Measure.measurePreserving_neg (volume : Measure R2d)).measure_preimage m1.nullMeasurableSet
  have f1 : volume (P ∩ low) ≠ ⊤ := ne_top_of_le_ne_top h.volume_ne_top (measure_mono Set.inter_subset_left)
  have hd : Disjoint (P ∩ low) ((fun z : R2d => -z) ⁻¹' (P ∩ low)) := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : z 1 < 0 := h1
    have h2' : (-z) 1 < 0 := h2
    rw [PiLp.neg_apply] at h2'
    linarith
  have hsub : (P ∩ low) ∪ ((fun z : R2d => -z) ⁻¹' (P ∩ low)) ⊆ P := by
    rintro z (hz | hz)
    · exact hz.1
    · have := h.symm _ hz.1
      rwa [neg_neg] at this
  have h1 := measureReal_mono (μ := volume) hsub h.volume_ne_top
  rw [measureReal_union hd (measurable_neg m1) f1 (by rw [e3]; exact f1), h.real, measureReal_def, measureReal_def, e3] at h1
  rw [measureReal_def, e2]
  linarith
def onRow (x : R2d) : ℝ := if x 1 = 0 then 1 else 0
theorem site_le (h : Tile θ P) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (x : R2d) :
    ∫ z in cellAt P x ∩ low, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + (kink T x + kink (T + K) x) * (1 / K) - √3 / 4 * onRow x := by
  have f0 := cell_ne_top h x
  by_cases hx : x 1 = 0
  · have f1 : volume (cellAt P x ∩ low) ≠ ⊤ := ne_top_of_le_ne_top f0 (measure_mono Set.inter_subset_left)
    have h1 : ∫ z in cellAt P x ∩ low, rmp T K z ≤ ∫ _z in cellAt P x ∩ low, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_rmp T K f1) (integrableOn_const f1) ((h.measurableSet_cellAt x).inter measurableSet_low) fun z _ => rmp_le_one T K z
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have h2 := half_tile h hx
    have h3 : onRow x = 1 := if_pos hx
    have h4 : ramp T K (-x 1) = 1 := ramp_eq_one hK (by rw [hx]; linarith)
    have h5 : 0 ≤ (kink T x + kink (T + K) x) * (1 / K) := mul_nonneg (add_nonneg (kink_nonneg _ _) (kink_nonneg _ _)) (by positivity)
    rw [h3, h4]
    linarith
  · have h3 : onRow x = 0 := if_neg hx
    have h1 : ∫ z in cellAt P x ∩ low, rmp T K z ≤ ∫ z in cellAt P x, rmp T K z :=
      setIntegral_mono_set (integrableOn_rmp T K f0) (Filter.Eventually.of_forall fun z => rmp_nonneg T K z)
        (Filter.Eventually.of_forall fun z hz => hz.1)
    have h2 := tile_upper h (T := T) hK x
    rw [h3]
    linarith
theorem sum_kink_le {A : Finset R2d} (hA : Sep (A : Set R2d)) {N : ℝ} (hN : 0 ≤ N) (h : ∀ x ∈ A, -1 ≤ x 0 ∧ x 0 ≤ N + 1) (k : ℝ) :
    ∑ x ∈ A, kink k x ≤ 7 * (N + 3) := by
  classical
  have h1 : ((A.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 2 + 1) * (4 + 1)) := by
    refine card_rect_le (x₀ := -1) (y₀ := -k - 2) (hA.mono fun x hx => (Finset.mem_filter.1 hx).1) (by linarith) (by norm_num) fun x hx => ?_
    obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
    obtain ⟨h2, h3⟩ := h x hx
    rw [abs_le] at hk
    exact ⟨⟨h2, by linarith⟩, by linarith [hk.2], by linarith [hk.1]⟩
  have h2 : ∑ x ∈ A, kink k x = ((A.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) := by
    unfold kink
    rw [Finset.sum_boole]
  rw [h2]
  linarith
theorem sites_sum (h : Tile θ P) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) {A : Finset R2d} (hA : Sep (A : Set R2d))
    (hx : ∀ x ∈ A, -1 ≤ x 0 ∧ x 0 ≤ N + 1) :
    ∑ x ∈ A, ∫ z in cellAt P x ∩ low, rmp T K z ≤ √3 / 2 * ∑ x ∈ A, ramp T K (-x 1) + (14 * (N / K) + 42) - √3 / 4 * ∑ x ∈ A, onRow x := by
  have k0 : 0 < K := by linarith
  refine (Finset.sum_le_sum fun x _ => site_le h hT k0 x).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
  have h1 := sum_kink_le hA hN hx T
  have h2 := sum_kink_le hA hN hx (T + K)
  have h3 : (∑ x ∈ A, kink T x + ∑ x ∈ A, kink (T + K) x) * (1 / K) ≤ (14 * N + 42) * (1 / K) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : (14 * N + 42) * (1 / K) = 14 * (N / K) + 42 * (1 / K) := by ring
  have h5 : 1 / K ≤ 1 := (div_le_one k0).2 hK
  linarith
end
end Wc
end Zigzag
end E99Hoop
end

section -- E99Hoop.Exchange.FiniteWall
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
theorem stretchCost_zero (X : Set R2d) (T K s : ℝ) : stretchCost X T K s 0 = 0 := by
  have h : strip X s 0 (T + K) = ∅ := by
    ext p
    simp only [strip, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, h1, h2, -⟩
    linarith
  rw [stretchCost, h, finsum_mem_empty]
  ring
theorem le_cost_pieces {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K N a : ℝ} (hN : 0 ≤ N) (h : ∀ s, a < stretchCost X T K s N) (s : ℝ) (n : ℕ) :
    n * a ≤ stretchCost X T K s (n * N) := by
  induction n with
  | zero => simp [stretchCost_zero]
  | succ n ih =>
    have h1 := stretchCost_add hs hy T K s (N := n * N) (N' := N) (by positivity) hN
    have h2 := h (s + n * N)
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul, ← h1]
    linarith
theorem exists_cheap (τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (T K : ℝ) (o : R2d) (X : Set R2d), 2 ≤ T ∧ 1 ≤ K ∧ 1 / ε ≤ K ∧ IsWallBelow (unitLattice τ o) X T ∧
    ∀ N : ℝ, 1 ≤ N → ∃ s : ℝ, stretchCost X T K s N ≤ (w τ + ε) * N := by
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc, hcw⟩ := exists_lt_of_csInf_lt (wallCosts_nonempty τ) (show sInf (wallCosts τ) < w τ + δ from lt_add_of_pos_right _ hδ0)
  have hc0 : 0 ≤ c := (w_nonneg τ).trans (csInf_le (bddBelow_wallCosts τ) hc)
  obtain ⟨o, X, hX⟩ := hc
  obtain ⟨T₀, -, -, -, hT₀, -, -, -, -, hw₀, -⟩ := hX 1 one_pos 1
  set T := max T₀ 2 with hT
  set K := max 1 (max (1 / ε) (54 / δ)) with hK
  have hT2 : 2 ≤ T := le_max_right _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKε : 1 / ε ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKδ : 54 / δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hwT : IsWallBelow (unitLattice τ o) X T := hw₀.mono (le_max_left _ _)
  refine ⟨T, K, o, X, hT2, hK1, hKε, hwT, fun N hN => ?_⟩
  by_contra hno
  push Not at hno
  have hexp : ∀ s, (c + 6 * δ) * N < stretchCost X T K s N := fun s => by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by linarith)) (hno s)
    rw [hδ] at hcw ⊢
    linarith
  set Q := 4 * (N + 1) * (T + K + 1) + (c + 6 * δ) * N with hQ
  set M := max 1 (max (54 / δ) (max (54 * (T + K) / δ) (Q / δ + 1))) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 54 / δ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 54 * (T + K) / δ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : Q / δ + 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨T', K', s, N', hT', hK', hN', hMK, hMN, hw', hcost⟩ := hX δ hδ0 M
  have hK'1 : 1 ≤ K' := hM1.trans hMK
  have hMN' : M ≤ N' := by
    refine le_trans ?_ hMN
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hmin : IsWallBelow (unitLattice τ o) X (min T T') := by
    rcases le_total T T' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h1 := (abs_le.1 (stretchChange_explicit (T := T) (K := K) (T' := T') (K' := K') s hmin (le_min (by linarith) hT') (min_le_left _ _) (min_le_right _ _)
    hK1 hK'1 hN'.le)).2
  have a1 : 54 * (1 / K) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hKδ
    linarith
  have a2 : 54 * (1 / K') ≤ δ := by
    have := hM2.trans hMK
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at this
    linarith
  have a3 : 54 * (T' + K' + 1) ≤ δ * N' := by
    rw [div_le_iff₀ hδ0] at hM2
    have h2 := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ T' + K' + 1 by linarith)
    have h3 := mul_le_mul_of_nonneg_left hMN hδ0.le
    linarith
  have a4 : 54 * (T + K) ≤ δ * N' := by
    have := hM3.trans hMN'
    rw [div_le_iff₀ hδ0] at this
    linarith
  have a5 := mul_le_mul_of_nonneg_right a1 hN'.le
  have a6 := mul_le_mul_of_nonneg_right a2 hN'.le
  have h2 : stretchCost X T K s N' ≤ (c + 5 * δ) * N' := by linarith
  have hN0 : 0 < N := by linarith
  set n := ⌊N' / N⌋₊ with hn
  have hn1 : n * N ≤ N' := by
    have := Nat.floor_le (div_nonneg hN'.le hN0.le)
    rwa [le_div_iff₀ hN0] at this
  have hn2 : N' < (n + 1) * N := by
    have := Nat.lt_floor_add_one (N' / N)
    rwa [div_lt_iff₀ hN0] at this
  have h3 := le_cost_pieces hwT.1 hwT.2.1 hN0.le hexp s n
  have h4 := stretchCost_add hwT.1 hwT.2.1 T K s (N := n * N) (N' := N' - n * N) (by positivity) (by linarith)
  rw [add_sub_cancel] at h4
  have h5 := Rep.le_stretchCost (s := s + n * N) hwT.1 hwT.2.1 (T := T) (K := K) (show 0 ≤ N' - n * N by linarith) (by linarith) (by linarith)
  have h6 : 4 * (N' - n * N + 1) * (T + K + 1) ≤ 4 * (N + 1) * (T + K + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 := mul_le_mul_of_nonneg_left (show N' - N ≤ n * N by linarith) (show 0 ≤ c + 6 * δ by linarith)
  have h8 : Q + δ ≤ δ * N' := by
    have := mul_le_mul_of_nonneg_left (hM4.trans hMN') hδ0.le
    rwa [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at this
  have h9 : (c + 6 * δ) * (N' - N) = (c + 5 * δ) * N' + δ * N' - (c + 6 * δ) * N := by ring
  have h10 : (n : ℝ) * ((c + 6 * δ) * N) = (c + 6 * δ) * (n * N) := by ring
  linarith
theorem finiteWall : FiniteWall := by
  classical
  intro τ ε hε
  obtain ⟨T, K, o, X, hT, hK, hKε, hX, hcheap⟩ := exists_cheap τ (show 0 < ε / 32 by positivity)
  have k0 : 0 < K := by linarith
  refine ⟨T, T, 6 * K + 20, o, X, hT, le_rfl, by linarith, hX, fun P hP N hN => ?_⟩
  obtain ⟨s, hs⟩ := hcheap N hN
  refine ⟨s, T, le_rfl, le_rfl, ?_⟩
  have hN0 : 0 < N := by linarith
  have hfin := strip_finite hX.1 hX.2.1 s N (T + K)
  set S := hfin.toFinset with hS
  have mS : ∀ p, p ∈ S ↔ p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -(T + K) ≤ p 1 := fun p => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  have h1 := lattice_side (o := o) hP hT hK s hN0.le (S.filter fun p => p 1 < -T) fun x hx => by
    obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h3, h4, h5, h6⟩ := (mS x).1 hx
    exact ⟨(hX.2.2 x h2).1 h3, ⟨h4, h5.le⟩, h6, h2⟩
  have hncard : ((strip X s N T).ncard : ℝ) = ∑ p ∈ S.filter (fun p => ¬p 1 < -T), ramp T K (-p 1) := by
    have h2 : strip X s N T = ↑(S.filter fun p => ¬p 1 < -T) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, mS, not_lt]
      constructor
      · rintro ⟨h3, h4, h5, h6⟩
        exact ⟨⟨h3, h4, h5, by linarith⟩, h6⟩
      · rintro ⟨⟨h3, h4, h5, -⟩, h6⟩
        exact ⟨h3, h4, h5, h6⟩
    rw [h2, Set.ncard_coe_finset, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
    · simp
    · exact ramp_eq_one k0 (by linarith [not_lt.1 (Finset.mem_filter.1 hp).2])
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p 1 < -T) fun p => ramp T K (-p 1)
  rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hS, ← hsplit, ← hncard, mul_add] at hs
  have h2 : 15 * (N / K) ≤ 15 / 32 * ε * N := by
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)] at hKε
    have h3 : N / K ≤ ε / 32 * N := by
      rw [div_le_iff₀ k0]
      nlinarith
    linarith
  have h3 : 0 < ε * N := by positivity
  linarith
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.BareRim
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def rimO : R2d := !₂[0, -1]
def rimBare : Set R2d := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ (p ∈ unitLattice (π / 6) rimO ∧ p 1 ≤ -1)}
theorem hasRow_rimBare : HasRow rimBare := fun m => Or.inl ⟨m, rfl⟩
theorem sep_rimBare : Sep rimBare := by
  have far : ∀ p q : R2d, p 1 = 0 → q 1 ≤ -1 → 1 ≤ dist p q := by
    intro p q hp hq
    have h2 : (1 : ℝ) ≤ dist p q ^ 2 := by
      rw [dist_sq_eq p q, hp]
      nlinarith [sq_nonneg (p 0 - q 0)]
    exact (one_le_sq_iff₀ dist_nonneg).1 h2
  rintro p (⟨m, rfl⟩ | ⟨hp, hp1⟩) q (⟨k, rfl⟩ | ⟨hq, hq1⟩) hne
  · have hmk : m ≠ k := fun h => hne (by rw [h])
    have h1 : (1 : ℝ) ≤ dist (!₂[(m : ℝ), 0] : R2d) !₂[(k : ℝ), 0] ^ 2 := by
      rw [dist_sq_eq]
      have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
        have h4 : m - k ≠ 0 := sub_ne_zero.2 hmk
        have h5 : 0 < (m - k) ^ 2 := by positivity
        linarith [Int.add_one_le_of_lt h5]
      have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
      simpa using h3
    exact (one_le_sq_iff₀ dist_nonneg).1 h1
  · exact far _ _ (by simp) hq1
  · rw [dist_comm]
    exact far _ _ (by simp) hp1
  · exact sep_unitLattice _ _ p hp q hq hne
theorem isWall_rimBare : IsWallBelow (unitLattice (π / 6) rimO) rimBare 1 := by
  refine ⟨sep_rimBare, ?_, fun p hp => ⟨?_, fun h => Or.inr ⟨h, hp.le⟩⟩⟩
  · rintro p (⟨m, rfl⟩ | ⟨-, hp⟩)
    · simp
    · linarith
  · rintro (⟨m, rfl⟩ | ⟨h, -⟩)
    · simp at hp
      linarith
    · exact h
theorem sqrt3_mem_latVec (m : ℤ) : (!₂[(m : ℝ) * √3, 0] : R2d) ∈ latVec (π / 6) := by
  rw [mem_latVec]
  refine ⟨2 * m, -m, ?_⟩
  have h1 : π / 6 + π / 3 = π / 2 := by ring
  rw [h1]
  apply ext2
  · simp [Real.cos_pi_div_six]
    ring
  · simp [Real.sin_pi_div_six]
    ring
theorem mem_rimO_iff {τ : ℝ} {p : R2d} : p + rimO ∈ unitLattice τ rimO ↔ p ∈ unitLattice τ 0 := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_cancel_right, sub_zero]
theorem rimBare_double {T K : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (n : ℕ) :
    stretchCost rimBare (T + 1) K (-n) (2 * n) ≤ 2 * ((3 - √3) / 4 * n + 13 * (n / K + T + K + 1)) := by
  classical
  have k0 : 0 < K := by linarith
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set k : ℕ := ⌊(n : ℝ) / √3⌋₊ with hk
  have hk1 : (k : ℝ) * √3 ≤ n := by
    have := Nat.floor_le (show 0 ≤ (n : ℝ) / √3 by positivity)
    rwa [le_div_iff₀ h30] at this
  have hk2 : (n : ℝ) ≤ (k + 1) * √3 := by
    have := (Nat.lt_floor_add_one ((n : ℝ) / √3)).le
    rwa [div_le_iff₀ h30] at this
  have inj : ∀ c : ℝ, c ≠ 0 → Function.Injective fun m : ℤ => (!₂[(m : ℝ) * c, 0] : R2d) := fun c hc a b h => by
    have h1 := congrArg (fun p : R2d => p 0) h
    simp only [Matrix.cons_val_zero] at h1
    exact_mod_cast mul_right_cancel₀ hc h1
  set Z₀ : Finset R2d := (Finset.Ico (-(k : ℤ)) k).image fun m : ℤ => (!₂[(m : ℝ) * √3, 0] : R2d) with hZ₀
  have hZcard : (Z₀.card : ℝ) = 2 * k := by
    rw [hZ₀, Finset.card_image_of_injective _ (inj _ h30.ne'), Int.card_Ico]
    have : ((k : ℤ) - -(k : ℤ)).toNat = 2 * k := by omega
    rw [this]
    push_cast
    ring
  have hZ : ∀ p ∈ Z₀, p ∈ unitLattice (π / 6) 0 ∧ -(n : ℝ) ≤ p 0 ∧ p 0 < n ∧ p 1 = 0 := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hm
    have h6 : -(k : ℝ) ≤ m := by exact_mod_cast h4
    have h7 : (m : ℝ) < k := by exact_mod_cast h5
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_unitLattice_iff_sub, sub_zero]
      exact sqrt3_mem_latVec m
    · change -(n : ℝ) ≤ (m : ℝ) * √3
      have := mul_le_mul_of_nonneg_right h6 h30.le
      linarith
    · change (m : ℝ) * √3 < n
      have := mul_lt_mul_of_pos_right h7 h30
      linarith
    · rfl
  have half := half_sum_ge (π / 6) hT hK hn Z₀ hZ
  have hbf := strip_finite (isWall_bare (π / 6)).1 (isWall_bare (π / 6)).2.1 (-n) (2 * n) (T + K)
  rw [finsum_mem_eq_finite_toFinset_sum _ hbf] at half
  set H := ∑ p ∈ hbf.toFinset, ramp T K (-p 1) with hH
  have hXf := strip_finite isWall_rimBare.1 isWall_rimBare.2.1 (-n) (2 * n) (T + 1 + K)
  set R : Finset R2d := (Finset.Ico (-(n : ℤ)) n).image fun m : ℤ => (!₂[(m : ℝ) * 1, 0] : R2d) with hR
  set Q : Finset R2d := hbf.toFinset.image fun p => p + rimO with hQ
  have o0 : ∀ p : R2d, (p + rimO) 0 = p 0 := fun p => by simp [rimO]
  have o1 : ∀ p : R2d, (p + rimO) 1 = p 1 - 1 := fun p => by simp [rimO]; ring
  have hR1 : ∀ p ∈ R, p 1 = 0 := by
    intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    rfl
  have hQ1 : ∀ p ∈ Q, p 1 ≤ -1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have := ((hbf.mem_toFinset).1 hq).1.2
    rw [o1]
    linarith
  have hdis : Disjoint R Q := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h4 := hR1 p hp
    have h5 := hQ1 p hp'
    linarith
  have hsub : R ∪ Q ⊆ hXf.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hm
      have h6 : -(n : ℝ) ≤ m := by exact_mod_cast h4
      have h7 : (m : ℝ) < n := by exact_mod_cast h5
      refine ⟨Or.inl ⟨m, by rw [mul_one]⟩, ?_, ?_, ?_⟩
      · change -(n : ℝ) ≤ (m : ℝ) * 1
        linarith
      · change (m : ℝ) * 1 < -n + 2 * n
        linarith
      · change -(T + 1 + K) ≤ (0 : ℝ)
        linarith
    · have h8 := hQ1 p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨h4, -⟩, h5, h6, h7⟩ := (hbf.mem_toFinset).1 hq
      refine ⟨Or.inr ⟨mem_rimO_iff.2 h4, h8⟩, ?_, ?_, ?_⟩
      · rw [o0]
        exact h5
      · rw [o0]
        exact h6
      · rw [o1]
        linarith
  have hsum : 2 * (n : ℝ) + H ≤ ∑ᶠ p ∈ strip rimBare (-n) (2 * n) (T + 1 + K), ramp (T + 1) K (-p 1) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hXf]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ramp_nonneg _ _ _)
    rw [Finset.sum_union hdis]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hR, Finset.card_image_of_injective _ (inj 1 one_ne_zero), Int.card_Ico]
        have : ((n : ℤ) - -(n : ℤ)).toNat = 2 * n := by omega
        rw [this]
        push_cast
        ring
      · rw [hR1 p hp]
        exact ramp_eq_one k0 (by linarith)
    · rw [hQ, Finset.sum_image fun p _ q _ h => add_right_cancel h]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [o1]
      unfold ramp
      congr 3
      ring
  have h4 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ √3 / 2)
  have h5 : 0 ≤ (n : ℝ) / K := by positivity
  rw [hZcard] at half
  unfold stretchCost
  have h6 : √3 / 2 * (2 * n + H) = √3 * n + √3 / 2 * H := by ring
  rw [h6] at h4
  linarith
theorem rimBare_finite {T K : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (n : ℕ) :
    ∃ s : ℝ, (s = 0 ∨ s = -n) ∧ stretchCost rimBare (T + 1) K s n ≤ (3 - √3) / 4 * n + 13 * (n / K + T + K + 1) :=
  exists_half isWall_rimBare.1 isWall_rimBare.2.1 (T + 1) K (Nat.cast_nonneg n) (rimBare_double hT hK n)
theorem cStarUpper_mem : (3 - √3) / 4 ∈ rimCosts (π / 6) := by
  refine ⟨rimO, rimBare, hasRow_rimBare, costLE_of_finite (T₁ := 0 + 1) (C := 13) isWall_rimBare zero_le_one (by norm_num) (by norm_num) fun K hK M => ?_⟩
  obtain ⟨s, -, h⟩ := rimBare_finite le_rfl hK ⌈M⌉₊
  refine ⟨s, ⌈M⌉₊, Nat.le_ceil M, h.trans (le_of_eq ?_)⟩
  ring
theorem cStarUpper (h : WallPacking) : CStarUpper :=
  csInf_le ((h.bddBelow (π / 6)).mono (rimCosts_subset _)) cStarUpper_mem
end
end E99Hoop
end

section -- E99Hoop.Slim.S08.New.SubList
open scoped EuclideanGeometry
open Real Filter Finset
namespace E99Hoop.Slim.S08
noncomputable section
structure SubValid {ι : Type} (τ : ℝ) {m : ℕ} (φ : ℤ × ℤ →+ ZMod m) (W : ι → Tmpl) : Prop where
  sep : ∀ i, Sep ((W i).A : Set R2d)
  lo_nonneg : ∀ i, 0 ≤ (W i).lo
  lo_le : ∀ i, (W i).lo ≤ (W i).hi
  low : ∀ i, ∀ a ∈ (W i).A, ht τ a ≤ (W i).lo
  high : ∀ i, ∀ a ∈ (W i).A, ∀ c : ℤ × ℤ, c ∉ (W i).Z → dist a (site0 c) < 1 → (W i).hi ≤ ht τ (site0 c)
  apart : ∀ i i', ∀ c : ℤ × ℤ, φ c = 0 → (i = i' → c ≠ 0) → ∀ a ∈ (W i).A, ∀ a' ∈ (W i').A, dist (a - a') (site0 c) < 1 →
    (W i).hi - ht τ (site0 c) ≤ (W i').lo ∨ (W i').hi ≤ (W i).lo - ht τ (site0 c)
def anc (S : Set R2d) (t : Tmpl) : Set R2d := {p ∈ S | t.lo < -p 1 ∧ -p 1 ≤ t.hi}
def kept {ι : Type} (τ : ℝ) (W : ι → Tmpl) (S : Set R2d) : Set R2d :=
  {x | x ∈ unitLattice τ 0 ∧ x 1 < 0 ∧ ∀ i, ∀ p ∈ anc S (W i), ∀ z ∈ (W i).Z, x ≠ p + rot τ (site0 z)}
def wall {ι : Type} (τ : ℝ) (W : ι → Tmpl) (S : Set R2d) : Set R2d := {x | x ∈ kept τ W S ∨ ∃ i, ∃ p ∈ anc S (W i), ∃ a ∈ (W i).A, x = p + rot τ a}
set_option maxHeartbeats 1000000 in
theorem subBound {n m : ℕ} [NeZero m] (φ : ℤ × ℤ →+ ZMod m) {τ : ℝ} (W : Fin n → Tmpl) (hτ : GoodTilt τ) (h : SubValid τ φ W) :
    √3 / 4 - (∑ i, (W i).gain * ((W i).hi - (W i).lo)) / m ∈ wallCosts τ := by
  classical
  have r0 (c : ℤ × ℤ) : rot τ (site0 c) = (c.1 : ℝ) • e τ + (c.2 : ℝ) • e (τ + π / 3) := by
    rw [site0, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3)]
  choose! g hg using fun p (hp : p ∈ unitLattice τ 0) => show ∃ c, p = rot τ (site0 c) from let ⟨a, b, h⟩ := hp; ⟨(a, b), by rw [r0, h, zero_add]⟩
  replace hg {p q} (hp : p ∈ unitLattice τ 0) (hq : q ∈ unitLattice τ 0) : q = p + rot τ (site0 (g q - g p)) := by
    have : rot τ (site0 (g q - g p)) = rot τ (site0 (g q)) - rot τ (site0 (g p)) := by
      simp only [r0, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      module
    rw [this, ← hg q hq, ← hg p hp, add_sub_cancel]
  obtain ⟨R, hR, hA, hZ⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all.2 fun i => (eventually_all_finset (W i).A).2 fun a _ =>
    eventually_ge_atTop ((W i).hi + ‖a‖)).and (eventually_all.2 fun i => (eventually_all_finset (W i).Z).2 fun z _ =>
    eventually_ge_atTop ((W i).hi + ‖site0 z‖)))).exists
  let S (u : ZMod m) := {p ∈ unitLattice τ 0 | φ (g p) = u}
  have fD (s N : ℝ) (i : Fin n) := depthSites_finite' τ 0 s N (W i).lo (W i).hi
  let D (s N : ℝ) (u : ZMod m) (i : Fin n) := (fD s N i).toFinset.filter fun p => φ (g p) = u
  have ct (s N : ℝ) (i : Fin n) : ((depthSites τ 0 s N (W i).lo (W i).hi).ncard : ℝ) = ∑ u, ((D s N u i).card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (fD s N i)]
    exact_mod_cast card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have e1 (p v : R2d) : (p + rot τ v) 1 = p 1 + ht τ v := by rw [PiLp.add_apply, rot_one]
  have key (u : ZMod m) : IsWallBelow (unitLattice τ 0) (wall τ W (S u)) R ∧ ∀ K s N : ℝ, 0 < K →
      ∑ᶠ p ∈ strip (bare τ) s N (R + K), ramp R K (-p 1) + ∑ i, ((D (s + R) (N + -(2 * R)) u i).card : ℝ) * (W i).A.card ≤
        ∑ᶠ p ∈ strip (wall τ W (S u)) s N (R + K), ramp R K (-p 1) + ∑ i, ((D (s - R) (N + 2 * R) u i).card : ℝ) * (W i).Z.card + 1 := by
    have nr {i p v} (hp : p ∈ anc (S u) (W i)) (hv : (W i).hi + ‖v‖ ≤ R) :
        -R ≤ (p + rot τ v) 1 ∧ p 0 - R ≤ (p + rot τ v) 0 ∧ (p + rot τ v) 0 ≤ p 0 + R := by
      have k (k : Fin 2) := abs_le.1 (norm_rot τ v ▸ PiLp.norm_apply_le (rot τ v) k : |(rot τ v) k| ≤ ‖v‖)
      simp only [PiLp.add_apply]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hp.2.1, hp.2.2, h.lo_nonneg i, k 0, k 1]
    have nk {i p a q} (hp : p ∈ anc (S u) (W i)) (ha : a ∈ (W i).A) (hq : q ∈ kept τ W (S u)) : 1 ≤ dist (p + rot τ a) q := by
      by_contra! hd
      have e := hg hp.1.1 hq.1
      have := h.high i a ha _ (fun hz => hq.2.2 i p hp _ hz e) (by rwa [e, dist_add_left, dist_rot] at hd)
      linarith [hp.2.2, hq.2.1, (congrArg (fun x : R2d => x 1) e).trans (e1 _ _)]
    have nn {i j p q a b} (hp : p ∈ anc (S u) (W i)) (ha : a ∈ (W i).A) (hq : q ∈ anc (S u) (W j)) (hb : b ∈ (W j).A)
        (hd : dist (p + rot τ a) (q + rot τ b) < 1) : i = j ∧ p = q ∧ a = b := by
      have e := hg hp.1.1 hq.1.1
      rw [e, add_assoc, dist_add_left, ← rot_add, dist_rot, dist_eq_norm, add_comm, ← sub_sub, ← dist_eq_norm] at hd
      by_cases c0 : i = j ∧ g q - g p = 0
      · obtain ⟨rfl, c0⟩ := c0
        have z : site0 0 = 0 := by simp [site0]
        rw [c0, z] at e hd
        rw [dist_zero_right, ← dist_eq_norm] at hd
        exact ⟨rfl, by simp [e, rot], (h.sep i).eq_of_dist_lt ha hb hd⟩
      · have := (congrArg (fun x : R2d => x 1) e).trans (e1 _ _)
        rcases h.apart i j _ (by rw [map_sub, hp.1.2, hq.1.2, sub_self]) (fun x y => c0 ⟨x, y⟩) a ha b hb hd with h1 | h1 <;>
          linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
    have hw : IsWallBelow (unitLattice τ 0) (wall τ W (S u)) R := by
      refine ⟨?_, ?_, fun x hx => ⟨?_, fun hL => Or.inl ⟨hL, by linarith, ?_⟩⟩⟩
      · rintro x (hx | ⟨i, p, hp, a, ha, rfl⟩) y (hy | ⟨j, q, hq, b, hb, rfl⟩) hne
        · exact sep_unitLattice τ 0 x hx.1 y hy.1 hne
        · rw [dist_comm]
          exact nk hq hb hx
        · exact nk hp ha hy
        · by_contra! hd
          obtain ⟨rfl, rfl, rfl⟩ := nn hp ha hq hb hd
          exact hne rfl
      · rintro x (hx | ⟨i, p, hp, a, ha, rfl⟩)
        · exact hx.2.1.le
        · linarith [e1 p a, h.low i a ha, hp.2.1]
      · rintro (hx | ⟨i, p, hp, a, ha, rfl⟩)
        · exact hx.1
        · linarith [(nr hp (hA i a ha)).1]
      · rintro i p hp z hz rfl
        linarith [(nr hp (hZ i z hz)).1]
    refine ⟨hw, fun K s N hK => ?_⟩
    have hB := strip_finite (isWall_bare τ).1 (isWall_bare τ).2.1 s N (R + K)
    have hX := strip_finite hw.1 hw.2.1 s N (R + K)
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hX]
    let P := univ.sigma fun i => D (s + R) (N + -(2 * R)) u i ×ˢ (W i).A
    let Q := univ.sigma fun i => D (s - R) (N + 2 * R) u i ×ˢ (W i).Z
    let I := P.image fun x => x.2.1 + rot τ x.2.2
    let O := insert 0 (Q.image fun x => x.2.1 + rot τ (site0 x.2.2))
    have mP {i p a} (hx : (⟨i, p, a⟩ : Σ _, _) ∈ P) : p ∈ latStretch τ 0 (s + R) (N + -(2 * R)) ∧ p ∈ anc (S u) (W i) ∧ a ∈ (W i).A := by
      simp only [P, D, mem_sigma, mem_product, mem_filter, Set.Finite.mem_toFinset] at hx
      exact ⟨hx.2.1.1.1, ⟨⟨hx.2.1.1.1.1, hx.2.1.2⟩, hx.2.1.1.2⟩, hx.2.2⟩
    have hk : ∀ q ∈ hB.toFinset \ O, q ∈ strip (kept τ W (S u)) s N (R + K) := by
      intro q hq
      simp only [O, Finset.mem_sdiff,Set.Finite.mem_toFinset, mem_insert, not_or] at hq
      obtain ⟨⟨⟨hL, h0⟩, h1⟩, hq, hO⟩ := hq
      refine ⟨⟨hL, h0.lt_of_ne fun h => hq (hτ q (by simpa using mem_unitLattice_iff_sub.1 hL) h), ?_⟩, h1⟩
      rintro i p hp z hz rfl
      have := nr hp (hZ i z hz)
      refine hO (mem_image.2 ⟨⟨i, p, z⟩, ?_, rfl⟩)
      simp only [Q, D, mem_sigma, mem_product, mem_filter, Set.Finite.mem_toFinset]
      exact ⟨mem_univ _, ⟨⟨⟨hp.1.1, by linarith, by linarith⟩, hp.2⟩, hp.1.2⟩, hz⟩
    have hN : ∀ x ∈ I, x ∈ strip (wall τ W (S u)) s N (R + K) ∧ ramp R K (-x 1) = 1 ∧ x ∉ hB.toFinset \ O := by
      intro x hx
      obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, hp, ha⟩ := mP hy
      have h2 := nr hp (hA i a ha)
      refine ⟨⟨Or.inr ⟨i, p, hp, a, ha, rfl⟩, ?_, ?_, ?_⟩, ramp_eq_one hK ?_, fun hx => ?_⟩
      iterate 4 linarith [h1.2.1, h1.2.2]
      have := nk hp ha (hk _ hx).1
      rw [dist_self] at this
      linarith
    have cP : (I.card : ℝ) = ∑ i, ((D (s + R) (N + -(2 * R)) u i).card : ℝ) * (W i).A.card := by
      rw [card_image_of_injOn]
      · simp [P]
      · rintro ⟨i, p, a⟩ hx ⟨j, q, b⟩ hy e
        obtain ⟨-, hp, ha⟩ := mP hx
        obtain ⟨-, hq, hb⟩ := mP hy
        obtain ⟨rfl, rfl, rfl⟩ := nn hp ha hq hb (by rw [show p + rot τ a = q + rot τ b from e, dist_self]; exact one_pos)
        rfl
    have cQ : (Q.card : ℝ) = ∑ i, ((D (s - R) (N + 2 * R) u i).card : ℝ) * (W i).Z.card := by simp [Q]
    have t1 := sum_le_sum_of_subset_of_nonneg (union_subset (fun x hx => hX.mem_toFinset.2 (hN x hx).1)
      fun x hx => hX.mem_toFinset.2 ⟨Or.inl (hk x hx).1, (hk x hx).2⟩) fun x _ _ => ramp_nonneg R K (-x 1)
    rw [sum_union (disjoint_left.2 fun x hx => (hN x hx).2.2), sum_congr rfl fun x hx => (hN x hx).2.1, sum_const, nsmul_one, cP] at t1
    have t2 := sum_inter_add_sum_sdiff hB.toFinset O fun x => ramp R K (-x 1)
    have t3 := sum_le_card_nsmul (hB.toFinset ∩ O) (fun x => ramp R K (-x 1)) 1 fun x _ => ramp_le_one _ _ _
    have t4 : ((hB.toFinset ∩ O).card : ℝ) ≤ Q.card + 1 := by
      exact_mod_cast (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
    rw [nsmul_one] at t3
    linarith
  by_contra hc
  have hc (u : ZMod m) := mt (fun x : CostLE _ (wall τ W (S u)) _ => ⟨0, _, x⟩) hc
  simp only [CostLE] at hc
  push Not at hc
  choose δ hδ M hM using hc
  obtain ⟨a, ha⟩ := Finite.exists_min δ
  obtain ⟨b, hb⟩ := Finite.exists_max M
  have h0 := hδ a
  obtain ⟨K, hK, hK1, hK2⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (M b)).and (eventually_ge_atTop (48 / δ a)))).exists
  choose! s _ hs using fun N (hN : (0 : ℝ) ≤ N) => bare_finite τ hR hK hN
  have lim := tendsto_finsetSum univ fun i _ => ((freq' hτ (h.lo_le i) (fun N => s N + R) (-(2 * R))).mul_const ((W i).A.card : ℝ)).sub
    ((freq' hτ (h.lo_le i) (fun N => s N - R) (2 * R)).mul_const ((W i).Z.card : ℝ))
  set G := ∑ i, (W i).gain * ((W i).hi - (W i).lo)
  rw [show _ = G from sum_congr rfl fun i _ => by rw [Tmpl.gain]; ring] at lim
  obtain ⟨N, hN, hN0, hN1, hN2⟩ := ((lim.eventually_const_lt (show G - δ a / 4 < G by linarith)).and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (M b * (R + K + 1))).and (eventually_ge_atTop (4 * (12 * (R + K + 1) + 1) / δ a))))).exists
  simp only [ct, mul_sum, sum_div, sum_mul, ← sum_sub_distrib] at hN
  rw [sum_comm] at hN
  have h3 := hs N hN0.le
  have h6 : √3 ≤ 2 := by rw [Real.sqrt_le_left] <;> norm_num
  have h7 : N / K ≤ δ a * N / 48 := by
    rw [div_le_iff₀ h0] at hK2
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [div_le_iff₀ h0] at hN2
  have t := hN.trans_le (sum_le_sum (g := fun _ => G / m - δ a / 2) fun u _ => by
    have h1 := hM u R K (s N) N hR (by linarith) hN0 ((hb u).trans hK1) ((mul_le_mul_of_nonneg_right (hb u) (by linarith)).trans hN1) (key u).1
    have h4 := mul_le_mul_of_nonneg_left ((key u).2 K (s N) N (by linarith)) (show 0 ≤ √3 / 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_right (ha u) hN0.le
    unfold stretchCost at h1 h3
    simp only [mul_div_right_comm _ _ N, mul_assoc, sum_sub_distrib, ← mul_sum]
    rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hN0]
    linarith)
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ (NeZero.ne (m : ℝ))] at t
  nlinarith [Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := m))]
end
end E99Hoop.Slim.S08
end

section -- E99Hoop.Exchange.BlockMove
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
namespace Blk
def rotL (θ : ℝ) : R2d ≃ₗᵢ[ℝ] R2d where
  toFun := rot θ
  invFun := rot (-θ)
  map_add' := rot_add θ
  map_smul' := fun c v => rot_smul θ c v
  left_inv := fun z => by
    have h := rot_rot_neg (-θ) z
    rwa [neg_neg] at h
  right_inv := fun z => rot_rot_neg θ z
  norm_map' := norm_rot θ
theorem coe_rotL (θ : ℝ) : (rotL θ : R2d → R2d) = rot θ := rfl
theorem vol_rot_preimage (θ : ℝ) (s : Set R2d) : volume (rot θ ⁻¹' s) = volume s :=
  MeasurePreserving.measure_preimage_equiv (f := (rotL θ).toMeasurableEquiv) (rotL θ).measurePreserving s
theorem rot_image_eq (θ : ℝ) (s : Set R2d) : rot θ '' s = rot (-θ) ⁻¹' s := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := rot_rot_neg (-θ) x
    rw [neg_neg] at h
    rwa [Set.mem_preimage, h]
  · exact fun hz => ⟨rot (-θ) z, hz, rot_rot_neg θ z⟩
theorem vol_rot_image (θ : ℝ) (s : Set R2d) : volume (rot θ '' s) = volume s := by
  rw [rot_image_eq, vol_rot_preimage]
theorem measurable_rot (θ : ℝ) : Measurable (rot θ) := (rotL θ).continuous.measurable
theorem rot_neg_rot (θ : ℝ) (z : R2d) : rot (-θ) (rot θ z) = z := by
  have h := rot_rot_neg (-θ) z
  rwa [neg_neg] at h
theorem rot_neg' (θ : ℝ) (z : R2d) : rot θ (-z) = -rot θ z := map_neg (rotL θ) z
theorem rot_mem_latVec {θ : ℝ} {v : R2d} (β : ℝ) (hv : v ∈ latVec θ) : rot β v ∈ latVec (θ + β) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) β]
theorem tile_rot {θ : ℝ} {P : Set R2d} (h : Tile θ P) (t : ℝ) : Tile (θ + t) (rot t '' P) where
  meas := by
    rw [rot_image_eq]
    exact measurable_rot _ h.meas
  symm := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, h.symm z hz, rot_neg' t z⟩
  small := by
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_rot]
    exact h.small z hz
  vol := by rw [vol_rot_image, h.vol]
  cover := by
    intro o z
    obtain ⟨x, hx, hz⟩ := h.cover (rot (-t) o) (rot (-t) z)
    refine ⟨rot t x, ?_, rot (-t) z - x, hz, ?_⟩
    · have h1 := rot_mem_unitLattice t hx
      rwa [rot_rot_neg] at h1
    · rw [rot_sub, rot_rot_neg]
  null := by
    intro v hv hv0
    have hv' : rot (-t) v ∈ latVec θ := by
      have h1 := rot_mem_latVec (-t) hv
      rwa [add_neg_cancel_right] at h1
    have hv0' : rot (-t) v ≠ 0 := by
      intro h1
      have h2 := norm_rot (-t) v
      rw [h1, norm_zero] at h2
      exact hv0 (norm_eq_zero.1 h2.symm)
    have h1 := h.null _ hv' hv0'
    refine le_antisymm ?_ zero_le
    rw [← h1, ← vol_rot_image t (P ∩ {z | z - rot (-t) v ∈ P})]
    refine measure_mono ?_
    rintro _ ⟨⟨z, hz, rfl⟩, y, hy, hyz⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have h2 : z - rot (-t) v = y := by
      have h3 := congrArg (rot (-t)) hyz
      rw [rot_neg_rot, rot_sub, rot_neg_rot] at h3
      exact h3.symm
    rw [Set.mem_ofPred_eq, h2]
    exact hy
def mo (q : R2d) (θ : ℝ) (c x : R2d) : R2d := q + rot θ (x - c)
theorem mo_sub (q : R2d) (θ : ℝ) (c x y : R2d) : mo q θ c x - mo q θ c y = rot θ (x - y) := by
  rw [mo, mo, add_sub_add_left_eq_sub, ← rot_sub, sub_sub_sub_cancel_right]
theorem vol_mo_preimage (q : R2d) (θ : ℝ) (c : R2d) (s : Set R2d) : volume (mo q θ c ⁻¹' s) = volume s := by
  have h1 : mo q θ c ⁻¹' s = (fun x => x - c) ⁻¹' (rot θ ⁻¹' ((fun x => q + x) ⁻¹' s)) := rfl
  have h2 : (fun x : R2d => x - c) = fun x => x + -c := by
    funext x
    exact sub_eq_add_neg x c
  rw [h1, h2, measure_preimage_add_right, vol_rot_preimage, measure_preimage_add]
theorem mo_mem {τ τ' : ℝ} {q c o x : R2d} (hq : q ∈ unitLattice τ o) (hx : x ∈ unitLattice τ' c) : mo q (τ - τ') c x ∈ unitLattice τ o := by
  refine add_mem_unitLattice hq ?_
  have h := rot_mem_latVec (τ - τ') (mem_unitLattice_iff_sub.1 hx)
  rwa [add_sub_cancel] at h
theorem exists_motion {τ : ℝ} (hτ : GoodTilt τ) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℝ, 0 ≤ R → ∃ ρ > 0, ∀ (τ' : ℝ) (o o' : R2d) (s : ℝ), |τ' - τ| ≤ ρ →
      ∃ (a : ℝ) (q c : R2d), s ≤ a ∧ a ≤ s + S ∧ (∀ x ∈ unitLattice τ' o', mo q (τ - τ') c x ∈ unitLattice τ o) ∧
        ∀ x : R2d, ‖x‖ ≤ R → ‖mo q (τ - τ') c x - x - !₂[a, δ]‖ ≤ ε := by
  obtain ⟨S, hS, hs⟩ := slides_from hτ (half_pos hε)
  refine ⟨S, hS, fun R hR => ⟨ε / 2 / (R + 2), by positivity, fun τ' o o' s hτ' => ?_⟩⟩
  obtain ⟨l₀, hl₀, hc⟩ := Slides.exists_near τ' o'
  set c := o' + l₀ with hcdef
  have hcL : unitLattice τ' c = unitLattice τ' o' := unitLattice_eq_of_mem (add_mem_unitLattice (self_mem_unitLattice τ' o') hl₀)
  obtain ⟨a, ha0, ha1, l, hl, hal⟩ := hs s (o - c - !₂[0, δ])
  refine ⟨a, o + l, c, ha0, ha1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hcL] at hx
    exact mo_mem (add_mem_unitLattice (self_mem_unitLattice τ o) hl) hx
  · have e1 : (!₂[a, δ] : R2d) = !₂[a, 0] + !₂[0, δ] := by apply ext2 <;> simp
    have e2 : mo (o + l) (τ - τ') c x - x - !₂[a, δ] = (rot (τ - τ') (x - c) - (x - c)) - (!₂[a, 0] - (o - c - !₂[0, δ]) - l) := by
      rw [mo, e1]
      abel
    have h1 : ‖rot (τ - τ') (x - c) - (x - c)‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      have h2 : ‖x - c‖ ≤ R + 2 := (norm_sub_le _ _).trans (add_le_add hx hc)
      rw [abs_sub_comm]
      calc |τ' - τ| * ‖x - c‖ ≤ ε / 2 / (R + 2) * (R + 2) := mul_le_mul hτ' h2 (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by linarith)
    rw [e2]
    exact (norm_sub_le _ _).trans (by linarith)
theorem height_ge {Λ X : Set R2d} {T t a δ ε : ℝ} (hX : IsWallBelow Λ X T) (hTt : T ≤ t) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    {p x y : R2d} (hp : p ∈ X) (hpt : -t ≤ p 1) (hy : y ∈ Λ) (hxy : ‖y - x - !₂[a, δ]‖ ≤ ε) (hd : dist x (p - !₂[a, 0]) < 1) : -t ≤ y 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hyX : y ∈ X := (hX.2.2 y (by linarith)).2 hy
  have hne : p ≠ y := fun h => by
    rw [h] at hpt
    linarith
  have h1 : 1 ≤ ‖p - y‖ := by
    rw [← dist_eq_norm]
    exact hX.1 p hp y hyX hne
  have h2 : 0 ≤ (p - y) 1 := by
    rw [PiLp.sub_apply]
    linarith
  have h3 : 1 + ε ≤ ‖(p - y) + !₂[0, δ]‖ := by
    refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 (hδε.trans ?_)
    have h5 : ‖(p - y) + !₂[0, δ]‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * δ * (p - y) 1 + δ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h5]
    have h6 := mul_nonneg hδ h2
    nlinarith
  have h4 : p - !₂[a, 0] - x = ((p - y) + !₂[0, δ]) + (y - x - !₂[a, δ]) := by
    have e1 : (!₂[a, δ] : R2d) = !₂[a, 0] + !₂[0, δ] := by apply ext2 <;> simp
    rw [e1]
    abel
  rw [dist_comm, dist_eq_norm, h4] at hd
  have h5 := norm_sub_le ((p - y) + !₂[0, δ] + (y - x - !₂[a, δ])) (y - x - !₂[a, δ])
  rw [add_sub_cancel_right] at h5
  linarith
end Blk
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.RepeatRow
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Rep
theorem exists_int_slide {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ : ℝ, ∃ n k : ℤ, t₀ ≤ n ∧ (n : ℝ) ≤ t₀ + S ∧ |(k : ℝ) * √3 - n| ≤ ε := by
  have h3 : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h30 : 0 < √3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / ε))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmε : 1 / ε < m := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le √3 hm0
  set u : ℝ := j - k * √3 with hu
  have hu1 : |u| ≤ 1 / ((m : ℝ) + 1) := by
    rw [hu, abs_sub_comm]
    exact hjk
  have huε : |u| ≤ ε := by
    refine hu1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hmε
    nlinarith
  have hu2 : |u| ≤ 1 / 2 := by
    refine hu1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu0 : u ≠ 0 := by
    intro h
    have hirr : Irrational √3 := by
      have := Nat.Prime.irrational_sqrt Nat.prime_three
      simpa using this
    refine hirr ⟨(j : ℚ) / k, ?_⟩
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    rw [div_eq_iff hk]
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hj : (0 : ℝ) < j := by
    have h1 := (abs_le.1 hu2).1
    nlinarith
  have hau : 0 < |u| := abs_pos.2 hu0
  refine ⟨1 + (√3 / |u|) * j, by positivity, fun t₀ => ?_⟩
  set a : ℝ := ⌈t₀⌉ - ⌊(⌈t₀⌉ : ℝ) / √3⌋ * √3 with ha
  have a0 : 0 ≤ a := by
    have := Int.floor_le ((⌈t₀⌉ : ℝ) / √3)
    rw [le_div_iff₀ h30] at this
    linarith
  have a1 : a < √3 := by
    have := Int.lt_floor_add_one ((⌈t₀⌉ : ℝ) / √3)
    rw [div_lt_iff₀ h30] at this
    linarith
  have c0 := Int.le_ceil t₀
  have c1 := (Int.ceil_lt_add_one t₀).le
  have step : ∀ (i : ℕ) (b : ℤ), (i : ℝ) ≤ √3 / |u| → |a + i * u - b * √3| ≤ |u| →
      ∃ n k : ℤ, t₀ ≤ n ∧ (n : ℝ) ≤ t₀ + (1 + √3 / |u| * j) ∧ |(k : ℝ) * √3 - n| ≤ ε := by
    intro i b hi hb
    refine ⟨⌈t₀⌉ + i * j, ⌊(⌈t₀⌉ : ℝ) / √3⌋ + i * k + b, ?_, ?_, ?_⟩
    · push_cast
      have : 0 ≤ (i : ℝ) * j := by positivity
      linarith
    · push_cast
      have := mul_le_mul_of_nonneg_right hi hj.le
      linarith
    · rw [abs_sub_comm]
      refine le_trans (le_of_eq ?_) (hb.trans huε)
      congr 1
      rw [ha, hu]
      push_cast
      ring
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have e1 : |u| = -u := abs_of_neg hneg
    have f0 := Nat.floor_le (show 0 ≤ a / |u| by positivity)
    have f1 := Nat.lt_floor_add_one (a / |u|)
    refine step ⌊a / |u|⌋₊ 0 (f0.trans (div_le_div_of_nonneg_right a1.le hau.le)) ?_
    rw [le_div_iff₀ hau] at f0
    rw [div_lt_iff₀ hau] at f1
    rw [e1] at f0 f1 ⊢
    rw [Int.cast_zero, zero_mul, sub_zero, abs_le]
    constructor <;> linarith
  · have e1 : |u| = u := abs_of_pos hpos
    have f0 := Nat.floor_le (show 0 ≤ (√3 - a) / |u| from div_nonneg (by linarith) hau.le)
    have f1 := Nat.lt_floor_add_one ((√3 - a) / |u|)
    refine step ⌊(√3 - a) / |u|⌋₊ 1 (f0.trans (div_le_div_of_nonneg_right (by linarith) hau.le)) ?_
    rw [le_div_iff₀ hau] at f0
    rw [div_lt_iff₀ hau] at f1
    rw [e1] at f0 f1 ⊢
    rw [Int.cast_one, one_mul, abs_le]
    constructor <;> linarith
theorem sqrt3_mem_latVec (k : ℤ) : (!₂[(k : ℝ) * √3, 0] : R2d) ∈ latVec (π / 6) := by
  refine ⟨2 * k, -k, ?_⟩
  have h1 : π / 6 + π / 3 = π / 2 := by ring
  rw [h1]
  apply ext2
  · simp [Real.cos_pi_div_six]
    ring
  · simp [Real.sin_pi_div_six]
    ring
theorem exists_slid_row {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (o : R2d) (δ D N : ℝ), 0 ≤ N → ∃ (t : ℕ → ℝ) (φ : ℕ → R2d → R2d),
      Slid (unitLattice (π / 6) o) (unitLattice (π / 6) (o + !₂[0, -δ])) D N (N + (S + 4)) δ ε t φ ∧ ∀ j, ∃ m : ℤ, t j = m := by
  obtain ⟨S, hS, h⟩ := exists_int_slide hε
  refine ⟨S, hS, fun o δ D N hN => ?_⟩
  set P := N + (S + 4) with hP
  choose n k h1 h2 h3 using fun j : ℕ => h (j * P + 2)
  refine ⟨fun j => n j, fun j x => x + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]), ⟨?_, ?_, ?_, h1, ?_⟩, fun j => ⟨n j, rfl⟩⟩
  · intro j p q
    exact dist_add_right _ _ _
  · intro j p hp
    rw [mem_unitLattice_iff_sub] at hp ⊢
    have h4 : p + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]) - (o + !₂[0, -δ]) = p - o + !₂[(k j : ℝ) * √3, 0] := by abel
    rw [h4]
    exact add_mem hp (sqrt3_mem_latVec (k j))
  · intro j p _ _ _ _
    have h4 : p + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]) - p - !₂[(n j : ℝ), -δ] = !₂[(k j : ℝ) * √3 - n j, 0] := by
      apply ext2 <;> simp
    rw [h4]
    refine abs_le_of_sq_le_sq' ?_ hε.le |>.2
    rw [norm_sq_eq]
    have h5 := sq_le_sq' (abs_le.1 (h3 j)).1 (abs_le.1 (h3 j)).2
    simpa using h5
  · intro j
    have := h2 j
    rw [hP] at this ⊢
    linarith
theorem rowRepeat {η : ℝ} (hη : 0 < η) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (T K N c : ℝ) (o : R2d) (X : Set R2d), 0 ≤ T → 5 ≤ K → 1 ≤ N → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
      (∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : R2d) ∈ X) →
      (∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice (π / 6) o)) → stretchCost X T K 0 N ≤ c * N →
      ∃ c' ∈ rimCosts (π / 6), c' ≤ c + η + 162 / K + S * (T + K + 1) / N := by
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hδε, hη1⟩ := exists_delta hη
  obtain ⟨S, hS, hslid⟩ := exists_slid_row hε
  refine ⟨436 + 14 * (S + 4), by positivity, fun T K N c o X hT hK hN hs hy hrow hl hc => ?_⟩
  obtain ⟨t, φ, hsl, ht⟩ := hslid o δ (T + 5 + K) N (by linarith)
  have hX₁ := isWall_pieceWall hs hy (sep_unitLattice (π / 6) o) hT (by linarith) hl
  have hZ := hsl.isWall_row hX₁ (sep_unitLattice (π / 6) _) (by linarith) hδ.le hε.le hδε hT (by linarith) ht (by
    intro x hx x1 x2 x3 m m0 m1 hne
    refine hs x ?_ _ (hrow m m0 m1) hne
    rcases hx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exact (hl x (by linarith) (by linarith) (by linarith) h2).2 h1)
  refine ⟨_, ⟨_, _, fun m => Or.inr ⟨m, rfl⟩, costLE_blocks hT (by linarith) hN (by linarith) hs hy hl hc hδ.le hε.le hε1 hδε hsl hZ
    Set.subset_union_left⟩, ?_⟩
  linarith
end Rep
theorem rowFinite_of (hb : WallPacking) : RowFinite := by
  intro δ hδ
  obtain ⟨S, hS0, hS⟩ := Rep.rowRepeat (half_pos hδ)
  refine ⟨max 5 (324 / δ), S + |cStar| + 8, fun N K T o X hN hK hK0 hT hs hy hrow hl => ?_⟩
  have hK5 : 5 ≤ K := (le_max_left _ _).trans hK0
  have hP : 1 ≤ T + K + 1 := by linarith
  have hw := le_abs_self cStar
  rcases le_or_gt 1 N with hN1 | hN1
  · obtain ⟨c', hc', hle⟩ := hS T K N (stretchCost X T K 0 N / N) o X hT hK5 hN1 hs hy hrow hl (div_mul_cancel₀ _ hN.ne').ge
    have h1 : cStar ≤ c' := csInf_le ((hb.bddBelow (π / 6)).mono (rimCosts_subset _)) hc'
    have h2 : 162 / K ≤ δ / 2 := by
      have h3 := (le_max_right 5 (324 / δ)).trans hK0
      rw [div_le_iff₀ hδ] at h3
      rw [div_le_iff₀ hK]
      linarith
    have h3 : cStar - δ ≤ (stretchCost X T K 0 N + S * (T + K + 1)) / N := by
      rw [add_div]
      linarith
    rw [le_div_iff₀ hN] at h3
    have h4 : 0 ≤ (|cStar| + 8) * (T + K + 1) := by positivity
    linarith
  · have h1 := Rep.le_stretchCost (s := 0) hs hy hN.le hT hK.le
    have h2 : (cStar - δ) * N ≤ |cStar| * (T + K + 1) := by
      have h3 : cStar * N ≤ |cStar| * N := mul_le_mul_of_nonneg_right hw hN.le
      have h4 : |cStar| * N ≤ |cStar| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [mul_pos hδ hN]
    have h3 : 4 * (N + 1) * (T + K + 1) ≤ 8 * (T + K + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 0 ≤ S * (T + K + 1) := by positivity
    linarith
theorem measurable_w_of_packing (hb : WallPacking) : Measurable w := measurable_w repeatWall hb
theorem wallFinite_of_packing (hb : WallPacking) : WallFinite := wallFinite_of repeatWall hb
end
end E99Hoop
end

section -- E99Hoop.Limit.Main
open scoped EuclideanGeometry
namespace E99Hoop
theorem section2 (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : LimitExists ∧ ClassesIso ∧ TraceParts ∧ OneClassOfNoMass :=
  ⟨limitExists D2 D5, classesIso D2 D5, traceParts_of_cover (traceCover_of (classesIso D2 D5)), oneClassOfNoMass_of (classesIso D2 D5)⟩
theorem erdos_99_of_lattices (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner)
    (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) (hJ : PairPrice 0.2044) (hF : RimFloor 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.erdos_99_prop :=
  erdos_99_of_interfaces h1 h2 h3 (limitExists D2 D5) (classesIso D2 D5) hJ hF hE hP hG hW hC hS hN
end E99Hoop
end

section -- E99Hoop.Close.Ring
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)
namespace E99Hoop.Close
open E99Hoop.SecOne
structure Ring (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ) : Prop where
  lex : IsLexMinimalOptimum n A
  cell : IsCell A X
  round : Round A X o R δ
  disj : ∀ z ∈ X, z ∉ diamPoints A
noncomputable def smallCells (A X : Finset R2d) : Finset (Finset R2d) := (excCells A).erase X
noncomputable def smallW (A X : Finset R2d) : ℤ := ∑ Q ∈ smallCells A X, wt Q
namespace Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem three_le : 3 ≤ n := by
  have h1 := h.cell.three_le.trans (Finset.card_le_card (h.cell.1.trans (Erdos99Lean.core_subset A)))
  rwa [h.lex.1.1.1] at h1
theorem nearX : NearRound X o R δ := nearRound_cell h.cell h.round
theorem R_pos : 0 < R := by linarith [h.round.big]
theorem le_dist {y : R2d} (hy : y ∈ core A) : R - δ ≤ dist y o := by
  by_contra hlt
  push Not at hlt
  have h1 := mem_of_mem_hull h.lex h.cell hy (h.round.inner (Metric.mem_closedBall.2 hlt.le))
  exact absurd (h.nearX.le_dist_corner h1) (not_le.2 hlt)
theorem dist_le {y : R2d} (hy : y ∈ core A) : dist y o ≤ R + δ := h.round.outer y (Erdos99Lean.core_subset A hy)
theorem nearF : NearRound (diamPoints A) o R δ := by
  refine h.round.nearRound (inConvexPosition_diamPoints h.lex) (three_le_diam h.lex h.three_le) (Erdos99Lean.diamPoints_subset A) ?_
  rw [← h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)]
  exact convexHull_mono (Finset.coe_subset.2 h.cell.1)
theorem unit {a b : R2d} (hs : IsSide X a b) : dist a b = 1 := by
  by_contra hd
  exact h.disj a hs.1 (IsCell.added_edgeT h.lex h.cell hs hd).1.1
theorem addedSides_eq : addedSides X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨h1, h2⟩ := mem_addedSides.1 hp
  exact h2 (h.unit h1)
theorem wt_cell : wt X = (X.card : ℤ) - 4 := by
  unfold wt
  rw [h.addedSides_eq, Finset.card_empty]
  simp
theorem card_ge : 6 * R ≤ X.card := by
  have h1 := (abs_le.1 (h.nearX.abs_card_sub_le (fun a b hs => h.unit hs))).1
  have h2 := Real.pi_gt_d2
  have h3 := Real.pi_lt_d2
  have h4 := mul_le_mul_of_nonneg_left h.round.small (show 0 ≤ Real.pi by linarith)
  have h5 := h.R_pos
  have h6 := h.round.nonneg
  nlinarith
theorem mem_exc : X ∈ excCells A := by
  refine Finset.mem_filter.2 ⟨mem_cells.2 h.cell, ?_⟩
  rw [h.wt_cell]
  have h1 := h.card_ge
  have h2 := h.round.big
  have h3 : (4 : ℝ) < X.card := by linarith
  have h4 : 4 < X.card := by exact_mod_cast h3
  omega
theorem smallW_add : smallW A X + ((X.card : ℤ) - 4) = ∑ Q ∈ excCells A, wt Q := by
  rw [← h.wt_cell]
  exact Finset.sum_erase_add _ _ h.mem_exc
theorem smallW_le : smallW A X ≤ (edgesT A).card - X.card + 4 := by
  have h1 := h.smallW_add
  rw [sum_wt_exc h.lex] at h1
  have h2 := (sum_wt_le h.lex h.three_le).2
  linarith
theorem smallW_nonneg : 0 ≤ smallW A X :=
  Finset.sum_nonneg fun _ hQ => (one_le_wt h.lex (Finset.mem_of_mem_erase hQ)).trans' zero_le_one
theorem card_small_le {Q : Finset R2d} (hQ : Q ∈ smallCells A X) : (Q.card : ℤ) ≤ 5 * wt Q := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_erase hQ)
  exact card_le_five_wt h.lex (mem_cells.1 h1) h2
theorem sum_card_small_le : ((∑ Q ∈ smallCells A X, Q.card : ℕ) : ℤ) ≤ 5 * smallW A X := by
  rw [smallW, Finset.mul_sum]
  push_cast
  exact Finset.sum_le_sum fun Q hQ => h.card_small_le hQ
theorem card_smallCells_le : ((smallCells A X).card : ℤ) ≤ smallW A X := by
  rw [Finset.card_eq_sum_ones, smallW]
  push_cast
  exact Finset.sum_le_sum fun Q hQ => one_le_wt h.lex (Finset.mem_of_mem_erase hQ)
end Ring
end E99Hoop.Close
end

section -- E99Hoop.SecOne.SatUses
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)
namespace E99Hoop.SecOne
section Area
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n)
include h hn
theorem sum_area_excess_le :
    ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤ 10 * Metric.diam (A : Set R2d) :=
  sum_area_sub_le h (E99Hoop.SecOne.card_core_le h hn)
theorem card_flat_rhombi_le {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core A)).filter (IsFlat η)).card : ℝ) ≤ 40 / η * Metric.diam (A : Set R2d) :=
  card_flat_le h (E99Hoop.SecOne.card_core_le h hn) hη
theorem sum_rhombusDefect_core_le :
    ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤ 10240 * Metric.diam (A : Set R2d) :=
  sum_defect_le h (E99Hoop.SecOne.card_core_le h hn)
end Area
theorem midline_injOn {X : Finset R2d} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) (p : R2d × R2d) :
    Set.InjOn (midline (dart X p)) (Set.Icc 0 (hopLen X p : ℝ)) := by
  have hmono : StrictMonoOn (fun t => (inner ℝ (J (p.2 - p.1)) (midline (dart X p) t) : ℝ)) (Set.Icc 0 (hopLen X p : ℝ)) := by
    refine strictMonoOn_midline _ _ _ fun k hk => ?_
    have := cross_mids_lt hX htri (p := p) (Nat.lt_succ_self k) hk
    rw [inner_J_left]
    refine lt_of_le_of_lt ?_ this
    have h1 : (0 : ℝ) ≤ ((Nat.succ k : ℕ) : ℝ) - k := by
      push_cast
      linarith
    positivity
  intro s hs t ht he
  have he' : (inner ℝ (J (p.2 - p.1)) (midline (dart X p) s) : ℝ) = inner ℝ (J (p.2 - p.1)) (midline (dart X p) t) := by
    rw [show midline (dart X p) s = midline (dart X p) t from he]
  exact hmono.injOn hs ht he'
section Uses
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem inner_shares_le {δ : ℝ} (hT : TentFacts δ) (o : R2d) (R : ℝ) :
    ∑ X ∈ excCells A, ∑ _p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X ≤ innerW A o R δ := by
  unfold innerW
  refine Finset.sum_le_sum fun X hX => ?_
  have hs := share_nonneg h (isCell_of_exc hX)
  calc ∑ p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X
      = ∑ p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X * coreTent δ (place o R p) := by
        refine Finset.sum_congr rfl fun _ hp => ?_
        rw [hT.core_one _ (Finset.mem_filter.1 hp).2, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => mul_nonneg hs (hT.coreTent_nonneg _)
theorem fifth_le_share {X : Finset R2d} (hX : X ∈ excCells A) : 1 / 5 ≤ share X := by
  have hc := isCell_of_exc hX
  have h1 := card_le_five_wt h hc (Finset.mem_filter.1 hX).2
  have h2 : (0 : ℝ) < X.card := by exact_mod_cast (by have := hc.three_le; omega : 0 < X.card)
  have h3 : (X.card : ℝ) ≤ 5 * wt X := by exact_mod_cast h1
  unfold share
  rw [div_le_div_iff₀ (by norm_num) h2]
  linarith
variable (hn : 3 ≤ n)
include hn
theorem card_inner_strips_le {δ κ c : ℝ} (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100)
    (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : R2d} (hr : RimRound A o κ c) :
    (((strips A).filter (fun p => ‖place o (Metric.diam (A : Set R2d) / 2) p‖ ≤ 1 - δ)).card : ℝ) ≤
      5 * innerW A o (Metric.diam (A : Set R2d) / 2) δ + Real.pi / c := by
  set R := Metric.diam (A : Set R2d) / 2 with hR
  set I : R2d × R2d → Prop := fun p => ‖place o R p‖ ≤ 1 - δ with hI
  have hrev : Function.Injective revDart := fun p q hpq => by simpa using congrArg revDart hpq
  have hsub : ((strips A).filter I).image revDart ⊆
      ((edgesT A).filter (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2)).image revDart ∪
        (excCells A).biUnion (fun X => (ccwSides X).filter I) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hqs, hqI⟩ := Finset.mem_filter.1 hq
    rcases strip_start_cases h hn (mem_strips.1 hqs) with h1 | ⟨X, hX, hs⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨mem_edgesT.2 h1, ?_⟩, rfl⟩)
      by_contra hle
      have h2 := le_place hD hδ hκ hc hr (mem_edgesT.2 h1) (not_lt.1 hle)
      have h3 : ‖place o R q‖ ≤ 1 - δ := hqI
      linarith
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨X, hX, Finset.mem_filter.2 ⟨mem_ccwSides.2 hs, ?_⟩⟩)
      show ‖place o R (revDart q)‖ ≤ 1 - δ
      rw [place_revDart]
      exact hqI
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ hrev, Finset.card_image_of_injective _ hrev] at h1
  have h2 : (((edgesT A).filter (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2)).card : ℝ) ≤ Real.pi / c :=
    card_long_sides_le h hn hc0
  have h3 : ((((excCells A).biUnion (fun X => (ccwSides X).filter I)).card : ℕ) : ℝ) ≤ 5 * innerW A o R δ := by
    have h4 : (((excCells A).biUnion (fun X => (ccwSides X).filter I)).card : ℝ) ≤
        ∑ X ∈ excCells A, (((ccwSides X).filter I).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h4.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner_shares_le h hT o R) (by norm_num : (0 : ℝ) ≤ 5))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h5 := fifth_le_share h hX
    have h6 : (0 : ℝ) ≤ ((ccwSides X).filter I).card := Nat.cast_nonneg _
    nlinarith
  have h1' : (((strips A).filter I).card : ℝ) ≤
      ((edgesT A).filter (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2)).card +
        ((excCells A).biUnion (fun X => (ccwSides X).filter I)).card := by exact_mod_cast h1
  linarith
omit h hn in
theorem sum_test_aux {ι : Type*} {δ ω : ℝ} (hT : TentFacts δ) (s : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (y : ι → R2d)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ 1 + δ / 4) (g : R2d → ℝ) (hg : ∀ x, |g x| ≤ 1) (hω : 0 ≤ ω)
    (hgω : ∀ j, ∀ x, ‖x - rimPt δ j‖ < δ → |g x - g (rimPt δ j)| ≤ ω) :
    |∑ i ∈ s, v i * g (y i) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * ∑ i ∈ s, v i * tent δ j (y i)| ≤
      ∑ i ∈ s, v i * coreTent δ (y i) + ω * ∑ i ∈ s, v i := by
  have e1 : ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * ∑ i ∈ s, v i * tent δ j (y i) =
      ∑ i ∈ s, v i * ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hsum := hT.sum_eq (y i) (hy i hi)
  have e2 : v i * g (y i) - v i * ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) =
      v i * (coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))) := by
    have e3 : g (y i) = coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * g (y i) := by
      rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
    have e4 : ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j)) =
        ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * g (y i) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e4]
    linear_combination v i * e3
  have h1 : |∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))| ≤ ω := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (rimM δ), |tent δ j (y i) * (g (y i) - g (rimPt δ j))|
        ≤ ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * ω := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hT.tent_nonneg j _)]
          by_cases h0 : tent δ j (y i) = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hgω j _ (hT.supp j _ h0)) (hT.tent_nonneg j _)
      _ = (∑ j ∈ Finset.range (rimM δ), tent δ j (y i)) * ω := by rw [Finset.sum_mul]
      _ ≤ 1 * ω := mul_le_mul_of_nonneg_right (by linarith [hT.coreTent_nonneg (y i)]) hω
      _ = ω := one_mul _
  have h2 : |coreTent δ (y i) * g (y i)| ≤ coreTent δ (y i) := by
    rw [abs_mul, abs_of_nonneg (hT.coreTent_nonneg _)]
    exact mul_le_of_le_one_right (hT.coreTent_nonneg _) (hg _)
  rw [e2, abs_mul, abs_of_nonneg (hv i hi)]
  have h3 := (abs_add_le (coreTent δ (y i) * g (y i)) (∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j)))).trans
    (add_le_add h2 h1)
  calc v i * |coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))|
      ≤ v i * (coreTent δ (y i) + ω) := mul_le_mul_of_nonneg_left h3 (hv i hi)
    _ = v i * coreTent δ (y i) + ω * v i := by ring
theorem sum_test_le {δ κ c ω : ℝ} (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100)
    (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : R2d} (hr : RimRound A o κ c) (g : R2d → ℝ) (hg : ∀ x, |g x| ≤ 1) (hω : 0 ≤ ω)
    (hgω : ∀ j, ∀ x, ‖x - rimPt δ j‖ < δ → |g x - g (rimPt δ j)| ≤ ω) :
    |∑ p ∈ edgesT A, g (place o (Metric.diam (A : Set R2d) / 2) p) -
        ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * g (place o (Metric.diam (A : Set R2d) / 2) p)| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set R2d) / 2) δ j - rimW A o (Metric.diam (A : Set R2d) / 2) δ j| +
        innerW A o (Metric.diam (A : Set R2d) / 2) δ + 2 * ω * (edgesT A).card + Real.pi / c := by
  set R := Metric.diam (A : Set R2d) / 2 with hR
  have hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4 :=
    fun p h1 h2 => place_le_core hD hκ hδ hr h1 h2
  have f1 := sum_test_aux hT (edgesT A) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (place o R)
    (fun p hp => place_le_edgesT hD hκ hδ hr hp) g hg hω hgω
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at f1
  have f2 : ∑ p ∈ edgesT A, coreTent δ (place o R p) ≤ Real.pi / c := by
    have e1 : ∑ p ∈ edgesT A, coreTent δ (place o R p) + ∑ j ∈ Finset.range (rimM δ), rimF A o R δ j = (edgesT A).card := by
      unfold rimF
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p hp => hT.sum_eq _ (place_le_edgesT hD hκ hδ hr hp)]
      simp
    have e2 := sum_rimF_ge h hn hT hD hδ hκ hc0 hc hr
    linarith
  set S := (excCells A).sigma (fun X => ccwSides X) with hS
  have g1 := sum_test_aux hT S (fun x => share x.1)
    (fun x hx => share_nonneg h (isCell_of_exc (Finset.mem_sigma.1 hx).1)) (fun x => place o R x.2)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx
      have hcell := isCell_of_exc h1
      have hs := mem_ccwSides.1 h2
      exact hplace _ (hcell.1 hs.1) (hcell.1 hs.2.1)) g hg hω hgω
  simp only [hS, Finset.sum_sigma] at g1
  have g2 : ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X ≤ (edgesT A).card := by
    have e1 := sum_rimW_add_innerW_le h hn hT hplace
    have e2 : ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ = ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X := by
      unfold rimW innerW
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hcell := isCell_of_exc hX
      have hs := mem_ccwSides.1 hp
      rw [← Finset.mul_sum, ← mul_add, add_comm, hT.sum_eq _ (hplace _ (hcell.1 hs.1) (hcell.1 hs.2.1)), mul_one]
    linarith
  have k1 : |∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimF A o R δ j - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimW A o R δ j| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF A o R δ j - rimW A o R δ j| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg _)
  have f1' : |∑ p ∈ edgesT A, g (place o R p) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimF A o R δ j| ≤
      ∑ p ∈ edgesT A, coreTent δ (place o R p) + ω * (edgesT A).card := f1
  have g1' : |∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * g (place o R p) -
      ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimW A o R δ j| ≤
      innerW A o R δ + ω * ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X := g1
  have g3 := mul_le_mul_of_nonneg_left g2 hω
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 f1'
  have a3 := abs_le.1 g1'
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
end Uses
end E99Hoop.SecOne
end
