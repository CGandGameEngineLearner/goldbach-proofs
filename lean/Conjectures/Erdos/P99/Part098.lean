import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part095
import Conjectures.Erdos.P99.Part096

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

section -- E99Hoop.Price.RimWindow
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
noncomputable section
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
theorem E99Hoop.IsCut.hp_nonneg {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Q : Cut} {E : ℝ} (h : IsCut Y 𝒯 Q E) : 0 ≤ E := by
  obtain ⟨z, m, -, I, g, hI, -, -, h1, -⟩ := h.edges
  have h2 : I.card ≤ m := by simpa using Finset.card_le_card hI
  have h3 : (I.card : ℝ) ≤ m := by exact_mod_cast h2
  linarith
end
namespace E99Hoop.Price
noncomputable section
structure RimSet (A : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ X : ℝ) : Prop where
  del : IsDelaunay A 𝒯
  adm : ∀ T ∈ 𝒯, AdmissibleF T
  win : Window A z₀ φ (ℓ / 2 + 10) (3 * X + 10) (X / 8)
  top : ∀ z ∈ hull A, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ X / 8
  big : 100 ≤ X
  len : 1 ≤ ℓ
namespace RimSet
variable {A : Finset R2d} {𝒯 : Finset (Finset R2d)} {z₀ : R2d} {φ ℓ X : ℝ} {k : ℕ} {v : ZMod k → R2d}
theorem hull_sub (S : RimSet A 𝒯 z₀ φ ℓ X) {T : Finset R2d} (hT : T ∈ 𝒯) : hull T ⊆ hull A :=
  convexHull_mono (Finset.coe_subset.2 (S.del.triple T hT).1)
theorem cen (S : RimSet A 𝒯 z₀ φ ℓ X) {T : Finset R2d} (hT : T ∈ 𝒯) : centroid T ∈ hull T := centroid_mem_hull (S.del.triple T hT).2.1
theorem corner_frontier (h : Hoop A k v) (i : ZMod k) : v i ∈ frontier (hull A) := h.segment_subset_frontier i (left_mem_segment ℝ _ _)
def NearEnd (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ X : ℝ) (e' : R2d × R2d) : Prop :=
  ∃ T ∈ 𝒯, AdmissibleF T ∧ e' ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
    -(3 * X) ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ -(3 * X) + 4 * X
theorem near_of {x : ℝ} (h1 : |x| ≤ ℓ / 2 + 2) (h2 : ¬ |x| ≤ ℓ / 2 - 8) : |x - ℓ / 2| ≤ 8 ∨ |x - -(ℓ / 2)| ≤ 8 := by
  have h3 := abs_le.1 h1
  rw [not_le, lt_abs] at h2
  rcases h2 with h2 | h2
  · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
structure CutBelow (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ X : ℝ) (Q : Cut) : Prop where
  up : ∀ {T}, T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q.Above p
  low : ∀ {p}, Q.Above p → -(3 * X) + 19 ≤ lvl z₀ φ p
  high : ∀ {p}, ¬ Q.Above p → lvl z₀ φ p ≤ -(X / 2) - 17
theorem CutBelow.of (Q : Cut) (e1 : Q.z₀ = z₀) (e2 : Q.φ = φ) (e3 : Q.ℓ = ℓ) (hσ : Q.σ ≤ 1 / 100) (𝒯 : Finset (Finset R2d))
    (h1 : -(3 * X) + 20 ≤ Q.c) (h2 : Q.c ≤ -(X / 2) - 20) : CutBelow 𝒯 z₀ φ ℓ X Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    rw [Cut.hp_mem_up, e1, e2, e3]
  · intro p h
    have h5 := h.hp_lv_ge hσ
    rw [Cut.lv, e1, e2] at h5
    linarith
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rw [Cut.lv, e1, e2] at h5
    linarith
variable {Q : Cut} {R : Finset (R2d × R2d)}
theorem near_of_rest (S : RimSet A 𝒯 z₀ φ ℓ X) (h : Hoop A k v) (F : CutBelow 𝒯 z₀ φ ℓ X Q)
    (hR : ∀ e' : R2d × R2d, e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ ℓ / 2 ∧
      -(ℓ / 2) ≤ pos z₀ φ (v (i + 1))) {e' : R2d × R2d} (he : e' ∈ bdry (Q.up 𝒯)) (hlow : e' ∉ Q.lowEdges 𝒯) (heR : e' ∉ R) : NearEnd 𝒯 z₀ φ ℓ X e' := by
  have hX := S.big
  have hℓ := S.len
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (S.del.mem_bdry hsub).1 he
  obtain ⟨hT1, hA, h3, p, hp, hpA⟩ := F.up.1 hT
  have hc := S.cen hT1
  have hlev : ∀ x ∈ hull T, -(3 * X) + 17 ≤ lvl z₀ φ x := by
    intro x hx
    have h4 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hp))
    linarith [F.low hpA]
  have htop := S.top _ (S.hull_sub hT1 hc) (by linarith)
  have hlc := hlev _ hc
  by_cases hcol : |pos z₀ φ (centroid T)| ≤ ℓ / 2 - 8
  swap
  · exact ⟨T, hT1, hA, hTd.mem_dE.2 ⟨d, hTd⟩, near_of (by linarith) hcol, by linarith, by linarith⟩
  exfalso
  have hcol' := abs_le.1 hcol
  have p1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.ha) hc)
  have p2 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.hb) hc)
  by_cases hac : ∃ y ∈ convexHull ℝ (A : Set R2d), ori e'.1 e'.2 y < 0
  · obtain ⟨T', hT', d', hTd'⟩ := S.del.exists_across hT1 hTd hac
    have hA' := S.adm T' hT'
    have p3 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA' (mem_hull_of_mem hTd'.hb) (S.cen hT'))
    refine hlow (mem_lowEdges_of S.del hT hTd hT' hTd' fun q hq hqA => h7 T' hT' d' hTd' (F.up.2 ⟨hT', hA', ?_, q, hq, hqA⟩))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · push Not at hac
    have hmem : ∀ {x}, x ∈ T → x ∈ A := fun hx => (S.del.triple T hT1).1 hx
    obtain ⟨i, h4, h5⟩ := h.hp_eq_side (hmem hTd.ha) (hmem hTd.hb) (ne_of_ori_pos hTd.2).1 hac
    have hl1 := hlev _ (mem_hull_of_mem hTd.ha)
    rw [h4] at hl1 p1
    rw [h5] at p2
    have hpi : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := S.win.upper (corner_frontier h i) (by linarith) (by linarith)
    have h8 := S.win.pos_lt h i (by linarith) h6
    exact heR ((hR e').2 ⟨i, Prod.ext h4 h5, h8, by linarith, by linarith⟩)
theorem near_of_side (S : RimSet A 𝒯 z₀ φ ℓ X) (h : Hoop A k v) (F : CutBelow 𝒯 z₀ φ ℓ X Q)
    (hR : ∀ e' : R2d × R2d, e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ ℓ / 2 ∧
      -(ℓ / 2) ≤ pos z₀ φ (v (i + 1))) {e' : R2d × R2d} (heR : e' ∈ R) (hrest : ¬ (e' ∈ bdry (Q.up 𝒯) ∧ e' ∉ Q.lowEdges 𝒯)) : NearEnd 𝒯 z₀ φ ℓ X e' := by
  classical
  have hX := S.big
  have hℓ := S.len
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  obtain ⟨i, rfl, h1, h2, h3⟩ := (hR e').1 heR
  have hpi : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := S.win.upper_of_pos_lt h i (by linarith) h1
  obtain ⟨T, hT, d, hTd⟩ := h.hp_exists_left S.del i
  have hA := S.adm T hT
  have hc := S.cen hT
  have p1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA hc (mem_hull_of_mem hTd.ha))
  have l1 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hc (mem_hull_of_mem hTd.ha))
  have hpi' := abs_le.1 hpi
  have hcol2 : |pos z₀ φ (centroid T)| ≤ ℓ / 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have htop := S.top _ (S.hull_sub hT hc) (by linarith)
  have hab : Q.Above (v i) := by
    by_contra h5
    linarith [F.high h5]
  by_cases hcol : |pos z₀ φ (centroid T)| ≤ ℓ / 2 - 8
  swap
  · exact ⟨T, hT, hA, hTd.mem_dE.2 ⟨d, hTd⟩, near_of hcol2 hcol, by linarith, by linarith⟩
  refine absurd ⟨(S.del.mem_bdry hsub).2 ⟨⟨T, F.up.2 ⟨hT, hA, by linarith, v i, hTd.ha, hab⟩, d, hTd⟩, fun T' hT' w hw _ => ?_⟩, fun hl => ?_⟩ hrest
  · have h5 : 0 ≤ ori (v i) (v (i + 1)) w := h.left_nonneg i ((S.del.triple T' hT').1 hw.hc)
    have h6 : 0 < ori (v (i + 1)) (v i) w := hw.2
    rw [ori_swap] at h6
    linarith
  · exact (Finset.mem_filter.1 hl).2.1 hab
end RimSet
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price.RimSet
open E99Hoop.Price
theorem E99Hoop.rimWindowPrice_of (hcut : CutLemma) {b : ℝ} (hwave : ExistsWave b) : RimWindowPrice b := by
  classical
  obtain ⟨K, hcut⟩ := hcut
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro A 𝒯 hbare hd hadm z₀ φ ℓ h σ m ζ θ o hℓ hh hh8 hhℓ hσ hσ1 hm hζ hdeep htop hfit hsides
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 hbare
  set X := h * ℓ with hX
  have hX3 : 3 * h * ℓ = 3 * X := by rw [hX]; ring
  rw [hX3] at hdeep hfit ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ o (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  have S : RimSet A 𝒯 z₀ φ ℓ X := by
    refine ⟨hd, hadm, ⟨?_, by linarith⟩, htop, hhℓ, hℓ⟩
    rwa [neg_add, ← sub_eq_add_neg]
  have hclean : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(3 * X)) (-(X / 2))) :=
    ⟨fun T hT _ => hadm T hT, by rw [hd.cover]; exact (slab_mono le_rfl (by linarith) (by linarith)).trans hdeep⟩
  obtain ⟨c, h1, h2, hc⟩ := hcut A 𝒯 hv.sep hd z₀ φ ℓ (-(3 * X)) (-(X / 2)) σ m θ o hℓ (by linarith) hσ hσ1 hm hclean hfit
  set E := K * (σ * ℓ + m / (-(X / 2) - -(3 * X)) + 1) with hE
  have F : CutBelow 𝒯 z₀ φ ℓ X ⟨θ, o, z₀, φ, ℓ, σ, c⟩ := CutBelow.of ⟨θ, o, z₀, φ, ℓ, σ, c⟩ rfl rfl rfl hσ1 𝒯 h1 h2
  set Q := Cut.mk θ o z₀ φ ℓ σ c with hQ
  obtain ⟨z, n, hz, hs1⟩ := hc.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hE0 := hc.hp_nonneg
  obtain ⟨R, hR, hRsum⟩ := exists_chain hv z₀ φ (ℓ / 2)
  have hrim : |∑ e' ∈ R, Φ e'.1 e'.2| ≤ C / ζ := by
    refine hRsum hw hζ fun i β hβ hi => ?_
    obtain ⟨j, h3, h4, h5, h6⟩ := (hR _).1 hi
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h3
    simp only at h7 h8
    rw [← h7, ← h8] at h4
    rw [← h7] at h5
    rw [← h8] at h6
    have h9 : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine hsides (v i) (hv.mem i) β (hβ ▸ hv.mem (i + 1)) (hβ ▸ hv.segment_subset_frontier i) (mem_slab.2 ⟨by linarith, ?_, ?_⟩)
    · exact S.win.upper_of_pos_lt hv i (by linarith) h4
    · exact S.top _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (hv.mem i))) (by linarith)
  set rest := bdry (Q.up 𝒯) \ Q.lowEdges 𝒯 with hrest
  have hlow : Q.lowEdges 𝒯 ⊆ bdry (Q.up 𝒯) := Finset.filter_subset _ _
  have hsplit : ∑ e' ∈ rest, Φ e'.1 e'.2 + ∑ e' ∈ Q.lowEdges 𝒯, Φ e'.1 e'.2 = ∑ e' ∈ bdry (Q.up 𝒯), Φ e'.1 e'.2 := Finset.sum_sdiff hlow
  have hdiff : ∑ e' ∈ rest \ R, Φ e'.1 e'.2 - ∑ e' ∈ R \ rest, Φ e'.1 e'.2 = ∑ e' ∈ rest, Φ e'.1 e'.2 - ∑ e' ∈ R, Φ e'.1 e'.2 :=
    Finset.sum_sdiff_sub_sum_sdiff
  have d1 : |∑ e' ∈ rest \ R, Φ e'.1 e'.2| ≤ C * (15552 * (4 * X / 8 + 1)) := by
    refine end_sum hd hC hw.bdd z₀ φ ℓ (-(3 * X)) (4 * X) (by linarith) _ fun e' he => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 he
    obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h3
    exact S.near_of_rest hv F hR h5 h6 h4
  have d2 : |∑ e' ∈ R \ rest, Φ e'.1 e'.2| ≤ C * (15552 * (4 * X / 8 + 1)) := by
    refine end_sum hd hC hw.bdd z₀ φ ℓ (-(3 * X)) (4 * X) (by linarith) _ fun e' he => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 he
    exact S.near_of_side hv F hR h3 fun h5 => h4 (Finset.mem_sdiff.2 h5)
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => hadm T (hsub hT)
  have hexIn : Ex (Q.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * X)) (X / 8)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT _ => hadm T hT
    obtain ⟨h5, hA, h6, p, hp, h7⟩ := F.up.1 hT
    have h8 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA (S.cen h5) (mem_hull_of_mem hp))
    have h9 := F.low h7
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, S.top _ (S.hull_sub h5 (S.cen h5)) (by linarith)⟩⟩
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 := (abs_le.1 hrim).1
  have q3 := (abs_le.1 d1).1
  have q4 := (abs_le.1 d2).2
  have q6 : 2 * (C * (15552 * (4 * X / 8 + 1))) ≤ C * (90000 * (X + 1)) := by
    have : C * (2 * (15552 * (4 * X / 8 + 1))) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  have hs0 : 0 ≤ σ * ℓ := mul_nonneg hσ (by linarith)
  refine price_numbers (E := E) hC hs0 (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le hs0 hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / ζ) = C / ζ := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  have q7 : 0 ≤ C * (4 * (σ * ℓ) + 2 * E) := mul_nonneg hC (by linarith)
  have q8 : 0 ≤ C / ζ := div_nonneg hC hζ.le
  rw [e2] at q1
  rw [e1]
  clear_value E
  clear hs1 hrim d1 d2 hcut hwave
  linarith
end
namespace E99Hoop.Price
noncomputable section
end
end E99Hoop.Price
end

section -- E99Hoop.ShortRun.FirstGeom
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim Price
noncomputable section
section Geometry
variable {A : Finset R2d} (H : RimData A)
theorem norm_smul_e {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) : ‖r • e ψ‖ = r := by
  rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hr]
theorem depth_ge (z : R2d) : H.D / 2 - 11 / 10 * √H.D - ‖z - H.o‖ ≤ depth A z := by
  refine le_depth H.frontier_nonempty ?_
  refine Set.Subset.trans ?_ H.round.inside
  refine (Metric.ball_subset_ball' ?_).trans Metric.ball_subset_closedBall
  rw [dist_eq_norm]
  exact le_of_eq (sub_add_cancel _ _)
theorem depth_le' {z : R2d} (hz : z ∈ hull A) {r ψ : ℝ} (hr : 0 ≤ r) (h : z = H.o + r • e ψ) : depth A z ≤ H.D / 2 + 11 / 10 * √H.D - r := by
  have h0 : r ≤ H.D / 2 + 11 / 10 * √H.D := by
    have h1 := H.round.outer z hz
    rwa [h, dist_eq_norm, add_sub_cancel_left, norm_smul_e hr] at h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hr1 : 0 ≤ H.D / 2 + 11 / 10 * √H.D + η := by linarith
  have hw : H.o + (H.D / 2 + 11 / 10 * √H.D + η) • e ψ ∉ hull A := fun hw => by
    have h1 := H.round.outer _ hw
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_e hr1] at h1
    change _ ≤ H.D / 2 + 11 / 10 * √H.D at h1
    linarith
  refine (depth_le hz hw).trans ?_
  rw [h, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith
structure NearRun (H : RimData A) (o : R2d) (α s δ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  first : |H.φ a - (α - s / 2)| ≤ δ
  last : |H.φ (a + N) - (α + s / 2)| ≤ δ
  len : |(N : ℝ) - s * radius A| ≤ δ * radius A
  rad : 11 / 10 * √H.D ≤ δ * radius A
  dir : 33 / 10 / √√H.D ≤ δ
  cen : ‖H.o - o‖ ≤ δ * radius A
variable {H} {o : R2d} {α s δ : ℝ} {a : ℤ} {N : ℕ}
theorem radius_pos (H : RimData A) : 0 < radius A := by
  have := H.big
  rw [radius]
  linarith
theorem D_half (H : RimData A) : H.D / 2 = radius A := rfl
theorem NearRun.scaled (h : NearRun H o α s δ a N) {lo hi l₂ h₂ : ℝ} (h0 : 0 ≤ h₂) (hlo : l₂ * radius A ≤ lo) (hhi : hi ≤ h₂ * radius A) {z : R2d}
    (hz : z ∈ H.band a N lo hi) : dist ((radius A)⁻¹ • (z - o)) (e α) ≤ s / 2 + h₂ + 4 * δ ∧ ‖(radius A)⁻¹ • (z - o)‖ ≤ 1 + 2 * δ - l₂ := by
  have hR := radius_pos H
  obtain ⟨hzA, ⟨r, hr, ψ, hψ1, hψ2, hzr⟩, hd1, hd2⟩ := hz
  have k1 := depth_ge H z
  have k2 := depth_le' H hzA hr.le hzr
  rw [D_half] at k1 k2
  have k3 : ‖z - H.o‖ = r := by rw [hzr, add_sub_cancel_left, norm_smul_e hr.le]
  rw [k3] at k1
  have k4 := h.rad
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h.first
  obtain ⟨q, hq⟩ : ∃ q, q = (radius A)⁻¹ * r := ⟨_, rfl⟩
  have hqr : r = radius A * q := by rw [hq, mul_inv_cancel_left₀ hR.ne']
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 + δ - l₂ := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith
  have q2 : 1 - δ - h₂ ≤ q := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith
  have q3 : q ≤ 1 + δ := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith [depth_nonneg (A := A) z]
  have hc : ‖(radius A)⁻¹ • (H.o - o)‖ ≤ δ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_comm]
    exact h.cen
  have hy : (radius A)⁻¹ • (z - o) = (radius A)⁻¹ • (H.o - o) + q • e ψ := by
    rw [hzr, hq, mul_smul, ← smul_add]
    congr 1
    abel
  constructor
  · have e1 : (radius A)⁻¹ • (z - o) - e α = (radius A)⁻¹ • (H.o - o) + ((q - 1) • e ψ + (e ψ - e α)) := by
      rw [hy]
      module
    rw [dist_eq_norm, e1]
    have t1 := norm_add_le ((radius A)⁻¹ • (H.o - o)) ((q - 1) • e ψ + (e ψ - e α))
    have t2 := norm_add_le ((q - 1) • e ψ) (e ψ - e α)
    have t3 : ‖(q - 1) • e ψ‖ ≤ δ + h₂ := by
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have t4 : ‖e ψ - e α‖ ≤ s / 2 + δ := (dist_e_le ψ α).trans (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rw [hy]
    have t1 := norm_add_le ((radius A)⁻¹ • (H.o - o)) (q • e ψ)
    rw [norm_smul_e q0] at t1
    linarith
theorem sin_low {x s δ u t : ℝ} (hs : s ≤ 1) (hδ : δ ≤ s / 100) (ht0 : 0 ≤ t) (ht : t ≤ s / 100) (hu : u ≤ 1 / 2) (h1 : s / 2 - δ ≤ x) (h2 : x ≤ s / 2 + δ) :
    s / 32 ≤ (1 - u) * Real.sin x - (t + δ) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hs0 : 0 ≤ s := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h3 := Real.mul_le_sin hx0 (by linarith)
  have h4 : 1 / 2 * x ≤ 2 / π * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  have h5 : 0 ≤ Real.sin x := by linarith
  have h6 : 1 / 2 * Real.sin x ≤ (1 - u) * Real.sin x := mul_le_mul_of_nonneg_right (by linarith) h5
  linarith
theorem NearRun.disk (h : NearRun H o α s δ a N) (hs : s ≤ 1) (hδ : δ ≤ s / 100) {u t lo hi : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ s / 100) (hu : u ≤ 1 / 2)
    (hut : t + 2 * δ ≤ u) (hlo : lo ≤ (u - t - 2 * δ) * radius A) (hhi : (u + t + 2 * δ) * radius A ≤ hi) (hR10 : 10 ≤ s / 32 * radius A) {z : R2d}
    (hz : dist ((radius A)⁻¹ • (z - o)) ((1 - u) • e α) ≤ t) : z ∈ H.band a N lo hi ∩ H.ends a N := by
  have hR := radius_pos H
  have hpi := Real.pi_gt_three
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have k4 := h.rad
  obtain ⟨w, hw⟩ : ∃ w, w = ((radius A)⁻¹ • (z - o) - (1 - u) • e α) + (radius A)⁻¹ • (o - H.o) := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ t + δ := by
    rw [hw]
    refine (norm_add_le _ _).trans (add_le_add (by rwa [← dist_eq_norm]) ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_comm, norm_sub_rev]
    exact h.cen
  have hzw : z - H.o = radius A • ((1 - u) • e α + w) := by
    have e1 : (1 - u) • e α + w = (radius A)⁻¹ • (z - H.o) := by
      rw [hw, show z - H.o = (z - o) + (o - H.o) by abel, smul_add]
      abel
    rw [e1, smul_inv_smul₀ hR.ne']
  have hcr : ∀ v : R2d, ‖v‖ = 1 → |cross v w| ≤ t + δ := fun v hv => by
    have := abs_cross_le v w
    rw [hv, one_mul] at this
    exact this.trans hwn
  have c1 : 10 ≤ cross (e (H.φ a)) (z - H.o) := by
    rw [hzw, cross_smul_right, cross_add_right, cross_smul_right, cross_e_e]
    have s1 := sin_low (x := α - H.φ a) hs hδ ht0 ht hu (by linarith) (by linarith)
    have s2 := (abs_le.1 (hcr _ (norm_e (H.φ a)))).1
    refine hR10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le
  have c2 : 10 ≤ cross (z - H.o) (e (H.φ (a + N))) := by
    rw [hzw, cross_smul_left, cross_add_left, cross_smul_left, cross_e_e]
    have s1 := sin_low (x := H.φ (a + N) - α) hs hδ ht0 ht hu (by linarith) (by linarith)
    have s2 := (abs_le.1 (hcr _ (norm_e (H.φ (a + N))))).2
    rw [cross_swap] at s2
    refine hR10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le
  have hs0 : 0 ≤ s := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h.first
  have hs1 : 0 < s := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0] at hR10
      norm_num at hR10
    · exact h0
  have hsec : z ∈ sector H.o (H.φ a) (H.φ (a + N)) := mem_sector (by linarith) (by linarith) (by linarith) (by linarith)
  have n1 : ‖z - H.o‖ ≤ radius A * (1 - u + t + δ) := by
    rw [hzw, norm_smul, Real.norm_of_nonneg hR.le]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have := norm_add_le ((1 - u) • e α) w
    rw [norm_smul_e (by linarith)] at this
    linarith
  have n2 : radius A * (1 - u - t - δ) ≤ ‖z - H.o‖ := by
    rw [hzw, norm_smul, Real.norm_of_nonneg hR.le]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have := norm_sub_le ((1 - u) • e α + w) w
    rw [add_sub_cancel_right, norm_smul_e (by linarith)] at this
    linarith
  have hzA : z ∈ hull A := by
    refine H.round.inside ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    change _ ≤ H.D / 2 - 11 / 10 * √H.D
    rw [D_half]
    have := mul_nonneg hR.le (show 0 ≤ u - t - 2 * δ by linarith)
    linarith
  obtain ⟨r, hr, ψ, -, -, hzr⟩ := id hsec
  have k1 := depth_ge H z
  have k2 := depth_le' H hzA hr.le hzr
  have k3 : ‖z - H.o‖ = r := by rw [hzr, add_sub_cancel_left, norm_smul_e hr.le]
  rw [← k3] at k2
  rw [D_half] at k1 k2
  exact ⟨⟨hzA, hsec, by linarith, by linarith⟩, le_infDist_ray (H.c_polar a) (c1.trans (le_abs_self _)),
    le_infDist_ray (H.c_polar (a + N)) (by rw [cross_swap, abs_neg]; exact c2.trans (le_abs_self _))⟩
theorem NearRun.side_dir (h : NearRun H o α s δ a N) {j : ℤ} (h1 : a ≤ j) (h2 : j < a + N) : |H.α j - (α + π / 2)| ≤ s / 2 + 2 * δ := by
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have f3 := h.dir
  have m1 := H.φ_mono.monotone h1
  have m2 := H.φ_mono.monotone h2.le
  have n1 := abs_le.1 (H.polar.near j)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at n1
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Geometry
theorem centre_dist {x y : R2d} {r r' : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall x r ⊆ Metric.closedBall y r') : ‖y - x‖ ≤ r' - r := by
  obtain ⟨u, hu, hxy⟩ : ∃ u : R2d, ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
    by_cases h0 : x - y = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖x - y‖⁻¹ • (x - y), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : x + r • u ∈ Metric.closedBall y r' := h (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr])
  have h2 : x + r • u - y = (‖x - y‖ + r) • u := by
    rw [add_smul, ← hxy]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm, h2, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h1
  rw [norm_sub_rev]
  linarith
theorem exists_nearRun {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) (α : ℝ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ H : RimData (A n), H.tri = L.tri n ∧ ∃ (a : ℤ) (N : ℕ), NearRun H (L.o n) α s δ a N := by
  have hsq := Real.tendsto_sqrt_atTop.comp hA.diam
  have hsq2 := Real.tendsto_sqrt_atTop.comp hsq
  have hδ1 : 0 < min (δ / 2) 1 := by positivity
  filter_upwards [hA.diam.eventually_ge_atTop 400, L.round _ hδ1, hsq.eventually_ge_atTop (22 / 5 / δ), hsq.eventually_ge_atTop (36 * s / δ),
    hsq2.eventually_ge_atTop (33 / 10 / δ), hA.diam.eventually_ge_atTop (16 / δ)] with n h1 h2 h3 h4 h5 h6
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨β, hβ⟩ := hv.exists_angles
  obtain ⟨c, hc⟩ := hv.exists_roundAt_opt (hA.opt n).1 h1
  obtain ⟨φ, hφ⟩ := hc.exists_polar hv hβ h1
  let H : RimData (A n) := ⟨k, v, β, c, φ, L.tri n, hv, hβ, hc, hφ, h1, L.del n, (hA.limData L).adm n⟩
  refine ⟨H, rfl, ?_⟩
  simp only [Function.comp_apply] at h3 h4 h5
  change 22 / 5 / δ ≤ √H.D at h3
  change 36 * s / δ ≤ √H.D at h4
  change 33 / 10 / δ ≤ √√H.D at h5
  change 16 / δ ≤ H.D at h6
  have hD : 400 ≤ H.D := h1
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hD0 : 0 < H.D := by linarith
  have hq0 : 0 < √H.D := by linarith
  have hqq : 0 < √√H.D := Real.sqrt_pos.2 hq0
  have hR : 0 < radius (A n) := radius_pos H
  have hRD : H.D = 2 * radius (A n) := by rw [← D_half H]; ring
  rw [div_le_iff₀ hδ] at h3 h4 h5 h6
  obtain ⟨a, ha1, ha2⟩ := exists_first H.φ_mono H.polar.period (α - s / 2)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊s * radius (A n)⌋₊ := ⟨_, rfl⟩
  have N1 : (N : ℝ) ≤ s * radius (A n) := by rw [hN]; exact Nat.floor_le (by positivity)
  have N2 : s * radius (A n) < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have rad : 11 / 10 * √H.D ≤ δ / 2 * radius (A n) := by
    have := mul_le_mul_of_nonneg_right h3 hq0.le
    have e1 : √H.D * δ * √H.D = δ * H.D := by rw [mul_right_comm, ← sq, q2, mul_comm]
    have e3 : δ * H.D = 2 * (δ * radius (A n)) := by rw [hRD]; ring
    linarith
  have st := (abs_le.1 (H.φ_sub_le (a - 1) 1)).2
  rw [Nat.cast_one, Nat.cast_one, sub_add_cancel, mul_one] at st
  have h9 : 9 / √H.D ≤ 1 := (div_le_one hq0).2 (by linarith)
  have h8 : 2 / H.D ≤ δ / 8 := by
    rw [div_le_iff₀ hD0]
    linarith
  have st2 : 2 / H.D * (9 / √H.D) ≤ δ / 8 * 1 := mul_le_mul h8 h9 (by positivity) (by positivity)
  have sN := abs_le.1 (H.φ_sub_le a N)
  have e2 : 2 * (N : ℝ) / H.D ≤ s := by
    rw [div_le_iff₀ hD0, hRD]
    linarith
  have e3 : s - δ / 8 ≤ 2 * (N : ℝ) / H.D := by
    have e4 : s ≤ 2 * (N : ℝ) / H.D + 2 / H.D := by
      rw [← add_div, le_div_iff₀ hD0, hRD]
      linarith
    linarith
  have e5 : 2 * (N : ℝ) / H.D * (9 / √H.D) ≤ δ / 4 := by
    refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    linarith
  refine ⟨a, N, ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [sN.1], by linarith [sN.2]⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [hRD] at h6
    have : 1 ≤ δ * radius (A n) := by linarith
    linarith
  · have : 0 ≤ δ * radius (A n) := by positivity
    linarith
  · have : 0 ≤ δ * radius (A n) := by positivity
    linarith
  · rw [div_le_iff₀ hqq]
    linarith
  · have h7 : Metric.closedBall (L.o n) ((1 - min (δ / 2) 1) * radius (A n)) ⊆ Metric.closedBall H.o (radius (A n) + 11 / 10 * √H.D) := fun x hx =>
      Metric.mem_closedBall.2 (H.round.outer x (h2.1 hx))
    have h10 := centre_dist (mul_nonneg (sub_nonneg.2 (min_le_right _ _)) hR.le) h7
    have h11 := mul_le_mul_of_nonneg_right (min_le_left (δ / 2) 1) hR.le
    linarith
theorem exIn_compact {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ] (h : Limit.LimData A o tri μ)
    {K : Set R2d} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ U : Set R2d, (∀ z ∈ U, (radius (A n))⁻¹ • (z - o n) ∈ K) → exIn (tri n) U ≤ (μ.real K + η) * radius (A n) := by
  classical
  obtain ⟨V, hKV, hVo, hV⟩ := hK.exists_isOpen_lt_add (μ := μ) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨f, f1, f0, fc, f01⟩ := exists_continuous_one_zero_of_isCompact hK hVo.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hKV)
  have hV2 : μ.real V < μ.real K + η := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hη.le, ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).2 hV
  have hint : ∫ x, f x ∂μ < μ.real K + η := by
    refine lt_of_le_of_lt ?_ hV2
    rw [← MeasureTheory.integral_indicator_one hVo.measurableSet]
    refine integral_mono (f.continuous.integrable_of_hasCompactSupport fc) ((integrable_const (1 : ℝ)).indicator hVo.measurableSet) fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      exact (f01 x).2
    · rw [Set.indicator_of_notMem hx, f0 hx]
      rfl
  filter_upwards [(h.weak f f.continuous fc).eventually_lt_const hint, h.top.eventually_gt_atTop 0] with n h1 hR U hU
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine le_trans ?_ h1.le
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have hex := (h.adm n T hT).exF_nonneg
  split_ifs with hm
  · rw [f1 (hU _ hm), Pi.one_apply, mul_one]
  · exact mul_nonneg hex (f01 _).1
end
end Fr
end ShortRun
end E99Hoop
end

section -- E99Hoop.Rim.ExampleRuns
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace Ex
noncomputable section
variable {A : Finset R2d} {k : ℕ}
theorem exists_odd (x : ℝ) : ∃ k : ℕ, Odd k ∧ 2800 ≤ k ∧ x ≤ k := by
  obtain ⟨m, hm⟩ := exists_nat_ge x
  refine ⟨2 * (m + 1400) + 1, ⟨m + 1400, rfl⟩, by omega, ?_⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]
theorem diam_reg_le (hk : 3 ≤ k) : Real.cos (th k / 2) / Real.sin (th k) ≤ k / 2 := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 := Real.mul_le_sin h0.le (by linarith [pi_pos])
  have h3 : 2 / π * th k * k = 2 := by
    rw [mul_assoc, th_mul hk, div_mul_cancel₀ _ pi_pos.ne']
  have h4 := mul_le_mul_of_nonneg_right h2 hk0.le
  rw [div_le_iff₀ hs]
  linarith [Real.cos_le_one (th k / 2)]
theorem chord_reg (hk : 3 ≤ k) (i : ℤ) :
    regV k (i : ZMod k) - regV k ((0 : ℤ) : ZMod k) = (Real.sin (th k * i) / Real.sin (th k)) • e (th k * i + π / 2) := by
  have hs := sin_th_pos hk
  rw [regV_int hk, regV_int hk, ← smul_sub, e_sub_e, smul_smul]
  have e1 : (2 * th k * (i : ℝ) - 2 * th k * ((0 : ℤ) : ℝ)) / 2 = th k * i := by
    push_cast
    ring
  have e2 : (2 * th k * ((0 : ℤ) : ℝ) + 2 * th k * (i : ℝ)) / 2 = th k * i := by
    push_cast
    ring
  rw [e1, e2]
  congr 1
  field_simp
theorem fits_band {H : RimData A} {θ ε σ m lo hi : ℝ} (h : Fits (unitLattice θ 0) (A : Set R2d) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0) (hσ : ε ≤ σ) (hm : 0 ≤ m)
    (hlo : 5 ≤ lo) (a : ℤ) (N : ℕ) : Fits (unitLattice θ 0) (A : Set R2d) (H.band a N lo hi ∩ H.ends a N) σ m :=
  h.mono (fun _ hz => ⟨hz.1.1, hlo.trans hz.1.2.2.1⟩) hσ hm
theorem exIn_band {H : RimData A} {ε lo hi : ℝ} (h : exIn H.tri {z | 8 ≤ depth A z} ≤ ε) (hlo : 8 ≤ lo) (a : ℤ) (N : ℕ) : exIn H.tri (H.band a N lo hi) ≤ ε :=
  (exIn_mono' H.del H.adm fun _ _ (hz : _ ∈ H.band a N lo hi) => hlo.trans hz.2.2.1).trans h
theorem exists_reg_run (hodd : Odd k) (hk : 2800 ≤ k) {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) {N : ℕ} (hN : 16 ≤ ι * N) (θ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A), (∀ i, H.α i = th k * (2 * i + 1) + π / 2) ∧ H.D = Real.cos (th k / 2) / Real.sin (th k) ∧
      H.Clean ι ϑ 0 N ∧ H.FitsStrip ι σ 0 N θ 0 ∧ H.turn 0 N ≤ 4 * N / H.D := by
  have hN0 : (0 : ℝ) < N := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hι.le (not_lt.1 hc)
    linarith
  obtain ⟨A, H, -, -, h3, h4, h5, h6, -⟩ := exists_filled_reg hodd hk θ (ε := min σ (ϑ * N)) (by positivity)
  refine ⟨A, H, h3, h4, exIn_band (h6.trans (min_le_right _ _)) (by linarith) 0 N, fits_band h5 (min_le_left _ _) (by positivity) (by linarith) 0 N, ?_⟩
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD := H.D_ge
  have hD2 : H.D ≤ k / 2 := by
    rw [h4]
    exact diam_reg_le hk3
  have h7 : H.turn 0 N = th k * (2 * (N - 1)) := by
    rw [RimData.turn, h3, h3]
    push_cast
    ring
  have h0 := th_pos hk3
  rw [h7, le_div_iff₀ (by linarith)]
  have h8 : th k * H.D ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_left hD2 h0.le
    have h9 := th_mul hk3
    linarith
  have h10 : 0 ≤ th k * H.D := by positivity
  nlinarith [Real.pi_lt_d4]
theorem exists_clean_run' {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (N₀ θ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (p : R2d), N₀ ≤ N ∧ (N : ℝ) ≤ H.D / 1000 ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θ p := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₀ (16 / ι))
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7000 * N)
  have h1 : 16 ≤ ι * N := by
    have := (div_le_iff₀ hι).1 ((le_max_right _ _).trans hN)
    linarith
  obtain ⟨A, H, -, h4, h5, h6, -⟩ := exists_reg_run hodd hk hι hϑ hσ h1 θ
  refine ⟨A, H, 0, N, 0, (le_max_left _ _).trans hN, ?_, h5, h6⟩
  have h7 := le_diam_reg (k := k) (by omega)
  rw [h4]
  linarith
theorem exists_clean_run {ι ϑ : ℝ} (hι : 0 < ι) (_hι' : ι ≤ 1 / 100) (hϑ : 0 < ϑ) (N₀ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N ∧ (N : ℝ) ≤ H.D / 1000 ∧ H.Clean ι ϑ a N := by
  obtain ⟨A, H, a, N, -, h1, h2, h3, -⟩ := exists_clean_run' hι hϑ one_pos N₀ 0
  exact ⟨A, H, a, N, h1, h2, h3⟩
theorem exists_flat_run {τ₀ : ℝ} (hτ₀ : GoodTilt τ₀) {η h r : ℝ} (hη : 0 < η) (hh0 : 0 < h) (hh : h ≤ 1 / 8) (hr : 0 < r) (R₁ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (β d τ θ : ℝ) (p : R2d), R₁ ≤ N ∧ (N : ℝ) ≤ H.D / 4 ∧ 0 < h ∧ h ≤ 1 / 8 ∧ 110 ≤ h * N ∧
      0 < d ∧ H.c (a + N) - H.c a = d • e β ∧ (∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) ∧
      Fits (unitLattice θ p) (A : Set R2d) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) ∧
      GoodTilt τ ∧ tiltDist τ τ₀ ≤ 2 * r ∧ tiltDist θ (β - τ) ≤ 10 * η / N ∧ τ = τ₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R₁ (110 / h))
  have hhN : 110 ≤ h * N := by
    have := (div_le_iff₀ hh0).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hh0.le (not_lt.1 hc)
    linarith
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (max (28 * N) (4 * (N : ℝ) ^ 2 / η))
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : 28 * (N : ℝ) ≤ k := (le_max_left _ _).trans hkN
  have hk2 : 4 * (N : ℝ) ^ 2 ≤ k * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hkN)
  have h0 := th_pos hk3
  have hs := sin_th_pos hk3
  have hthN : th k * N < π := by
    rw [← th_mul hk3]
    exact mul_lt_mul_of_pos_left (by linarith) h0
  have hrise : N * (th k * N) ≤ η := by
    have h1 : N * (th k * N) * k = π * (N : ℝ) ^ 2 := by
      rw [← th_mul hk3]
      ring
    have h2 : π * (N : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (sq_nonneg _)
    refine le_of_mul_le_mul_right (a := (k : ℝ)) ?_ hk0
    linarith
  obtain ⟨A, H, -, h2, -, h4, h5, -, -⟩ := exists_filled_reg hodd hk (th k * N + π / 2 - τ₀) hη
  have hc : ∀ i : ℤ, H.c i - H.c 0 = (Real.sin (th k * i) / Real.sin (th k)) • e (th k * i + π / 2) := fun i => by
    rw [h2, h2]
    exact chord_reg hk3 i
  refine ⟨A, H, 0, N, th k * N + π / 2, Real.sin (th k * N) / Real.sin (th k), τ₀, th k * N + π / 2 - τ₀, 0, (le_max_left _ _).trans hN, ?_, hh0, hh, hhN, ?_, ?_, ?_,
    fits_band h5 le_rfl (by positivity) (by linarith) 0 N, hτ₀, ?_, ?_, rfl⟩
  · have := le_diam_reg hk3
    rw [h4]
    linarith
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hthN) hs
  · rw [zero_add, hc, Int.cast_natCast]
  · intro i hi0 hi1
    rw [zero_add] at hi1
    have g0 : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have g1 : (i : ℝ) ≤ N := by exact_mod_cast hi1
    have g2 := St.norm_c_sub_le H i 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg g0] at g2
    rw [hc, norm_smul, norm_e, mul_one, Real.norm_eq_abs] at g2
    rw [hc, cross_smul_right, cross_e_e, abs_mul]
    have g3 : |Real.sin (th k * i + π / 2 - (th k * N + π / 2))| ≤ th k * N := by
      refine Real.abs_sin_le_abs.trans ?_
      have g4 := mul_le_mul_of_nonneg_left g1 h0.le
      have g5 := mul_nonneg h0.le g0
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul (g2.trans g1) g3 (abs_nonneg _) hN0.le).trans hrise
  · rw [tiltDist_self]
    linarith
  · rw [tiltDist_self]
    positivity
theorem flatRun_applies (hF : FlatRun) : ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η h M : ℝ, 0 < η → η ≤ η₀ → 0 < h → h ≤ 1 / 8 →
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ N ∧ (w τ₀ - C * (h + √η)) * N ≤ H.cost h a N := by
  obtain ⟨C, η₀, hη₀, hF⟩ := hF
  refine ⟨C, η₀, hη₀, fun τ₀ hτ₀ η h M hη hη' hh0 hh => ?_⟩
  obtain ⟨r, hr, R₁, hF⟩ := hF τ₀ hτ₀ η hη hη'
  obtain ⟨A, H, a, N, β, d, τ, θ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩ := exists_flat_run hτ₀ hη hh0 hh hr (max M R₁)
  exact ⟨A, H, a, N, (le_max_left _ _).trans h1, hF A H a N h β d τ θ p ((le_max_right _ _).trans h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩
theorem exists_short_run {ι ϑ σ s₀ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (hs₀ : 0 < s₀) (τ₀ N₀ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : R2d), N₀ ≤ N ∧ (N : ℝ) ≤ s₀ * √H.D ∧ H.turn a N ≤ 4 * N / H.D ∧ H.Clean ι ϑ a N ∧
      H.FitsStrip ι σ a N θ p ∧ a ≤ i ∧ i < a + N ∧ H.α i - θ = τ₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₀ (16 / ι))
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7 * (N / s₀) ^ 2)
  have h1 : 16 ≤ ι * N := by
    have := (div_le_iff₀ hι).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at h1
      linarith
    · exact h0
  obtain ⟨A, H, h3, h4, h5, h6, h7⟩ := exists_reg_run hodd hk hι hϑ hσ h1 (th k * (2 * ((0 : ℤ) : ℝ) + 1) + π / 2 - τ₀)
  refine ⟨A, H, 0, N, 0, _, 0, (le_max_left _ _).trans hN, ?_, h7, h5, h6, le_rfl, by omega, by rw [h3]; ring⟩
  have h8 := le_diam_reg (k := k) (by omega)
  have h9 : N / s₀ ≤ √H.D := by
    apply Real.le_sqrt_of_sq_le
    rw [h4]
    linarith
  rwa [div_le_iff₀' hs₀] at h9
theorem shortRun_applies (hS : ShortRun) : ∃ C : ℝ, ∃ η₀ > 0, ∀ ι η τ₀ M : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ N ∧ (w τ₀ - C * (ι + √η)) * N ≤ H.cost ι a N := by
  obtain ⟨C, η₀, hη₀, hS⟩ := hS
  refine ⟨C, η₀, hη₀, fun ι η τ₀ M hι hι' hη hη' hτ₀ => ?_⟩
  obtain ⟨r, hr, N₀, hS⟩ := hS ι hι hι' η hη hη' τ₀ hτ₀
  obtain ⟨s₀, hs₀, hS⟩ := hS 4
  obtain ⟨A, H, a, N, i, θ, p, h1, h2, h3, -, h5, h6, h7, h8⟩ := exists_short_run hι one_pos (mul_pos hι hη) hs₀ τ₀ (max M N₀)
  refine ⟨A, H, a, N, (le_max_left _ _).trans h1, hS A H a N i θ τ₀ p ((le_max_right _ _).trans h1) h2 h3 h5 h6 h7 ?_ hτ₀ ?_⟩
  · rw [h8, tiltDist_self]
    exact hr.le
  · rw [h8, tiltDist_self]
    positivity
theorem exists_block_run {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (τ₀ D₀ : ℝ) :
    ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : R2d), D₀ ≤ H.D ∧ √H.D ≤ 2 * N ∧ (N : ℝ) ≤ 2 * √H.D ∧ H.turn a N ≤ 4 * N / H.D ∧
      H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θ p ∧ a ≤ i ∧ i < a + N ∧ H.α i - θ = τ₀ := by
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7 * max D₀ ((16 / ι) ^ 2))
  have h8 := le_diam_reg (k := k) (by omega)
  have hk' : (2800 : ℝ) ≤ k := by exact_mod_cast hk
  set D := Real.cos (th k / 2) / Real.sin (th k) with hD
  have h9 : max D₀ ((16 / ι) ^ 2) ≤ D := by linarith
  have h10 : 1 ≤ √D := Real.one_le_sqrt.2 (by linarith)
  have h11 : 16 / ι ≤ √D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans h9)
  have h12 := Nat.le_ceil √D
  have h13 := Nat.ceil_lt_add_one (show 0 ≤ √D by linarith)
  have h1 : 16 ≤ ι * (⌈√D⌉₊ : ℕ) := by
    have := (div_le_iff₀ hι).1 (h11.trans h12)
    linarith
  have hN0 : 0 < ⌈√D⌉₊ := Nat.ceil_pos.2 (by linarith)
  obtain ⟨A, H, h3, h4, h5, h6, h7⟩ := exists_reg_run hodd hk hι hϑ hσ h1 (th k * (2 * ((0 : ℤ) : ℝ) + 1) + π / 2 - τ₀)
  refine ⟨A, H, 0, ⌈√D⌉₊, 0, _, 0, ?_, ?_, ?_, h7, h5, h6, le_rfl, by omega, by rw [h3]; ring⟩
  · rw [h4]
    exact (le_max_left _ _).trans h9
  · rw [h4]
    linarith
  · rw [h4]
    linarith
theorem blockPrice_applies {b : ℝ} (hB : BlockPrice b) : ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η τ₀ M : ℝ, 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    NoCoincidence τ₀ → ∃ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ H.D ∧ (min (w τ₀) (√3 * b) - C * (ι + √η)) * N ≤ H.cost ι a N := by
  obtain ⟨C, hB⟩ := hB
  refine ⟨C, fun ι hι hι' => ?_⟩
  obtain ⟨η₀, hη₀, hB⟩ := hB ι hι hι'
  refine ⟨η₀, hη₀, fun η τ₀ M hη hη' hτ₀ hτ₀' => ?_⟩
  obtain ⟨r, hr, ϑ, hϑ, hB⟩ := hB η hη hη' τ₀ hτ₀ hτ₀'
  obtain ⟨D₀, hB⟩ := hB 4 2 0
  obtain ⟨A, H, a, N, i, θ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_block_run hι hϑ (mul_pos hι hη) τ₀ (max M D₀)
  refine ⟨A, H, a, N, (le_max_left _ _).trans h1, hB A H a N i θ τ₀ p ((le_max_right _ _).trans h1) h2 h3 h4 h5 h6 h7 h8 ?_ hτ₀ ?_⟩
  · rw [h9, tiltDist_self]
    exact hr.le
  · rw [h9, tiltDist_self, mul_zero]
end
end Ex
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.LongHalf
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
def Shorter (H : RimData A) (ι σ ϑ η θr g N₀ : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ) : Prop :=
  ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → N' < N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N'
theorem halves (hSL : StripLattice) {ι η σ ϑ N₀ : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hη : 0 < η) (hσ : 0 < σ) (hϑ : 0 < ϑ) (hU : Unique ι σ η N₀) :
    ∃ ϑA > 0, ∃ X : ℝ, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), X ≤ N → (N : ℝ) ≤ H.D / 1000 → Right H ι σ ϑ η θr a N →
      Shorter H ι σ ϑ η θr g N₀ V a N → exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N → NotBad H ι g V a N := by
  obtain ⟨ϑS, hϑS, NS, hS⟩ := hSL (ι / 3) (2 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 9) (by positivity)
  refine ⟨min (ϑ / 3) ϑS, lt_min (by positivity) hϑS, max (max NS (3 * N₀)) 10, fun A H g θr V a N hN hND hQ hsh hex => ?_⟩
  have hN1 : NS ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : 3 * N₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : (10 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN₀ : N₀ ≤ N := by
    by_cases h : 0 ≤ N₀
    · linarith
    · linarith
  have hD := H.D_ge
  obtain ⟨Λ, p, hΛ⟩ := hS A H a N hN1 hND (by
    refine le_trans (exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)) (hex.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring))
  have hm : σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by
    have : 0 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨θ, pθ, hθ, hθr⟩ := hQ.lat
  have hιN : 0 < ι * N := by positivity
  have hdir : tiltDist Λ θr ≤ 9 / 2 * η / N := by
    have h1 : H.FitsStrip ι σ a N Λ p := fits_sub H le_rfl le_rfl (by linarith) (by linarith) (by linarith) le_rfl hm hΛ
    have h2 := hU A H a N hN₀ hND Λ θ p pθ h1 hθ
    have h3 := tiltDist_triangle Λ θ θr
    have h4 : 9 / 2 * η / (N : ℝ) = η / (2 * N) + 4 * η / N := by field_simp; ring
    linarith
  have key : ∀ (a' : ℤ) (h : ℕ), a ≤ a' → a' + h ≤ a + N → (N : ℝ) / 3 ≤ h → (h : ℝ) ≤ 3 / 5 * N → NotBad H ι g V a' h := by
    intro a' h h1 h2 h3 h4
    have hh0 : (0 : ℝ) < h := by linarith
    have hhN : (h : ℝ) < N := by linarith
    refine hsh a' h h1 h2 (by exact_mod_cast hhN) (by linarith) ⟨?_, Λ, p, ?_, ?_⟩
    · refine le_trans (exIn_mono H (band_sub H h1 h2 ?_ ?_)) (hex.trans ?_)
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · calc min (ϑ / 3) ϑS * N ≤ ϑ / 3 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le
          _ = ϑ * (N / 3) := by ring
          _ ≤ ϑ * h := mul_le_mul_of_nonneg_left h3 hϑ.le
    · refine fits_sub H h1 h2 (by linarith) ?_ ?_ le_rfl ?_ hΛ
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · have h5 : ((N : ℝ) / 3) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ σ * ι ^ 2 by positivity)
        calc σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 = σ * ι ^ 2 * ((N : ℝ) / 3) ^ 2 := by ring
          _ ≤ _ := h6
    · refine hdir.trans ((div_le_div_iff₀ hN0 hh0).2 ?_)
      have := mul_le_mul_of_nonneg_left h4 hη.le
      nlinarith [mul_pos hη hN0]
  obtain ⟨h, k, hhk, h1, h2⟩ : ∃ h k : ℕ, h + k = N ∧ k ≤ h ∧ h ≤ k + 1 := ⟨N - N / 2, N / 2, by omega, by omega, by omega⟩
  have e1 : (h : ℝ) + k = N := by exact_mod_cast hhk
  have e2 : (k : ℝ) ≤ h := by exact_mod_cast h1
  have e3 : (h : ℝ) ≤ k + 1 := by exact_mod_cast h2
  have n1 := key a h le_rfl (by omega) (by linarith) (by linarith)
  have n2 := key (a + h) k (by omega) (by omega) (by linarith) (by linarith)
  have hcost : H.cost ι a h + H.cost ι (a + h) k ≤ H.cost ι a N := by
    refine exIn_add_le H (fun z hz => band_disj H (b := a + N) le_rfl (by omega) (by push_cast; linarith) hz) ?_ ?_
    · refine band_sub H le_rfl (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine band_sub H (by omega) (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hshare : share V a h + share V (a + h) k ≤ share V a N := by
    have h3 := sum_share_le V (Finset.univ : Finset (Fin 2)) ![a, a + h] ![h, k] a N
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i _ j _ hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    simpa using h3
  unfold NotBad at n1 n2 ⊢
  have : g * N = g * h + g * k := by rw [← e1]; ring
  linarith
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.LongLevels
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
theorem levels_mult {c d : ℝ} (hc : 0 < c) (t : Finset ℕ) (h : ∀ l ∈ t, c * 2 ^ l / 64 ≤ d ∧ d ≤ 6 * (c * 2 ^ l)) : t.card ≤ 9 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  set l₀ := t.min' hne with hl₀
  have h0 := (h l₀ (t.min'_mem hne)).2
  have hsub : t ⊆ Finset.Icc l₀ (l₀ + 8) := by
    intro l hl
    refine Finset.mem_Icc.2 ⟨t.min'_le l hl, ?_⟩
    by_contra hcon
    have h1 : l₀ + 9 ≤ l := by omega
    have h2 := (h l hl).1
    have h3 : (2 : ℝ) ^ (l₀ + 9) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) h1
    rw [pow_add] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : 0 < c * 2 ^ l₀ := by positivity
    norm_num at h4
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega
def lev (H : RimData A) (a : ℤ) (N : ℕ) (c : ℝ) (l : ℕ) : Set R2d := H.band a N (c * 2 ^ l / 64) (6 * (c * 2 ^ l))
theorem levels_le (H : RimData A) (a : ℤ) (N : ℕ) {c X : ℝ} (hc : 0 < c) (s : Finset ℕ) (hs : ∀ l ∈ s, 6 * (c * 2 ^ l) ≤ X) :
    ∑ l ∈ s, exIn H.tri (lev H a N c l) ≤ 9 * exIn H.tri (H.band a N 0 X) := by
  have h := level_sum_le H s (lev H a N c) (H.band a N 0 X) 9 (fun l hl => band_sub H le_rfl le_rfl (by positivity) (hs l hl))
    fun z t _ hz => levels_mult hc (d := depth A z) t fun l hl => (hz l hl).2.2
  exact_mod_cast h
def start (q : ℕ → ℕ) (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | s + 1 => start q m₀ s + q (start q m₀ s) + 1
theorem start_mono (q : ℕ → ℕ) (m₀ : ℕ) : Monotone (start q m₀) := monotone_nat_of_le_succ fun s => by rw [start]; omega
theorem exists_scale (q : ℕ → ℕ) (m₀ S : ℕ) (hS : 0 < S) {f : ℕ → ℝ} {B : ℝ} (hB : ∑ t ∈ Finset.Ico m₀ (start q m₀ S), f t ≤ B) :
    ∃ s < S, ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t ≤ B / S := by
  have hsum : ∀ S, ∑ s ∈ Finset.range S, ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t = ∑ t ∈ Finset.Ico m₀ (start q m₀ S), f t := by
    intro S
    induction S with
    | zero => simp [start]
    | succ S ih =>
      rw [Finset.sum_range_succ, ih, start]
      have h1 : Finset.Icc (start q m₀ S) (start q m₀ S + q (start q m₀ S)) = Finset.Ico (start q m₀ S) (start q m₀ S + q (start q m₀ S) + 1) := by
        ext t
        rw [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [h1]
      exact Finset.sum_Ico_consecutive f (start_mono q m₀ (Nat.zero_le S)) (by omega)
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.2 hS
  obtain ⟨s, hs, h⟩ := Finset.exists_le_of_sum_le (s := Finset.range S) (Finset.nonempty_range_iff.2 hS.ne')
    (f := fun s => ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t) (g := fun _ => B / S) (by
      rw [hsum S, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hS0.ne']
      exact hB)
  exact ⟨s, Finset.mem_range.1 hs, h⟩
open Classical in
theorem bad_card (K q : ℕ) (u : ℕ → ℕ → Prop) : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, u l (j / 2 ^ l)).card ≤
    ∑ l ∈ Finset.range (q + 1), 2 ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => u l k).card := by
  have h1 : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, u l (j / 2 ^ l)) ⊆
      (Finset.range (q + 1)).biUnion fun l => (Finset.range (K * 2 ^ q)).filter fun j => u l (j / 2 ^ l) := by
    intro j hj
    obtain ⟨h1, l, hl, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨h1, h2⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l hl => ?_))
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  have hpos : 0 < 2 ^ l := by positivity
  have hpow : K * 2 ^ q = K * 2 ^ (q - l) * 2 ^ l := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => j / 2 ^ l) (fun j hj => ?_) _ fun k _ => ?_
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h3⟩
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact Finset.mem_range.1 h2
  · have h2 : ((Finset.range (K * 2 ^ q)).filter fun j => u l (j / 2 ^ l)).filter (fun j => j / 2 ^ l = k) ⊆ Finset.Ico (k * 2 ^ l) (k * 2 ^ l + 2 ^ l) := by
      intro j hj
      have h3 := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_Ico]
      have h4 := Nat.div_add_mod j (2 ^ l)
      have h5 := Nat.mod_lt j hpos
      rw [h3] at h4
      have h6 := Nat.zero_le (j % 2 ^ l)
      rw [mul_comm] at h4
      constructor <;> linarith
    refine (Finset.card_le_card h2).trans ?_
    rw [Nat.card_Ico]
    omega
def node (a : ℤ) (n l k : ℕ) : ℤ := a + (k * (2 ^ l * n) : ℕ)
open Classical in
theorem bad_le (H : RimData A) (a : ℤ) (N K q n : ℕ) (hn : K * 2 ^ q * n ≤ N) (hN : (N : ℝ) ≤ H.D / 100) {ι ϑ : ℝ} (Cl : ℕ → ℕ → Prop)
    (hCl : ∀ l k, l ≤ q → k < K * 2 ^ (q - l) → ¬ Cl l k →
      ϑ * (2 ^ l * n) ≤ exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l)))) (hϑ : 0 < ϑ) :
    ϑ * (n * ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
  have h1 : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card ≤
      ∑ l ∈ Finset.range (q + 1), 2 ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k).card := by
    convert bad_card K q fun l k => ¬ Cl l k
  have h2 : ((((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card : ℕ) : ℝ) ≤
      ∑ l ∈ Finset.range (q + 1), (2 : ℝ) ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k).card := by
    exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) hϑ.le
  refine h3.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  set B := (Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k with hB
  have hend : ∀ k ∈ B, (k + 1) * (2 ^ l * n) ≤ N := by
    intro k hk
    have h4 : k + 1 ≤ K * 2 ^ (q - l) := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have h5 : K * 2 ^ (q - l) * (2 ^ l * n) = K * 2 ^ q * n := by
      rw [← mul_assoc, mul_assoc K, ← pow_add, Nat.sub_add_cancel hl]
    exact (Nat.mul_le_mul_right _ h4).trans (h5.trans_le hn)
  have h4 : ∑ k ∈ B, exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l))) ≤ exIn H.tri (lev H a N (ι * n) l) := by
    refine sum_exIn_le H B _ _ (fun k hk => ?_) fun k hk k' hk' hne z hz => ?_
    · refine band_sub H ?_ ?_ le_rfl le_rfl
      · unfold node; omega
      · have h5 := hend k hk
        rw [add_mul, one_mul] at h5
        unfold node
        have h6 : ((k * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (N : ℕ) := Nat.cast_le.2 h5
        push_cast at h6 ⊢
        linarith
    · have hcase : ∀ i j, i ∈ B → j ∈ B → i < j → node a n l i + (2 ^ l * n : ℕ) ≤ node a n l j ∧ node a n l j + (2 ^ l * n : ℕ) ≤ a + N ∧ a ≤ node a n l i := by
        intro i j hi hj hij
        have h5 := hend j hj
        have h6 : (i + 1) * (2 ^ l * n) ≤ j * (2 ^ l * n) := Nat.mul_le_mul_right _ hij
        rw [add_mul, one_mul] at h5 h6
        unfold node
        have h7 : ((j * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (N : ℕ) := Nat.cast_le.2 h5
        have h8 : ((i * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (j * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h6
        rw [Nat.cast_add] at h7 h8
        refine ⟨by linarith, by linarith, by have := Int.natCast_nonneg (i * (2 ^ l * n)); linarith⟩
      have hwide : ∀ x : ℤ, a ≤ x → ((a + N : ℤ) : ℝ) - x ≤ H.D / 100 := by
        intro x hx
        have : (a : ℝ) ≤ x := Int.cast_le.2 hx
        push_cast
        linarith
      rcases lt_or_gt_of_ne hne with h5 | h5
      · obtain ⟨g1, g2, g3⟩ := hcase k k' hk hk' h5
        exact band_disj H g1 g2 (hwide _ g3) hz
      · obtain ⟨g1, g2, g3⟩ := hcase k' k hk' hk h5
        exact fun hz' => band_disj H g1 g2 (hwide _ g3) hz' hz
  refine le_trans ?_ h4
  have h5 : ∑ _k ∈ B, ϑ * ((2 : ℝ) ^ l * n) ≤ ∑ k ∈ B, exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l))) :=
    Finset.sum_le_sum fun k hk => hCl l k hl (Finset.mem_range.1 (Finset.mem_filter.1 hk).1) (Finset.mem_filter.1 hk).2
  refine le_trans (le_of_eq ?_) h5
  rw [Finset.sum_const, nsmul_eq_mul]
  ring
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.RimPay
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
namespace Fl
variable {A : Finset R2d} {H : RimData A} {a : ℤ} {N : ℕ}
theorem abs_lt_of_tilt {x y θ ζ : ℝ} (hxy : |x - y| ≤ 1 / 100) (hζ : ζ ≤ 1 / 200) (hx : tiltDist x θ < ζ) (hy : tiltDist y θ < ζ) : |x - y| < 2 * ζ := by
  have h1 : tiltDist x y < 2 * ζ := by
    have := tiltDist_triangle x θ y
    rw [tiltDist_comm θ y] at this
    linarith
  obtain ⟨t, k, h2, h3⟩ := exists_offset x y
  rw [h3] at h1
  have hk : k = 0 := by
    by_contra hk
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h5 : (k : ℝ) * (π / 3) = (x - y) - t := by linarith
    have h6 : |(k : ℝ) * (π / 3)| ≤ |x - y| + |t| := by
      rw [h5]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 3)] at h6
    nlinarith [Real.pi_gt_three]
  rw [hk, Int.cast_zero, zero_mul, add_zero] at h2
  rwa [h2, add_sub_cancel_left]
theorem few_parallel {κ ζ θ : ℝ} (hF : Flat H κ a N) (hκ : κ ≤ 1 / 100) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 200) :
    ∃ u w : ℕ, u ≤ w ∧ w ≤ N ∧ (w : ℝ) - u ≤ 2 + 4 * H.D * ζ ∧ (∀ j : ℕ, j < u → ζ ≤ tiltDist (H.α (a + j)) θ) ∧
      ∀ j : ℕ, w ≤ j → j < N → ζ ≤ tiltDist (H.α (a + j)) θ := by
  classical
  have hD : 0 < H.D := by linarith [H.D_ge]
  set P := (Finset.range N).filter fun j : ℕ => tiltDist (H.α (a + j)) θ < ζ with hP
  have hmem : ∀ j : ℕ, j ∈ P ↔ j < N ∧ tiltDist (H.α (a + j)) θ < ζ := fun j => by rw [hP, Finset.mem_filter, Finset.mem_range]
  rcases P.eq_empty_or_nonempty with h0 | h0
  · refine ⟨N, N, le_rfl, le_rfl, by rw [sub_self]; positivity, fun j hj => ?_, fun j h1 h2 => absurd h2 (by omega)⟩
    by_contra hc
    have := (hmem j).2 ⟨hj, not_le.1 hc⟩
    rw [h0] at this
    simp at this
  obtain ⟨m1, m2⟩ := (hmem _).1 (P.min'_mem h0)
  obtain ⟨n1, n2⟩ := (hmem _).1 (P.max'_mem h0)
  have hmn : P.min' h0 ≤ P.max' h0 := P.min'_le _ (P.max'_mem h0)
  set m := P.min' h0
  set n := P.max' h0
  refine ⟨m, n + 1, by omega, by omega, ?_, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · have s1 := hF.side m m1.le
    have s2 := hF.side n n1.le
    have h1 : |H.α (a + n) - H.α (a + m)| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := (abs_lt.1 (abs_lt_of_tilt h1 hζ n2 m2)).2
    have h3 := H.hoop.flat_run H.angles (a := a + m) (b := a + n) (by omega) (Δ := 2 * ζ) (by linarith) h2.le
    change _ ≤ 2 + H.D * (2 * ζ) / Real.cos (2 * ζ) at h3
    have h4 : 1 / 2 ≤ Real.cos (2 * ζ) := by
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * ζ)
      nlinarith
    have h5 : H.D * (2 * ζ) / Real.cos (2 * ζ) ≤ 4 * H.D * ζ := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ 4 * H.D * ζ := by positivity
      nlinarith
    push_cast at h3 ⊢
    linarith
  · by_contra hc
    have := P.min'_le j ((hmem j).2 ⟨by omega, not_le.1 hc⟩)
    omega
  · by_contra hc
    have := P.le_max' j ((hmem j).2 ⟨h2, not_le.1 hc⟩)
    omega
theorem exIn_add_le {𝒯 : Finset (Finset R2d)} {Y : Finset R2d} (hd : IsDelaunay Y 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {U V W : Set R2d} (hUV : ∀ z, z ∈ U → z ∉ V)
    (hU : ∀ z ∈ hull Y, z ∈ U → z ∈ W) (hV : ∀ z ∈ hull Y, z ∈ V → z ∈ W) : exIn 𝒯 U + exIn 𝒯 V ≤ exIn 𝒯 W := by
  classical
  have h1 : exIn 𝒯 U + exIn 𝒯 V = exIn 𝒯 (U ∪ V) := by
    unfold exIn
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]
      tauto
    · refine Finset.disjoint_left.2 fun T h2 h3 => ?_
      exact hUV _ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h3).2
  rw [h1]
  exact exIn_mono' hd ha fun z hz h => h.elim (hU z hz) (hV z hz)
theorem two_windows {b σ₀ C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hR : RW b σ₀ C) {κ ι σ m ζ θ : ℝ} {o : R2d} (hF : Flat H κ a N) (hκ : 0 < κ) (hκι : κ ≤ ι / 64)
    (hι : ι ≤ 1 / 200) (hN : 800 ≤ ι * N) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 200)
    (hfit : Fits (unitLattice θ o) A (H.band a N (ι / 32 * N) (2 * ι / 3 * N) ∩ H.ends a N) σ m) :
    b * (N - (2 + 4 * H.D * ζ) - 4 * (κ * N + 11)) - 2 * b * (ι * N) - 2 * C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) ≤
      exIn H.tri (H.band a N 0 (ι * N / 2)) := by
  obtain ⟨u, w, huw, hwN, hcount, h1, h2⟩ := few_parallel (θ := θ) hF (by linarith) hζ hζ1
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hκN : κ * N ≤ ι * N / 64 := by nlinarith
  have hκN0 : 0 ≤ κ * N := by positivity
  have hιN : ι * N ≤ N / 200 := by nlinarith
  have huw' : (u : ℝ) ≤ w := by exact_mod_cast huw
  have hwN' : (w : ℝ) ≤ N := by exact_mod_cast hwN
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have hsub : ((N - w : ℕ) : ℝ) = N - w := Nat.cast_sub hwN
  have p1 := window_pay hb hC hR hF hκ hκι hι hN hσ hσ₀ hm hζ hfit (u := 0) (v := u) (by omega) fun i i1 i2 => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = a + j := ⟨(i - a).toNat, by omega⟩
    exact h1 j (by omega)
  have p2 := window_pay hb hC hR hF hκ hκι hι hN hσ hσ₀ hm hζ hfit (u := w) (v := N - w) (by omega) fun i i1 i2 => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = a + j := ⟨(i - a).toNat, by omega⟩
    exact h2 j (by omega) (by omega)
  have hband : ∀ z ∈ hull A, κ * N ≤ E99Hoop.pos (H.c a) (H.α a) z → E99Hoop.pos (H.c a) (H.α a) z ≤ N - κ * N → lvl (H.c a) (H.α a) z ≤ 3 * (ι * N / 8) →
      z ∈ H.band a N 0 (ι * N / 2) := by
    intro z hz z1 z2 z3
    have := hF.shallow 0 N z (3 * (ι * N / 8)) (by omega) (by push_cast; linarith) (by push_cast; linarith) hz z3 (by linarith) (by linarith)
    rw [Nat.cast_zero, add_zero] at this
    exact ⟨this.1, this.2.1, this.2.2.1, by linarith [this.2.2.2]⟩
  have p3 := exIn_add_le H.del H.adm (W := H.band a N 0 (ι * N / 2))
    (U := win (H.c a) (H.α a) ((0 : ℕ) + (κ * N + 11)) ((0 : ℕ) + u - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8)))
    (V := win (H.c a) (H.α a) (w + (κ * N + 11)) (w + (N - w : ℕ) - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8)))
    (fun z z1 z2 => by linarith [z1.1.2, z2.1.1, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)])
    (fun z hz z1 => hband z hz (by linarith [z1.1.1, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)]) (by linarith [z1.1.2, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)]) z1.2.2)
    (fun z hz z1 => hband z hz (by linarith [z1.1.1]) (by linarith [z1.1.2]) z1.2.2)
  rw [hsub] at p2
  have p4 := mul_le_mul_of_nonneg_left (show (N : ℝ) - (2 + 4 * H.D * ζ) - 4 * (κ * N + 11) ≤ (u - 2 * (κ * N + 11)) + (N - w - 2 * (κ * N + 11)) by linarith) hb
  rw [mul_add b] at p4
  linarith [hsub ▸ p3]
theorem misfit_eq {ι κ B n : ℝ} (hι : ι ≠ 0) (hB : B ≠ 0) (hn : n ≠ 0) : ι * κ / (160 * B) * n ^ 2 / (ι * n / 8) = κ / (20 * B) * n := by
  field_simp
  ring
theorem count_error {L D Z n : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hn : 0 < n) (h : L * √D ≤ n) : D * (Z / n) ≤ Z / L * n := by
  have hL0 : 0 < L := by linarith
  have h4 : (L * √D) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt hD] at h4
  have h5 : L * D ≤ L ^ 2 * D := mul_le_mul_of_nonneg_right (by nlinarith) hD
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) hZ
  rw [← mul_div_assoc, div_le_iff₀ hn, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hL0]
  linarith
theorem sum_errors {b C B κ n k Z σ L D ι : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hCB : C ≤ B) (hB0 : 0 < B) (hκ : 0 < κ) (hN0 : 0 < n) (hk0 : 0 < k)
    (hZ0 : 0 < Z) (hσ0 : 0 < σ) (hL : 0 < L) (hk2 : B * k ≤ κ / 40) (hZ1 : B / Z = κ / 20) (hσ2 : B * σ ≤ κ / 20) (hL2 : B * Z / L ≤ κ / 40)
    (e3 : D * (Z / n) ≤ Z / L * n) (hN5 : 460 * B ≤ κ * n) :
    (b - (2 * b + C / 4) * ι - κ) * n ≤
      b * (n - (2 + 4 * D * (Z / n)) - 4 * (k * n + 11)) - 2 * b * (ι * n) - 2 * C * (n / Z + σ * n + κ / (20 * B) * n + ι * n / 8 + 1) := by
  have f1 : b * (4 * (D * (Z / n))) ≤ κ / 10 * n := by
    have g1 : b * (4 * (D * (Z / n))) ≤ b * (4 * (Z / L * n)) := mul_le_mul_of_nonneg_left (by linarith) hb
    have g0 : b * (4 * (Z / L * n)) ≤ B * (4 * (Z / L * n)) := mul_le_mul_of_nonneg_right hbB (by positivity)
    have g2 := mul_le_mul_of_nonneg_right hL2 hN0.le
    have g3 : B * (4 * (Z / L * n)) = 4 * (B * Z / L * n) := by ring
    linarith
  have f2 : b * (4 * (k * n)) ≤ κ / 10 * n := by
    have g1 := mul_le_mul_of_nonneg_right hbB (by positivity : 0 ≤ 4 * (k * n))
    have g2 := mul_le_mul_of_nonneg_right hk2 hN0.le
    linarith
  have f3 : C * (n / Z) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ n / Z)
    have g2 : B * (n / Z) = κ / 20 * n := by rw [← hZ1]; ring
    linarith
  have f4 : C * (σ * n) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ σ * n)
    have g2 := mul_le_mul_of_nonneg_right hσ2 hN0.le
    linarith
  have f5 : C * (κ / (20 * B) * n) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ κ / (20 * B) * n)
    have g2 : B * (κ / (20 * B) * n) = κ / 20 * n := by field_simp
    linarith
  have f6 : 0 ≤ κ * n := by positivity
  linarith
end Fl
theorem rimPay_of {b : ℝ} (h1 : RimWindowPrice b) (h2 : Rim.StripLattice) : RimPay b := by
  rcases lt_or_ge b 0 with hb | hb
  · refine ⟨0, le_rfl, fun ι _ _ κ hκ => ⟨1, one_pos, 0, 1, one_pos, 0, fun A H a N _ _ _ _ => ?_⟩⟩
    refine le_trans ?_ (exIn_nonneg' H.adm _)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) N.cast_nonneg
  obtain ⟨σ₀, hσ₀, C, hC, hR⟩ := Fl.exists_RW h1
  refine ⟨2 * b + C / 4, by positivity, fun ι hι0 hι κ hκ => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b + C + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hbB : b ≤ B := by linarith
  have hCB : C ≤ B := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = min (ι / 64) (κ / (40 * B)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ ι / 64 := hk ▸ min_le_left _ _
  have hk2 : B * k ≤ κ / 40 := by
    have := mul_le_mul_of_nonneg_left (hk ▸ min_le_right (ι / 64) (κ / (40 * B)) : k ≤ κ / (40 * B)) hB0.le
    rwa [show B * (κ / (40 * B)) = κ / 40 by field_simp] at this
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 20 * B / κ := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hZ1 : B / Z = κ / 20 := by rw [hZ]; field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min σ₀ (κ / (20 * B)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ2 : B * σ ≤ κ / 20 := by
    have := mul_le_mul_of_nonneg_left (hσ ▸ min_le_right σ₀ (κ / (20 * B)) : σ ≤ κ / (20 * B)) hB0.le
    rwa [show B * (κ / (20 * B)) = κ / 20 by field_simp] at this
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ι * κ / (160 * B) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 40 * B * Z / κ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL, le_add_iff_nonneg_left]; positivity
  have hL2 : B * Z / L ≤ κ / 40 := by
    rw [div_le_iff₀ (by linarith), hL]
    have : κ / 40 * (40 * B * Z / κ + 1) = B * Z + κ / 40 := by field_simp
    linarith
  obtain ⟨ϑ, hϑ, N₁, hstrip⟩ := h2 (ι / 32) (2 * ι / 3) (by positivity) (by linarith) (by linarith) σ hσ0 ε hε0
  obtain ⟨ρ₀, hρ₀, N₂, hflat⟩ := flatWindow k hk0 (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = |N₁| + |N₂| + 800 / ι + 200 * Z + 460 * B / κ := ⟨_, rfl⟩
  have x1 := abs_nonneg N₁
  have x2 := abs_nonneg N₂
  have x3 : 0 < 800 / ι := by positivity
  have x4 : 0 < 460 * B / κ := by positivity
  refine ⟨ϑ, hϑ, L, min ρ₀ (1 / 1000), by positivity, X ^ 2, fun A H a N hD hNL hNρ hex => ?_⟩
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hsq : √H.D ^ 2 = H.D := Real.sq_sqrt hD0.le
  have hsX : X ≤ √H.D := Real.le_sqrt_of_sq_le hD
  have hs0 : 0 < √H.D := Real.sqrt_pos.2 hD0
  have hNs : √H.D ≤ N := le_trans (by nlinarith) hNL
  have hNX : X ≤ N := hsX.trans hNs
  have hN0 : (0 : ℝ) < N := hs0.trans_le hNs
  have hN1 : N₁ ≤ N := by linarith [le_abs_self N₁]
  have hN2 : N₂ ≤ N := by linarith [le_abs_self N₂]
  have hN3 : 800 ≤ ι * N := by
    have := (div_le_iff₀ hι0).1 (show 800 / ι ≤ N by linarith)
    linarith
  have hN4 : 200 * Z ≤ N := by linarith
  have hN5 : 460 * B ≤ κ * N := by
    have := (div_le_iff₀ hκ).1 (show 460 * B / κ ≤ N by linarith)
    linarith
  have hNρ₀ : (N : ℝ) ≤ ρ₀ * H.D := hNρ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hND : (N : ℝ) ≤ H.D / 1000 := by
    have := hNρ.trans (mul_le_mul_of_nonneg_right (min_le_right ρ₀ (1 / 1000)) hD0.le)
    linarith
  obtain ⟨θ, p, hfit⟩ := hstrip A H a N hN1 hND (by
    rw [show ι / 32 * N / 2 = ι * N / 64 by ring, show 3 / 2 * (2 * ι / 3) * N = ι * N by ring]
    exact hex)
  have key := Fl.two_windows (ζ := Z / N) hb hC hR (hflat A H a N hN2 hNρ₀) hk0 hk1 hι hN3 hσ0.le (hσ ▸ min_le_left _ _) (by positivity) (by positivity)
    (by rw [div_le_iff₀ hN0]; linarith) hfit
  refine le_trans ?_ key
  have e2 : ε * (N : ℝ) ^ 2 / (ι * N / 8) = κ / (20 * B) * N := by
    rw [hε]
    exact Fl.misfit_eq hι0.ne' hB0.ne' hN0.ne'
  rw [one_div_div, e2]
  exact Fl.sum_errors hb hbB hCB hB0 hκ hN0 hk0 hZ0 hσ0 (by linarith) hk2 hZ1 hσ2 hL2 (Fl.count_error hL1 hD0.le hZ0.le hN0 hNL) hN5
end
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.StripCols
open scoped EuclideanGeometry
open Real MeasureTheory Filter
namespace E99Hoop.ShortRun
noncomputable section
namespace St
def co (P : Set R2d) : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' P
theorem mem_co {P : Set R2d} {t y : ℝ} : (t, y) ∈ co P ↔ (!₂[t, y] : R2d) ∈ P := Iff.rfl
theorem measurableSet_co {P : Set R2d} (hP : MeasurableSet P) : MeasurableSet (co P) := mp_coords.measurable hP
theorem volume_co {P : Set R2d} (hP : MeasurableSet P) : volume (co P) = volume P := mp_coords.measure_preimage hP.nullMeasurableSet
theorem measurable_col {P : Set R2d} (hP : MeasurableSet P) (y₁ y₂ : ℝ) : Measurable fun t : ℝ => volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : R2d) ∈ P} := by
  have h : MeasurableSet (co P ∩ Set.univ ×ˢ Set.Ioo y₁ y₂) := (measurableSet_co hP).inter (MeasurableSet.univ.prod measurableSet_Ioo)
  have h1 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h
  have h2 : (fun t : ℝ => volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : R2d) ∈ P}) = fun t : ℝ => volume (Prod.mk t ⁻¹' (co P ∩ Set.univ ×ˢ Set.Ioo y₁ y₂)) := by
    funext t
    congr 1
    ext y
    exact ⟨fun h => ⟨h.2, Set.mem_univ _, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
  rw [h2]
  exact h1
theorem measurable_lev {P : Set R2d} (hP : MeasurableSet P) (t₁ t₂ : ℝ) : Measurable fun y : ℝ => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : R2d) ∈ P} := by
  have h : MeasurableSet (co P ∩ Set.Ioo t₁ t₂ ×ˢ Set.univ) := (measurableSet_co hP).inter (measurableSet_Ioo.prod MeasurableSet.univ)
  have h1 := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) h
  have h2 : (fun y : ℝ => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : R2d) ∈ P}) =
      fun y : ℝ => volume ((fun t : ℝ => (t, y)) ⁻¹' (co P ∩ Set.Ioo t₁ t₂ ×ˢ Set.univ)) := by
    funext y
    congr 1
    ext t
    exact ⟨fun h => ⟨h.2, h.1, Set.mem_univ _⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [h2]
  exact h1
theorem level_cost (hCV : ColumnVar) {b : ℝ} (hb : 0 < b) {μ : Measure R2d} (hμ : IsFiniteMeasure μ) {E P : Set R2d} (hE : MeasurableSet E) (hP : P = E ∨ P = Eᶜ)
    {t₁ t₂ y₁ y₂ a : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂) (hflux : FluxLe b (box t₁ t₂ y₁ y₂) μ E) (ha : 0 ≤ a)
    (harea : volume (box t₁ t₂ y₁ y₂ \ P) ≤ ENNReal.ofReal a) {T' : Set ℝ} (hT' : MeasurableSet T') (hT's : T' ⊆ Set.Ioo t₁ t₂) (hT'0 : volume T' ≠ 0)
    (hcol : ∀ t ∈ T', volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : R2d) ∈ P} = 0) : b * ((y₂ - y₁) - a / (t₂ - t₁)) ≤ μ.real (box t₁ t₂ y₁ y₂) := by
  have hPm : MeasurableSet P := by
    rcases hP with rfl | rfl
    exacts [hE, hE.compl]
  have hw : 0 < t₂ - t₁ := sub_pos.2 ht
  set f : ℝ → ENNReal := fun y => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : R2d) ∈ P} with hf
  have hfm : Measurable f := measurable_lev hPm t₁ t₂
  set L : Set ℝ := Set.Ioo y₁ y₂ ∩ f ⁻¹' {0} with hL
  have hLm : MeasurableSet L := measurableSet_Ioo.inter (hfm (measurableSet_singleton 0))
  set T : Set ℝ := Set.Ioo y₁ y₂ \ L with hT
  have hTm : MeasurableSet T := measurableSet_Ioo.diff hLm
  have hLs : L ⊆ Set.Ioo y₁ y₂ := Set.inter_subset_left
  have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hLs)
  have hnull : volume ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) = 0 := by
    have hm : MeasurableSet ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) := (measurableSet_Ioo.prod hLm).inter (measurableSet_co hPm)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
    refine Eventually.of_forall fun y => ?_
    by_cases hyL : y ∈ L
    · exact measure_mono_null (fun t ht => by exact ⟨ht.1.1, ht.2⟩) (show f y = 0 from hyL.2)
    · exact measure_mono_null (t := ∅) (fun t ht => hyL ht.1.2) measure_empty
  have h1 : ENNReal.ofReal (t₂ - t₁) * volume L ≤ ENNReal.ofReal a := by
    have hbm : MeasurableSet (box t₁ t₂ y₁ y₂ \ P) := (isOpen_box _ _ _ _).measurableSet.diff hPm
    refine le_trans ?_ harea
    rw [← volume_co hbm, ← Real.volume_Ioo, ← Measure.prod_prod, ← Measure.volume_eq_prod]
    refine (measure_mono (t := ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) ∪ co (box t₁ t₂ y₁ y₂ \ P)) ?_).trans ((measure_union_le _ _).trans (by rw [hnull, zero_add]))
    rintro ⟨t, y⟩ ⟨h1, h2⟩
    by_cases h3 : (t, y) ∈ co P
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨⟨h1, hLs h2⟩, h3⟩
  have h2 : (t₂ - t₁) * volume.real L ≤ a := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal ha] at h3
  have h3 : ∀ᵐ y, volume {t | t ∈ T' ∧ y ∈ Set.Ioo y₁ y₂ ∧ (!₂[t, y] : R2d) ∈ P} = 0 := by
    have hm : MeasurableSet ((T' ×ˢ Set.Ioo y₁ y₂) ∩ co P) := (hT'.prod measurableSet_Ioo).inter (measurableSet_co hPm)
    have h4 : volume ((T' ×ˢ Set.Ioo y₁ y₂) ∩ co P) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
      refine Eventually.of_forall fun t => ?_
      by_cases htT : t ∈ T'
      · exact measure_mono_null (fun y hy => by exact ⟨hy.1.2, hy.2⟩) (hcol t htT)
      · exact measure_mono_null (t := ∅) (fun y hy => htT hy.1.1) measure_empty
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at h4
    filter_upwards [h4] with y hy
    exact measure_mono_null (fun t ht => by exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩) hy
  have h4 : ∀ᵐ y, y ∈ T → volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : R2d) ∈ P} ≠ 0 ∧ volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : R2d) ∉ P} ≠ 0 := by
    filter_upwards [h3] with y hy1 hyT
    refine ⟨fun h => hyT.2 ⟨hyT.1, h⟩, fun h => hT'0 ?_⟩
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hy1 h)
    by_cases h5 : (!₂[t, y] : R2d) ∈ P
    · exact Or.inl ⟨ht, hyT.1, h5⟩
    · exact Or.inr ⟨hT's ht, h5⟩
  have h5 := (hCV b μ E t₁ t₂ y₁ y₂ hb hμ hE ht hy hflux).2 T hTm (fun y hy => hy.1) (by
    filter_upwards [h4] with y h6 hyT
    obtain ⟨h7, h8⟩ := h6 hyT
    rcases hP with rfl | rfl
    · exact ⟨h7, h8⟩
    · simp only [Set.mem_compl_iff, not_not] at h7 h8
      exact ⟨h8, h7⟩)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) h5
  have h6 : volume.real L ≤ a / (t₂ - t₁) := (le_div_iff₀' hw).2 h2
  have h7 : volume.real (Set.Ioo y₁ y₂) ≤ volume.real L + volume.real T := by
    refine (measureReal_mono (fun y hy => ?_) (measure_union_ne_top hLfin
      (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (fun _ (hy : _ ∈ T) => hy.1))))).trans (measureReal_union_le L T)
    by_cases h : y ∈ L
    exacts [Or.inl h, Or.inr ⟨hy, h⟩]
  rw [Real.volume_real_Ioo_of_le hy.le] at h7
  linarith
end St
end
end E99Hoop.ShortRun
end

section -- E99Hoop.Block.CalibCut
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block.Ca
noncomputable section
def chi (d lam t : ℝ) : ℝ := up (d / 2) d t * (1 - up (lam - d) (lam - d / 2) t)
def psi (d t : ℝ) : ℝ := up (-(2 * d)) (-d) t * (1 - up (1 / 2) (3 / 4) t)
def cut (φ d lam : ℝ) (z : R2d) : ℝ := chi d lam (pos 0 φ z) * psi d (lvl 0 φ z)
variable {d lam t : ℝ}
theorem chi_contDiff (d lam : ℝ) : ContDiff ℝ 1 (chi d lam) := (up_contDiff _ _).mul (contDiff_const.sub (up_contDiff _ _))
theorem psi_contDiff (d : ℝ) : ContDiff ℝ 1 (psi d) := (up_contDiff _ _).mul (contDiff_const.sub (up_contDiff _ _))
theorem chi_nonneg (d lam t : ℝ) : 0 ≤ chi d lam t := mul_nonneg (up_nonneg _ _ _) (sub_nonneg.2 (up_le_one _ _ _))
theorem psi_nonneg (d t : ℝ) : 0 ≤ psi d t := mul_nonneg (up_nonneg _ _ _) (sub_nonneg.2 (up_le_one _ _ _))
theorem chi_le_one (d lam t : ℝ) : chi d lam t ≤ 1 :=
  mul_le_one₀ (up_le_one _ _ _) (sub_nonneg.2 (up_le_one _ _ _)) (by linarith [up_nonneg (lam - d) (lam - d / 2) t])
theorem psi_le_one (d t : ℝ) : psi d t ≤ 1 :=
  mul_le_one₀ (up_le_one _ _ _) (sub_nonneg.2 (up_le_one _ _ _)) (by linarith [up_nonneg (1 / 2) (3 / 4) t])
theorem chi_zero (hd : 0 < d) (h : t ≤ d / 2 ∨ lam - d / 2 ≤ t) : chi d lam t = 0 := by
  rcases h with h | h
  · rw [chi, up_zero (by linarith) h, zero_mul]
  · rw [chi, up_one (a := lam - d) (by linarith) h, sub_self, mul_zero]
theorem psi_zero (hd : 0 < d) (h : t ≤ -(2 * d) ∨ 3 / 4 ≤ t) : psi d t = 0 := by
  rcases h with h | h
  · rw [psi, up_zero (by linarith) h, zero_mul]
  · rw [psi, up_one (a := 1 / 2) (by norm_num) h, sub_self, mul_zero]
theorem chi_one (hd : 0 < d) (h1 : d ≤ t) (h2 : t ≤ lam - d) : chi d lam t = 1 := by
  rw [chi, up_one (by linarith) h1, up_zero (by linarith) h2, sub_zero, mul_one]
theorem deriv_psi (h : t < 0) : deriv (psi d) t = deriv (up (-(2 * d)) (-d)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [gt_mem_nhds h] with s hs
  rw [psi, up_zero (a := 1 / 2) (by norm_num) (by linarith), sub_zero, mul_one]
theorem abs_deriv_chi (hd : 0 < d) (t : ℝ) : |deriv (chi d lam) t| ≤ deriv (up (d / 2) d) t + deriv (up (lam - d) (lam - d / 2)) t := by
  have h1 := (up_diff (d / 2) d t).hasDerivAt.mul ((up_diff (lam - d) (lam - d / 2) t).hasDerivAt.const_sub 1)
  have h2 : deriv (chi d lam) t = deriv (up (d / 2) d) t * (1 - up (lam - d) (lam - d / 2) t) + up (d / 2) d t * -deriv (up (lam - d) (lam - d / 2)) t :=
    h1.deriv
  have a1 := deriv_up_nonneg (show d / 2 < d by linarith) t
  have a2 := deriv_up_nonneg (show lam - d < lam - d / 2 by linarith) t
  have b1 := up_nonneg (d / 2) d t
  have b2 := up_le_one (d / 2) d t
  have b3 := up_nonneg (lam - d) (lam - d / 2) t
  have b4 := up_le_one (lam - d) (lam - d / 2) t
  rw [h2, abs_le]
  constructor <;> nlinarith
theorem integral_abs_deriv_chi (hd : 0 < d) (hl : 2 * d ≤ lam) : ∫ t in Set.Ioo 0 lam, |deriv (chi d lam) t| ≤ 2 := by
  have h1 : Continuous (deriv (chi d lam)) := (chi_contDiff d lam).continuous_deriv le_rfl
  have c1 := deriv_up_continuous (d / 2) d
  have c2 := deriv_up_continuous (lam - d) (lam - d / 2)
  calc ∫ t in Set.Ioo 0 lam, |deriv (chi d lam) t|
      ≤ ∫ t in Set.Ioo 0 lam, (deriv (up (d / 2) d) t + deriv (up (lam - d) (lam - d / 2)) t) :=
        setIntegral_mono (integrable_Ioo h1.abs _ _) (integrable_Ioo (c1.add c2) _ _) (abs_deriv_chi hd)
    _ = 2 := by
        rw [integral_add (integrable_Ioo c1 _ _) (integrable_Ioo c2 _ _), integral_deriv (up_contDiff _ _) (by linarith),
          integral_deriv (up_contDiff _ _) (by linarith), up_one (by linarith) (by linarith), up_zero (by linarith) (by linarith),
          up_one (by linarith) (by linarith), up_zero (by linarith) (by linarith)]
        norm_num
theorem integral_chi (hd : 0 < d) (hl : 2 * d ≤ lam) : lam - 2 * d ≤ ∫ t in Set.Ioo 0 lam, chi d lam t := by
  have h1 : ∫ t in Set.Icc d (lam - d), chi d lam t = lam - 2 * d := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ)) fun t ht => chi_one hd ht.1 ht.2, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [← h1]
  refine setIntegral_mono_set (integrable_Ioo (chi_contDiff d lam).continuous _ _) (ae_of_all _ (chi_nonneg d lam)) ?_
  exact ae_of_all _ fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem psi_at_zero (hd : 0 < d) : psi d 0 = 1 := by
  rw [psi, up_one (a := -(2 * d)) (b := -d) (by linarith) (by linarith), up_zero (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num), sub_zero, mul_one]
theorem integral_deriv_psi (hd : 0 < d) : ∫ t in Set.Ioo (-(3 * d)) 0, deriv (psi d) t = 1 := by
  rw [integral_deriv (psi_contDiff d) (by linarith), psi_at_zero hd, psi_zero (t := -(3 * d)) hd (Or.inl (by linarith)), sub_zero]
theorem integral_psi (hd : 0 < d) : ∫ t in Set.Ioo (-(3 * d)) 0, psi d t ≤ 3 * d := by
  calc ∫ t in Set.Ioo (-(3 * d)) 0, psi d t ≤ ∫ _t in Set.Ioo (-(3 * d)) 0, (1 : ℝ) :=
        setIntegral_mono (integrable_Ioo (psi_contDiff d).continuous _ _) (integrable_Ioo continuous_const _ _) (psi_le_one d)
    _ = 3 * d := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
        ring
theorem integral_main (φ : ℝ) (hd : 0 < d) (hl : 2 * d ≤ lam) :
    lam - 2 * d ≤ ∫ z in rect φ 0 lam (-(3 * d)) 0, chi d lam (pos 0 φ z) * deriv (psi d) (lvl 0 φ z) := by
  rw [integral_rect φ _ _ _ _ (chi_contDiff d lam).continuous ((psi_contDiff d).continuous_deriv le_rfl), integral_deriv_psi hd, mul_one]
  exact integral_chi hd hl
theorem integral_ends (φ : ℝ) (hd : 0 < d) (hl : 2 * d ≤ lam) :
    ∫ z in rect φ 0 lam (-(3 * d)) 0, |deriv (chi d lam) (pos 0 φ z)| * psi d (lvl 0 φ z) ≤ 6 * d := by
  rw [integral_rect φ _ _ _ _ (f := fun t => |deriv (chi d lam) t|) ((chi_contDiff d lam).continuous_deriv le_rfl).abs (psi_contDiff d).continuous]
  have h1 := integral_abs_deriv_chi hd hl
  have h2 := integral_psi hd
  have h3 : 0 ≤ ∫ t in Set.Ioo (-(3 * d)) 0, psi d t := integral_nonneg (psi_nonneg d)
  nlinarith
theorem hasFDerivAt_pos (φ : ℝ) (z : R2d) : HasFDerivAt (pos 0 φ) (innerSL ℝ (e φ)) z := by
  have h : pos 0 φ = fun z => innerSL ℝ (e φ) z := by
    ext z
    rw [pos, sub_zero, real_inner_comm, innerSL_apply_apply]
  rw [h]
  exact (innerSL ℝ (e φ)).hasFDerivAt
theorem hasFDerivAt_lvl (φ : ℝ) (z : R2d) : HasFDerivAt (lvl 0 φ) (innerSL ℝ (e (φ + π / 2))) z := hasFDerivAt_pos (φ + π / 2) z
theorem contDiff_pos (φ : ℝ) : ContDiff ℝ 1 (pos 0 φ) := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
theorem cut_contDiff (φ d lam : ℝ) : ContDiff ℝ 1 (cut φ d lam) :=
  ((chi_contDiff d lam).comp (contDiff_pos φ)).mul ((psi_contDiff d).comp (contDiff_pos (φ + π / 2)))
theorem fderiv_cut (φ d lam : ℝ) (z v : R2d) : fderiv ℝ (cut φ d lam) z v =
    inner ℝ v (e φ) * (deriv (chi d lam) (pos 0 φ z) * psi d (lvl 0 φ z)) +
      inner ℝ v (e (φ + π / 2)) * (chi d lam (pos 0 φ z) * deriv (psi d) (lvl 0 φ z)) := by
  have h1 := (((chi_contDiff d lam).differentiable one_ne_zero) (pos 0 φ z)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_pos φ z)
  have h2 := (((psi_contDiff d).differentiable one_ne_zero) (lvl 0 φ z)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_lvl φ z)
  have h3 : fderiv ℝ (cut φ d lam) z = _ := (h1.mul h2).fderiv
  rw [h3]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  rw [real_inner_comm v (e φ), real_inner_comm v (e (φ + π / 2))]
  ring
theorem cut_isTest (S : Runs) {ι : ℝ} (hι : 0 < ι) : Dens.IsTest (S.G' ι) (cut S.φ (ι * S.lam) S.lam) := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  set d := ι * S.lam with hdd
  have h1 : tsupport (cut S.φ d S.lam) ⊆ {z | pos 0 S.φ z ∈ Set.Icc (d / 2) (S.lam - d / 2) ∧ lvl 0 S.φ z ∈ Set.Icc (-(2 * d)) (3 / 4)} := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_Icc.preimage (continuous_pos _)).inter (isClosed_Icc.preimage (continuous_lvl _)))
    rw [Function.mem_support, cut, mul_ne_zero_iff] at hz
    constructor
    · by_contra h
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact hz.1 (chi_zero hd (h.imp le_of_lt le_of_lt))
    · by_contra h
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact hz.2 (psi_zero hd (h.imp le_of_lt le_of_lt))
  have h2 : tsupport (cut S.φ d S.lam) ⊆ S.G' ι := by
    intro z hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h1 hz
    exact ⟨by linarith, by linarith, by rw [mul_assoc]; linarith, by linarith⟩
  exact ⟨cut_contDiff _ _ _, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((bounded_G' S ι).subset h2), h2⟩
theorem cut_nonneg (φ d lam : ℝ) (z : R2d) : 0 ≤ cut φ d lam z := mul_nonneg (chi_nonneg _ _ _) (psi_nonneg _ _)
theorem cut_le_one (φ d lam : ℝ) (z : R2d) : cut φ d lam z ≤ 1 := mul_le_one₀ (chi_le_one _ _ _) (psi_nonneg _ _) (psi_le_one _ _)
theorem divg_smul_const {f : R2d → ℝ} (hf : Differentiable ℝ f) (v z : R2d) : Dens.divg (fun z => f z • v) z = fderiv ℝ f z v := by
  have h1 : fderiv ℝ (fun z => f z • v) z = (fderiv ℝ f z).smulRight v := ((hf z).hasFDerivAt.smul_const v).fderiv
  have h2 : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  rw [Dens.divg, h1, Fin.sum_univ_two]
  conv_rhs => rw [h2]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_smul]
  ring
end
end E99Hoop.Block.Ca
end

section -- E99Hoop.Block.RimOtherNear
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ro
open Price
variable {S : Runs} {ι : ℝ}
theorem exIn_lt {θ : ℕ → ℝ} (B : Blk S ι θ) {y : R2d} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ S.G' ι) {U : ℕ → Set R2d}
    (hU : ∀ᶠ n in atTop, U n ⊆ Box.disk (S.R n) (S.o n) y s) : ∀ᶠ n in atTop, exIn (S.tri n) (U n) < (B.μ.real (Metric.closedBall y s) + η) * S.R n := by
  classical
  obtain ⟨δ, hδ, hδ2, hδG⟩ : ∃ δ > 0, B.μ.real (Metric.closedBall y (s + 2 * δ)) < B.μ.real (Metric.closedBall y s) + η ∧ Metric.closedBall y (s + 2 * δ) ⊆ S.G' ι := by
    have h1 : Tendsto (fun r => B.μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (B.μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top B.μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (B.μ (Metric.cthickening r (Metric.closedBall y s))).toReal < B.μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨ρ', hρ', h6⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open (Ca.isOpen_G' S ι) hG
    have hm : 0 < min ρ ρ' := lt_min hρ hρ'
    have h7 := min_le_left ρ ρ'
    have h8 := min_le_right ρ ρ'
    have h9 : Metric.cthickening (2 * (min ρ ρ' / 4)) (Metric.closedBall y s) = Metric.closedBall y (s + 2 * (min ρ ρ' / 4)) := by
      rw [cthickening_closedBall (by positivity) hs, add_comm]
    refine ⟨min ρ ρ' / 4, by positivity, ?_, ?_⟩
    · have h5 := h4 (y := 2 * (min ρ ρ' / 4)) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      rwa [h9] at h5
    · rw [← h9]
      exact (Metric.cthickening_mono (by linarith) _).trans h6
  let f : R2d → ℝ := fun x => max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ))
  have hf : Continuous f := by
    change Continuous fun x : R2d => max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ))
    fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hf2 : ∀ x ∉ Metric.closedBall y (s + 2 * δ), f x = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  have hf3 : ∀ x ∈ Metric.closedBall y s, f x = 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : 1 ≤ (s + 2 * δ - ‖x - y‖) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    change max 0 (min 1 _) = (1 : ℝ)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y (s + 2 * δ)) hf2
  have hfG : tsupport f ⊆ S.G' ι := (closure_minimal (fun x hx => by
    by_contra hcon
    exact hx (hf2 x hcon)) Metric.isClosed_closedBall).trans hδG
  have hint : ∫ x, f x ∂B.μ < B.μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← MeasureTheory.integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  have hR : Tendsto S.R atTop atTop := B.lim.top
  filter_upwards [hU, (B.weak f hf hfc hfG).eventually_lt_const hint, hR.eventually_gt_atTop 0] with n h1 h2 hR
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h2
  refine lt_of_le_of_lt ?_ h2
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have h3 : 0 ≤ exF T := ((S.H n).adm T hT).exF_nonneg
  split_ifs with hm
  · rw [hf3 _ ((Box.mem_disk hR).1 (h1 hm)), mul_one]
  · exact mul_nonneg h3 (hf0 _)
variable {m : Measure R2d} {E : Set R2d} {x : R2d}
theorem ball_sub (hx : RimPoint S ι m E x) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ρ ⊆ S.G' ι := by
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 (Ca.isOpen_G' S ι) x hx.mem
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hs)] with ρ hρ
  exact (Metric.closedBall_subset_ball hρ).trans hsG
theorem collar_small [IsFiniteMeasure m] (hx : RimPoint S ι m E x) {l a c ϑ : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c) (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι ∧
      (m.restrict (S.G ι)).real (slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E) ≤ l * (-a - -c) * ρ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = l + c + a := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; linarith
  have hca : 0 < c - a := by linarith
  have h2 := tendsto_mul_nhdsGT (k := k) hk0
  have e1 := (hx.thin.comp h2).eventually_lt_const (show 0 < ϑ / (2 * k) by positivity)
  have e2 := (hx.fills.comp h2).eventually_lt_const (show 0 < l * (c - a) / k ^ 2 by positivity)
  have hlvl : ∀ z, lvl 0 S.φ z = lvl x S.φ z := by
    intro z
    have h3 := hx.rim
    rw [lvl_eq] at h3 ⊢
    rw [lvl_eq]
    linear_combination h3
  filter_upwards [e1, e2, h2.eventually (ball_sub hx), self_mem_nhdsWithin] with ρ h3 h4 h5 hρ
  have hρ : 0 < ρ := hρ
  have haρ : 0 < a * ρ := mul_pos ha hρ
  have hcρ : 0 < c * ρ := mul_pos (by linarith) hρ
  have hkρ : k * ρ = l * ρ + c * ρ + a * ρ := by rw [hk]; ring
  have hkpos : 0 < k * ρ := mul_pos hk0 hρ
  have hsub : slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ Metric.closedBall x (k * ρ) := fun z hz =>
    mem_ball_of_slab hz (k := (c + a / 2) * ρ) (by linarith) (by linarith) (by linarith)
  have hG : ∀ z ∈ Metric.closedBall x (k * ρ), lvl x S.φ z < 0 → z ∈ S.G ι := fun z hz hz1 =>
    ⟨(Ca.mem_half S z).2 (by rw [hlvl]; exact hz1), h5 hz⟩
  refine ⟨fun z hz => hG z (hsub hz) (lt_of_le_of_lt (mem_slab.1 hz).2.2 (by linarith)), ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    exact lt_of_le_of_lt (measureReal_mono hsub) (h3.trans_le (le_of_eq (by field_simp)))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h6 : slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) ⊆ S.G ι ∩ Metric.ball x (k * ρ) from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h6)
        ((measure_mono (Set.sdiff_subset.trans (show S.G ι ∩ Metric.ball x (k * ρ) ⊆ Metric.ball x (k * ρ) from fun _ hz => hz.2))).trans_lt (measure_ball_lt_top (x := x) (r := k * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by field_simp; ring)))
    intro z hz
    have h7 : z ∈ Metric.closedBall x (l * ρ + c * ρ) := mem_ball_of_slab hz (k := c * ρ) (by linarith) (by linarith) le_rfl
    exact ⟨hG z (Metric.closedBall_subset_closedBall (by linarith) h7) (lt_of_le_of_lt (mem_slab.1 hz).2.2 (by linarith)),
      Metric.closedBall_subset_ball (by linarith) h7⟩
end Ro
end
end E99Hoop.Block
end

section -- E99Hoop.Block.GeoColumn
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ge
theorem cross_ray {O c z z₀ : R2d} {x r φ κ : ℝ} (hc : c - O = r • e x) (h : ‖e x - e (φ + π / 2)‖ ≤ κ) :
    |cross (e x) (z - O) + (pos z₀ φ z - pos z₀ φ c)| ≤ κ * dist z c := by
  have h1 : cross (e x) (z - O) = inner ℝ (J (e x)) (z - c) := by
    rw [show z - O = (z - c) + (c - O) by abel, hc, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero, inner_J_left]
  have h2 : e φ = -J (e (φ + π / 2)) := by
    rw [neg_J_e]
    congr 1
    ring
  have h3 : cross (e x) (z - O) + (pos z₀ φ z - pos z₀ φ c) = inner ℝ (J (e x - e (φ + π / 2))) (z - c) := by
    rw [h1, pos_sub, real_inner_comm (e φ) (z - c), h2, J_sub, inner_sub_left, inner_neg_left]
    ring
  rw [h3, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_J]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
variable (S : Runs)
theorem one_le_N (n : ℕ) : 1 ≤ S.N n := by
  have h1 := S.lo n
  have h2 := S.hi n
  omega
theorem phi_lt : ∀ᶠ n in atTop, (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π := by
  filter_upwards [ev_N S one_pos, ev_R S (4 * (S.lam + 1))] with n h1 h2
  have hR := R_pos S n
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 ((S.H n).φ_sub_le (S.a n) (S.N n))).2
  have h5 : 9 / √(S.H n).D ≤ 1 := by
    have := R_ge S n
    change 9 / S.R n ≤ 1
    rw [div_le_one hR]
    linarith
  have h6 : 2 * (S.N n : ℝ) / (S.H n).D ≤ 1 / 2 := by
    rw [← R_sq S n, div_le_iff₀ (by positivity)]
    nlinarith
  have h7 : 0 ≤ 2 * (S.N n : ℝ) / (S.H n).D := by
    rw [← R_sq S n]
    positivity
  have h8 := mul_le_mul_of_nonneg_left h5 h7
  linarith [Real.pi_gt_three]
theorem in_column {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), ε * S.R n ≤ pos (S.o n) S.φ z → pos (S.o n) S.φ z ≤ (S.lam - ε) * S.R n →
    -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    z ∈ Rim.sector (S.H n).o ((S.H n).φ (S.a n)) ((S.H n).φ (S.a n + S.N n)) ∧ z ∈ (S.H n).ends (S.a n) (S.N n) := by
  have hlam := S.lam_pos
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * S.lam + M + 4 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ε / 8 ∧ κ * B ≤ ε / 4 :=
    ⟨min 1 (min (ε / 8) (ε / 4 / B)), lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ hB0).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  filter_upwards [near S (M := S.lam + 1) (by positivity) hκ0, ev_N S hκ0, hull_under S (M := S.lam) hlam one_pos, ev_R S (20 / ε), phi_lt S] with n h1 h2 h3 h4 h5 z hz p1 p2 l1
  have hR := R_pos S n
  rw [div_le_iff₀ hε] at h4
  have h2' := abs_le.1 h2
  have hεR : 0 < ε * S.R n := by positivity
  have p2' : pos (S.o n) S.φ z ≤ S.lam * S.R n - ε * S.R n := by linarith
  have hlR : 0 < S.lam * S.R n := by positivity
  have hMR : 0 < M * S.R n := by positivity
  have k1 : κ * S.R n ≤ S.R n := by nlinarith
  have k2 : κ * S.R n ≤ ε * S.R n / 8 := by nlinarith
  have k3 : κ * (B * S.R n) ≤ ε * S.R n / 4 := by nlinarith
  have hBR : B * S.R n = 2 * (S.lam * S.R n) + M * S.R n + 4 * S.R n := by rw [hB]; ring
  have l2 := h3 z hz (abs_le.2 ⟨by linarith, by linarith⟩)
  have hN0 : (0 : ℝ) ≤ S.N n := Nat.cast_nonneg _
  obtain ⟨-, a2, a3⟩ := h1 (S.a n) (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hN0]; linarith)
  obtain ⟨-, b2, -⟩ := h1 (S.a n + S.N n) (by push_cast; rw [sub_self, abs_zero]; positivity)
  rw [add_sub_cancel_left] at a3
  obtain ⟨a4, a5⟩ := coords a3
  have a6 := abs_le.1 a4
  have a7 := abs_le.1 a5
  have ob : pos (S.o n) S.φ ((S.H n).c (S.a n + S.N n)) = 0 := by
    change pos (S.o n) S.φ (S.o n) = 0
    simp [pos]
  have ob' : lvl (S.o n) S.φ ((S.H n).c (S.a n + S.N n)) = 0 := by
    change lvl (S.o n) S.φ (S.o n) = 0
    simp [lvl]
  have da : dist z ((S.H n).c (S.a n)) ≤ B * S.R n := by
    refine (Price.dist_le_pos_lvl (S.o n) S.φ _ _).trans ?_
    have u1 : |pos (S.o n) S.φ z - pos (S.o n) S.φ ((S.H n).c (S.a n))| ≤ S.lam * S.R n + 2 * S.R n := by
      rw [abs_le]
      constructor <;> linarith [a6.1, a6.2, h2'.1, h2'.2]
    have u2 : |lvl (S.o n) S.φ z - lvl (S.o n) S.φ ((S.H n).c (S.a n))| ≤ M * S.R n + 2 * S.R n := by
      rw [abs_le]
      constructor <;> linarith [a7.1, a7.2]
    linarith
  have db : dist z ((S.H n).c (S.a n + S.N n)) ≤ B * S.R n := by
    refine (Price.dist_le_pos_lvl (S.o n) S.φ _ _).trans ?_
    rw [ob, ob', sub_zero, sub_zero]
    have u1 : |pos (S.o n) S.φ z| ≤ S.lam * S.R n := by
      rw [abs_le]
      constructor <;> linarith
    have u2 : |lvl (S.o n) S.φ z| ≤ M * S.R n + S.R n := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have ca := abs_le.1 ((cross_ray (z := z) (z₀ := S.o n) ((S.H n).c_polar (S.a n)) a2).trans (mul_le_mul_of_nonneg_left da hκ0.le))
  have cb := abs_le.1 ((cross_ray (z := z) (z₀ := S.o n) ((S.H n).c_polar (S.a n + S.N n)) b2).trans (mul_le_mul_of_nonneg_left db hκ0.le))
  rw [ob, sub_zero] at cb
  have ca' : ε * S.R n / 2 ≤ cross (e ((S.H n).φ (S.a n))) (z - (S.H n).o) := by linarith [ca.1, a6.1, h2'.1]
  have cb' : cross (e ((S.H n).φ (S.a n + S.N n))) (z - (S.H n).o) ≤ -(ε * S.R n / 2) := by linarith [cb.2]
  refine ⟨Rim.mem_sector ((S.H n).φ_mono (by have := one_le_N S n; omega)) h5 (by linarith) (by rw [cross_swap]; linarith), ?_, ?_⟩
  · exact Rim.le_infDist_ray ((S.H n).c_polar (S.a n)) (by rw [abs_of_pos (by linarith)]; linarith)
  · exact Rim.le_infDist_ray ((S.H n).c_polar (S.a n + S.N n)) (by rw [abs_of_neg (by linarith)]; linarith)
theorem depth_near {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), |pos (S.o n) S.φ z| ≤ M * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    |depth (S.A n) z + lvl (S.o n) S.φ z| ≤ ε * S.R n := by
  filter_upwards [hull_under S hM (half_pos hε), under_hull S (M := 2 * M) (by positivity) hε] with n h1 h2 z hz p1 l1
  have hR := R_pos S n
  have hεR : 0 < ε * S.R n := by positivity
  have l2 := h1 z hz p1
  have p2 := abs_le.1 p1
  rw [abs_le]
  constructor
  · have h3 : -lvl (S.o n) S.φ z - ε * S.R n ≤ depth (S.A n) z := by
      refine Rim.le_depth (S.H n).frontier_nonempty fun w hw => ?_
      rw [Metric.mem_ball] at hw
      have k1 := abs_le.1 ((Price.abs_pos_sub_le (S.o n) S.φ w z).trans hw.le)
      have k2 := abs_le.1 ((Price.abs_lvl_sub_le (S.o n) S.φ w z).trans hw.le)
      exact h2 w (abs_le.2 ⟨by linarith [k1.1], by linarith [k1.2]⟩) (by linarith [k2.1]) (by linarith [k2.2])
    linarith
  · have h3 : Price.pt (S.o n) S.φ (pos (S.o n) S.φ z) (3 / 4 * (ε * S.R n)) ∉ hull (S.A n) := by
      intro h4
      have h5 := h1 _ h4 (by rwa [Price.pos_pt])
      rw [Price.lvl_pt] at h5
      linarith
    have h4 := (Rim.depth_le hz h3).trans (Price.dist_le_pos_lvl (S.o n) S.φ _ _)
    rw [Price.pos_pt, Price.lvl_pt, sub_self, abs_zero, zero_add, abs_of_nonpos (by linarith)] at h4
    linarith
end Ge
theorem column : Column := by
  intro S M ε hM hε
  have hlam := S.lam_pos
  filter_upwards [Ge.in_column S hM hε, Ge.depth_near S (M := M + S.lam) (by positivity) hε] with n h1 h2 z hz p1 p2 l1
  have hR := Ge.R_pos S n
  have k1 : 0 < ε * S.R n := by positivity
  have k2 : 0 < M * S.R n := by positivity
  have k3 : 0 < S.lam * S.R n := by positivity
  obtain ⟨h3, h4⟩ := h1 z hz p1 p2 l1
  exact ⟨h3, h4, h2 z hz (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)⟩
end
end E99Hoop.Block
end

section -- E99Hoop.Lattice.Scales
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem GoodOn.mono {Y : Set R2d} {θ : ℝ} {o : R2d} {A : Finset R2d} {m m' : ℝ} (h : GoodOn Y θ o A m) (hm : m ≤ m') : GoodOn Y θ o A m' :=
  let ⟨D, h1, h2⟩ := h
  ⟨D, h1, h2.trans hm⟩
theorem good_scale : ∃ c > 0, ∃ C' > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ R : ℝ, C' / ε ≤ R → ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (x : R2d),
    Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 (Metric.closedBall x R) → (∀ t, 1 ≤ t → t ≤ R → exMeet 𝒯 (Metric.closedBall x t) ≤ c * ε ^ 2 * t) →
    ∃ (θ : ℝ) (o : R2d), GoodOn Y θ o (net θ x R) (ε * R ^ 2) := by
  obtain ⟨ε₁, hε₁, Λ₁, hΛ₁, hconc⟩ := conc_step
  obtain ⟨Λ₂, hΛ₂, Ca, hCa, hstart⟩ := start_fit
  set c₇ : ℝ := min 1 (ε₁ / (Ca + 1)) with hc₇
  have c0 : 0 < c₇ := by positivity
  have c1 : c₇ ≤ 1 := min_le_left _ _
  have c2 : Ca * c₇ ≤ ε₁ := by
    have h1 : c₇ ≤ ε₁ / (Ca + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨C, κ₀, hC, hκ₀, hstep⟩ := hconc (2 / c₇) (by rw [le_div_iff₀ c0]; linarith)
  obtain ⟨c₉, hc₉, j1, j2, j3, j4⟩ : ∃ c₉ > 0, c₉ ≤ κ₀ ∧ c₉ ≤ ε₁ / (C + 1) ∧ c₉ ≤ 1 / (C + 1) ∧ c₉ ≤ c₇ / 4000 :=
    ⟨min κ₀ (min (ε₁ / (C + 1)) (min (1 / (C + 1)) (c₇ / 4000))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [le_div_iff₀ (by positivity)] at j2 j3
  refine ⟨c₉ ^ 2 / (Λ₁ + Λ₂), by positivity, c₇ / c₉, by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = c₉ * ε := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have k0 : κ ≤ c₉ := by
    rw [hκdef]
    exact mul_le_of_le_one_right hc₉.le hε1
  have k1 : κ ≤ κ₀ := k0.trans j1
  have k2 : C * κ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_left k0 hC
    linarith
  have k3 : C * κ ≤ ε := by
    calc C * κ = C * c₉ * ε := by rw [hκdef]; ring
      _ ≤ 1 * ε := by
        have : C * c₉ ≤ 1 := by linarith
        gcongr
      _ = ε := one_mul _
  have k4 : κ ≤ c₇ / 4000 := k0.trans j4
  set a : ℝ := c₇ / κ with ha
  have ha4 : 4000 ≤ a := by
    rw [ha, le_div_iff₀ hκ]
    linarith
  have haκ : κ * a = c₇ := by rw [ha]; field_simp
  intro R hR Y 𝒯 x hY hD hcl hex
  have hR' : a ≤ R := by
    refine le_trans (le_of_eq ?_) hR
    rw [ha, hκdef, div_div]
  have hcls : ∀ r ≤ R, CleanOn 𝒯 (Metric.closedBall x r) := fun r hr => WB.CleanOn.mono hcl (Metric.closedBall_subset_closedBall hr)
  have hexs : ∀ r, 1 ≤ r → r ≤ R → (Λ₁ + Λ₂) * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have := mul_le_mul_of_nonneg_left (hex r h1 hr) (show 0 ≤ Λ₁ + Λ₂ by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hκdef]
    field_simp
  have hx1 : ∀ r, 1 ≤ r → r ≤ R → Λ₁ * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have h2 := exMeet_nonneg (hcls r hr)
    have := hexs r h1 hr
    have := mul_nonneg hΛ₂.le h2
    linarith
  have hx2 : ∀ r, 1 ≤ r → r ≤ R → Λ₂ * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have h2 := exMeet_nonneg (hcls r hr)
    have := hexs r h1 hr
    have := mul_nonneg hΛ₁.le h2
    linarith
  have step : ∀ s, a ≤ s → s ≤ R → (∃ (θ : ℝ) (o : R2d), GoodOn Y θ o (net θ x (100 / 101 * s)) (ε₁ * (100 / 101 * s) ^ 2)) →
      ∃ (θ : ℝ) (o : R2d), GoodOn Y θ o (net θ x s) (C * κ * s ^ 2) := by
    rintro s hs hsR ⟨θ, o, hg⟩
    have hs0 : 0 < s := by linarith
    obtain ⟨θ', o', h⟩ := hstep κ (100 / 101 * s) s hκ k1 (by
      have h1 : c₇ ≤ κ * s := by
        rw [← haκ]
        gcongr
      calc (1 : ℝ) ≤ 2 / c₇ * (100 / 101 * c₇) := by field_simp; norm_num
        _ ≤ 2 / c₇ * (100 / 101 * (κ * s)) := by gcongr
        _ = _ := by ring) (by linarith) hs0.le (by linarith) Y 𝒯 x θ o hY hD (hcls _ (by linarith)) (hx1 _ (by linarith) (by linarith)) hg
    refine ⟨θ', o', h.mono ?_⟩
    have h1 : (100 / 101 * s) ^ 2 ≤ s ^ 2 := by
      have : 100 / 101 * s ≤ s := by linarith
      gcongr
    calc C * (κ * (100 / 101 * s) ^ 2) ≤ C * (κ * s ^ 2) := by gcongr
      _ = _ := by ring
  have claim : ∀ k : ℕ, ∀ r, a / 2 ≤ r → r ≤ (101 / 100 : ℝ) ^ k * a → r ≤ R → ∃ (θ : ℝ) (o : R2d), GoodOn Y θ o (net θ x r) (ε₁ * r ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro r h1 h2 h3
      rw [pow_zero, one_mul] at h2
      have hr0 : 0 < r := by linarith
      obtain ⟨θ, o, h⟩ := hstart r (κ ^ 2 * r) (by linarith) (by positivity) Y 𝒯 x hY hD (hcls r h3) (hx2 r (by linarith) h3)
      refine ⟨θ, o, h.mono ?_⟩
      have h4 : κ * r ≤ c₇ := by
        rw [← haκ]
        gcongr
      have h5 : (κ * r) ^ 2 ≤ c₇ := by
        calc (κ * r) ^ 2 ≤ c₇ ^ 2 := by gcongr
          _ ≤ c₇ := by nlinarith
      calc Ca * (κ ^ 2 * r * r) * r ^ 2 = Ca * (κ * r) ^ 2 * r ^ 2 := by ring
        _ ≤ Ca * c₇ * r ^ 2 := by gcongr
        _ ≤ ε₁ * r ^ 2 := by gcongr
    | succ k ih =>
      intro r h1 h2 h3
      by_cases h4 : r ≤ (101 / 100 : ℝ) ^ k * a
      · exact ih r h1 h4 h3
      · rw [not_le] at h4
        have h5 : a ≤ r := by
          refine le_trans ?_ h4.le
          exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
        have h6 : 100 / 101 * r ≤ (101 / 100 : ℝ) ^ k * a := by
          rw [pow_succ] at h2
          linarith
        obtain ⟨θ, o, h⟩ := step r h5 h3 (ih (100 / 101 * r) (by linarith) h6 (by linarith))
        exact ⟨θ, o, h.mono (by gcongr)⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / a) (show (1 : ℝ) < 101 / 100 by norm_num)
  have hk' : R ≤ (101 / 100 : ℝ) ^ k * a := by
    rw [div_lt_iff₀ (by linarith)] at hk
    exact hk.le
  obtain ⟨θ, o, h⟩ := step R hR' le_rfl (claim k (100 / 101 * R) (by linarith) (by linarith) (by linarith))
  exact ⟨θ, o, h.mono (by gcongr)⟩
theorem coreD2 : CoreD2Explicit := by
  obtain ⟨Cf, hCf, hfits⟩ := fitsOfGood
  obtain ⟨c₀, hc₀, H₁, hcentre⟩ := goodCentre
  obtain ⟨cg, hcg, Cg, hCg, hgood⟩ := good_scale
  refine ⟨c₀ * (cg / (Cf + 1) ^ 2), by positivity, |H₁| + 100 + 5 / 2 * (Cg * (Cf + 1)), by positivity, ?_⟩
  intro σ ε hσ hσ1 hε hε1 Y 𝒯 c H hH hY hD hcl hex
  have hs0 : 0 < σ * ε := by positivity
  have hs1 : σ * ε ≤ 1 := mul_le_one₀ hσ1 hε.le hε1
  have hs2 : 1 ≤ 1 / (σ * ε) := by rwa [le_div_iff₀ hs0, one_mul]
  have e1 : (|H₁| + 100 + 5 / 2 * (Cg * (Cf + 1))) / (σ * ε) = (|H₁| + 100) * (1 / (σ * ε)) + 5 / 2 * (Cg / (σ * ε / (Cf + 1))) := by field_simp
  have h0 : |H₁| + 100 ≤ (|H₁| + 100) * (1 / (σ * ε)) := le_mul_of_one_le_right (by positivity) hs2
  have hp : 0 < Cg / (σ * ε / (Cf + 1)) := by positivity
  rw [e1] at hH
  have h1 : H₁ ≤ H := by linarith [le_abs_self H₁]
  have h2 : 100 ≤ H := by linarith [abs_nonneg H₁]
  have h3 : 5 / 2 * (Cg / (σ * ε / (Cf + 1))) ≤ H := by linarith [abs_nonneg H₁]
  have h1' : σ * ε / (Cf + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨x, hx, hxt⟩ := hcentre Y 𝒯 c H (cg * (σ * ε / (Cf + 1)) ^ 2) (c₀ * (cg / (Cf + 1) ^ 2) * (σ * ε) ^ 2) h1 (by positivity) (by positivity)
    (le_of_eq (by field_simp)) hD hcl hex
  have hsub : Metric.closedBall x (2 / 5 * H) ⊆ Metric.closedBall c H := Metric.closedBall_subset_closedBall' (by linarith)
  obtain ⟨θ, o, hg⟩ := hgood (σ * ε / (Cf + 1)) (by positivity) h1' (2 / 5 * H) (by linarith) Y 𝒯 x hY hD (WB.CleanOn.mono hcl hsub) (fun t ht1 ht2 => hxt t ht1 (by linarith))
  have hF := hfits Y θ θ o x (2 / 5 * H) (3 / 20 * H) _ σ hY hσ (by linarith) hg
  refine ⟨θ, o, hF.mono (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)) le_rfl ?_⟩
  rw [div_le_iff₀ hσ]
  have h4 : Cf / (Cf + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc Cf * (σ * ε / (Cf + 1) * (2 / 5 * H) ^ 2) = Cf / (Cf + 1) * (4 / 25 * (σ * ε * H ^ 2)) := by ring
    _ ≤ 1 * (4 / 25 * (σ * ε * H ^ 2)) := by gcongr
    _ ≤ ε * H ^ 2 * σ := by
      have : 0 ≤ σ * ε * H ^ 2 := by positivity
      linarith
end
end E99Hoop.Lat
end
