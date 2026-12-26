import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part089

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

section -- E99Hoop.Wall.FloorWave
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Floor
noncomputable section
variable {M : Set R2d} {o : R2d} {D₁ s N D : ℝ} {A : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem tilt_pos : 0 < tiltDist (π / 6) 0 := by
  have hp := Real.pi_pos
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h => ?_
  rw [tiltDist, eq_comm, norm_eq_zero, sub_zero, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have h2 : (2 * n : ℝ) = 1 := by
    have : π * (2 * n - 1) = 0 := by linear_combination 6 * hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega
theorem admissible_of_triOf {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) (hA : AdmissibleF T) : Admissible a b c := by
  obtain ⟨p, q, r, hT, h1, h2, h3, O, ρ, hρ, hp, hq, hr⟩ := hA
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have side : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    rw [← Finset.mem_coe, hT] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | (rw [dist_comm]; assumption)
  have circ : ∀ x ∈ T, dist x O = ρ := by
    intro x hx
    rw [← Finset.mem_coe, hT] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨side a h.ha b h.hb hab, side b h.hb c h.hc hbc, side c h.hc a h.ha hca, O, ρ, hρ, circ a h.ha, circ b h.hb, circ c h.hc⟩
theorem table_up {k k' : ℕ} (hk : k < 6) (hk' : k' < 6) {j : ℤ} (h0 : ux k = ux (k' + 1)) (h1 : uy k = uy (k' + 1))
    (h2 : 3 * j + (uy k + uy (k + 1)) < 15) (h3 : 15 ≤ 3 * j + (uy k' + uy (k' + 1))) : k = 3 := by
  interval_cases k <;> interval_cases k' <;> simp only [ux, uy] at h0 h1 h2 h3 <;> omega
theorem cen_up_int {j S : ℤ} : (j : ℝ) * (√3 / 2) + (S : ℝ) / 3 * (√3 / 2) < 5 * (√3 / 2) ↔ 3 * j + S < 15 := by
  have h3 := s3_pos
  have h4 : (j : ℝ) * (√3 / 2) + (S : ℝ) / 3 * (√3 / 2) < 5 * (√3 / 2) ↔ (3 * j + S : ℝ) < 15 := by
    constructor <;> intro h <;> nlinarith
  rw [h4]
  exact_mod_cast Iff.rfl
theorem nbr_up_inj {a : R2d} {k l : ℕ} (hk : k < 7) (hl : l < 7) (h : nbr 0 a k = nbr 0 a l) : ux k = ux l ∧ uy k = uy l := by
  have h3 := s3_pos
  have e0 := congrArg (fun p : R2d => p 0) h
  have e1 := congrArg (fun p : R2d => p 1) h
  simp only [(nbr_up a hk).1, (nbr_up a hk).2, (nbr_up a hl).1, (nbr_up a hl).2] at e0 e1
  constructor
  · have : (ux k : ℝ) = ux l := by linarith
    exact_mod_cast this
  · have : (uy k : ℝ) = uy l := by
      have h5 : ((uy k : ℝ) - uy l) * (√3 / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
    exact_mod_cast this
theorem edge_cases (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) {a b : R2d} (he : (a, b) ∈ bdry (fam 𝒯 s N D)) :
    (|a 0 - s| ≤ 3 ∨ |a 0 - (s + N)| ≤ 3) ∨
      (a 1 < -D₁ ∧ b 1 < -D₁ ∧ a ∈ unitLattice (π / 6) o ∧ b ∈ unitLattice (π / 6) o ∧ dist a b = 1) ∨
      (0 < a 1 ∧ 0 < b 1 ∧ a ∈ unitLattice 0 0 ∧ b = nbr 0 a 3) := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨⟨T, hT, c, h1⟩, h2⟩ := (ht.del.mem_bdry fam_sub).1 he
  change TriOf T a b c at h1
  obtain ⟨ha, haM, -⟩ := fam_vertex ht hD0 hT h1.ha
  obtain ⟨-, hbM, -⟩ := fam_vertex ht hD0 hT h1.hb
  obtain ⟨hT1, t1, t2, t3, t4⟩ := mem_fam.1 hT
  obtain ⟨n0, n1⟩ := cen_near h1 (fam_adm ht hD0 hT) h1.ha
  obtain ⟨T', hT', d, h1'⟩ := ht.del.exists_across_of_cover hT1 h1 (left_mem_segment ℝ a b) fun x hx => by
    obtain ⟨y, hy, hd⟩ := hF.cov x
    refine ⟨y, ht.near a ha y hy ?_, hd⟩
    rw [dist_comm] at hd
    linarith [dist_triangle y x a]
  have hnot := h2 T' hT' d h1'
  obtain ⟨m0, m1⟩ := cen_near h1' (ht.adm_vertex hT' h1'.hb ha) h1'.hb
  rw [abs_le] at n0 n1 m0 m1
  by_cases k1 : s ≤ centroid T' 0
  swap
  · left; left
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, m0.1, m0.2]
  by_cases k2 : centroid T' 0 < s + N
  swap
  · left; right
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, m0.1, m0.2]
  right
  by_cases k3 : -(D + 1 / 4) < centroid T' 1
  · right
    have k4 : 5 * (√3 / 2) ≤ centroid T' 1 := by
      by_contra hlt
      exact hnot (mem_fam.2 ⟨hT', k1, k2, k3, not_le.1 hlt⟩)
    have a2 : 2.99 ≤ a 1 := by linarith [m1.2]
    obtain ⟨j, hj⟩ := up_height hF haM (by linarith)
    have j4 : 4 ≤ j := by
      by_contra hlt
      have : (j : ℝ) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
      have hhi := s3_hi
      nlinarith
    have j4' : (4 : ℝ) ≤ j := by exact_mod_cast j4
    have a3 : 3 ≤ a 1 := by nlinarith
    obtain ⟨k, hk, s1⟩ := up_struct hF ht hT1 h1.ha ha a3
    obtain ⟨k', hk', s2⟩ := up_struct hF ht hT' h1'.hb ha a3
    obtain ⟨u1, -⟩ := h1.unique_first s1
    obtain ⟨-, u2⟩ := h1'.rotate.unique_first s2
    obtain ⟨x1, x2⟩ := nbr_up_inj (a := a) (by omega : k < 7) (by omega : k' + 1 < 7) (u1.trans u2.symm)
    rw [(cen_up hk s1).2, hj, cen_up_int] at t4
    rw [(cen_up hk' s2).2, hj, ← not_lt, cen_up_int, not_lt] at k4
    have hk3 := table_up hk hk' x1 x2 t4 k4
    subst hk3
    refine ⟨by linarith, ?_, (hF.up a (by linarith)).1 haM, u1.symm⟩
    rw [← u1, (nbr_up a (by norm_num)).2]
    simp only [uy]
    push_cast
    linarith
  · left
    have a2 : a 1 < -(D₁ + 3) := by linarith [m1.1]
    obtain ⟨k, hk, s1⟩ := low_struct hF ht hT1 h1.ha ha a2
    obtain ⟨u1, -⟩ := h1.unique_first s1
    have hd : dist a b = 1 := by rw [← u1, dist_comm, dist_nbr]
    have hb1 := (abs_le.1 ((abs_sub1_le a b).trans hd.le)).1
    exact ⟨by linarith, by linarith, (hF.low a (by linarith)).1 haM, (hF.low b (by linarith)).1 hbM, hd⟩
theorem top_edge (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) {a : R2d} (ha : a ∈ unitLattice 0 0) (ha1 : a 1 = 5 * (√3 / 2))
    (h0 : s + 3 ≤ a 0) (h1 : a 0 ≤ s + N - 3) : (a, nbr 0 a 3) ∈ bdry (fam 𝒯 s N D) := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hb : a ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have haM : a ∈ M := (hF.up a (by linarith)).2 ha
  have hm := up_match hF ht haM hb (by linarith)
  refine (ht.del.mem_bdry fam_sub).2 ⟨?_, ?_⟩
  · obtain ⟨T, hT, hs⟩ := exists_struct ht hm haM hb 3
    obtain ⟨c0, c1⟩ := cen_up (by norm_num) hs
    simp only [ux, uy] at c0 c1
    push_cast at c0 c1
    refine ⟨T, mem_fam.2 ⟨hT, ?_, ?_, ?_, ?_⟩, _, hs⟩
    · rw [c0]; linarith
    · rw [c0]; linarith
    · rw [c1]; linarith
    · rw [c1]; linarith
  · intro T hT d hd hTf
    obtain ⟨k, hk, s2⟩ := struct_of_match ht hm hT hd.hb hb
    obtain ⟨-, u2⟩ := hd.rotate.unique_first s2
    obtain ⟨x1, x2⟩ := nbr_up_inj (a := a) (by omega : k + 1 < 7) (by norm_num : 3 < 7) u2
    have hk2 : k = 2 := by
      interval_cases k <;> simp only [ux, uy] at x1 x2 <;> omega
    subst hk2
    have c1 := (cen_up (by norm_num) s2).2
    simp only [uy] at c1
    push_cast at c1
    have := (mem_fam.1 hTf).2.2.2.2
    rw [c1] at this
    linarith
theorem card_ints (x y : ℝ) : y - x - 1 ≤ ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) := by
  rw [Int.card_Icc]
  have h1 := Int.ceil_lt_add_one x
  have h2 := Int.lt_floor_add_one y
  have h3 : ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
  push_cast at h3
  linarith
def rowPt (r : ℕ) (m : ℤ) : R2d := !₂[(m : ℝ) + r / 2, r * (√3 / 2)]
@[simp] theorem rowPt_zero (r : ℕ) (m : ℤ) : rowPt r m 0 = m + r / 2 := by simp [rowPt]
@[simp] theorem rowPt_one (r : ℕ) (m : ℤ) : rowPt r m 1 = r * (√3 / 2) := by simp [rowPt]
theorem rowPt_mem (r : ℕ) (m : ℤ) : rowPt r m ∈ unitLattice 0 0 := mem_L0.2 ⟨m, r, by simp, by simp⟩
theorem rowPt_inj (r : ℕ) : Function.Injective (rowPt r) := by
  intro m m' h
  have := congrArg (fun p : R2d => p 0) h
  simp only [rowPt_zero, add_left_inj] at this
  exact_mod_cast this
open Classical in
theorem side_card (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) :
    (((bdry (fam 𝒯 s N D)).filter fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3).card : ℝ) ≤ 34000 * (D + 1) := by
  set S := (bdry (fam 𝒯 s N D)).filter fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3 with hS
  have hAs : Sep (A : Set R2d) := hF.sep.mono fun y hy => ht.sub y (Finset.mem_coe.1 hy)
  have fact : ∀ e ∈ S, e.1 ∈ A ∧ e.2 ∈ A ∧ dist e.1 e.2 ≤ 2 ∧ -D - 19 / 12 < e.1 1 ∧ e.1 1 < 5.67 := by
    intro e he
    obtain ⟨⟨T, hT, c, h1⟩, -⟩ := (ht.del.mem_bdry fam_sub).1 (Finset.mem_filter.1 he).1
    obtain ⟨-, -, -, -, h5, h6⟩ := fam_vertex ht hD0 hT h1.ha
    have hsub := (ht.del.dtri (fam_sub hT)).sub
    exact ⟨hsub h1.ha, hsub h1.hb, (fam_adm ht hD0 hT).dist_le_two h1.ha h1.hb, h5, h6⟩
  have fib : ∀ a ∈ S.image Prod.fst, (S.filter fun e => e.1 = a).card ≤ 81 := by
    intro a _
    have hinj : (S.filter fun e => e.1 = a).card ≤ (A.filter fun b => dist a b ≤ 2).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro e he
        obtain ⟨he1, rfl⟩ := Finset.mem_filter.1 he
        obtain ⟨-, f2, f3, -⟩ := fact e he1
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f2, f3⟩)
      · intro e he e' he' h
        exact Prod.ext ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm) h
    have hr := card_rect_le (F := A.filter fun b => dist a b ≤ 2) (hAs.mono fun y hy => (Finset.mem_filter.1 hy).1)
      (x := a 0 - 2) (y := a 1 - 2) (a := 4) (c := 4) (by norm_num) (by norm_num) (by
        intro p hp
        have hd := (Finset.mem_filter.1 hp).2
        have h0 := abs_le.1 ((abs_sub0_le a p).trans hd)
        have h1 := abs_le.1 ((abs_sub1_le a p).trans hd)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2])
    have hr' : (A.filter fun b => dist a b ≤ 2).card ≤ 81 := by
      have : ((A.filter fun b => dist a b ≤ 2).card : ℝ) ≤ 81 := by linarith
      exact_mod_cast this
    exact hinj.trans hr'
  have part : ∀ x : ℝ, ((A.filter fun a => |a 0 - x| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) ≤ 13 * (2 * (D + 7.5) + 1) := by
    intro x
    have hr := card_rect_le (F := A.filter fun a => |a 0 - x| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67)
      (hAs.mono fun y hy => (Finset.mem_filter.1 hy).1)
      (x := x - 3) (y := -D - 19 / 12) (a := 6) (c := D + 7.5) (by norm_num) (by linarith) (by
        intro p hp
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
        rw [abs_le] at h1
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2])
    linarith
  have img : ((S.image Prod.fst).card : ℝ) ≤ 26 * (2 * (D + 7.5) + 1) := by
    have h1 : S.image Prod.fst ⊆ (A.filter fun a => |a 0 - s| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67) ∪
        (A.filter fun a => |a 0 - (s + N)| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67) := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨f1, -, -, f4, f5⟩ := fact e he
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨f1, h, f4, f5⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨f1, h, f4, f5⟩)
    have h2 : ((S.image Prod.fst).card : ℝ) ≤ ((A.filter fun a => |a 0 - s| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) +
        ((A.filter fun a => |a 0 - (s + N)| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith [part s, part (s + N)]
  have h1 : (S.card : ℝ) ≤ 81 * ((S.image Prod.fst).card : ℝ) := by exact_mod_cast Finset.card_le_mul_card_image S 81 fib
  linarith
theorem wave_le {b C : ℝ} {Φ : R2d → R2d → ℝ} {P : R2d} (hW : Wave 0 0 Φ P C) (hb : 0 ≤ b) (hP : b ≤ inner ℝ P !₂[(0 : ℝ), -1])
    (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) :
    b * (N - 7) - (C + 2 * (C / tiltDist (π / 6) 0)) * (34000 * (D + 1)) ≤ ∑ T ∈ fam 𝒯 s N D, exF T := by
  classical
  have h30 := s3_pos
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hW.bdd 0 0 (by rw [dist_self]; norm_num))
  set Cf := C / tiltDist (π / 6) 0 with hCf
  have hCf0 : 0 ≤ Cf := div_nonneg hC tilt_pos.le
  obtain ⟨f, hf, hΦf⟩ := hW.turned (π / 6) o tilt_pos
  set F : R2d → ℝ := fun p => if p 1 < -D₁ then f p else 0 with hFdef
  have hFb : ∀ p, |F p| ≤ Cf := by
    intro p
    simp only [hFdef]
    split_ifs
    · exact hf p
    · rwa [abs_zero]
  set G : R2d → R2d → ℝ := fun p q => Φ p q - (F q - F p) with hG
  have hGodd : ∀ p q, G q p = -G p q := by
    intro p q
    simp only [hG, hW.odd p q]
    ring
  have hGb : ∀ p q, dist p q ≤ 2 → -(C + 2 * Cf) ≤ G p q := by
    intro p q hd
    have h1 := abs_le.1 (hW.bdd p q hd)
    have h2 := abs_le.1 (hFb p)
    have h3 := abs_le.1 (hFb q)
    simp only [hG]
    linarith [h1.1, h2.1, h3.2]
  have up : ∑ e ∈ bdry (fam 𝒯 s N D), G e.1 e.2 ≤ ∑ T ∈ fam 𝒯 s N D, exF T := by
    rw [← ht.del.sum_dE_eq_sum_bdry fam_sub G hGodd]
    refine Finset.sum_le_sum fun T hT => ?_
    obtain ⟨x, y, z, h1⟩ := ht.del.exists_triOf (fam_sub hT)
    rw [h1.sum_dE G, exF_eq h1.1]
    have h2 := hW.cond x y z (admissible_of_triOf h1 (fam_adm ht hD0 hT)) h1.2
    simp only [hG]
    linarith
  set β : ℝ := inner ℝ P !₂[(0 : ℝ), -1] with hβ
  have hJ : ∀ a : R2d, J (nbr 0 a 3 - a) = !₂[(0 : ℝ), -1] := by
    intro a
    obtain ⟨e0, e1⟩ := nbr_up a (by norm_num : 3 < 7)
    simp only [ux, uy] at e0 e1
    push_cast at e0 e1
    apply ext2
    · rw [J_zero_coord, PiLp.sub_apply, e1]
      simp
    · rw [J_one_coord, PiLp.sub_apply, e0]
      simp
  have hGtop : ∀ a : R2d, a ∈ unitLattice 0 0 → 0 < a 1 → G a (nbr 0 a 3) = β := by
    intro a ha ha1
    have e1 := (nbr_up a (by norm_num : 3 < 7)).2
    simp only [uy, Int.cast_zero, zero_mul, add_zero] at e1
    have hn : nbr 0 a 3 ∈ unitLattice 0 0 := by
      have := nbr_mem 0 a 3
      rwa [unitLattice_eq_of_mem ha] at this
    have h1 := hW.frame a ha _ hn (by rw [dist_comm, dist_nbr])
    have hp := hF.pos
    simp only [hG, hFdef]
    rw [if_neg (by rw [e1]; linarith), if_neg (by linarith), h1, hJ]
    ring
  set I := Finset.Icc ⌈s + 1 / 2⌉ ⌊s + N - 11 / 2⌋ with hI
  set Etop : Finset (R2d × R2d) := I.image fun m => (rowPt 5 m, nbr 0 (rowPt 5 m) 3) with hE
  have hEb : Etop ⊆ bdry (fam 𝒯 s N D) := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hm
    have m1' := Int.ceil_le.1 m1
    have m2' := Int.le_floor.1 m2
    refine top_edge hF ht hD0 (rowPt_mem 5 m) (by rw [rowPt_one]; norm_num) ?_ ?_ <;> rw [rowPt_zero] <;> push_cast <;> linarith
  have hEc : N - 7 ≤ (Etop.card : ℝ) := by
    rw [hE, Finset.card_image_of_injective _ fun m m' h => rowPt_inj 5 (congrArg Prod.fst h)]
    have := card_ints (s + 1 / 2) (s + N - 11 / 2)
    rw [← hI] at this
    linarith
  have sTop : ∑ e ∈ Etop, G e.1 e.2 = Etop.card * β := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun e he => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he
    refine hGtop _ (rowPt_mem 5 m) ?_
    rw [rowPt_one]
    positivity
  have sRest : -(C + 2 * Cf) * (34000 * (D + 1)) ≤ ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, G e.1 e.2 := by
    set p : R2d × R2d → Prop := fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3 with hp
    have h1 : ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, (if p e then -(C + 2 * Cf) else 0) ≤ ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, G e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have he1 := (Finset.mem_sdiff.1 he).1
      obtain ⟨⟨T, hT, c, h1⟩, -⟩ := (ht.del.mem_bdry fam_sub).1 he1
      split_ifs with hpe
      · exact hGb _ _ ((fam_adm ht hD0 hT).dist_le_two h1.ha h1.hb)
      · rcases edge_cases hF ht hD (a := e.1) (b := e.2) he1 with h | ⟨q1, q2, q3, q4, q5⟩ | ⟨q1, -, q3, q4⟩
        · exact absurd h hpe
        · have h2 := hΦf e.1 q3 e.2 q4 q5
          simp only [hG, hFdef]
          rw [if_pos q1, if_pos q2, h2]
          linarith
        · rw [q4, hGtop _ q3 q1]
          linarith
    refine le_trans ?_ h1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (((bdry (fam 𝒯 s N D) \ Etop).filter p).card : ℝ) ≤ 34000 * (D + 1) := by
      refine le_trans ?_ (side_card hF ht hD0)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C + 2 * Cf by positivity)
    linarith
  have hsplit := Finset.sum_sdiff (f := fun e : R2d × R2d => G e.1 e.2) hEb
  have h4 : b * (N - 7) ≤ Etop.card * β :=
    (mul_le_mul_of_nonneg_left hEc hb).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _))
  linarith
end
end E99Hoop.Floor
end

section -- E99Hoop.Wall.CertFinal
open Real
namespace E99Hoop
namespace Cert
theorem cells_eq : (WallChk.listData.map fun c => (c.r0, c.r1, c.val)) = cellsOf 0 pieces := by decide +kernel
theorem cells_cost (hL : ListBound) : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2 := by
  intro c hc
  rw [← cells_eq] at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact WallChk.lists_cost hL d hd
def Families : Prop :=
  FamCost 1 0 0.35978 8.79 0.00262 ∧ FamCost 4 1 0.35904 28.98 0.00099 ∧ FamCost 3 1 0.36718 25.98 0.00092 ∧ FamCost 5 2 0.36291 24.86 0.00093 ∧
    FamCost 2 1 0.37045 14.70 0.00154 ∧ FamCost 3 2 0.36833 35.77 0.00067 ∧ FamCost 4 3 0.37833 26.70 0.00051 ∧ FamCost 1 1 0.37440 6.16 0.00264
theorem Families.famOK (h : Families) (i : ℕ) : FamOK i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  match i with
  | 0 => exact h0.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 1 => exact h1.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 2 => exact h2.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 3 => exact h3.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 4 => exact h4.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 5 => exact h5.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 6 => exact h6.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | n + 7 =>
    have e : fam (n + 7) = (1, 1, 3744000, 616, 264) := rfl
    unfold FamOK
    rw [e]
    exact h7.mono (by norm_num) (by norm_num) (by norm_num)
end Cert
theorem wallCert_of (hb : WallPacking) (hL : ListBound) (hF : Cert.Families) : WallCert :=
  wallCert hb (Cert.cells_cost hL) hF.famOK
end E99Hoop
end

section -- E99Hoop.Wall.Near30
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Near30
theorem stretchCost_zero (X : Set R2d) (T K s : ℝ) : stretchCost X T K s 0 = 0 := by
  have h : strip X s 0 (T + K) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨-, h1, h2, -⟩
    linarith
  rw [stretchCost, h, finsum_mem_empty]
  ring
theorem stretchCost_blocks {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K : ℝ) {W : ℝ} (hW : 0 ≤ W) (b : ℤ) (B : ℕ) :
    stretchCost X T K (b * W) (B * W) = ∑ i ∈ Finset.range B, stretchCost X T K (((b + i : ℤ) : ℝ) * W) W := by
  induction B with
  | zero => simp [stretchCost_zero]
  | succ B ih =>
    rw [Finset.sum_range_succ, ← ih, show ((B + 1 : ℕ) : ℝ) * W = B * W + W by push_cast; ring, ← stretchCost_add hs hy T K (b * W) (by positivity) hW]
    congr 2
    push_cast
    ring
theorem exists_block_at {η x R T W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 10 ≤ T) (hW : 2 ≤ W) (hR : W + T + 10 ≤ R) (hx : Sm x R η)
    (hrim : ∀ c : ℝ, ∃ (U : Set R2d) (q : R2d), Blk x T η c W U q ∧ W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤ (cStar + 12 * η) * W) (c : ℝ) :
    ∃ (U : Set R2d) (q : R2d), Blk x T η c W U q ∧ W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤
      (cStar - sv (cStar - C0) (Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η))) + 12 * η) * W := by
  by_cases h : cStar - C0 - Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η)) / 2 ≤ 0
  · obtain ⟨U, q, h1, h2⟩ := hrim c
    refine ⟨U, q, h1, ?_⟩
    rw [sv, max_eq_left h, sub_zero]
    exact h2
  · obtain ⟨q, h1, h2⟩ := bare_block hη hη1 hT hW hR hx c
    refine ⟨∅, q, h1, ?_⟩
    rw [sv, max_eq_right (by linarith), Set.ncard_empty, Nat.cast_zero, mul_zero, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
end Near30
open Near30
theorem wallNear30 (hP : WallPacking) (hF : C0 ≤ cStar) : WallNear30 := by
  intro ε hε
  have hU := cStarUpper hP
  have hC0 : 0 ≤ C0 := by
    have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    unfold C0
    linarith
  have ha0 : 0 ≤ cStar - C0 := by linarith
  have ha : cStar - C0 ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    unfold CStarUpper at hU
    unfold C0
    linarith
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧ 69 * η ≤ ε :=
    ⟨min (1 / 100) (ε / 69), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 100) (ε / 69)]⟩
  obtain ⟨T, hT, hrim⟩ := rim_block hη hη1 (by linarith)
  obtain ⟨K, hKη⟩ : ∃ K : ℝ, K = 1 / η := ⟨_, rfl⟩
  have hKη1 : K * η = 1 := by
    rw [hKη]
    field_simp
  have hK : 1 ≤ K := by
    rw [hKη, le_div_iff₀ hη]
    linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨W, hWM, -, hrim⟩ := hrim (max 2 (2 * (T + K + 1) / η))
  have hW : 2 ≤ W := (le_max_left _ _).trans hWM
  have hW0 : 0 < W := by linarith
  have hWη : 2 * (T + K + 1) ≤ W * η := by
    have := (le_max_right _ _).trans hWM
    rwa [div_le_iff₀ hη] at this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = W + 2 * (T + K) + 10 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by linarith
  refine ⟨η / (8 * R), by positivity, fun x hx0 hxR => ?_⟩
  have hx := sm_of (by linarith) hR1 hxR
  have hblk := fun β : ℤ => exists_block_at hη hη1 hT hW (by linarith) hx (hrim x R (by linarith) hx) (β * W)
  choose U q hB hcost using hblk
  have hwall := glue_wall hB hx hη hη1 hW (by linarith)
  set X := glue x W U q with hX
  have hone : ∀ β : ℤ, stretchCost X T K (β * W) W ≤
      (cStar - sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * β)) + 14 * η) * W := by
    intro β
    have h1 := block_cost (hB β) hx hη hη1 (by linarith) (K := K) (by linarith) hW hK hwall.1 hwall.2.1 (X := X) (fun u hu => by
      have := (hB β).ucol u hu
      exact ⟨β, by linarith, by linarith, Or.inl hu⟩) (fun p hp h1 h2 h3 => ⟨β, h1, h2, Or.inr ⟨hp, h3⟩⟩)
    have h2 := hcost β
    rw [show -(2 * ((β : ℝ) * W + W / 2) * Real.sin x + 4 * η) = -(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * β by ring] at h2
    have h3 : W / K = W * η := by
      rw [hKη]
      field_simp
    rw [h3] at h1
    linarith
  have hsin : Real.sin x ≠ 0 := by
    have h1 : |x| ≤ 1 := hxR.trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := Real.pi_gt_three
    intro h0
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)] at h0
    rw [h0, abs_zero] at hx0
    exact lt_irrefl _ hx0
  have hθ0 : -(2 * W * Real.sin x) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by positivity) hsin)
  have hθ : |-(2 * W * Real.sin x)| ≤ η := by
    rw [abs_neg, abs_mul, abs_of_pos (show 0 < 2 * W by positivity)]
    have h1 := hx.sin
    have h2 := mul_le_mul_of_nonneg_left (show W ≤ R by linarith) (abs_nonneg (Real.sin x))
    linarith
  have hlong : ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T K s N ≤ (cStar - (cStar - C0) ^ 2 + 15 * η) * N := by
    intro M
    obtain ⟨M', hM'⟩ := exists_nat_ge M
    obtain ⟨b, B, hB1, hB2⟩ := mean_saving ha0 ha hθ0 (lt_of_le_of_lt hθ (by linarith)) (-(W * Real.sin x + 4 * η)) M'
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hMB : M ≤ B := hM'.trans (by exact_mod_cast hB1)
    refine ⟨b * W, B * W, hMB.trans (by nlinarith), ?_⟩
    rw [stretchCost_blocks hwall.1 hwall.2.1 T K hW0.le]
    calc _ ≤ ∑ i ∈ Finset.range B, (cStar + 14 * η -
            sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * (b + i)))) * W := by
          refine Finset.sum_le_sum fun i _ => (hone (b + i)).trans (le_of_eq ?_)
          push_cast
          ring
      _ = (B * (cStar + 14 * η) - ∑ i ∈ Finset.range B, sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * (b + i)))) * W := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (B * (cStar - (cStar - C0) ^ 2 + 15 * η)) * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW0.le
          have h1 := mul_le_mul_of_nonneg_left hθ hB0
          linarith
      _ = _ := by ring
  have hc := costLE_of_stretches hwall (by linarith) le_rfl hK hlong
  have h1 : w (π / 6 + x) ≤ cStar - (cStar - C0) ^ 2 + 15 * η + 54 / K := csInf_le (hP.bddBelow _) ⟨0, X, hc⟩
  have h2 : 54 / K = 54 * η := by
    rw [hKη]
    field_simp
  linarith
theorem wallNear30Half (hP : WallPacking) (hF : C0 ≤ cStar) : WallNear30Half := (wallNear30 hP hF).half
theorem wallNear30_of_floor (hP : WallPacking) (hF : CStarFloor 0.2044) : WallNear30 := wallNear30 hP (C0_lt_cStar hF).le
end
end E99Hoop
end

section -- E99Hoop.Slim.S08.New.Sound
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S07
open E99Hoop.Slim.S08
noncomputable section
def pt (p : ℕ × ℕ) : R2d := !₂[((p.1 : ℝ) - 64 * K) / (2 * K), √3 / 2 * (((p.2 : ℝ) - 64 * K) / K)]
def un (τ : ℝ) : ℝ := √3 / 2 * cos τ / (K * R)
theorem site0_co (x : ℤ × ℤ) : site0 x 0 = x.1 + x.2 / 2 ∧ site0 x 1 = √3 / 2 * x.2 := by
  constructor <;> simp [site0, cos_pi_div_three, sin_pi_div_three] <;> ring
theorem dist_lt {p q : ℕ × ℕ} {x : ℤ × ℤ} : dist (pt p - pt q) (site0 x) < 1 ↔ Nr p q (2 * x.1 + x.2) x.2 := by
  have e : dist (pt p - pt q) (site0 x) ^ 2 * 4398046511104 = ((p.1 : ℝ) - q.1 - (2 * x.1 + x.2) * K) ^ 2 + 3 * ((p.2 : ℝ) - q.2 - x.2 * K) ^ 2 := by
    rw [dist_sq_eq, (site0_co x).1, (site0_co x).2]
    simp only [pt, PiLp.sub_apply, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination ((p.2 : ℝ) - q.2 - x.2 * 1048576) ^ 2 * sq_sqrt (zero_le_three (α := ℝ))
  rw [← sq_lt_one_iff₀ dist_nonneg, Nr, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [← e]
  constructor <;> intro h <;> linarith
theorem ht_co {τ ρ : ℝ} (h : sin τ * R = √3 * ρ * cos τ) : (∀ p : ℕ × ℕ, ht τ (pt p) = un τ * (ρ * (p.1 - 64 * K) + R * (p.2 - 64 * K))) ∧
    ∀ x : ℤ × ℤ, ht τ (site0 x) = un τ * (K * (ρ * (2 * x.1 + x.2) + R * x.2)) := by
  simp only [ht, site0_co, pt, un, K, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  push_cast at *
  exact ⟨fun p => by linear_combination ((p.1 : ℝ) - 67108864) / 412316860416 * h, fun x => by linear_combination ((x.1 : ℝ) + x.2 / 2) / 196608 * h⟩
theorem win_sound {τ t : ℝ} {r0 r1 : ℕ} {w : Win} (ht0 : 0 ≤ t ∧ t ≤ 1) (hr : sin τ * R = √3 * E t r0 r1 * cos τ) (hu : 0 ≤ un τ) (h0 : r0 ≤ R) (h1 : r1 ≤ R)
    (hw : winOK r0 r1 w (pk w.P) = true) : ∃ T : Tmpl, T.lo = un τ * (R * E t w.lo0 w.lo1) ∧ T.hi = un τ * (R * E t w.hi0 w.hi1) ∧
      (∀ a ∈ T.A, ∃ p ∈ w.P, pt p = a) ∧ Sep (T.A : Set R2d) ∧ 0 ≤ T.lo ∧ T.lo ≤ T.hi ∧ (∀ a ∈ T.A, ht τ a ≤ T.lo) ∧
      (∀ a ∈ T.A, ∀ c : ℤ × ℤ, c ∉ T.Z → dist a (site0 c) < 1 → T.hi ≤ ht τ (site0 c)) ∧
      w.g * (un τ * (R * E t (w.hi0 - w.lo0) (w.hi1 - w.lo1))) ≤ T.gain * (T.hi - T.lo) := by
  classical
  obtain ⟨⟨l0, l1, -⟩, hs, hg, hP⟩ := winOK_sound hw h0 h1
  obtain ⟨Z, hZ, hZ'⟩ := near_sound ht0 h0 h1 hw
  have hd : (w.P.map pt).Pairwise fun a b => 1 ≤ dist a b := List.pairwise_map.2 ((sep_sound hs).2.imp fun {p q} h => not_lt.1 fun k =>
    absurd ((dist_lt (x := 0)).1 (by simpa [site0, dist_eq_norm] using k)) (by simpa [Nr] using h))
  have z (a b : ℕ) : 0 ≤ un τ * (R * E t a b) := by
    have := ht0.1
    have := sub_nonneg.2 ht0.2
    unfold E
    positivity
  have hA {a : R2d} (h : a ∈ (w.P.map pt).toFinset) : ∃ p ∈ w.P, pt p = a := by simpa using h
  refine ⟨⟨Z, (w.P.map pt).toFinset, _, _⟩, rfl, rfl, fun a h => hA h, ?_, z _ _, mm hu (mm (Nat.cast_nonneg _) (E_mono ht0 l0 l1)), fun a h => ?_, fun a h c hc k => ?_, ?_⟩
  · have : Std.Symm fun a b : R2d => 1 ≤ dist a b := ⟨fun a b h => by rwa [dist_comm]⟩
    exact fun a ha b hb => hd.forall (by simpa using ha) (by simpa using hb)
  · obtain ⟨p, hp, rfl⟩ := hA h
    obtain ⟨-, -, -, -, e⟩ := hP p hp
    rw [(ht_co hr).1]
    have := E_mono ht0 e.1 e.2
    refine mm hu ?_
    unfold E at *
    push_cast at this
    linarith
  · obtain ⟨p, hp, rfl⟩ := hA h
    have o : pt (64 * K, 64 * K) = 0 := ext2 (by simp [pt]) (by simp [pt])
    rw [(ht_co hr).2]
    exact mm hu (hZ' c hc p hp (dist_lt.1 (by rwa [o, sub_zero])))
  · have e : un τ * (R * E t w.hi0 w.hi1) - un τ * (R * E t w.lo0 w.lo1) = un τ * (R * E t (w.hi0 - w.lo0) (w.hi1 - w.lo1)) := by
      unfold E
      rw [Nat.cast_sub l0, Nat.cast_sub l1]
      ring
    have : (w.g : ℝ) + Z.card ≤ w.P.length := by exact_mod_cast (Nat.add_le_add_left hZ _).trans hg
    refine (mul_le_mul_of_nonneg_right ?_ (z _ _)).trans_eq (congrArg _ e.symm)
    rw [Tmpl.gain, List.toFinset_card_of_nodup (hd.imp fun {a b} h e => by norm_num [e] at h), List.length_map]
    linarith
theorem rec_sum (f : Win → ℕ) (W : List Win) : @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => Nat.add (f w) ih) W = ∑ i : Fin W.length, f W[(i : ℕ)] := by
  rw [Fin.sum_univ_fun_getElem]
  induction W with
  | nil => rfl
  | cons w W ih => exact congrArg (f w + ·) ih
theorem cellOK_sound {c : Cell} (h : cellOK c = true) {V : ℕ} (hV0 : V * (c.M / 2) ≤ val0 c.W) (hV1 : V * (c.M / 2) ≤ val1 c.W) :
    Cert.CellCost K R c.r0 c.r1 V := by
  intro τ hτ hτ0 hτ6 hl hr
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨b1, b2, b3, b4, b5, hW⟩ := h
  have b4 : c.M % 2 = 0 := b4
  have b5 : c.G % 2 = 1 := b5
  have h0 := b1.trans b2
  obtain ⟨g1, g2⟩ := winsOK_sound hW
  have hc : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR : (0 : ℝ) < R := by norm_num [R]
  rw [div_le_iff₀' hR] at hl
  rw [le_div_iff₀' hR] at hr
  obtain ⟨s, t, hs, ht, hst, e⟩ := (segment_eq_Icc (hl.trans hr)).symm ▸ Set.mem_Icc.2 ⟨hl, hr⟩
  obtain rfl : s = 1 - t := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨ht, sub_nonneg.1 hs⟩
  have hs : sin τ * R = √3 * E t c.r0 c.r1 * cos τ := by
    rw [show E t c.r0 c.r1 = _ from e, tan_eq_sin_div_cos]
    field_simp
  have hu : 0 ≤ un τ := by unfold un; positivity
  have : NeZero (c.M / 2) := ⟨by omega⟩
  let φ : ℤ × ℤ →+ ZMod (c.M / 2) := (Int.castAddHom _).comp (AddMonoidHom.fst ℤ ℤ + (((c.G + 1) / 2 : ℕ) : ℤ) • AddMonoidHom.snd ℤ ℤ)
  have w (i : Fin c.W.length) := g1 _ (List.getElem_mem i.2)
  choose T e1 e2 hA t1 t2 t3 t4 t5 hg using fun i => win_sound ht hs hu h0 b2 (w i).1
  refine ⟨_, subBound φ T hτ ⟨t1, t2, t3, t4, t5, fun i i' x hx hne a ha a' ha' hd => ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hA i a ha
    obtain ⟨q, hq, rfl⟩ := hA i' a' ha'
    have hd := dist_lt.1 hd
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 + ((c.G + 1) / 2 : ℕ) * x.2) _).1 hx
    have hk : 2 * x.1 + x.2 + c.G * x.2 = c.M * k := by
      have e1 : (c.M : ℤ) = 2 * (c.M / 2 : ℕ) := by omega
      have e2 : (c.G : ℤ) + 1 = 2 * ((c.G + 1) / 2 : ℕ) := by omega
      linear_combination 2 * hk + x.2 * e2 - k * e1
    rw [e1, e1, e2, e2, (ht_co hs).2, sub_le_iff_le_add, le_sub_iff_add_le, ← mul_add, ← mul_add]
    refine Or.imp (mm hu) (mm hu) ?_
    have A := pair_sound ht b3 h0 b2 (w i).1 (w i').1 hp hq hd ⟨k, hk⟩
    have B := pair_sound (S := -(2 * x.1 + x.2)) (J := -x.2) ht b3 h0 b2 (w i').1 (w i).1 hq hp (by unfold Nr at *; linarith) ⟨-k, by linear_combination -hk⟩
    push_cast at A B
    rcases lt_trichotomy i i' with o | rfl | o
    · exact (B (Or.inl (List.pairwise_iff_getElem.1 g2 i i' i.2 i'.2 o))).symm.imp (fun h => by linarith) fun h => by linarith
    · by_cases o : 0 < x.2 ∨ x.2 = 0 ∧ 0 < 2 * x.1 + x.2
      · exact A (Or.inr ⟨rfl, (w i).2, o⟩)
      · have : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h => hne rfl (Prod.ext h.1 h.2)
        exact (B (Or.inr ⟨rfl, (w i).2, by omega⟩)).symm.imp (fun h => by linarith) fun h => by linarith
    · exact A (Or.inl (List.pairwise_iff_getElem.1 g2 i' i i'.2 i.2 o))
  · have e : √3 / 2 * cos τ * ((V : ℝ) / K) * (c.M / 2 : ℕ) = un τ * (R * E t (V * (c.M / 2)) (V * (c.M / 2))) := by
      simp only [un, E, K, R]
      push_cast
      ring
    rw [sub_le_sub_iff_left, le_div_iff₀ (Nat.cast_pos.2 (by omega)), e]
    refine (mm hu (mm hR.le (E_mono ht hV0 hV1))).trans (Eq.trans_le ?_ (Finset.sum_le_sum fun i _ => hg i))
    rw [show val0 c.W = _ from rec_sum (fun w => w.g * (w.hi0 - w.lo0)) c.W, show val1 c.W = _ from rec_sum (fun w => w.g * (w.hi1 - w.lo1)) c.W]
    simp only [E, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
end
end E99Hoop.Slim.S07
end

section -- E99Hoop.Close.RingFree
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT primeEdges primeFaces)
namespace E99Hoop.Close
open E99Hoop.SecOne
theorem exists_support_partner {A : Finset R2d} {a a' : R2d} (hD : 0 < Metric.diam (A : Set R2d)) (ha' : a' ∈ A)
    (haa : dist a a' = Metric.diam (A : Set R2d)) : ∃ ν : R2d, ‖ν‖ = 1 ∧ ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - a) ν ≤ (0 : ℝ) := by
  have hn : 0 < ‖a - a'‖ := by rw [← dist_eq_norm, haa]; exact hD
  refine ⟨‖a - a'‖⁻¹ • (a - a'), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
  have hconv : Convex ℝ {y : R2d | inner ℝ (y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)} := by
    intro x hx y hy s t hs ht hst
    have hx' : inner ℝ (x - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ) := hx
    have hy' : inner ℝ (y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ) := hy
    have e : s • x + t • y - a = s • (x - a) + t • (y - a) := by
      rw [show s = 1 - t by linarith]
      module
    change inner ℝ (s • x + t • y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  refine fun y hy => convexHull_min (fun x hx => ?_) hconv hy
  change inner ℝ (x - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)
  have h1 := inner_partner_nonneg (Finset.mem_coe.1 hx) ha' haa
  rw [real_inner_smul_right, real_inner_comm, ← neg_sub a x, inner_neg_right]
  have h2 : 0 ≤ ‖a - a'‖⁻¹ * inner ℝ (a - a') (a - x) := mul_nonneg (inv_nonneg.2 hn.le) h1
  linarith
theorem cap_long {K : Set R2d} {o x x' ν ν' y : R2d} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R) (hℓ : 0 < dist x x') (hR5 : 5 * dist x x' ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hxK : x ∈ K) (hxK' : x' ∈ K)
    (hx : dist x o ≤ R + δ) (hx' : dist x' o ≤ R + δ) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0)
    (hsup' : ∀ y ∈ K, inner ℝ (y - x') ν' ≤ 0) (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K)
    (hout : cross (x' - x) (y - x) < 0) : dist y x ≤ dist x x' ∨ dist y x' ≤ dist x x' := by
  set ℓ := dist x x' with hℓdef
  have hc : 0 < ℓ⁻¹ := inv_pos.2 hℓ
  have hds : ∀ u v : R2d, dist (ℓ⁻¹ • u) (ℓ⁻¹ • v) = ℓ⁻¹ * dist u v := by
    intro u v
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  have hcr : ∀ u v w z : R2d, cross (ℓ⁻¹ • u - ℓ⁻¹ • v) (ℓ⁻¹ • w - ℓ⁻¹ • z) = ℓ⁻¹ * (ℓ⁻¹ * cross (u - v) (w - z)) := by
    intro u v w z
    rw [← smul_sub, ← smul_sub, cross_smul_left, cross_smul_right]
  have hsupp : ∀ z μ : R2d, (∀ y ∈ K, inner ℝ (y - z) μ ≤ (0 : ℝ)) → ∀ y ∈ (fun u : R2d => ℓ⁻¹ • u) '' K, inner ℝ (y - ℓ⁻¹ • z) μ ≤ (0 : ℝ) := by
    rintro z μ hz _ ⟨y, hy, rfl⟩
    change inner ℝ (ℓ⁻¹ • y - ℓ⁻¹ • z) μ ≤ (0 : ℝ)
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hz y hy)
  have hsum : ℓ⁻¹ * R + ℓ⁻¹ * δ = ℓ⁻¹ * (R + δ) := by ring
  have key := cap_of_normals (K := (fun u : R2d => ℓ⁻¹ • u) '' K) (o := ℓ⁻¹ • o) (x := ℓ⁻¹ • x) (x' := ℓ⁻¹ • x') (ν := ν) (ν' := ν')
    (y := ℓ⁻¹ • y) (R := ℓ⁻¹ * R) (δ := ℓ⁻¹ * δ) (by positivity) (by
      have := mul_le_mul_of_nonneg_left hsm hc.le
      linarith) (by
      have := mul_le_mul_of_nonneg_left hR5 hc.le
      rw [mul_left_comm, inv_mul_cancel₀ hℓ.ne'] at this
      linarith) (by
      intro z hz
      refine ⟨ℓ • z, hin ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hz ⊢
        have h1 : z = ℓ⁻¹ • (ℓ • z) := by rw [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
        rw [h1, hds, ← mul_sub] at hz
        exact le_of_mul_le_mul_left hz hc
      · change ℓ⁻¹ • (ℓ • z) = z
        rw [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul])
    ⟨x, hxK, rfl⟩ ⟨x', hxK', rfl⟩ (by rw [hds, hsum]; exact mul_le_mul_of_nonneg_left hx hc.le)
    (by rw [hds, hsum]; exact mul_le_mul_of_nonneg_left hx' hc.le) (by rw [hds]; exact inv_mul_cancel₀ hℓ.ne') hν hν'
    (hsupp x ν hsup) (hsupp x' ν' hsup') (by rw [hcr]; positivity) ⟨y, hy, rfl⟩
    (by rw [hcr]; exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hout))
  rw [hds, hds] at key
  have hback : ∀ d : ℝ, ℓ⁻¹ * d ≤ 2 / 3 → d ≤ ℓ := by
    intro d hd
    have h1 := mul_le_mul_of_nonneg_left hd hℓ.le
    rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at h1
    linarith
  exact key.imp (hback _) (hback _)
theorem dist_le_perimeter {Q : Finset R2d} (hQ : InConvexPosition Q) (h3 : 3 ≤ Q.card) {a b : R2d} (ha : a ∈ Q) (hb : b ∈ Q) :
    dist a b ≤ ∑ p ∈ ccwSides Q, dist p.1 p.2 := by
  obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hQ h3 ha hb
  have hpos : 0 < Q.card := by omega
  have hi' : (polySucc Q)^[i % Q.card] a = b := by
    rw [← Erdos99Lean.polySucc_minimalPeriod hQ h3 ha, Function.iterate_mod_minimalPeriod_eq]
    exact hi
  have hlt := Nat.mod_lt i hpos
  set m := i % Q.card
  have h1 : dist a b ≤ ∑ j ∈ Finset.range m, dist ((polySucc Q)^[j] a) ((polySucc Q)^[j + 1] a) := by
    have := dist_le_range_sum_dist (fun j => (polySucc Q)^[j] a) m
    rwa [hi'] at this
  refine h1.trans ?_
  rw [sum_ccwSides hQ h3 (fun p => dist p.1 p.2), ← sum_walk hQ h3 ha (fun c => dist c (polySucc Q c))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hlt.le) fun _ _ _ => dist_nonneg).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => by rw [Function.iterate_succ_apply']
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem side_le_card {Q : Finset R2d} (hQ : IsCell A Q) {a b : R2d} (hs : IsSide Q a b) : dist a b ≤ Q.card := by
  have h3 := hQ.three_le
  have h3' : (3 : ℝ) ≤ Q.card := by exact_mod_cast h3
  by_cases hd : dist a b = 1
  · rw [hd]
    linarith
  · have hmem : (a, b) ∈ ccwSides Q := mem_ccwSides.2 hs
    have h0 := sum_ccwSides_sub hQ.2.1 h3
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    have h1 : b - a = -∑ p ∈ (ccwSides Q).erase (a, b), (p.2 - p.1) := eq_neg_of_add_eq_zero_left h0
    have hunit : ∀ p ∈ (ccwSides Q).erase (a, b), ‖p.2 - p.1‖ = 1 := by
      intro p hp
      obtain ⟨hne, hp'⟩ := Finset.mem_erase.1 hp
      rw [← dist_eq_norm, dist_comm]
      by_contra hp1
      have hle := IsCell.card_added_le_one h hQ
      rw [Finset.card_le_one] at hle
      exact hne (hle p (mem_addedSides.2 ⟨mem_ccwSides.1 hp', hp1⟩) (a, b) (mem_addedSides.2 ⟨hs, hd⟩))
    rw [dist_comm, dist_eq_norm, h1, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := Finset.card_erase_le (s := ccwSides Q) (a := (a, b))
    rw [card_ccwSides hQ.2.1 h3] at h4
    exact_mod_cast h4
theorem dist_corners_le {Q : Finset R2d} (hQ : IsCell A Q) {a b : R2d} (ha : a ∈ Q) (hb : b ∈ Q) : dist a b ≤ 2 * Q.card := by
  have h3 := hQ.three_le
  refine (dist_le_perimeter hQ.2.1 h3 ha hb).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : R2d × R2d => dist p.1 p.2 ≠ 1)]
  have h1 : ∑ p ∈ (ccwSides Q).filter (fun p => dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ Q.card := by
    have h2 : ∑ p ∈ (ccwSides Q).filter (fun p => dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ ((addedSides Q).card : ℝ) * Q.card := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun p hp => side_le_card h hQ (mem_ccwSides.1 (Finset.mem_filter.1 hp).1)
    have h4 : ((addedSides Q).card : ℝ) ≤ 1 := by exact_mod_cast IsCell.card_added_le_one h hQ
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) Q.card)
    linarith
  have h2 : ∑ p ∈ (ccwSides Q).filter (fun p => ¬ dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ Q.card := by
    rw [Finset.sum_congr rfl (fun p hp => not_not.1 (Finset.mem_filter.1 hp).2), Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := Finset.card_filter_le (ccwSides Q) (fun p => ¬ dist p.1 p.2 ≠ 1)
    rw [card_ccwSides hQ.2.1 h3] at h4
    exact_mod_cast h4
  linarith
end Lex
theorem exists_corner_lt_one {a u w x : R2d} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset R2d)) : Set R2d)) :
    ∃ c ∈ ({a, a + u, a + w, a + u + w} : Finset R2d), dist x c < 1 := by
  obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := convexHull_min (vertices_subset_paraClosed a u w) (convex_paraClosed a u w) hx
  by_contra hno
  push Not at hno
  have hsq : ∀ c ∈ ({a, a + u, a + w, a + u + w} : Finset R2d), 1 ≤ dist (a + s • u + t • w) c ^ 2 := by
    intro c hc
    have := pow_le_pow_left₀ zero_le_one (hno c hc) 2
    rwa [one_pow] at this
  have h1 := hsq a (by simp)
  have h2 := hsq (a + u) (by simp)
  have h3 := hsq (a + w) (by simp)
  have h4 := hsq (a + u + w) (by simp)
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← norm_sq_eq, hw, one_pow]
  rw [dist_sq_eq] at h1 h2 h3 h4
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have m1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1))
  have m2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 (sub_nonneg.2 ht1))
  have m3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.2 hs1) ht0)
  have m4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs0 ht0)
  have key : (1 : ℝ) ≤ s * (1 - s) * (u 0 ^ 2 + u 1 ^ 2) + t * (1 - t) * (w 0 ^ 2 + w 1 ^ 2) := by linarith
  rw [hu2, hw2] at key
  nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (t - 1 / 2)]
theorem isCell_of_small {A X Q : Finset R2d} (hQ : Q ∈ smallCells A X) : IsCell A Q :=
  mem_cells.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hQ)).1
namespace Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem small_of_added {Q : Finset R2d} (hQ : IsCell A Q) {a b : R2d} (hs : IsSide Q a b) (hd : dist a b ≠ 1) : Q ∈ smallCells A X := by
  refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨mem_cells.2 hQ, ?_⟩⟩
  · rintro rfl
    exact hd (h.unit hs)
  · intro h0
    have h1 := ((wt_eq_zero_iff h.lex hQ).1 h0).2
    have h2 : (a, b) ∈ addedSides Q := mem_addedSides.2 ⟨hs, hd⟩
    rw [h1] at h2
    exact Finset.notMem_empty _ h2
theorem exists_small_of_added {a b : R2d} (hs : IsEdgeT A a b) (hd : dist a b ≠ 1) : ∃ Q ∈ smallCells A X, IsSide Q a b := by
  have hc := lex_diam_core h.lex
  have hp : (a, b) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc hs.1, hc hs.2.1⟩, Or.inr hs, edgeT_asymm h.lex h.three_le hs⟩
  obtain ⟨Q, ⟨hQ, hs'⟩, -⟩ := exists_unique_cell h.lex h.three_le hp
  exact ⟨Q, h.small_of_added (mem_cells.1 hQ) hs' hd, hs'⟩
theorem free_dist {x c : R2d} (hx : x ∈ A) (hxc : x ∉ core A) (hc : c ∈ core A) : 1 ≤ dist x c :=
  lex_sep h.lex x hx c (Erdos99Lean.core_subset A hc) (by rintro rfl; exact hxc hc)
theorem free_near_small {x : R2d} (hx : x ∈ A) (hxc : x ∉ core A) (hxX : x ∉ convexHull ℝ (X : Set R2d)) :
    ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
  have hF := inConvexPosition_diamPoints h.lex
  have hF3 := three_le_diam h.lex h.three_le
  have hK := h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)
  have hinQ : ∀ Q ∈ smallCells A X, x ∈ convexHull ℝ (Q : Set R2d) → ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
    intro Q hQ hxQ
    have hc := isCell_of_small hQ
    obtain ⟨c, hcQ⟩ := Finset.card_pos.1 (by have := hc.three_le; omega : 0 < Q.card)
    refine ⟨Q, hQ, c, hcQ, ?_⟩
    exact Metric.mem_closedBall.1 (convexHull_min (fun y hy => Metric.mem_closedBall.2 (dist_corners_le h.lex hc (Finset.mem_coe.1 hy) hcQ))
      (convex_closedBall c _) hxQ)
  by_cases hxF : x ∈ convexHull ℝ (diamPoints A : Set R2d)
  · set z := Erdos99.toC x with hz
    by_cases hzd : z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A)
    · rcases hzd with hzV | hzE
      · exfalso
        rw [Finset.mem_coe, Erdos99.mem_cVerts, hz, LinearIsometryEquiv.symm_apply_apply] at hzV
        exact hxc hzV
      · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
        induction e using Sym2.ind with
        | _ α β =>
        obtain ⟨a, rfl⟩ : ∃ a, Erdos99.toC a = α := ⟨Erdos99.toC.symm α, Erdos99.toC.apply_symm_apply α⟩
        obtain ⟨b, rfl⟩ : ∃ b, Erdos99.toC b = β := ⟨Erdos99.toC.symm β, Erdos99.toC.apply_symm_apply β⟩
        rw [EstablishedExternalResults.edgeSeg_mk] at hze
        have hxs : x ∈ segment ℝ a b := by
          obtain ⟨s, t, hs, ht, hst, hst'⟩ := hze
          refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
          rw [map_add, map_smul, map_smul]
          exact hst'
        have hac := (mem_core_of_primeEdge h.lex he).1
        have hbc := (mem_core_of_primeEdge h.lex he).2
        have h1 := h.free_dist hx hxc hac
        have h2 := h.free_dist hx hxc hbc
        have h3 := dist_add_dist_of_mem_segment hxs
        rw [dist_comm a x] at h3
        have hd : dist a b ≠ 1 := by
          intro hd
          linarith
        have side : ∀ a b : R2d, IsEdgeT A a b → dist a b ≠ 1 → x ∈ segment ℝ a b → ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
          intro a b hs hd hxs
          obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
          exact hinQ Q hQ ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hsQ.1))
            (subset_convexHull ℝ _ (Finset.mem_coe.2 hsQ.2.1)) hxs)
        rcases (mk_mem_primeEdges h.lex).1 he with h4 | h4 | h4
        · exact absurd h4.2.2 hd
        · exact side a b h4 hd hxs
        · exact side b a h4 (by rw [dist_comm]; exact hd) (by rw [segment_symm]; exact hxs)
    ·
      have hzK : z ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) := by
        rw [hz, Erdos99Lean.toC_mem_convexHull_iff, hK]
        exact hxF
      have hzi : z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
        by_contra hni
        exact hzd (h.lex.isNormalForm.mem_primeDrawing_of_frontier (hull_interior_nonempty h.lex h.three_le) hzK hni)
      set f := connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ z with hf
      have hff : f ∈ primeFaces A := EstablishedExternalResults.mem_faces_iff.2 ⟨z, hzd, rfl⟩
      have hzf : z ∈ f := mem_connectedComponentIn hzd
      have hfb : Bornology.IsBounded f :=
        ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
          ((face_subset_interior h.lex hff hzf hzi).trans interior_subset)
      obtain ⟨Q, hQ, hfQ, -⟩ := exists_cell_of_face h.lex hff hfb
      have hxQ : x ∈ convexHull ℝ (Q : Set R2d) := by
        rw [hfQ, cInterior_eq] at hzf
        exact (Erdos99Lean.toC_mem_convexHull_iff Q x).1 (interior_subset hzf)
      refine hinQ Q (Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨mem_cells.2 hQ, fun h0 => ?_⟩⟩) hxQ
      · rintro rfl
        exact hxX hxQ
      · have hrh := (mem_rhombi_iff h.lex).2 ⟨mem_cells.2 hQ, h0⟩
        obtain ⟨a, u, w, hrep, hu, hw, -⟩ := Erdos99.rhombus_rep (lex_sepCore h.lex) (lex_triCore h.lex) hrh
        have hxQ' := hxQ
        rw [hrep] at hxQ'
        obtain ⟨c, hc, hdc⟩ := exists_corner_lt_one hu hw hxQ'
        rw [← hrep] at hc
        exact absurd (h.free_dist hx hxc (hQ.1 hc)) (not_le.2 hdc)
  ·
    obtain ⟨a, ha, hneg⟩ : ∃ a ∈ diamPoints A, cross (polySucc (diamPoints A) a - a) (x - a) < 0 := by
      by_contra hno
      push Not at hno
      apply hxF
      apply Erdos99Lean.mem_convexHull_of_depth_nonneg hF hF3
      intro a ha
      rw [Erdos99Lean.inner_rot_eq_det2]
      change 0 ≤ cross (Erdos99Lean.edgeDir (diamPoints A) a) (x - a)
      unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
      rw [cross_smul_left]
      have := hno a ha
      positivity
    have hs := isSide_polySucc hF hF3 ha
    set b := polySucc (diamPoints A) a with hb
    have hR := h.round.big
    have hsm := h.round.small
    have hδ := h.round.nonneg
    have hD : 0 < Metric.diam (A : Set R2d) := by rw [h.round.diam]; linarith
    obtain ⟨haA, a', ha', haa⟩ := (Erdos99Lean.mem_diamPoints A a).1 hs.1
    obtain ⟨hbA, b', hb', hbb⟩ := (Erdos99Lean.mem_diamPoints A b).1 hs.2.1
    obtain ⟨ν, hν, hsup⟩ := exists_support_partner hD ha' haa
    obtain ⟨ν', hν', hsup'⟩ := exists_support_partner hD hb' hbb
    have hXA : convexHull ℝ (X : Set R2d) ⊆ convexHull ℝ (A : Set R2d) :=
      convexHull_mono (Finset.coe_subset.2 (h.cell.1.trans (Erdos99Lean.core_subset A)))
    have hlen : 5 * dist a b ≤ R := by
      have h1 := h.nearF.side_length_le hs
      have h2 : √(δ * R) ≤ R / 100 := by
        rw [Real.sqrt_le_left (by linarith)]
        have := mul_le_mul_of_nonneg_right hsm (show 0 ≤ R by linarith)
        nlinarith
      linarith
    have ho : 0 ≤ cross (b - a) (o - a) := by
      refine cross_nonneg_of_mem_hull hs ?_
      rw [← hK]
      exact convexHull_mono (Finset.coe_subset.2 h.cell.1) (h.round.inner (Metric.mem_closedBall_self (by linarith)))
    have hcap := cap_long hδ (by linarith) (dist_pos.2 hs.2.2.1) hlen (h.round.inner.trans hXA) (subset_convexHull ℝ _ (Finset.mem_coe.2 haA))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hbA)) (h.round.outer a haA) (h.round.outer b hbA) hν hν' hsup hsup' ho
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hneg
    have hac := lex_diam_core h.lex hs.1
    have hbc := lex_diam_core h.lex hs.2.1
    by_cases hd : dist a b = 1
    ·
      exfalso
      have hcap' := cap_of_normals hδ (by linarith) (by linarith) (h.round.inner.trans hXA) (subset_convexHull ℝ _ (Finset.mem_coe.2 haA))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hbA)) (h.round.outer a haA) (h.round.outer b hbA) hd hν hν' hsup hsup' ho
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hneg
      have h1 := h.free_dist hx hxc hac
      have h2 := h.free_dist hx hxc hbc
      rcases hcap' with h3 | h3 <;> linarith
    · obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
      have h1 := side_le_card h.lex (isCell_of_small hQ) hsQ
      have h2 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
      rcases hcap with h3 | h3
      · exact ⟨Q, hQ, a, hsQ.1, by linarith⟩
      · exact ⟨Q, hQ, b, hsQ.2.1, by linarith⟩
end Ring
end E99Hoop.Close
section
open E99Hoop.SecOne
open E99Hoop
open E99Hoop.Close
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
noncomputable def E99Hoop.Close.freeOut (A X : Finset R2d) : Finset R2d :=
  A.filter (fun x => x ∉ core A ∧ x ∉ convexHull ℝ (X : Set R2d))
end
namespace E99Hoop.Close
open E99Hoop.SecOne
namespace Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
theorem card_free_le (h : Ring n A X o R δ) : ((freeOut A X).card : ℝ) ≤ 2025 * (smallW A X : ℝ) ^ 2 := by
  have hpt : ∀ Q ∈ smallCells A X, ∃ c, c ∈ Q := by
    intro Q hQ
    exact Finset.card_pos.1 (by have := (isCell_of_small hQ).three_le; omega : 0 < Q.card)
  choose! c hc using hpt
  have hsub : freeOut A X ⊆ (smallCells A X).biUnion (fun Q => A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨Q, hQ, a, ha, hda⟩ := h.free_near_small h1 h2 h3
    refine Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_filter.2 ⟨h1, ?_⟩⟩
    have h4 := dist_corners_le h.lex (isCell_of_small hQ) ha (hc Q hQ)
    have h5 := dist_triangle x a (c Q)
    linarith
  have hone : ∀ Q ∈ smallCells A X, ((A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)).card : ℝ) ≤ 81 * (Q.card : ℝ) ^ 2 := by
    intro Q hQ
    have h3 : (3 : ℝ) ≤ Q.card := by exact_mod_cast (isCell_of_small hQ).three_le
    have h1 := Erdos99Lean.card_le_of_separated_ball (X := A.filter (fun x => dist x (c Q) ≤ 4 * Q.card))
      (fun p hp q hq hpq => lex_sep h.lex p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq) (c Q) (4 * Q.card + 1 / 2) (by positivity)
      (fun p hp => (Finset.mem_filter.1 hp).2.trans_lt (by linarith))
    refine h1.trans ?_
    nlinarith
  have hk : ∑ Q ∈ smallCells A X, (Q.card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h.sum_card_small_le
  have h0 : (0 : ℝ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc ((freeOut A X).card : ℝ) ≤ ∑ Q ∈ smallCells A X, ((A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ Q ∈ smallCells A X, 81 * (Q.card : ℝ) ^ 2 := Finset.sum_le_sum hone
    _ = 81 * ∑ Q ∈ smallCells A X, (Q.card : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 81 * (∑ Q ∈ smallCells A X, (Q.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
    _ ≤ 81 * (5 * smallW A X) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hk 2) (by norm_num)
    _ = 2025 * (smallW A X : ℝ) ^ 2 := by ring
end Ring
end E99Hoop.Close
end

section -- E99Hoop.Close.RingStrips
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)
namespace E99Hoop.Close
open E99Hoop.SecOne
noncomputable def tanB (R δ : ℝ) : ℝ := 2 * √(δ * R) + (5 * δ + 1) / 2
def BStart (A X : Finset R2d) (p : R2d × R2d) : Prop := IsEdgeT A p.1 p.2 ∨ IsSide X p.2 p.1
def Bdry (A X : Finset R2d) (p : R2d × R2d) : Prop := BStart A X p ∨ BStart A X (revDart (hopEnd (core A) p))
theorem midpt_mem_segment (p : R2d × R2d) : midpt p ∈ segment ℝ p.1 p.2 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by unfold midpt; rw [smul_add]⟩
theorem sideDir_of_unit {a b : R2d} (hab : dist a b = 1) : sideDir a b = b - a := by
  unfold sideDir
  rw [← dist_eq_norm, dist_comm, hab, inv_one, one_smul]
theorem midpt_norm_sq (p : R2d × R2d) (o : R2d) (hp : dist p.1 p.2 = 1) :
    ‖midpt p - o‖ ^ 2 = (dist p.1 o ^ 2 + dist p.2 o ^ 2) / 2 - 1 / 4 := by
  have h1 := dist_sq_eq p.1 p.2
  rw [hp] at h1
  rw [norm_sq_eq, dist_sq_eq, dist_sq_eq]
  simp only [midpt, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  linear_combination (1 / 4 : ℝ) * h1
theorem abs_dist_midpt_le (p : R2d × R2d) (hp : dist p.1 p.2 = 1) : dist (midpt p) p.1 = 1 / 2 ∧ dist (midpt p) p.2 = 1 / 2 := by
  constructor
  · have h1 : midpt p - p.1 = (1 / 2 : ℝ) • (p.2 - p.1) := by unfold midpt; module
    rw [dist_eq_norm, h1, norm_smul, ← dist_eq_norm, dist_comm, hp]
    norm_num
  · have h1 : midpt p - p.2 = (1 / 2 : ℝ) • (p.1 - p.2) := by unfold midpt; module
    rw [dist_eq_norm, h1, norm_smul, ← dist_eq_norm, hp]
    norm_num
theorem steps_le {R δ σ H T : ℝ} {j : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R) (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 = δ * R) (hj0 : 0 ≤ j)
    (hj : j ≤ 5 * δ + 2) (hH0 : 0 ≤ H) (hH : H ≤ R + δ - 17 / 20 * j) (hT : |T| ≤ 2 * σ + j / 2)
    (hn : (R - δ) ^ 2 - 1 / 4 ≤ H ^ 2 + T ^ 2) : j ≤ 5 * δ + 1 := by
  have hσR : σ ≤ R / 100 := by
    apply (pow_le_pow_iff_left₀ hσ0 (by linarith) two_ne_zero).1
    rw [hσ]
    nlinarith
  have h1 : H ^ 2 ≤ (R + δ - 17 / 20 * j) ^ 2 := pow_le_pow_left₀ hH0 hH 2
  have h2 : T ^ 2 ≤ (2 * σ + j / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hT 2
  have hjR : j ≤ 51 / 1000 * R := by linarith
  have h3 : j * (17 / 10 * (R + δ) - 39 / 40 * j - 2 * σ) ≤ 8 * (δ * R) + 1 / 4 := by nlinarith
  have h4 : 163 / 100 * R ≤ 17 / 10 * (R + δ) - 39 / 40 * j - 2 * σ := by linarith
  have h5 : j * (163 / 100 * R) ≤ 8 * (δ * R) + 1 / 4 := (mul_le_mul_of_nonneg_left h4 hj0).trans h3
  by_contra hcon
  push Not at hcon
  have h6 : (5 * δ + 1) * (163 / 100 * R) < j * (163 / 100 * R) := mul_lt_mul_of_pos_right hcon (by linarith)
  nlinarith [mul_nonneg hδ (show 0 ≤ R by linarith)]
theorem sqrt_three_gt : (17 : ℝ) / 20 < √3 / 2 := by
  have : (17 : ℝ) / 10 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith
namespace Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem sqrt_facts : 0 ≤ √(δ * R) ∧ √(δ * R) ^ 2 = δ * R ∧ √(δ * R) ≤ R / 100 := by
  have h0 : 0 ≤ δ * R := mul_nonneg h.round.nonneg h.R_pos.le
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt h0, ?_⟩
  rw [Real.sqrt_le_left (by linarith [h.R_pos])]
  have := mul_le_mul_of_nonneg_right h.round.small h.R_pos.le
  nlinarith
theorem tanB_le : tanB R δ ≤ 4 / 125 * R + 1 / 2 := by
  unfold tanB
  obtain ⟨-, -, h1⟩ := h.sqrt_facts
  have h2 := h.round.small
  have h3 := h.R_pos
  linarith
theorem mids_ring {p : R2d × R2d} (hp : IsStrip (core A) p) (k : ℕ) :
    (R - δ) ^ 2 - 1 / 4 ≤ ‖mids (core A) p k - o‖ ^ 2 ∧ ‖mids (core A) p k - o‖ ≤ R + δ ∧ R - δ - 1 / 2 ≤ ‖mids (core A) p k - o‖ := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (dart_mem hp.mem k)
  have hd : dist (dart (core A) p k).1 (dart (core A) p k).2 = 1 := by
    rw [dist_comm, dist_eq_norm, dart_sub]
    exact hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex)
  have hR0 : 0 ≤ R - δ := by linarith [h.round.small, h.round.nonneg, h.R_pos]
  refine ⟨?_, ?_, ?_⟩
  · unfold mids
    rw [midpt_norm_sq _ o hd]
    have h3 := pow_le_pow_left₀ hR0 (h.le_dist h1) 2
    have h4 := pow_le_pow_left₀ hR0 (h.le_dist h2) 2
    linarith
  · rw [← dist_eq_norm]
    exact (convex_closedBall o (R + δ)).segment_subset (Metric.mem_closedBall.2 (h.dist_le h1)) (Metric.mem_closedBall.2 (h.dist_le h2))
      (midpt_mem_segment _)
  · have h3 := dist_triangle_left (dart (core A) p k).1 o (mids (core A) p k)
    have h4 : dist (mids (core A) p k) (dart (core A) p k).1 = 1 / 2 := (abs_dist_midpt_le _ hd).1
    have h5 := h.le_dist h1
    rw [h4, dist_eq_norm (mids (core A) p k) o] at h3
    linarith
theorem step_facts (p : R2d × R2d) (hp : IsStrip (core A) p) {k : ℕ} (hk : k < hopLen (core A) p) :
    |inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1) - inner ℝ (mids (core A) p k - o) (p.2 - p.1)| < 1 / 2 ∧
    17 / 20 < cross (p.2 - p.1) (mids (core A) p (k + 1) - o) - cross (p.2 - p.1) (mids (core A) p k - o) ∧
    cross (p.2 - p.1) (mids (core A) p (k + 1) - o) - cross (p.2 - p.1) (mids (core A) p k - o) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := mids_step (lex_sepCore h.lex) (lex_triCore h.lex) hk
  have e1 : mids (core A) p (k + 1) - o = (mids (core A) p (k + 1) - mids (core A) p k) + (mids (core A) p k - o) := by abel
  have h4 := abs_cross_le (p.2 - p.1) (mids (core A) p (k + 1) - mids (core A) p k)
  rw [h1, hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, inner_add_left, add_sub_cancel_right, real_inner_comm]
    exact h2
  · rw [e1, cross_add_right, add_sub_cancel_right]
    exact sqrt_three_gt.trans h3
  · rw [e1, cross_add_right, add_sub_cancel_right]
    exact (abs_le.1 h4).2
theorem rim_strip {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : IsEdgeT A p.1 p.2) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    (k : ℝ) ≤ 5 * δ + 1 ∧ cross (p.2 - p.1) (mids (core A) p k - o) ≤ -(R - δ - k) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
  obtain ⟨hσ0, hσ, hσR⟩ := h.sqrt_facts
  have hδ := h.round.nonneg
  have hsm := h.round.small
  have hR := h.round.big
  have hunit : dist p.1 p.2 = 1 := by
    obtain ⟨q, hq⟩ := hp.2
    exact hq.2.1
  have hsd := sideDir_of_unit hunit
  have h0 : R - δ ≤ -cross (p.2 - p.1) (mids (core A) p 0 - o) := by
    have h1 := h.nearF.le_inner_normal hs (midpt_mem_segment p)
    rw [hsd, inner_neg_J, cross_swap] at h1
    exact h1
  have hT0 : |inner ℝ (mids (core A) p 0 - o) (p.2 - p.1)| ≤ 2 * √(δ * R) := by
    have h1 := h.nearF.abs_inner_dir_le hs (midpt_mem_segment p)
    rwa [hsd] at h1
  have key : ∀ k : ℕ, k ≤ hopLen (core A) p → (k : ℝ) ≤ 5 * δ + 1 ∧
      cross (p.2 - p.1) (mids (core A) p k - o) ≤ -(R - δ - k) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 ∧
      -(R + δ - 17 / 20 * k) ≤ cross (p.2 - p.1) (mids (core A) p k - o) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := (h.mids_ring hp 0).2.1
      have h2 := abs_cross_le (p.2 - p.1) (mids (core A) p 0 - o)
      rw [hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h2
      refine ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, ?_⟩
      push_cast
      linarith [(abs_le.1 h2).1]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨s1, s2, s3⟩ := h.step_facts p hp (show k < hopLen (core A) p by omega)
      have s1' := abs_lt.1 s1
      have i3' := abs_le.1 i3
      have hT : |inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + ((k : ℝ) + 1) / 2 := by
        rw [abs_le]
        constructor <;> linarith [s1'.1, s1'.2, i3'.1, i3'.2]
      have hC1 : cross (p.2 - p.1) (mids (core A) p (k + 1) - o) ≤ -(R - δ - (k + 1)) := by linarith
      have hC2 : -(R + δ - 17 / 20 * (k + 1)) ≤ cross (p.2 - p.1) (mids (core A) p (k + 1) - o) := by linarith
      have hsplit : ‖mids (core A) p (k + 1) - o‖ ^ 2 = (-cross (p.2 - p.1) (mids (core A) p (k + 1) - o)) ^ 2 +
          (inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1)) ^ 2 := by
        have h1 := norm_sq_split (mids (core A) p (k + 1) - o) (hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex))
        rwa [inner_neg_J, cross_swap] at h1
      have hring := (h.mids_ring hp (k + 1)).1
      rw [hsplit] at hring
      have h2 := steps_le (j := (k : ℝ) + 1) hδ hsm hR hσ0 hσ (by positivity) (by linarith) (by linarith) (by linarith) hT hring
      push_cast
      exact ⟨h2, hC1, hT, hC2⟩
  obtain ⟨k1, k2, k3, -⟩ := key k hk
  exact ⟨k1, k2, k3⟩
theorem cell_strip {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : IsSide X p.2 p.1) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    (k : ℝ) ≤ 3 * δ ∧ R - δ + 17 / 20 * k ≤ cross (p.2 - p.1) (mids (core A) p k - o) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
  have hsd := sideDir_of_unit (h.unit hs)
  have hmem : mids (core A) p 0 ∈ segment ℝ p.2 p.1 := by
    rw [segment_symm]
    exact midpt_mem_segment p
  have h0 : R - δ ≤ cross (p.2 - p.1) (mids (core A) p 0 - o) := by
    have h1 := h.nearX.le_inner_normal hs hmem
    have h2 : inner ℝ (mids (core A) p 0 - o) (-J (p.1 - p.2)) = cross (p.2 - p.1) (mids (core A) p 0 - o) := by
      rw [inner_neg_J]
      simp only [cross, PiLp.sub_apply]
      ring
    rwa [hsd, h2] at h1
  have hT0 : |inner ℝ (mids (core A) p 0 - o) (p.2 - p.1)| ≤ 2 * √(δ * R) := by
    have h1 := h.nearX.abs_inner_dir_le hs hmem
    rwa [hsd, ← neg_sub p.2 p.1, inner_neg_right, abs_neg] at h1
  have key : ∀ k : ℕ, k ≤ hopLen (core A) p → R - δ + 17 / 20 * k ≤ cross (p.2 - p.1) (mids (core A) p k - o) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨s1, s2, -⟩ := h.step_facts p hp (show k < hopLen (core A) p by omega)
      have s1' := abs_lt.1 s1
      have i2' := abs_le.1 i2
      refine ⟨by push_cast; linarith, ?_⟩
      push_cast
      rw [abs_le]
      constructor <;> linarith [s1'.1, s1'.2, i2'.1, i2'.2]
  obtain ⟨k1, k2⟩ := key k hk
  refine ⟨?_, k1, k2⟩
  have h2 := abs_cross_le (p.2 - p.1) (mids (core A) p k - o)
  rw [hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h2
  linarith [(abs_le.1 h2).2, (h.mids_ring hp k).2.1, h.round.nonneg]
theorem rim_end {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : IsEdgeT A p.1 p.2) :
    ¬ IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 := by
  intro he
  obtain ⟨h1, h2, -⟩ := h.rim_strip hp hs le_rfl
  obtain ⟨-, h3, -⟩ := h.rim_strip hp.rev he (k := 0) (Nat.zero_le _)
  have e1 : mids (core A) (revDart (hopEnd (core A) p)) 0 = mids (core A) p (hopLen (core A) p) := by
    rw [hp.mids_rev (lex_sepCore h.lex) (lex_triCore h.lex) (Nat.zero_le _), Nat.sub_zero]
  have e2 : (revDart (hopEnd (core A) p)).2 - (revDart (hopEnd (core A) p)).1 = -(p.2 - p.1) := by
    rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := core A) p, neg_sub]
  have e3 : ∀ v w : R2d, cross (-v) w = -cross v w := by
    intro v w
    simp only [cross, PiLp.neg_apply]
    ring
  rw [e1, e2, e3] at h3
  push_cast at h3
  linarith [h.round.small, h.round.big, h.round.nonneg]
theorem cell_end {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : IsSide X p.2 p.1) :
    ¬ IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 := by
  intro he
  obtain ⟨-, h2, -⟩ := h.cell_strip hp hs le_rfl
  obtain ⟨-, h3, -⟩ := h.cell_strip hp.rev he (k := 0) (Nat.zero_le _)
  have e1 : mids (core A) (revDart (hopEnd (core A) p)) 0 = mids (core A) p (hopLen (core A) p) := by
    rw [hp.mids_rev (lex_sepCore h.lex) (lex_triCore h.lex) (Nat.zero_le _), Nat.sub_zero]
  have e2 : (revDart (hopEnd (core A) p)).2 - (revDart (hopEnd (core A) p)).1 = -(p.2 - p.1) := by
    rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := core A) p, neg_sub]
  have e3 : ∀ v w : R2d, cross (-v) w = -cross v w := by
    intro v w
    simp only [cross, PiLp.neg_apply]
    ring
  rw [e1, e2, e3] at h3
  push_cast at h3
  have h4 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
  linarith [h.round.small, h.round.big, h.round.nonneg]
theorem bstart_tan {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : BStart A X p) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ tanB R δ ∧ (k : ℝ) ≤ 5 * δ + 1 := by
  unfold tanB
  rcases hs with hs | hs
  · obtain ⟨h1, -, h3⟩ := h.rim_strip hp hs hk
    exact ⟨by linarith, h1⟩
  · obtain ⟨h1, -, h3⟩ := h.cell_strip hp hs hk
    have := h.round.nonneg
    exact ⟨by linarith, by linarith⟩
theorem tan_le {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : Bdry A X p) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ tanB R δ := by
  rcases hs with hs | hs
  · exact (h.bstart_tan hp hs hk).1
  · have hS := lex_sepCore h.lex
    have ht := lex_triCore h.lex
    have h1 := (h.bstart_tan hp.rev hs (k := hopLen (core A) p - k) (by rw [hp.hopLen_rev hS ht]; omega)).1
    rw [hp.mids_rev hS ht (by omega), show hopLen (core A) p - (hopLen (core A) p - k) = k by omega, revDart_fst, revDart_snd,
      ← neg_sub (hopEnd (core A) p).2 (hopEnd (core A) p).1, hopEnd_sub, inner_neg_right, abs_neg] at h1
    exact h1
theorem hopLen_le {p : R2d × R2d} (hp : IsStrip (core A) p) (hs : Bdry A X p) : (hopLen (core A) p : ℝ) ≤ 5 * δ + 1 := by
  rcases hs with hs | hs
  · exact (h.bstart_tan hp hs le_rfl).2
  · have h1 := (h.bstart_tan hp.rev hs le_rfl).2
    rwa [hp.hopLen_rev (lex_sepCore h.lex) (lex_triCore h.lex)] at h1
end Ring
theorem not_both_tangential {x y d₁ d₂ : R2d} {τ r : ℝ} (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hτ : 0 ≤ τ) (hr : 0 < r) (hx : r ≤ ‖x‖)
    (hxy : ‖x - y‖ ≤ 2) (h1 : |inner ℝ x d₁| ≤ τ) (h2 : |inner ℝ y d₂| ≤ τ) (hb : 3 * (τ + 2) ≤ r) : 1 / 2 ≤ |inner ℝ d₁ d₂| := by
  have h2' : |inner ℝ x d₂| ≤ τ + 2 := by
    have e : inner ℝ x d₂ = inner ℝ (x - y) d₂ + inner ℝ y d₂ := by rw [← inner_add_left, sub_add_cancel]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_real_inner_le_norm (x - y) d₂
    rw [hd₂, mul_one] at h3
    linarith
  have h1' : |inner ℝ x d₁| ≤ τ + 2 := by linarith
  have a1 : (inner ℝ x d₁) ^ 2 ≤ (τ + 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
  have a2 : (inner ℝ x d₂) ^ 2 ≤ (τ + 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
  have b1 := norm_sq_split x hd₁
  have b2 := norm_sq_split x hd₂
  have key : ‖x‖ ^ 2 * inner ℝ d₁ d₂ = inner ℝ x d₁ * inner ℝ x d₂ + inner ℝ x (-J d₁) * inner ℝ x (-J d₂) := by
    rw [norm_sq_eq, inner_neg_J, inner_neg_J, inner_eq d₁ d₂, inner_eq x d₁, inner_eq x d₂, cross, cross]
    ring
  set s₁ := inner ℝ x d₁
  set s₂ := inner ℝ x d₂
  set c₁ := inner ℝ x (-J d₁)
  set c₂ := inner ℝ x (-J d₂)
  set N := ‖x‖ ^ 2
  have hN : 9 * (τ + 2) ^ 2 ≤ N := by
    have h3 := pow_le_pow_left₀ (by linarith) (hb.trans hx) 2
    calc 9 * (τ + 2) ^ 2 = (3 * (τ + 2)) ^ 2 := by ring
      _ ≤ N := h3
  have hN0 : 0 < N := pow_pos (hr.trans_le hx) 2
  have hm := sq_nonneg (τ + 2)
  have c1 : 8 / 9 * N ≤ c₁ ^ 2 := by linarith
  have c2 : 8 / 9 * N ≤ c₂ ^ 2 := by linarith
  have c3 : (8 / 9 * N) ^ 2 ≤ (|c₁| * |c₂|) ^ 2 := by
    rw [mul_pow |c₁|, sq_abs, sq_abs, sq]
    exact mul_le_mul c1 c2 (by positivity) (sq_nonneg _)
  have c4 : 8 / 9 * N ≤ |c₁ * c₂| := by
    rw [abs_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 c3
  have c5 : |s₁ * s₂| ≤ 1 / 9 * N := by
    rw [abs_mul]
    have := mul_le_mul h1' h2' (abs_nonneg _) (by linarith)
    nlinarith
  have c6 : 7 / 9 * N ≤ |N * inner ℝ d₁ d₂| := by
    rw [key]
    have h3 := abs_sub_abs_le_abs_sub (c₁ * c₂) (-(s₁ * s₂))
    rw [abs_neg, sub_neg_eq_add, add_comm (c₁ * c₂)] at h3
    linarith
  rw [abs_mul, abs_of_pos hN0] at c6
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hN0]
end E99Hoop.Close
end

section -- E99Hoop.LargeCell.Seq
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
def U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
structure LexSeq where
  n : ℕ → ℕ
  A : ℕ → Finset R2d
  lex : ∀ k, IsLexMinimalOptimum (n k) (A k)
  three : ∀ k, 3 ≤ n k
  tend : Tendsto n atTop atTop
variable (S : LexSeq)
namespace LexSeq
def D (k : ℕ) : ℝ := Metric.diam (S.A k : Set R2d)
def R (k : ℕ) : ℝ := S.D k / 2
def o (k : ℕ) : R2d := hullCentre (S.A k)
def pl (k : ℕ) (p : R2d × R2d) : R2d := place (S.o k) (S.R k) p
def fin (k : ℕ) (p : R2d × R2d) : R2d × R2d := hopEnd (core (S.A k)) p
def rv (k : ℕ) (p : R2d × R2d) : R2d × R2d := revDart (S.fin k p)
def len (k : ℕ) (p : R2d × R2d) : ℕ := hopLen (core (S.A k)) p
def st (k : ℕ) : Finset (R2d × R2d) := strips (S.A k)
def exS (k : ℕ) : Finset ((_ : Finset R2d) × (R2d × R2d)) := (excCells (S.A k)).sigma (fun X => ccwSides X)
def Negl (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ k in U, f k ≤ ε * S.R k
def Negl2 (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ k in U, f k ≤ ε * S.R k ^ 2
def fam (k : ℕ) (ω : ℝ) : Finset (R2d × R2d) := (S.st k).filter (fun p => ‖edir p - e ω‖ ≤ 1 / 20)
end LexSeq
def ind (J : Set R2d) (y : R2d) : ℝ := if y ∈ J then 1 else 0
namespace LexSeq
def net (k : ℕ) (ω : ℝ) (J : Set R2d) : ℝ := ∑ p ∈ S.fam k ω, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p)))
end LexSeq
def cone (a b : ℝ) : Set R2d := {y | 0 ≤ cross (e a) y ∧ 0 < cross y (e b)}
def ShortSides : Prop := ∀ c > 0, ∀ᶠ k in U, ∀ p ∈ edgesT (S.A k), dist p.1 p.2 ≤ c * S.R k
def SmallCells : Prop := ∀ c > 0, ∀ᶠ k in U, ∀ X ∈ excCells (S.A k), (X.card : ℝ) ≤ c * S.R k
def IsPhase (ω : ℝ) : Prop := ∀ θ > 0, ∀ c > 0, S.Negl (fun k =>
  (((S.st k).filter (fun p => c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖)).card : ℝ))
def EqOne (ω a b : ℝ) : Prop := Tendsto (fun k => (S.R k)⁻¹ • (S.net k ω (cone a b) • e ω +
  S.net k (ω + 2 * Real.pi / 3) (cone a b) • e (ω + 2 * Real.pi / 3) +
  S.net k (ω - 2 * Real.pi / 3) (cone a b) • e (ω - 2 * Real.pi / 3))) U (nhds (e b - e a))
def EqTwo (ω a b s₀ s₁ s₂ : ℝ) : Prop := Tendsto (fun k => (S.R k)⁻¹ * (s₀ * S.net k ω (cone a b) +
  s₁ * S.net k (ω + 2 * Real.pi / 3) (cone a b) + s₂ * S.net k (ω - 2 * Real.pi / 3) (cone a b))) U (nhds 0)
def prof (x : ℝ) : ℝ := if x ≤ -(1 / 2) then 2 / √3 * (1 + x) else 2 * √(1 - x ^ 2) - 2 / √3
def lowL (ω x : ℝ) : Set R2d := {y | inner ℝ (e ω) y < 0 ∧ cross (e ω) y ≤ x}
def lowR (ω x : ℝ) : Set R2d := {y | 0 ≤ inner ℝ (e ω) y ∧ cross (e ω) y ≤ x}
def HasProfile (ω : ℝ) : Prop := ∀ x, -1 < x → x ≤ 0 →
  Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (lowL ω x)) U (nhds (prof x)) ∧
  Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (lowR ω x)) U (nhds (prof x))
def Spans (ω : ℝ) : Prop := ∀ η > 0, ∀ᶠ k in U, ∃ p ∈ S.fam k ω,
  cross (e ω) (S.pl k p) ≤ -1 + η ∧ 1 - η ≤ cross (e ω) (S.pl k (S.fin k p))
end
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.CountAbove
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem frame_eq (z₀ : R2d) (φ : ℝ) (z : R2d) : Erdos99Lean.frame z₀ (e φ) z = (lvl z₀ φ z, pos z₀ φ z) := by
  have h : Erdos99.rot (e φ) = e (φ + π / 2) := by
    apply ext2 <;> simp [Erdos99.rot, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [Erdos99Lean.frame, h, lvl, pos, real_inner_comm, real_inner_comm (z - z₀) (e φ)]
theorem rect_area (z₀ : R2d) (φ : ℝ) {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') :
    volume {z | (a ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ b) ∧ a' ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ b'} = ENNReal.ofReal ((b' - a') * (b - a)) := by
  rw [← Erdos99Lean.volume_frame_rect (norm_e φ) z₀ h' h]
  congr 1
  ext z
  rw [Set.mem_preimage, frame_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact and_comm
theorem lvl_le_of_mem_hull {z₀ : R2d} {φ b : ℝ} {T : Finset R2d} (h : ∀ t ∈ T, lvl z₀ φ t ≤ b) {z : R2d} (hz : z ∈ hull T) : lvl z₀ φ z ≤ b := by
  have hl : IsLinearMap ℝ fun z : R2d => (inner ℝ z (e (φ + π / 2)) : ℝ) :=
    ⟨fun x y => inner_add_left x y _, fun c x => real_inner_smul_left x _ c⟩
  have hc := convex_halfSpace_le hl (b + inner ℝ z₀ (e (φ + π / 2)))
  have h1 : hull T ⊆ {z : R2d | (inner ℝ z (e (φ + π / 2)) : ℝ) ≤ b + inner ℝ z₀ (e (φ + π / 2))} := by
    refine convexHull_min (fun t ht => ?_) hc
    have := h t (Finset.mem_coe.1 ht)
    rw [lvl, inner_sub_left] at this
    change (inner ℝ t (e (φ + π / 2)) : ℝ) ≤ _
    linarith
  have h2 : (inner ℝ z (e (φ + π / 2)) : ℝ) ≤ _ := h1 hz
  rw [lvl, inner_sub_left]
  linarith
namespace Cut
variable {Q : Cut} {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)}
theorem ends_area {a b : ℝ} (hab : a ≤ b) :
    volume {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b} ≤ ENNReal.ofReal (4 * (b - a)) := by
  have hsub : {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b} ⊆
      {z | (Q.ℓ / 2 - 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ a ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ b} ∪
      {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2 - 2)) ∧ a ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ b} := by
    rintro z ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rcases le_abs.1 h1 with h | h
    · exact Or.inl ⟨⟨h, h6⟩, h3, h4⟩
    · exact Or.inr ⟨⟨h5, by linarith⟩, h3, h4⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [rect_area _ _ (by linarith) hab, rect_area _ _ (by linarith) hab,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem ends_card {S : Finset R2d} (hS : Sep (S : Set R2d)) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ S, Q.ℓ / 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 + 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b) : (S.card : ℝ) ≤ 14 * (2 * (b - a) + 3) := by
  classical
  have h1 : ((S.filter fun z => Q.ℓ / 2 ≤ Q.ps z).card : ℝ) ≤ (4 * 1 + 3) * (4 * ((b - a) / 2) + 3) := by
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := Q.ℓ / 2 + 1) (l₀ := (a + b) / 2) zero_le_one
      (by linarith) fun z hz => ?_
    obtain ⟨hz, h0⟩ := Finset.mem_filter.1 hz
    obtain ⟨-, h2, h3, h4⟩ := h z hz
    have h5 := (abs_le.1 h2).2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h2 : ((S.filter fun z => ¬ Q.ℓ / 2 ≤ Q.ps z).card : ℝ) ≤ (4 * 1 + 3) * (4 * ((b - a) / 2) + 3) := by
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := -(Q.ℓ / 2 + 1)) (l₀ := (a + b) / 2) zero_le_one
      (by linarith) fun z hz => ?_
    obtain ⟨hz, h0⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, h4⟩ := h z hz
    have h5 := (abs_le.1 h2).1
    have h6 := (le_abs.1 h1).resolve_left h0
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h3 : ((S.filter fun z => Q.ℓ / 2 ≤ Q.ps z).card : ℝ) + ((S.filter fun z => ¬ Q.ℓ / 2 ≤ Q.ps z).card : ℝ) = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) fun z => Q.ℓ / 2 ≤ Q.ps z
  linarith
theorem lv_sub_le (z w : R2d) : Q.lv z - Q.lv w ≤ dist z w := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z w)).2
theorem abs_ps_le (z w : R2d) : |Q.ps z| ≤ |Q.ps w| + dist z w := by
  have h1 := abs_pos_sub_le Q.z₀ Q.φ z w
  have h2 := abs_sub_abs_le_abs_sub (pos Q.z₀ Q.φ z) (pos Q.z₀ Q.φ w)
  change |pos Q.z₀ Q.φ z| ≤ |pos Q.z₀ Q.φ w| + _
  linarith
theorem far_end {T : Finset R2d} (hA : AdmissibleF T) (h3 : T.card = 3) (hc : centroid T ∉ Q.column) {z : R2d} (hz : z ∈ hull T)
    (hz2 : |Q.ps z| ≤ Q.ℓ / 2) : Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ ∀ t ∈ T, Q.ℓ / 2 - 4 ≤ |Q.ps t| ∧ |Q.ps t| ≤ Q.ℓ / 2 + 4 := by
  have h1 : Q.ℓ / 2 < |Q.ps (centroid T)| := not_le.1 hc
  have h2 := abs_ps_le (Q := Q) (centroid T) z
  have h4 := hA.dist_le_two_of_mem (centroid_mem h3) hz
  refine ⟨by linarith, fun t ht => ?_⟩
  have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
  have h5 := abs_ps_le (Q := Q) z t
  have h6 := abs_ps_le (Q := Q) t z
  have h7 := hA.dist_le_two_of_mem hz ht'
  have h8 := hA.dist_le_two_of_mem ht' hz
  exact ⟨by linarith, by linarith⟩
theorem ps_corner {T : Finset R2d} (hA : AdmissibleF T) (h3 : T.card = 3) (hc : centroid T ∈ Q.column) {v : R2d} (hv : v ∈ T) :
    |Q.ps v| ≤ Q.ℓ / 2 + 2 := by
  have h1 : |Q.ps (centroid T)| ≤ Q.ℓ / 2 := hc
  have h2 := abs_ps_le (Q := Q) v (centroid T)
  have h4 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) (centroid_mem h3)
  linarith
theorem volume_strip_ne_top (a b : ℝ) : volume {z ∈ Q.column | a ≤ Q.lv z ∧ Q.lv z ≤ b} ≠ ⊤ := by
  have hsub : {z ∈ Q.column | a ≤ Q.lv z ∧ Q.lv z ≤ b} ⊆ {z | (-|Q.ℓ / 2| ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ |Q.ℓ / 2|) ∧
      min a b ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ max a b} := by
    rintro z ⟨h1, h2, h3⟩
    have h4 := abs_le.1 (le_trans (show |Q.ps z| ≤ Q.ℓ / 2 from h1) (le_abs_self _))
    exact ⟨h4, (min_le_left _ _).trans h2, h3.trans (le_max_right _ _)⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [rect_area _ _ (by linarith [abs_nonneg (Q.ℓ / 2)]) (min_le_max)]
  exact ENNReal.ofReal_ne_top
theorem upSet_subset (h : IsDelaunay Y 𝒯) : Q.upSet 𝒯 ⊆ hull Y := by
  refine Set.iUnion₂_subset fun T hT => ?_
  exact convexHull_mono (by exact_mod_cast (h.triple T (up_subset hT)).1)
end Cut
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} {d : R2d}
theorem not_frontier (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {v : R2d} (h1 : v ∈ ent Y 𝒮 d) (h2 : v ∈ ent Y 𝒮 (-d)) : v ∉ frontier (hull Y) := by
  obtain ⟨-, S, hS, hSv⟩ := mem_ent.1 h1
  obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 h2
  obtain ⟨s, hs, k1⟩ := hSv.exists_interior
  obtain ⟨t, ht, k2⟩ := hTv.exists_interior
  have hsub : ∀ R ∈ 𝒮, interior (convexHull ℝ (R : Set R2d)) ⊆ interior (hull Y) := fun R hR =>
    interior_mono (convexHull_mono (by exact_mod_cast (h.triple R (h𝒮 hR)).1))
  have m1 := hsub S hS (k1 s hs le_rfl)
  have m2 := hsub T hT (k2 t ht le_rfl)
  have hc : Convex ℝ (interior (hull Y)) := (convex_convexHull ℝ _).interior
  have h3 : v = (t / (s + t)) • (v + s • d) + (s / (s + t)) • (v + t • -d) := by
    have h4 : t / (s + t) + s / (s + t) = 1 := by field_simp; ring
    have h5 : t / (s + t) * s = s / (s + t) * t := by ring
    calc v = (t / (s + t) + s / (s + t)) • v + (t / (s + t) * s - s / (s + t) * t) • d := by rw [h4, h5]; module
      _ = _ := by module
  have h6 : v ∈ interior (hull Y) := by
    rw [h3]
    exact hc m1 m2 (by positivity) (by positivity) (by field_simp; ring)
  exact fun h7 => h7.2 h6
open Classical in
theorem ent_card_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (P : R2d → Prop) {V W F : Finset R2d}
    (hcov : ∀ T ∈ 𝒮, ∀ v ∈ T, P v → v ∈ V ∨ v ∈ W) (hF : F ⊆ V) (hF2 : ∀ v ∈ F, v ∈ frontier (hull Y)) :
    (((ent Y 𝒮 d).filter P).card + ((ent Y 𝒮 (-d)).filter P).card + F.card : ℝ) ≤ 2 * V.card + 2 * W.card := by
  set A := (ent Y 𝒮 d).filter P with hA
  set B := (ent Y 𝒮 (-d)).filter P with hB
  have hin : ∀ (d' : R2d), ∀ v ∈ (ent Y 𝒮 d').filter P, v ∈ V ∪ W := by
    intro d' v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 h1
    exact Finset.mem_union.2 (hcov T hT v hTv.mem h2)
  have h1 : (A ∪ B).card ≤ V.card + W.card :=
    (Finset.card_le_card (Finset.union_subset (hin d) (hin (-d)))).trans (Finset.card_union_le _ _)
  have h2 : (A ∩ B).card ≤ (V \ F).card + W.card := by
    refine (Finset.card_le_card (t := (V \ F) ∪ W) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.1 hv
    rcases Finset.mem_union.1 (hin d v hvA) with h3 | h3
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h3, fun h4 => ?_⟩)
      exact h.not_frontier h𝒮 (Finset.mem_filter.1 hvA).1 (Finset.mem_filter.1 hvB).1 (hF2 v h4)
    · exact Finset.mem_union_right _ h3
  have h3 := Finset.card_union_add_card_inter A B
  have h4 := Finset.card_sdiff_add_card_eq_card hF
  have h5 : A.card + B.card + F.card ≤ 2 * V.card + 2 * W.card := by omega
  exact_mod_cast h5
open Classical in
theorem sum_exF_eq (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) (P : R2d → Prop) :
    ∑ T ∈ 𝒮, exF T = (volume (⋃ T ∈ 𝒮, hull T)).toReal - √3 / 4 * (((ent Y 𝒮 d).filter P).card + ((ent Y 𝒮 (-d)).filter P).card : ℝ)
      - √3 / 4 * (((ent Y 𝒮 d).filter fun v => ¬ P v).card + ((ent Y 𝒮 (-d)).filter fun v => ¬ P v).card : ℝ) := by
  have h1 : (𝒮.card : ℝ) = (ent Y 𝒮 d).card + (ent Y 𝒮 (-d)).card := by exact_mod_cast h.card_eq_sum h𝒮 hd
  have h2 : ∀ d' : R2d, (((ent Y 𝒮 d').filter P).card : ℝ) + ((ent Y 𝒮 d').filter fun v => ¬ P v).card = (ent Y 𝒮 d').card := by
    intro d'
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := ent Y 𝒮 d') P
  simp only [exF]
  rw [Finset.sum_sub_distrib, h.sum_triVol_sub h𝒮, Finset.sum_const, nsmul_eq_mul, h1, ← h2 d, ← h2 (-d)]
  ring
end IsDelaunay
open Classical in
theorem IsCut.count_above : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (Q : Cut) (E H : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    1 ≤ Q.ℓ → 0 ≤ Q.σ → Q.σ ≤ 1 / 100 → 0 ≤ H → IsCut Y 𝒯 Q E →
    (∀ T ∈ 𝒯, (hull T ∩ {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z}).Nonempty → AdmissibleF T) →
    (∀ y ∈ Y, Q.ℓ / 2 - 4 ≤ |Q.ps y| → |Q.ps y| ≤ Q.ℓ / 2 + 4 → Q.lv y ≤ Q.c + H) →
    ∀ d : R2d, Q.Skew d → GenDir Y d →
      (volume ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d)).toReal
        - √3 / 2 * ({p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} : Finset R2d).card
        + √3 / 4 * ({p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} : Finset R2d).card
      ≤ ∑ T ∈ Q.up 𝒯, exF T + C * (E + H + 1) := by
  refine ⟨100, by norm_num, ?_⟩
  intro Y 𝒯 Q E H hs hD hℓ hσ0 hσ hH hQ hadm hends d hsk hgen
  set V : Finset R2d := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} with hV
  set F : Finset R2d := {p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} with hF
  set W : Finset R2d := {p ∈ Y | Q.ℓ / 2 ≤ |Q.ps p| ∧ |Q.ps p| ≤ Q.ℓ / 2 + 2 ∧ Q.Above p} with hW
  set U := Q.upSet 𝒯 with hU
  set L := Q.lowD d with hL
  have hE : 0 ≤ E := ENNReal.toReal_nonneg.trans hQ.below
  have hLm : MeasurableSet L := Cut.measurableSet_lowD d
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono (Cut.upSet_subset hD))
  have hWc : (W.card : ℝ) ≤ 14 * (2 * (Q.c + H - (Q.c - 1 / 100)) + 3) := by
    refine Cut.ends_card (Q := Q) (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (by linarith) fun z hz => ?_
    obtain ⟨hzY, h1, h2, h3⟩ := Finset.mem_filter.1 hz
    exact ⟨h1, h2, (h3.lv_gt hσ).le, hends z hzY (by linarith) (by linarith)⟩
  have hcount := hD.ent_card_le (d := d) Cut.up_subset (𝒮 := Q.up 𝒯) Q.Above (V := V) (W := W) (F := F) (fun T hT v hv hva => by
      obtain ⟨hT1, hA, hc, -⟩ := Cut.mem_up.1 hT
      have hvY := (hD.triple T hT1).1 hv
      rcases le_total |Q.ps v| (Q.ℓ / 2) with h1 | h1
      · exact Or.inl (Finset.mem_filter.2 ⟨hvY, h1, hva⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hvY, h1, Cut.ps_corner hA (hD.triple T hT1).2.1 hc hv, hva⟩))
    (fun v hv => by
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨h1, h2⟩)
    (fun v hv => (Finset.mem_filter.1 hv).2.2)
  have hsum := hD.sum_exF_eq (𝒮 := Q.up 𝒯) Cut.up_subset hgen Q.Above
  have hent := hQ.entries d hsk hgen
  set N : Set R2d := {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c ≤ Q.lv z ∧ Q.lv z ≤ Q.c + H} with hN
  set S : Set R2d := {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (U ∪ Q.lowTri) with hS
  have hNv : volume N ≤ ENNReal.ofReal (4 * (Q.c + H - Q.c)) := Cut.ends_area (by linarith)
  have hNfin : volume N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNv
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hsub : {z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ L ⊆ (U \ L) ∪ (S ∪ N) := by
    rintro z ⟨⟨hzY, h1, h2⟩, hzL⟩
    by_cases hzU : z ∈ U
    · exact Or.inl ⟨hzU, hzL⟩
    rcases le_or_gt (Q.lv z) (Q.c + 5) with h3 | h3
    · refine Or.inr (Or.inl ⟨⟨h1, h2, h3⟩, ?_⟩)
      rintro (h4 | h4)
      · exact hzU h4
      · exact hzL (Cut.lowTri_subset_lowD hsk h4)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨T, hT, hzT⟩ := hD.exists_mem hzY
      have hA := hadm T hT ⟨z, hzT, h1, h2⟩
      have h3T := (hD.triple T hT).2.1
      have hlev : ∀ t ∈ T, Q.c + 3 < Q.lv t := by
        intro t ht
        have h4 := Cut.lv_sub_le (Q := Q) z t
        have h5 := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
        linarith
      have hc : centroid T ∉ Q.column := by
        intro hc
        obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
        exact hzU (Set.mem_biUnion (Cut.mem_up.2 ⟨hT, hA, hc, t, ht, Or.inl (hlev t ht)⟩) hzT)
      obtain ⟨h4, h5⟩ := Cut.far_end hA h3T hc hzT h1
      exact ⟨h4, h1, by linarith, lvl_le_of_mem_hull (fun t ht => hends t ((hD.triple T hT).1 ht) (h5 t ht).1 (h5 t ht).2) hzT⟩
  have ha1 : volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ L) ≤ volume.real (U \ L) + (volume.real S + volume.real N) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _))
    exact measure_union_ne_top (ne_top_of_le_ne_top hUfin (measure_mono Set.sdiff_subset)) (measure_union_ne_top hSfin hNfin)
  have ha2 : volume.real (U ∩ L) + volume.real (U \ L) = volume.real U := measureReal_inter_add_sdiff (μ := volume) (s := U) hLm hUfin
  have ha3 : volume.real S ≤ E := hQ.cover
  have ha4 : volume.real N ≤ 4 * H := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    change (volume N).toReal ≤ _
    linarith
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hW2 : √3 / 2 * W.card ≤ W.card := by
    have : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    nlinarith
  have hc2 := mul_le_mul_of_nonneg_left hcount (show 0 ≤ √3 / 4 by positivity)
  rw [hsum]
  change volume.real _ - _ + _ ≤ volume.real U - _ - _ + _
  change _ ≤ volume.real (U ∩ L) + E at hent
  linarith
end
end E99Hoop
end

section -- E99Hoop.Exchange.MoveTile
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
namespace Mv
theorem rot_axis (φ s : ℝ) : rot φ (!₂[s, 0] : R2d) = s • e φ := by
  apply ext2 <;> simp [rot, mul_comm]
theorem exists_slide {τ₀ : ℝ} (hτ : GoodTilt τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ η > 0, ∀ Q : Cut, tiltDist Q.θ (Q.φ + τ₀) ≤ η → ∀ a : R2d, ∃ s : ℝ, 0 ≤ s ∧ s ≤ S ∧
      ∃ q ∈ Q.lat, ‖q - a + s • e Q.φ‖ ≤ ε := by
  obtain ⟨S, hS, η, hη, h⟩ := slides_near hτ hε
  refine ⟨S, hS, η, hη, fun Q hQ a => ?_⟩
  obtain ⟨x, k, hx, hxd⟩ := exists_offset Q.θ (Q.φ + τ₀)
  rw [hxd] at hQ
  obtain ⟨s, h0, h1, l, hl, h2⟩ := h (τ₀ + x) (by rwa [add_sub_cancel_left]) 0 (rot (-Q.φ) (a - Q.o))
  refine ⟨s, h0, by linarith, Q.o - rot Q.φ l, ?_, ?_⟩
  · have h3 := Blk.rot_mem_latVec Q.φ hl
    have h4 : latVec Q.θ = latVec (τ₀ + x + Q.φ) := by
      rw [hx, show Q.φ + τ₀ + x + k * (π / 3) = τ₀ + x + Q.φ + k * (π / 3) by ring, latVec_add_int_mul]
    rw [sub_eq_add_neg]
    refine add_mem_unitLattice (self_mem_unitLattice _ _) (neg_mem ?_)
    rwa [h4]
  · have h5 : Q.o - rot Q.φ l - a + s • e Q.φ = rot Q.φ (!₂[s, 0] - rot (-Q.φ) (a - Q.o) - l) := by
      rw [rot_sub, rot_sub, rot_rot_neg, rot_axis]
      abel
    rw [h5, norm_rot]
    exact h2
theorem mo_mem_D (Q : Cut) {θ : ℝ} {d c q y z : R2d} (h : z - y ∈ dT θ d) :
    Blk.mo q (Q.θ - θ) c z ∈ Q.D (rot (Q.θ - θ) d) (Blk.mo q (Q.θ - θ) c y) := by
  obtain ⟨k, hk, hz⟩ := h
  have he : ∀ j : ℕ, e (Q.θ + j * (π / 3)) = rot (Q.θ - θ) (e (θ + j * (π / 3))) := fun j => by
    rw [rot_e]
    congr 1
    ring
  refine ⟨k, ?_, ?_⟩
  · rw [he, he, cross_rot, cross_rot]
    exact hk
  · set b := Blk.mo q (Q.θ - θ) c y with hb
    have h1 : Blk.mo q (Q.θ - θ) c z = b + rot (Q.θ - θ) (z - y) := by
      rw [← Blk.mo_sub q (Q.θ - θ) c z y, hb]
      abel
    rw [h1]
    set T := convexHull ℝ {b, nbr Q.θ b k, nbr Q.θ b (k + 1)} with hT
    have hconv : Convex ℝ {x : R2d | b + rot (Q.θ - θ) x ∈ T} := by
      intro x hx x' hx' s t hs ht hst
      have h2 := convex_convexHull ℝ {b, nbr Q.θ b k, nbr Q.θ b (k + 1)} hx hx' hs ht hst
      have h3 : b + rot (Q.θ - θ) (s • x + t • x') = s • (b + rot (Q.θ - θ) x) + t • (b + rot (Q.θ - θ) x') := by
        have h4 : b = s • b + t • b := by rw [← add_smul, hst, one_smul]
        rw [rot_add, rot_smul, rot_smul, smul_add, smul_add]
        nth_rewrite 1 [h4]
        abel
      change b + rot (Q.θ - θ) (s • x + t • x') ∈ T
      rw [h3]
      exact h2
    have hmem : ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set R2d) ⊆ {x : R2d | b + rot (Q.θ - θ) x ∈ T} := by
      have h0 : rot (Q.θ - θ) (0 : R2d) = 0 := map_zero (Blk.rotL (Q.θ - θ))
      rintro x (rfl | rfl | rfl)
      · change b + rot (Q.θ - θ) 0 ∈ T
        rw [h0, add_zero]
        exact subset_convexHull ℝ _ (by simp)
      · change b + rot (Q.θ - θ) (nbr θ 0 k) ∈ T
        rw [nbr, zero_add, ← he]
        exact subset_convexHull ℝ _ (by simp [nbr])
      · change b + rot (Q.θ - θ) (nbr θ 0 (k + 1)) ∈ T
        rw [nbr, zero_add, ← he]
        exact subset_convexHull ℝ _ (by simp [nbr])
    exact convexHull_min hmem hconv hz
theorem norm_le_of_mem_dT {θ : ℝ} {d z : R2d} (h : z ∈ dT θ d) : ‖z‖ ≤ 1 := by
  have h1 := Cut.dist_le_of_mem_D h
  rwa [dist_zero_right] at h1
def highD (Q : Cut) (d : R2d) : Set R2d := ⋃ a ∈ {a ∈ Q.lat | Q.c < Q.lv a}, Q.D d a ∩ Q.lowD d
theorem volume_highD (Q : Cut) (d : R2d) : volume (highD Q d) = 0 := by
  have hc := countable_unitLattice Q.θ Q.o
  refine (measure_biUnion_null_iff (hc.mono (fun _ h => h.1 : {a ∈ Q.lat | Q.c < Q.lv a} ⊆ Q.lat))).2 fun a ha => ?_
  have h1 : Q.D d a ∩ Q.lowD d ⊆ ⋃ b ∈ {b ∈ Q.lat | Q.lv b ≤ Q.c}, Q.D d a ∩ Q.D d b := by
    rintro z ⟨h1, h2⟩
    obtain ⟨b, hb, h3⟩ := Set.mem_iUnion₂.1 h2
    exact Set.mem_biUnion hb ⟨h1, h3⟩
  refine measure_mono_null h1 ((measure_biUnion_null_iff (hc.mono (fun _ h => h.1 : {b ∈ Q.lat | Q.lv b ≤ Q.c} ⊆ Q.lat))).2 fun b hb => ?_)
  exact Cut.aedisjoint_D ha.1 hb.1 fun h => absurd ha.2 (not_lt.2 (h ▸ hb.2))
theorem norm_mo_sub_le (q : R2d) (β : ℝ) (c z u : R2d) : ‖Blk.mo q β c z - z - u‖ ≤ ‖q - c - u‖ + |β| * ‖z - c‖ := by
  have h1 : Blk.mo q β c z - z - u = (q - c - u) + (rot β (z - c) - (z - c)) := by
    rw [Blk.mo]
    abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_rot_sub_le _ _))
end Mv
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Exchange.Cells
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
namespace Cells
def cell (a lam : ℝ) (q : ℕ) : Set ℝ := Set.Ioc (a + q * lam) (a + (q + 1) * lam)
theorem cell_disj (a lam : ℝ) (hl : 0 < lam) : Pairwise (Function.onFun Disjoint (cell a lam)) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (cell a lam p) (cell a lam q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨h2, _⟩
    have h3 : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    have h4 := mul_le_mul_of_nonneg_right h3 hl.le
    linarith
  intro p q hpq
  rcases lt_or_gt_of_ne hpq with h | h
  · exact key p q h
  · exact (key q p h).symm
theorem cell_meas (a lam : ℝ) (q : ℕ) : MeasurableSet (cell a lam q) := measurableSet_Ioc
theorem cell_vol (a lam : ℝ) (q : ℕ) : volume (cell a lam q) = ENNReal.ofReal lam := by
  rw [cell, Real.volume_Ioc]
  congr 1
  ring
theorem cell_sub (a lam : ℝ) (hl : 0 < lam) (Q : ℕ) (hQ : (Q : ℝ) * lam = 2 * π) (q : ℕ) (hq : q < Q) : cell a lam q ⊆ Set.Ioc a (a + 2 * π) := by
  rintro z ⟨h1, h2⟩
  have h3 : (q : ℝ) + 1 ≤ Q := by exact_mod_cast hq
  have h4 := mul_le_mul_of_nonneg_right h3 hl.le
  have h5 : 0 ≤ (q : ℝ) * lam := by positivity
  exact ⟨by linarith, by linarith⟩
theorem card_le (a lam : ℝ) (hl : 0 < lam) (J : Finset ℕ) (U : Set ℝ) (hJ : ∀ q ∈ J, cell a lam q ⊆ U) : ENNReal.ofReal (lam * (J.card : ℝ)) ≤ volume U := by
  have h1 : volume (⋃ q ∈ J, cell a lam q) = ∑ q ∈ J, volume (cell a lam q) :=
    measure_biUnion_finset (fun p _ q _ hpq => cell_disj a lam hl hpq) fun q _ => cell_meas a lam q
  have h2 : ∑ q ∈ J, volume (cell a lam q) = ENNReal.ofReal (lam * (J.card : ℝ)) := by
    rw [Finset.sum_congr rfl fun q _ => cell_vol a lam q, Finset.sum_const, nsmul_eq_mul, mul_comm lam, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [← h2, ← h1]
  exact measure_mono (Set.iUnion₂_subset hJ)
theorem sum_r_le {M : ℕ} (x r : Fin M → ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) : ∑ l, r l ≤ 2 * π := by
  have h1 : volume (⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) = ∑' l, volume (Set.Icc (x l - r l / 2) (x l + r l / 2)) :=
    measure_iUnion hd fun l => measurableSet_Icc
  have h2 : volume (⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ volume (Set.Icc 0 (2 * π)) := by
    refine measure_mono (Set.iUnion_subset fun l z hz => ?_)
    have := hr l
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [h1, tsum_fintype, Real.volume_Icc, sub_zero] at h2
  have h3 : ∑ l, volume (Set.Icc (x l - r l / 2) (x l + r l / 2)) = ENNReal.ofReal (∑ l, r l) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => (hr l).1.le]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
def strips (h lam c r : ℝ) : Set ℝ := Set.Icc (c + r / 2 - 2 * h * r - lam) (c + r / 2 + lam) ∪ Set.Icc (c - r / 2 - lam) (c - r / 2 + 2 * h * r + lam)
theorem strips_vol (h lam c r : ℝ) (hh : 0 ≤ h) (hl : 0 ≤ lam) (hr : 0 ≤ r) : volume (strips h lam c r) ≤ ENNReal.ofReal (4 * h * r + 4 * lam) := by
  refine (measure_union_le _ _).trans ?_
  have h1 : 0 ≤ h * r := mul_nonneg hh hr
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
def rounds : Finset ℤ := {-1, 0, 1}
theorem bad_sub {M : ℕ} (x r : Fin M → ℝ) (h a : ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (Q : ℕ) (hQ : 0 < Q) (q : ℕ) (hq : q < Q) (h1 : ¬ farCell a Q x r q) (h2 : ¬ nearCell h a Q x r q) :
    cell a (2 * π / Q) q ⊆ ⋃ l : Fin M, ⋃ m ∈ rounds, strips h (2 * π / Q) (π / 2 + x l + 2 * π * m) (r l) := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have hQl : (Q : ℝ) * (2 * π / Q) = 2 * π := by field_simp
  have h5 : 0 ≤ (q : ℝ) * (2 * π / Q) := by positivity
  have h3 : (q : ℝ) + 1 ≤ Q := by exact_mod_cast hq
  have h4 := mul_le_mul_of_nonneg_right h3 hl.le
  unfold farCell at h1
  unfold nearCell at h2
  push Not at h1 h2
  obtain ⟨y, hy1, hy2, l, m, hy⟩ := h1
  obtain ⟨y', hy1', hy2', hy'⟩ := h2 l m
  generalize hlam : 2 * π / (Q : ℝ) = lam at *
  have hrl := hr l
  rw [abs_lt] at hy
  have hm : m ∈ rounds := by
    have e1 : (-2 : ℝ) < m := by
      by_contra hc
      have : 2 * π * (m : ℝ) ≤ 2 * π * (-2) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [hy.2]
    have e2 : (m : ℝ) < 2 := by
      by_contra hc
      have : 2 * π * 2 ≤ 2 * π * (m : ℝ) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [hy.1]
    have e3 : -2 < m := by exact_mod_cast e1
    have e4 : m < 2 := by exact_mod_cast e2
    simp only [rounds, Finset.mem_insert, Finset.mem_singleton]
    omega
  rintro z ⟨hz1, hz2⟩
  refine Set.mem_iUnion.2 ⟨l, Set.mem_iUnion₂.2 ⟨m, hm, ?_⟩⟩
  have e5 : (q + 1 : ℝ) * lam = q * lam + lam := by ring
  have e6 : r l * (1 / 2 - 2 * h) = r l / 2 - 2 * h * r l := by ring
  rw [e6] at hy'
  rcases lt_abs.1 hy' with h6 | h6
  · exact Or.inl ⟨by linarith, by linarith [hy.2]⟩
  · exact Or.inr ⟨by linarith [hy.1], by linarith⟩
theorem few {M : ℕ} (x r : Fin M → ℝ) (h a : ℝ) (hh : 0 < h) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2)))
    (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (Q : ℕ) (hQ : 0 < Q) (J : Finset ℕ) (hJ : ∀ q ∈ J, q < Q ∧ ¬ farCell a Q x r q ∧ ¬ nearCell h a Q x r q) :
    2 * π / Q * (J.card : ℝ) ≤ 24 * π * h + 12 * M * (2 * π / Q) := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have h1 := card_le a (2 * π / Q) hl J _ fun q hq => bad_sub x r h a hr ha ha' Q hQ q (hJ q hq).1 (hJ q hq).2.1 (hJ q hq).2.2
  have hnn : ∀ l, 0 ≤ 4 * h * r l + 4 * (2 * π / Q) := fun l => by
    have := mul_pos hh (hr l).1
    linarith
  have h2 : volume (⋃ l : Fin M, ⋃ m ∈ rounds, strips h (2 * π / Q) (π / 2 + x l + 2 * π * m) (r l)) ≤
      ENNReal.ofReal (∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q))) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (by norm_num) (hnn l)]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => strips_vol h (2 * π / Q) _ (r l) hh.le hl.le (hr l).1.le).trans ?_
    have hc : rounds.card = 3 := by decide
    rw [Finset.sum_const, hc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
    simp
  have h3 : 0 ≤ ∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q)) := Finset.sum_nonneg fun l _ => mul_nonneg (by norm_num) (hnn l)
  have h4 := (ENNReal.ofReal_le_ofReal_iff h3).1 (h1.trans h2)
  have h5 : ∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q)) = 12 * h * ∑ l, r l + 12 * M * (2 * π / Q) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : 12 * h * ∑ l, r l ≤ 12 * h * (2 * π) := mul_le_mul_of_nonneg_left (sum_r_le x r hr hd) (by positivity)
  rw [h5] at h4
  linarith
def off {M : ℕ} (x r : Fin M → ℝ) : Set ℝ := {t | ∀ (l : Fin M) (m : ℤ), r l / 2 ≤ |t - x l - 2 * π * m|}
theorem off_meas {M : ℕ} (x r : Fin M → ℝ) : MeasurableSet (off x r) := by
  have h : off x r = ⋂ (l : Fin M), ⋂ (m : ℤ), {t | r l / 2 ≤ |t - x l - 2 * π * m|} := by
    ext t
    simp [off]
  rw [h]
  exact (isClosed_iInter fun l => isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)).measurableSet
theorem off_add {M : ℕ} (x r : Fin M → ℝ) (t : ℝ) : t + 2 * π ∈ off x r ↔ t ∈ off x r := by
  constructor
  · intro h l m
    have := h l (m + 1)
    push_cast at this
    rwa [show t + 2 * π - x l - 2 * π * (m + 1) = t - x l - 2 * π * m by ring] at this
  · intro h l m
    have := h l (m - 1)
    push_cast at this
    rwa [show t - x l - 2 * π * (m - 1) = t + 2 * π - x l - 2 * π * m by ring] at this
theorem integrableOn_of_bdd (F : ℝ → ℝ) (hF : Measurable F) (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (S : Set ℝ) (hS : volume S ≠ ⊤) : IntegrableOn F S := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hS⟩
  refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 t).1]
  exact (h01 t).2
theorem far_sum {M : ℕ} (x r : Fin M → ℝ) (a : ℝ) (Q : ℕ) (hQ : 0 < Q) (F : ℝ → ℝ) (hF : Measurable F) (hp : Function.Periodic F (2 * π))
    (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (J : Finset ℕ) (hJ : ∀ q ∈ J, q < Q ∧ farCell a Q x r q) :
    ∑ q ∈ J, ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) ≤ ∫ t in turn, (off x r).indicator F t := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have hQl : (Q : ℝ) * (2 * π / Q) = 2 * π := by field_simp
  set G : ℝ → ℝ := (off x r).indicator F with hG
  have hGm : Measurable G := hF.indicator (off_meas x r)
  have hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1 := by
    intro t
    by_cases ht : t ∈ off x r
    · rw [hG, Set.indicator_of_mem ht]
      exact h01 t
    · rw [hG, Set.indicator_of_notMem ht]
      exact ⟨le_rfl, zero_le_one⟩
  have hGp : Function.Periodic G (2 * π) := by
    intro t
    by_cases ht : t ∈ off x r
    · rw [hG, Set.indicator_of_mem ht, Set.indicator_of_mem ((off_add x r t).2 ht), hp t]
    · rw [hG, Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h => ht ((off_add x r t).1 h)]
  have hsm : Measurable fun y : ℝ => G (y - π / 2) := hGm.comp (measurable_id.sub_const _)
  have hint : IntegrableOn (fun y => G (y - π / 2)) (Set.Ioc a (a + 2 * π)) :=
    integrableOn_of_bdd _ hsm (fun t => hG01 _) _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h1 : ∑ q ∈ J, ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) = ∑ q ∈ J, ∫ y in cell a (2 * π / Q) q, G (y - π / 2) := by
    refine Finset.sum_congr rfl fun q hq => setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy' : y - π / 2 ∈ off x r := (hJ q hq).2 y hy.1.le hy.2
    show F (y - π / 2) = G (y - π / 2)
    rw [hG, Set.indicator_of_mem hy']
  have hsub : ∀ q ∈ J, cell a (2 * π / Q) q ⊆ Set.Ioc a (a + 2 * π) := fun q hq => cell_sub a _ hl Q hQl q (hJ q hq).1
  have h2 : ∑ q ∈ J, ∫ y in cell a (2 * π / Q) q, G (y - π / 2) = ∫ y in ⋃ q ∈ J, cell a (2 * π / Q) q, G (y - π / 2) :=
    (integral_biUnion_finset J (fun q _ => cell_meas a _ q) (fun p _ q _ hpq => cell_disj a _ hl hpq) fun q hq => hint.mono_set (hsub q hq)).symm
  have h3 : ∫ y in ⋃ q ∈ J, cell a (2 * π / Q) q, G (y - π / 2) ≤ ∫ y in Set.Ioc a (a + 2 * π), G (y - π / 2) :=
    setIntegral_mono_set hint (Eventually.of_forall fun y => (hG01 _).1) (Filter.Eventually.of_forall fun _ hx => Set.iUnion₂_subset hsub hx)
  have h4 : ∫ y in Set.Ioc a (a + 2 * π), G (y - π / 2) = ∫ t in turn, G t := by
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right (fun t => G t) (π / 2),
      show a + 2 * π - π / 2 = (a - π / 2) + 2 * π by ring, hGp.intervalIntegral_add_eq (a - π / 2) 0, zero_add,
      intervalIntegral.integral_of_le (by positivity)]
  rw [h1, h2, ← h4]
  exact h3
theorem off_S {M : ℕ} (x r : Fin M → ℝ) (S : Set ℝ) : volume (S ∩ off x r) ≤ volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) := by
  have hfin : (⋃ l : Fin M, ({x l - r l / 2, x l + r l / 2} : Set ℝ)).Finite := Set.finite_iUnion fun l => (Set.finite_singleton _).insert _
  have hsub : S ∩ off x r ⊆ (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ∪ ⋃ l : Fin M, ({x l - r l / 2, x l + r l / 2} : Set ℝ) := by
    rintro t ⟨hS, ht⟩
    by_cases hU : t ∈ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)
    · right
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hU
      refine Set.mem_iUnion.2 ⟨l, ?_⟩
      have h1 := ht l 0
      rw [Int.cast_zero, mul_zero, sub_zero] at h1
      rcases le_abs.1 h1 with h2 | h2
      · exact Or.inr (le_antisymm hl.2 (by linarith))
      · exact Or.inl (le_antisymm (by linarith) hl.1)
    · exact Or.inl ⟨hS, hU⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hfin.measure_zero volume, add_zero]
theorem round_le {M : ℕ} (x r : Fin M → ℝ) (F : ℝ → ℝ) (hF : Measurable F) (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (S : Set ℝ) (hS : MeasurableSet S) (hSt : S ⊆ turn)
    (ε : ℝ) (hε : 0 < ε) (hvol : volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε) :
    ∫ t in turn, (off x r).indicator F t ≤ (∫ t in turn \ S, F t) + ε := by
  have htop : volume turn ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hFt : IntegrableOn F turn := integrableOn_of_bdd F hF h01 _ htop
  have hGt : IntegrableOn ((off x r).indicator F) turn := hFt.indicator (off_meas x r)
  have h1 : ∫ t in turn, (off x r).indicator F t = (∫ t in S, (off x r).indicator F t) + ∫ t in turn \ S, (off x r).indicator F t := by
    have := integral_inter_add_sdiff (f := (off x r).indicator F) hS hGt
    rw [Set.inter_eq_self_of_subset_right hSt] at this
    exact this.symm
  have h2 : ∫ t in turn \ S, (off x r).indicator F t ≤ ∫ t in turn \ S, F t := by
    refine setIntegral_mono (hGt.mono_set Set.sdiff_subset) (hFt.mono_set Set.sdiff_subset) fun t => ?_
    exact Set.indicator_le_self' (fun _ _ => (h01 t).1) t
  have h3 : ∫ t in S, (off x r).indicator F t ≤ ε := by
    have hle : volume (S ∩ off x r) ≤ ENNReal.ofReal ε := (off_S x r S).trans hvol
    have hne : volume (S ∩ off x r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [setIntegral_indicator (off_meas x r)]
    calc ∫ t in S ∩ off x r, F t ≤ ∫ _ in S ∩ off x r, (1 : ℝ) :=
          setIntegral_mono (integrableOn_of_bdd F hF h01 _ hne) (integrableOn_const hne) fun t => (h01 t).2
      _ = volume.real (S ∩ off x r) := by simp
      _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hle
  rw [h1]
  linarith
end Cells
theorem cellCount : CellCount := by
  classical
  intro M x r h hh _ hr hd ε hε
  have hpi := Real.pi_pos
  refine ⟨⌈2 * π * (12 * M + 1) / ε⌉₊, fun Q hQ hQ0 a ha ha' => ⟨?_, ?_⟩⟩
  · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have h1 := Cells.few x r h a hh hr hd ha ha' Q hQ0 _ fun q hq => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    refine h1.trans ?_
    have h2 : 2 * π * (12 * M + 1) / ε ≤ Q := (Nat.le_ceil _).trans (by exact_mod_cast hQ)
    rw [div_le_iff₀ hε] at h2
    have h3 : 12 * (M : ℝ) * (2 * π / Q) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hQ']
      linarith
    have h4 : 24 * π * h ≤ 200 * h := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hh.le
    linarith
  · intro F hF hp h01 S hS hSt hvol
    exact (Cells.far_sum x r a Q hQ0 F hF hp h01 _ fun q hq => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩).trans
      (Cells.round_le x r F hF h01 S hS hSt ε hε hvol)
end
end E99Hoop.Exchange
end

section -- E99Hoop.Exchange.Recenter
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
theorem recenter_dist_le {p q : R2d} {r s : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall p r ⊆ Metric.closedBall q s) : dist p q ≤ s - r := by
  obtain ⟨u, hu, hy⟩ : ∃ u : R2d, ‖u‖ = 1 ∧ p - q = ‖p - q‖ • u := by
    by_cases h0 : p - q = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖p - q‖⁻¹ • (p - q), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : p + r • u ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  have h2 := h h1
  have h3 : p + r • u - q = (‖p - q‖ + r) • u := by
    rw [add_smul, ← hy]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm, h3, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h2
  rw [dist_eq_norm]
  linarith
theorem recenter_sqrt {A : ℕ → Finset R2d} (hA : HoopSeq A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 11 / 10 * √(Metric.diam (A n : Set R2d)) ≤ ε * radius (A n) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hA.diam).eventually_ge_atTop (3 / ε)] with n hn
  simp only [Function.comp_apply] at hn
  rw [div_le_iff₀ hε] at hn
  have h1 : √(Metric.diam (A n : Set R2d)) * √(Metric.diam (A n : Set R2d)) = Metric.diam (A n : Set R2d) := Real.mul_self_sqrt Metric.diam_nonneg
  have h2 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (Metric.diam (A n : Set R2d)))
  rw [radius]
  nlinarith [Real.sqrt_nonneg (Metric.diam (A n : Set R2d))]
theorem recenter_dist {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {o : ℕ → R2d} (ho : ∀ᶠ n in atTop, RoundAt (A n) (o n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist (o n) (L.o n) ≤ ε * radius (A n) := by
  have hm : 0 < min ε 1 / 2 := by positivity
  filter_upwards [ho, recenter_sqrt hA hm, L.round _ hm, hA.radius_top.eventually_gt_atTop 0] with n h1 h2 h3 hR
  have h4 : min ε 1 / 2 * radius (A n) ≤ radius (A n) := by nlinarith [min_le_right ε 1]
  have h5 := recenter_dist_le (by change 0 ≤ radius (A n) - _; linarith) (h1.inside.trans h3.2)
  change _ ≤ _ - (radius (A n) - _) at h5
  have h6 : min ε 1 * radius (A n) ≤ ε * radius (A n) := mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
  linarith
theorem recenter_round {A : ℕ → Finset R2d} (hA : HoopSeq A) {o : ℕ → R2d} (ho : ∀ᶠ n in atTop, RoundAt (A n) (o n)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set R2d) ∧
      convexHull ℝ (A n : Set R2d) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n)) := by
  filter_upwards [ho, recenter_sqrt hA hε] with n h1 h2
  constructor
  · refine Set.Subset.trans (Metric.closedBall_subset_closedBall ?_) h1.inside
    change _ ≤ radius (A n) - _
    linarith
  · intro x hx
    have h3 := h1.outer x hx
    change _ ≤ radius (A n) + _ at h3
    rw [Metric.mem_closedBall]
    linarith
theorem recenter_weak {A : ℕ → Finset R2d} {o o' : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} (h : Limit.LimData A o tri μ)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, dist (o' n) (o n) ≤ ε * radius (A n)) (f : R2d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o' n))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨M, hM⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : R2d)
  have hf0 : ∀ x : R2d, M < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra h0
    have := hM (subset_tsupport f h0)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  let g : R2d → ℝ := fun x => max 0 (min 1 (M + 2 - ‖x‖))
  have hg : Continuous g := by
    change Continuous fun x : R2d => max 0 (min 1 (M + 2 - ‖x‖))
    fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x : R2d, ‖x‖ ≤ M + 1 → g x = 1 := by
    intro x hx
    change max 0 (min 1 (M + 2 - ‖x‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2d) (M + 2)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hI : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  refine (h.weak f hf hfc).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε₁ := ε / (2 * ((∫ x, g x ∂μ) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) ε₁ hε₁0
  filter_upwards [hd (min δ 1 / 2) (by positivity), h.top.eventually_gt_atTop 0, (h.weak g hg hgc).eventually_lt_const (lt_add_one _)] with n h1 hR h2
  have key : ∀ z z' : R2d, dist z' z ≤ min δ 1 / 2 → |f z - f z'| ≤ ε₁ * g z := by
    intro z z' hz
    have hz1 : dist z' z < δ := by linarith [min_le_left δ 1]
    have hz2 : dist z' z < 1 := by linarith [min_le_right δ 1]
    by_cases hzM : ‖z‖ ≤ M + 1
    · rw [hg1 z hzM, mul_one, abs_sub_comm, ← Real.dist_eq]
      exact (hu hz1).le
    · have h3 : ‖z‖ ≤ ‖z'‖ + dist z' z := by
        rw [dist_comm, dist_eq_norm]
        have := norm_add_le z' (z - z')
        rwa [add_sub_cancel] at this
      rw [hf0 z (by linarith), hf0 z' (by linarith), sub_zero, abs_zero]
      exact mul_nonneg hε₁0.le (hg0 z)
  have h3 : |(radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n)) -
      (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o' n))| ≤
      ε₁ * ((radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * g ((radius (A n))⁻¹ • (centroid T - o n))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hR), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hR).le
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    have hex := (h.adm n T hT).exF_nonneg
    rw [← mul_sub, abs_mul, abs_of_nonneg hex, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (key _ _ ?_) hex
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← dist_eq_norm, dist_comm,
      inv_mul_le_iff₀ hR, mul_comm]
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  refine lt_of_le_of_lt h3 ?_
  have h4 : ε₁ * ((∫ x, g x ∂μ) + 1) = ε / 2 := by
    rw [hε₁]
    field_simp
  have h5 := mul_lt_mul_of_pos_left h2 hε₁0
  linarith
theorem recenter : Recenter := by
  classical
  intro A hA L
  have hex : ∀ᶠ n in atTop, ∃ o, RoundAt (A n) o := by
    filter_upwards [hA.diam.eventually_ge_atTop 400] with n hn
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    exact h.exists_roundAt_opt (hA.opt n).1 hn
  let o' : ℕ → R2d := fun n => if h : ∃ o, RoundAt (A n) o then h.choose else L.o n
  have ho : ∀ᶠ n in atTop, RoundAt (A n) (o' n) := by
    filter_upwards [hex] with n hn
    change RoundAt (A n) (if h : ∃ o, RoundAt (A n) o then h.choose else L.o n)
    rw [dif_pos hn]
    exact hn.choose_spec
  have hd : ∀ ε > 0, ∀ᶠ n in atTop, dist (o' n) (L.o n) ≤ ε * radius (A n) := fun ε hε => recenter_dist hA L ho hε
  have hfits : ∀ i, ∀ᵐ x, x ∈ L.E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ (y : R2d) (s : ℝ), 0 < s → s ≤ s₀ → dist x y ≤ s / 4 →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θL : ℝ) (oL : R2d),
        Fits (unitLattice θL oL) (A n : Set R2d) (Metric.closedBall (o' n + radius (A n) • y) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
        radius (A n) * tiltDist θL (L.dir i n) ≤ C := by
    intro i
    filter_upwards [L.fits i] with x hx hxE σ hσ ε hε
    obtain ⟨s₀, hs₀, H⟩ := hx hxE σ hσ (ε / 4) (by positivity)
    refine ⟨s₀ / 2, by positivity, fun y s hs hss hxy => ?_⟩
    obtain ⟨C, hC⟩ := H y (2 * s) (by positivity) (by linarith) (by linarith)
    refine ⟨C, ?_⟩
    filter_upwards [hC, hd s hs] with n hn h1
    obtain ⟨θL, oL, h2, h3⟩ := hn
    refine ⟨θL, oL, h2.mono (Metric.closedBall_subset_closedBall' ?_) le_rfl (le_of_eq (by ring)), h3⟩
    rw [dist_add_right]
    linarith
  exact ⟨{ L with
      o := o'
      round := recenter_round hA ho
      weak := recenter_weak (hA.limData L) hd
      fits := hfits }, ho, rfl, rfl, id, fun _ => ⟨rfl, rfl⟩⟩
end
end E99Hoop.Exchange
end
