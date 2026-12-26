import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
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

section -- E99Hoop.Cut.Edges
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem nbr_succ (θ : ℝ) (a : R2d) (k : ℕ) : nbr θ a (k + 1) = a + rot (π / 3) (nbr θ a k - a) := by
  rw [nbr, nbr, add_sub_cancel_left, rot_e]
  congr 2
  push_cast
  ring
theorem apex_rev (a b : R2d) : a + rot (-(π / 3)) (b - a) = b + rot (π / 3) (a - b) := by
  apply ext2 <;>
    simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three] <;> ring
namespace Cut
variable {Q : Cut} {Y B : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem abs_ps_near (a b : R2d) : |Q.ps a| ≤ |Q.ps b| + dist a b := by
  have h1 : |Q.ps a - Q.ps b| ≤ dist a b := abs_pos_sub_le _ _ _ _
  have h2 := abs_sub_abs_le_abs_sub (Q.ps a) (Q.ps b)
  linarith
theorem exists_nbr {a b : R2d} (ha : a ∈ Q.lat) (hb : b ∈ Q.lat) (h : dist a b = 1) :
    ∃ k : ℕ, k < 6 ∧ b = nbr Q.θ a k ∧ a + rot (π / 3) (b - a) = nbr Q.θ a (k + 1) := by
  obtain ⟨k, hk, h1⟩ := exists_e_of_mem_latVec (sub_mem_latVec hb ha) (by rw [← dist_eq_norm, dist_comm]; exact h)
  have h2 : b = nbr Q.θ a k := by rw [nbr, ← h1, add_sub_cancel]
  exact ⟨k, hk, h2, by rw [nbr_succ, ← h2]⟩
theorem point_unique (hs : Sep (Y : Set R2d)) (hσ : Q.σ ≤ 1 / 100) {p q a : R2d} (hp : p ∈ Y) (hq : q ∈ Y) (h1 : dist p a ≤ Q.σ)
    (h2 : dist q a ≤ Q.σ) : p = q := by
  refine hs.eq_of_dist_lt (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) ?_
  have := dist_triangle_right p q a
  linarith
theorem tri_of_edge (hd : IsDelaunay Y 𝒯) {a b y y' d : R2d} {T : Finset R2d} (ha : Q.Good Y 𝒯 a) (hb : b ∈ Q.lat) (hT : T ∈ 𝒯)
    (h : TriOf T y y' d) (hy : dist y a ≤ Q.σ) (hy' : dist y' b ≤ Q.σ) :
    dist a b = 1 ∧ a + rot (π / 3) (b - a) ∈ Q.lat ∧ dist d (a + rot (π / 3) (b - a)) ≤ Q.σ := by
  obtain ⟨-, k, -, p, q, h1, h2, h3⟩ := ha.tri hd hy hT h.ha
  obtain ⟨rfl, rfl⟩ := h.unique_first h1
  have h4 : b = nbr Q.θ a k := partner_unique ha.mat.small hb (ha.nbr_mem k) hy' h2
  rw [nbr_succ, ← h4] at h3
  refine ⟨by rw [h4, dist_comm, dist_nbr], ?_, h3⟩
  have h5 := ha.nbr_mem (k + 1)
  rwa [nbr_succ, ← h4] at h5
theorem mem_lowEdges_of_step (h : Q.GoodLevel Y 𝒯 B) {a b y y' : R2d} (ha : Q.Good Y 𝒯 a) (hb : Q.Good Y 𝒯 b) (hab : dist a b = 1)
    (hla : Q.lv a ≤ Q.c) (hlb : Q.lv b ≤ Q.c) (hup : Q.c < Q.lv (a + rot (π / 3) (b - a))) (hdn : Q.lv (a + rot (-(π / 3)) (b - a)) < Q.c)
    (hpa : |Q.ps a| ≤ Q.ℓ / 2 - 4) (hyY : y ∈ Y) (hyY' : y' ∈ Y) (hy : dist y a ≤ Q.σ) (hy' : dist y' b ≤ Q.σ) :
    (y, y') ∈ Q.lowEdges 𝒯 := by
  have hσ := h.σ1
  have ny : ¬ Q.Above y := fun hA => absurd ((above_iff hσ ha.site hy).1 hA) (not_lt.2 hla)
  have ny' : ¬ Q.Above y' := fun hA => absurd ((above_iff hσ hb.site hy').1 hA) (not_lt.2 hlb)
  refine mem_lowEdges.2 ⟨(h.del.mem_bdry up_subset).2 ⟨?_, ?_⟩, ny, ny'⟩
  · obtain ⟨k, -, hk, hk1⟩ := exists_nbr ha.site hb.site hab
    obtain ⟨T, hT, hA, p, q, h1, h2, h3⟩ := ha.six h.del hyY hy k
    rw [← hk] at h2
    rw [← hk1] at h3
    have hp : p = y' := point_unique h.sep hσ ((h.del.triple T hT).1 h1.hb) hyY' h2 hy'
    subst hp
    have hq : Q.Above q := (above_iff hσ (by rw [hk1]; exact ha.nbr_mem _) h3).2 hup
    refine ⟨T, mem_up.2 ⟨hT, hA, ?_, q, h1.hc, hq⟩, q, h1⟩
    have h4 := hA.dist_le_two_of_mem (centroid_mem (h.del.triple T hT).2.1) (subset_convexHull ℝ _ (Finset.mem_coe.2 h1.ha))
    have h5 := abs_ps_near (Q := Q) (centroid T) y
    have h6 := abs_ps_near (Q := Q) y a
    change |Q.ps (centroid T)| ≤ Q.ℓ / 2
    linarith
  · intro T hT d hTd hTu
    have h1 := tri_of_edge h.del hb ha.site hT hTd hy' hy
    rw [← apex_rev] at h1
    obtain ⟨-, -, -, p, hp, hpA⟩ := mem_up.1 hTu
    rcases hTd.mem_iff.1 hp with rfl | rfl | rfl
    · exact ny' hpA
    · exact ny hpA
    · exact absurd ((above_iff hσ h1.2.1 h1.2.2).1 hpA) (not_lt.2 hdn.le)
theorem step_of_mem_lowEdges (h : Q.GoodLevel Y 𝒯 B) {a b : R2d} {x : R2d × R2d} (hx : x ∈ Q.lowEdges 𝒯) (ha : Q.Good Y 𝒯 a) (hb : b ∈ Q.lat)
    (h1 : dist x.1 a ≤ Q.σ) (h2 : dist x.2 b ≤ Q.σ) : dist a b = 1 ∧ Q.c < Q.lv (a + rot (π / 3) (b - a)) := by
  obtain ⟨hx, n1, n2⟩ := mem_lowEdges.1 hx
  obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hx
  obtain ⟨k1, k2, k3⟩ := tri_of_edge h.del ha hb (up_subset hT) hTd h1 h2
  obtain ⟨-, -, -, p, hp, hpA⟩ := mem_up.1 hT
  refine ⟨k1, ?_⟩
  rcases hTd.mem_iff.1 hp with rfl | rfl | rfl
  · exact absurd hpA n1
  · exact absurd hpA n2
  · exact (above_iff h.σ1 k2 k3).1 hpA
theorem TopPath.ps_lt {z : ℕ → R2d} {m : ℕ} (hz : Q.TopPath z m) {i j : ℕ} (hij : i < j) (hj : j ≤ m) : Q.ps (z i) < Q.ps (z j) := by
  induction j, hij using Nat.le_induction with
  | base => linarith [hz.forth i (by omega)]
  | succ n hn ih => linarith [ih (by omega), hz.forth n (by omega)]
theorem TopPath.inj {z : ℕ → R2d} {m : ℕ} (hz : Q.TopPath z m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : z i = z j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (hz.ps_lt h1 hj) (by rw [h]; exact lt_irrefl _)
  · exact h1
  · exact absurd (hz.ps_lt h1 hi) (by rw [h]; exact lt_irrefl _)
theorem TopPath.abs_ps {z : ℕ → R2d} {m : ℕ} (hz : Q.TopPath z m) {j : ℕ} (hj : j ≤ m) : |Q.ps (z j)| ≤ Q.ℓ / 2 := by
  have h1 : Q.ps (z 0) ≤ Q.ps (z j) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact le_rfl
    · exact (hz.ps_lt h hj).le
  have h2 : Q.ps (z j) ≤ Q.ps (z m) := by
    rcases hj.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hz.ps_lt h le_rfl).le
  exact abs_le.2 ⟨by linarith [hz.first.1], by linarith [hz.last.2]⟩
theorem card_ends_le {S : Finset R2d} (hS : Sep (S : Set R2d)) (h : ∀ z ∈ S, |Q.lv z - Q.c| ≤ 6 ∧ |Q.ps z| ≤ Q.ℓ / 2 + 4 ∧ Q.ℓ / 2 - 7 ≤ |Q.ps z|) :
    (S.card : ℝ) ≤ 1350 := by
  classical
  have h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ((S.filter fun z => |Q.ps z - s * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) ≤ (4 * (11 / 2) + 3) * (4 * 6 + 3) := by
    intro s _
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := s * (Q.ℓ / 2 - 3 / 2)) (l₀ := Q.c)
      (by norm_num) (by norm_num) fun z hz => ?_
    obtain ⟨hz, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨h2, (h z hz).1⟩
  have h2 : S ⊆ (S.filter fun z => |Q.ps z - 1 * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2) ∪ S.filter fun z => |Q.ps z - (-1) * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2 := by
    intro z hz
    obtain ⟨-, h3, h4⟩ := h z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_total 0 (Q.ps z) with h5 | h5
    · rw [abs_of_nonneg h5] at h3 h4
      exact Or.inl ⟨hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos h5] at h3 h4
      exact Or.inr ⟨hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h3 : (S.card : ℝ) ≤ ((S.filter fun z => |Q.ps z - 1 * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) +
      ((S.filter fun z => |Q.ps z - (-1) * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  linarith [h1 1 (Or.inl rfl), h1 (-1) (Or.inr rfl)]
theorem card_bad_sites_le {z : ℕ → R2d} {m : ℕ} (hz : Q.TopPath z m) {S : Finset ℕ}
    (h : ∀ j ∈ S, j ≤ m ∧ (z j ∈ B ∨ Q.ℓ / 2 - 4 < |Q.ps (z j)|)) : (S.card : ℝ) ≤ B.card + 1350 := by
  classical
  have h1 : (S.image z).card = S.card :=
    Finset.card_image_of_injOn fun i hi j hj hij => hz.inj (h i hi).1 (h j hj).1 hij
  have h2 : ((((S.image z).filter fun x => x ∉ B).card : ℕ) : ℝ) ≤ 1350 := by
    refine card_ends_le (Q := Q) ((sep_unitLattice Q.θ Q.o).mono ?_) ?_
    · intro x hx
      obtain ⟨hx, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hz.site j (h j hj).1
    · intro x hx
      obtain ⟨hx, hxB⟩ := Finset.mem_filter.1 hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hjm, h3⟩ := h j hj
      have h4 := hz.level j hjm
      have h5 := hz.abs_ps hjm
      have h6 := h3.resolve_left hxB
      exact ⟨abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩, by linarith, by linarith⟩
  have h3 : ((S.image z).filter fun x => x ∈ B).card ≤ B.card := Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have h4 := Finset.card_filter_add_card_filter_not (s := S.image z) (fun x => x ∈ B)
  rw [← h1, ← h4]
  push_cast
  have h5 : (((S.image z).filter fun x => x ∈ B).card : ℝ) ≤ B.card := by exact_mod_cast h3
  linarith
theorem card_bad_edges_le (h : Q.GoodLevel Y 𝒯 B) {S : Finset (R2d × R2d)} (hS : S ⊆ Q.lowEdges 𝒯)
    (hb : ∀ x ∈ S, ∃ v, (v = x.1 ∨ v = x.2) ∧ ((∃ b ∈ B, dist v b ≤ 2) ∨ Q.ℓ / 2 - 5 < |Q.ps v|)) :
    (S.card : ℝ) ≤ 121 * (361 * B.card + 1350) := by
  classical
  have key : ∀ x ∈ S, x.1 ∈ Y ∧ x.2 ∈ Y ∧ dist x.1 x.2 ≤ 2 ∧ |Q.lv x.1 - Q.c| ≤ 6 ∧ |Q.ps x.1| ≤ Q.ℓ / 2 + 4 := by
    intro x hx
    obtain ⟨hx, n1, n2⟩ := mem_lowEdges.1 (hS hx)
    obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hx
    have hsub := (h.del.triple T (up_subset hT)).1
    exact ⟨hsub hTd.ha, hsub hTd.hb, (mem_up.1 hT).2.1.dist_le_two hTd.ha hTd.hb,
      h.lv_near hT hTd.ha n1 (subset_convexHull ℝ _ (Finset.mem_coe.2 hTd.ha))⟩
  have hfib : ∀ p ∈ S.image Prod.fst, (S.filter fun x => x.1 = p).card ≤ 121 := by
    intro p _
    have e1 : ((S.filter fun x => x.1 = p).image Prod.snd).card = (S.filter fun x => x.1 = p).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy
    rw [← e1]
    have e2 : (((S.filter fun x => x.1 = p).image Prod.snd).card : ℝ) ≤ (4 * 2 + 3) * (4 * 2 + 3) := by
      refine card_ball_le (b := p) (h.sep.mono ?_) (by norm_num) ?_
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
        exact Finset.mem_coe.2 (key x (Finset.mem_filter.1 hx).1).2.1
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨hxS, hxp⟩ := Finset.mem_filter.1 hx
        rw [dist_comm, ← hxp]
        exact (key x hxS).2.2.1
    have e3 : (((S.filter fun x => x.1 = p).image Prod.snd).card : ℝ) ≤ (121 : ℕ) := e2.trans (by norm_num)
    exact_mod_cast e3
  have h1 := Finset.card_le_mul_card_image S 121 hfib
  have hsepP : Sep ((S.image Prod.fst : Finset R2d) : Set R2d) := by
    refine h.sep.mono fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact Finset.mem_coe.2 (key x hx).1
  have h2 : (((S.image Prod.fst).filter fun p => ∃ b ∈ B, dist p b ≤ 4).card : ℝ) ≤ (4 * 4 + 3) * (4 * 4 + 3) * B.card :=
    card_near_le (hsepP.mono (by exact_mod_cast Finset.filter_subset _ _)) (by norm_num) fun p hp => (Finset.mem_filter.1 hp).2
  have h3 : (((S.image Prod.fst).filter fun p => ¬ ∃ b ∈ B, dist p b ≤ 4).card : ℝ) ≤ 1350 := by
    refine card_ends_le (Q := Q) (hsepP.mono (by exact_mod_cast Finset.filter_subset _ _)) fun p hp => ?_
    obtain ⟨hp, hpB⟩ := Finset.mem_filter.1 hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨-, -, k1, k2, k3⟩ := key x hx
    refine ⟨k2, k3, ?_⟩
    obtain ⟨v, hv, h4⟩ := hb x hx
    have h5 : dist x.1 v ≤ 2 := by
      rcases hv with rfl | rfl
      · rw [dist_self]; norm_num
      · exact k1
    rcases h4 with ⟨b, hbB, h6⟩ | h6
    · exact absurd ⟨b, hbB, by linarith [dist_triangle x.1 v b]⟩ hpB
    · have h7 := abs_ps_near (Q := Q) v x.1
      rw [dist_comm] at h7
      linarith
  have h4 := Finset.card_filter_add_card_filter_not (s := S.image Prod.fst) (fun p => ∃ b ∈ B, dist p b ≤ 4)
  have h5 : (S.card : ℝ) ≤ 121 * ((S.image Prod.fst).card : ℝ) := by exact_mod_cast h1
  have h6 : ((S.image Prod.fst).card : ℝ) = (((S.image Prod.fst).filter fun p => ∃ b ∈ B, dist p b ≤ 4).card : ℝ) +
      (((S.image Prod.fst).filter fun p => ¬ ∃ b ∈ B, dist p b ≤ 4).card : ℝ) := by exact_mod_cast h4.symm
  linarith
theorem GoodLevel.edges : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (B : Finset R2d), Q.GoodLevel Y 𝒯 B →
    ∀ (z : ℕ → R2d) (m : ℕ), Q.TopPath z m →
      (∀ a ∈ Q.lat, ∀ b ∈ Q.lat, dist a b = 1 → Q.lv a ≤ Q.c → Q.lv b ≤ Q.c → Q.c < Q.lv (a + rot (π / 3) (b - a)) →
        |Q.ps a| ≤ Q.ℓ / 2 → |Q.ps b| ≤ Q.ℓ / 2 → ∃ j < m, z j = a ∧ z (j + 1) = b) →
      (∀ j < m, Q.lv (z j + rot (-(π / 3)) (z (j + 1) - z j)) < Q.c) →
      ∃ (I : Finset ℕ) (g : ℕ → R2d × R2d), I ⊆ Finset.range m ∧ Set.InjOn g I ∧
        (∀ j ∈ I, g j ∈ Q.lowEdges 𝒯 ∧ dist (g j).1 (z j) ≤ Q.σ ∧ dist (g j).2 (z (j + 1)) ≤ Q.σ) ∧
        (m : ℝ) - I.card ≤ C * (B.card + 1) ∧ ((Q.lowEdges 𝒯).card : ℝ) - I.card ≤ C * (B.card + 1) := by
  classical
  refine ⟨170000, by norm_num, fun Q Y 𝒯 B h z m hz hcomp hdn => ?_⟩
  have hσ := h.σ1
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hgood : ∀ j ≤ m, z j ∉ B → Q.Good Y 𝒯 (z j) := by
    intro j hj hjB
    have h1 := hz.level j hj
    exact h.good _ (hz.site j hj) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (by linarith [hz.abs_ps hj]) hjB
  set ok : ℕ → Prop := fun j => z j ∉ B ∧ |Q.ps (z j)| ≤ Q.ℓ / 2 - 4 with hok
  set I := (Finset.range m).filter fun j => ok j ∧ ok (j + 1) with hI
  have hmI : ∀ {j}, j ∈ I ↔ j < m ∧ ok j ∧ ok (j + 1) := by
    intro j
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have hex : ∀ j : ℕ, ∃ w : R2d × R2d, j ∈ I → w.1 ∈ Y ∧ w.2 ∈ Y ∧ dist w.1 (z j) ≤ Q.σ ∧ dist w.2 (z (j + 1)) ≤ Q.σ := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨hjm, h1, h2⟩ := hmI.1 hj
      obtain ⟨y, hy, hd⟩ := (hgood j hjm.le h1.1).partner
      obtain ⟨y', hy', hd'⟩ := (hgood (j + 1) hjm h2.1).partner
      exact ⟨(y, y'), fun _ => ⟨hy, hy', hd, hd'⟩⟩
    · exact ⟨(0, 0), fun h1 => absurd h1 hj⟩
  choose g hg using hex
  refine ⟨I, g, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' := (hmI.1 (Finset.mem_coe.1 hi)).1.le
    have hj' := (hmI.1 (Finset.mem_coe.1 hj)).1.le
    have h1 := (hg i hi).2.2.1
    rw [hij] at h1
    exact hz.inj hi' hj' (partner_unique hσ (hz.site i hi') (hz.site j hj') h1 (hg j hj).2.2.1)
  · intro j hj
    obtain ⟨hjm, h1, h2⟩ := hmI.1 hj
    obtain ⟨k1, k2, k3, k4⟩ := hg j hj
    exact ⟨mem_lowEdges_of_step h (hgood j hjm.le h1.1) (hgood (j + 1) hjm h2.1) (hz.step j hjm) (hz.level j hjm.le).2 (hz.level (j + 1) hjm).2
      (hz.apex j hjm) (hdn j hjm) h1.2 k1 k2 k3 k4, k3, k4⟩
  · set S₁ := (Finset.range m).filter fun j => ¬ ok j with hS₁
    set S₂ := (Finset.range m).filter fun j => ¬ ok (j + 1) with hS₂
    have hbad : ∀ {j}, ¬ ok j → z j ∈ B ∨ Q.ℓ / 2 - 4 < |Q.ps (z j)| := by
      intro j hj
      by_contra hcon
      rw [not_or, not_lt] at hcon
      exact hj hcon
    have c1 : (S₁.card : ℝ) ≤ B.card + 1350 := card_bad_sites_le hz fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨(Finset.mem_range.1 h1).le, hbad h2⟩
    have c2 : (S₂.card : ℝ) ≤ B.card + 1350 := by
      rw [← Finset.card_image_of_injective S₂ (add_left_injective 1)]
      refine card_bad_sites_le hz fun j hj => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨Finset.mem_range.1 h1, hbad h2⟩
    have h3 : Finset.range m ⊆ I ∪ (S₁ ∪ S₂) := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_union, hmI, hS₁, hS₂, Finset.mem_filter, Finset.mem_filter]
      by_cases k1 : ok j
      · by_cases k2 : ok (j + 1)
        · exact Or.inl ⟨Finset.mem_range.1 hj, k1, k2⟩
        · exact Or.inr (Or.inr ⟨hj, k2⟩)
      · exact Or.inr (Or.inl ⟨hj, k1⟩)
    have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_range] at h4
    have h5 : (m : ℝ) ≤ I.card + (S₁.card + S₂.card) := by exact_mod_cast h4
    linarith
  · set S := (Q.lowEdges 𝒯).filter fun x => x ∉ I.image g with hS
    have h1 : (S.card : ℝ) ≤ 121 * (361 * B.card + 1350) := by
      refine card_bad_edges_le h (Finset.filter_subset _ _) fun x hx => ?_
      obtain ⟨hx, hxI⟩ := Finset.mem_filter.1 hx
      by_contra hcon
      push Not at hcon
      apply hxI
      obtain ⟨hxb, n1, n2⟩ := mem_lowEdges.1 hx
      obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hxb
      have hsub := (h.del.triple T (up_subset hT)).1
      obtain ⟨hn1, hp1⟩ := hcon x.1 (Or.inl rfl)
      obtain ⟨hn2, hp2⟩ := hcon x.2 (Or.inr rfl)
      obtain ⟨a, ha, haB, hda, hla⟩ := (h.corner hT hTd.ha n1).resolve_right fun ⟨b, hb, h2⟩ => absurd h2 (not_le.2 (hn1 b hb))
      obtain ⟨b, hb, hbB, hdb, hlb⟩ := (h.corner hT hTd.hb n2).resolve_right fun ⟨b, hb, h2⟩ => absurd h2 (not_le.2 (hn2 b hb))
      obtain ⟨hab, hap⟩ := step_of_mem_lowEdges h hx ha hb.site hda hdb
      have hpa := abs_ps_near (Q := Q) a x.1
      have hpb := abs_ps_near (Q := Q) b x.2
      rw [dist_comm] at hpa hpb
      obtain ⟨j, hj, rfl, rfl⟩ := hcomp a ha.site b hb.site hab hla hlb hap (by linarith) (by linarith)
      have hjI : j ∈ I := hmI.2 ⟨hj, ⟨haB, by linarith⟩, ⟨hbB, by linarith⟩⟩
      obtain ⟨k1, k2, k3, k4⟩ := hg j hjI
      exact Finset.mem_image.2 ⟨j, hjI, Prod.ext (point_unique h.sep hσ k1 (hsub hTd.ha) k3 hda) (point_unique h.sep hσ k2 (hsub hTd.hb) k4 hdb)⟩
    have h2 : Q.lowEdges 𝒯 ⊆ I.image g ∪ S := by
      intro x hx
      by_cases hxI : x ∈ I.image g
      · exact Finset.mem_union_left _ hxI
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hxI⟩)
    have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
    have h4 : ((Q.lowEdges 𝒯).card : ℝ) ≤ I.card + S.card := by exact_mod_cast h3
    linarith
end Cut
end
end E99Hoop
end

section -- E99Hoop.Cut.Level
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
open Classical in
theorem exists_sparse_level {α : Type*} (S : Finset α) (f : α → ℝ) {ca cb : ℝ} (h : ca + 100 ≤ cb) :
    ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ ((S.filter fun z => |f z - c| ≤ 17).card : ℝ) ≤ 60 * (S.card / (cb - ca)) := by
  have hD : 0 < cb - ca := by linarith
  set N : ℕ := ⌊(cb - ca - 40) / 36⌋₊ with hN
  have hN1 : (N : ℝ) ≤ (cb - ca - 40) / 36 := Nat.floor_le (by linarith)
  have hN2 : (cb - ca - 40) / 36 < N + 1 := Nat.lt_floor_add_one _
  set W : ℕ → Finset α := fun i => S.filter fun z => |f z - (ca + 20 + 36 * (i : ℝ))| ≤ 17 with hW
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun z hi hj => hij ?_
    have h1 := abs_le.1 (Finset.mem_filter.1 hi).2
    have h2 := abs_le.1 (Finset.mem_filter.1 hj).2
    have h3 : (i : ℝ) < j + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : (j : ℝ) < i + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : i < j + 1 := by exact_mod_cast h3
    have h6 : j < i + 1 := by exact_mod_cast h4
    omega
  have hsum : ∑ i ∈ Finset.range (N + 1), (W i).card ≤ S.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _)
  obtain ⟨i, hi, hle⟩ := Finset.exists_min_image (Finset.range (N + 1)) (fun i => (W i).card) ⟨0, by simp⟩
  have hmul : (N + 1) * (W i).card ≤ S.card := by
    refine le_trans ?_ hsum
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1)) (fun i => (W i).card) (W i).card hle
    simpa using this
  have hmul' : ((N : ℝ) + 1) * ((W i).card : ℝ) ≤ S.card := by exact_mod_cast hmul
  have hiN : (i : ℝ) ≤ N := by
    have := Finset.mem_range.1 hi
    exact_mod_cast Nat.lt_succ_iff.1 this
  refine ⟨ca + 20 + 36 * (i : ℝ), ?_, by linarith, ?_⟩
  · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · change ((W i).card : ℝ) ≤ _
    have h1 : (cb - ca) / 60 ≤ N + 1 := by linarith
    have h2 : (cb - ca) / 60 * ((W i).card : ℝ) ≤ S.card := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hmul'
    rw [← mul_div_assoc, le_div_iff₀ hD]
    linarith
namespace Cut
theorem good_of_no_bad {Q : Cut} {Y B₀ B₁ : Finset R2d} {𝒯 : Finset (Finset R2d)} {U : Set R2d} (hσ : Q.σ ≤ 1 / 100) (hc : CleanOn 𝒯 U)
    (h0 : ∀ y ∈ (Y : Set R2d) ∩ U, y ∉ B₀ → ∃ x ∈ Q.lat, dist y x ≤ Q.σ) (h1 : ∀ x ∈ Q.lat ∩ U, x ∉ B₁ → ∃ y ∈ (Y : Set R2d), dist x y ≤ Q.σ)
    {a : R2d} (ha : a ∈ Q.lat) (hU : ∀ z, dist z a ≤ 3 → z ∈ U ∧ z ∉ B₀ ∧ z ∉ B₁) : Q.Good Y 𝒯 a := by
  have hL : unitLattice Q.θ a = Q.lat := unitLattice_eq_of_mem ha
  refine ⟨ha, ⟨hσ, fun y hy hd => ?_, fun x hx hd => ?_⟩, fun T hT t ht hd => ?_⟩
  · obtain ⟨h2, h3, -⟩ := hU y hd
    rw [hL]
    exact h0 y ⟨Finset.mem_coe.2 hy, h2⟩ h3
  · obtain ⟨h2, -, h3⟩ := hU x (by linarith)
    rw [hL] at hx
    obtain ⟨y, hy, hxy⟩ := h1 x ⟨hx, h2⟩ h3
    exact ⟨y, Finset.mem_coe.1 hy, by rwa [dist_comm]⟩
  · exact hc.1 T hT ⟨t, subset_convexHull ℝ _ (Finset.mem_coe.2 ht), (hU t hd).1⟩
end Cut
theorem exists_goodLevel : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : R2d) (φ ℓ ca cb σ m θ : ℝ) (o : R2d), 1 ≤ ℓ → ca + 100 ≤ cb → 0 ≤ σ → σ ≤ 1 / 100 → 0 ≤ m →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) → Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) ca cb) σ m →
      ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ ∃ B : Finset R2d, (B.card : ℝ) ≤ C * (m / (cb - ca)) ∧
        Cut.GoodLevel ⟨θ, o, z₀, φ, ℓ, σ, c⟩ Y 𝒯 B := by
  classical
  refine ⟨43320, by norm_num, ?_⟩
  intro Y 𝒯 hY hd z₀ φ ℓ ca cb σ m θ o hℓ hab hσ0 hσ1 _ hclean hfits
  obtain ⟨B₀, B₁, hB0, hB1, h0, h1⟩ := hfits
  have hD : 0 < cb - ca := by linarith
  obtain ⟨c, hc1, hc2, hcard⟩ := exists_sparse_level (B₀ ∪ B₁) (lvl z₀ φ) hab
  set W : Finset R2d := (B₀ ∪ B₁).filter fun z => |lvl z₀ φ z - c| ≤ 17 with hW
  have hbdd : Bornology.IsBounded (⋃ b ∈ W, Metric.closedBall b 4) :=
    (Bornology.isBounded_biUnion_finset W).2 fun b _ => Metric.isBounded_closedBall
  have hfin := (sep_unitLattice θ o).finite_inter hbdd
  have hmem : ∀ a, a ∈ hfin.toFinset ↔ a ∈ unitLattice θ o ∧ ∃ b ∈ W, dist a b ≤ 4 := by
    intro a
    simp [Set.Finite.mem_toFinset, Metric.mem_closedBall]
  refine ⟨c, hc1, hc2, hfin.toFinset, ?_, ?_⟩
  · have h2 : (hfin.toFinset.card : ℝ) ≤ (4 * 4 + 3) * (4 * 4 + 3) * W.card :=
      card_near_le ((sep_unitLattice θ o).mono fun a ha => ((hmem a).1 (Finset.mem_coe.1 ha)).1) (by norm_num) fun a ha => ((hmem a).1 ha).2
    have h3 : ((B₀ ∪ B₁).card : ℝ) ≤ 2 * m := by
      have : ((B₀ ∪ B₁).card : ℝ) ≤ B₀.card + B₁.card := by exact_mod_cast Finset.card_union_le _ _
      linarith
    have h4 : ((B₀ ∪ B₁).card : ℝ) / (cb - ca) ≤ 2 * (m / (cb - ca)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h3 hD.le
    linarith
  · refine ⟨hY, hd, hℓ, hσ0, hσ1, ?_, ?_⟩
    · have hsub : slab z₀ φ (ℓ / 2 + 10) (c - 20) (c + 20) ⊆ slab z₀ φ (ℓ / 2 + 10) ca cb :=
        fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact ⟨fun T hT hne => hclean.1 T hT (hne.mono (Set.inter_subset_inter_right _ hsub)), hsub.trans hclean.2⟩
    · intro a ha hl hp haB
      change |lvl z₀ φ a - c| ≤ 13 at hl
      change |pos z₀ φ a| ≤ ℓ / 2 + 5 at hp
      refine Cut.good_of_no_bad (Q := ⟨θ, o, z₀, φ, ℓ, σ, c⟩) (U := slab z₀ φ (ℓ / 2 + 10) ca cb) hσ1 hclean h0 h1 ha fun z hz => ?_
      have k1 := abs_le.1 ((abs_lvl_sub_le z₀ φ z a).trans hz)
      have k2 := (abs_pos_sub_le z₀ φ z a).trans hz
      have k3 := abs_sub_abs_le_abs_sub (pos z₀ φ z) (pos z₀ φ a)
      have k4 := abs_le.1 hl
      have hnot : z ∉ B₀ ∪ B₁ := fun hzB => haB ((hmem a).2 ⟨ha, z,
        Finset.mem_filter.2 ⟨hzB, abs_le.2 ⟨by linarith [k1.1, k4.1], by linarith [k1.2, k4.2]⟩⟩, by rw [dist_comm]; linarith⟩)
      rw [Finset.mem_union, not_or] at hnot
      exact ⟨mem_slab.2 ⟨by linarith, by linarith [k1.1, k4.1], by linarith [k1.2, k4.2]⟩, hnot⟩
end
end E99Hoop
end

section -- E99Hoop.Cut.LowD
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem e_step (θ : ℝ) (k : ℕ) : e (θ + (k + 2 : ℕ) * (π / 3)) = e (θ + (k + 1 : ℕ) * (π / 3)) - e (θ + k * (π / 3)) := by
  have h := e_add_two_pi_div_three (θ + k * (π / 3))
  have h1 : θ + (k + 2 : ℕ) * (π / 3) = θ + k * (π / 3) + π / 3 + π / 3 := by
    push_cast
    ring
  have h2 : θ + (k + 1 : ℕ) * (π / 3) = θ + k * (π / 3) + π / 3 := by
    push_cast
    ring
  rw [h1, h2, h]
theorem e_opp (θ : ℝ) (k : ℕ) : e (θ + (k + 3 : ℕ) * (π / 3)) = -e (θ + k * (π / 3)) := by
  rw [← e_add_pi]
  congr 1
  push_cast
  ring
theorem cross_dir (θ : ℝ) (k : ℕ) : cross (e (θ + k * (π / 3))) (e (θ + (k + 1 : ℕ) * (π / 3))) = √3 / 2 := by
  rw [cross_e_e, ← Real.sin_pi_div_three]
  congr 1
  push_cast
  ring
def utri (θ : ℝ) (a : R2d) (k : ℕ) : Set R2d := convexHull ℝ {a, nbr θ a k, nbr θ a (k + 1)}
def utriSet (θ : ℝ) (a : R2d) (k : ℕ) : Set R2d := {a, nbr θ a k, nbr θ a (k + 1)}
theorem isCompact_utri (θ : ℝ) (a : R2d) (k : ℕ) : IsCompact (utri θ a k) :=
  Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)
theorem measurableSet_utri (θ : ℝ) (a : R2d) (k : ℕ) : MeasurableSet (utri θ a k) := (isCompact_utri θ a k).isClosed.measurableSet
theorem ori_utri (θ : ℝ) (a : R2d) (k : ℕ) : ori a (nbr θ a k) (nbr θ a (k + 1)) = √3 / 2 := by
  rw [ori, nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, cross_dir]
theorem ori_utri_pos (θ : ℝ) (a : R2d) (k : ℕ) : 0 < ori a (nbr θ a k) (nbr θ a (k + 1)) := by
  rw [ori_utri]
  positivity
theorem volume_utri (θ : ℝ) (a : R2d) (k : ℕ) : volume (utri θ a k) = ENNReal.ofReal (√3 / 4) := by
  rw [utri, volume_convexHull_tri, triArea_eq_ori, ori_utri, abs_of_pos (by positivity)]
  congr 1
  ring
theorem utriSet_second (θ : ℝ) (a : R2d) (k : ℕ) : utriSet θ (nbr θ a k) (k + 2) = utriSet θ a k := by
  have h1 : nbr θ (nbr θ a k) (k + 2) = nbr θ a (k + 1) := by
    rw [nbr, nbr, nbr, e_step]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
  have h2 : nbr θ (nbr θ a k) (k + 2 + 1) = a := by
    rw [nbr, nbr, show k + 2 + 1 = k + 3 from rfl, e_opp]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
  rw [utriSet, utriSet, h1, h2]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),
    fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
theorem utriSet_third (θ : ℝ) (a : R2d) (k : ℕ) : utriSet θ (nbr θ a (k + 1)) (k + 4) = utriSet θ a k := by
  have h1 : nbr θ (nbr θ a (k + 1)) (k + 4) = a := by
    rw [nbr, nbr, show k + 4 = k + 1 + 3 from rfl, e_opp]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
  have h2 : nbr θ (nbr θ a (k + 1)) (k + 4 + 1) = nbr θ a k := by
    rw [nbr, nbr, nbr, show k + 4 + 1 = k + 2 + 3 from rfl, e_opp, e_step]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
  rw [utriSet, utriSet, h1, h2]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))),
    fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)⟩
theorem utriSet_add_six (θ : ℝ) (a : R2d) (k : ℕ) : utriSet θ a (k + 6) = utriSet θ a k := by
  rw [utriSet, utriSet, nbr_add_six, show k + 6 + 1 = k + 1 + 6 by ring, nbr_add_six]
theorem utri_second (θ : ℝ) (a : R2d) (k : ℕ) : utri θ (nbr θ a k) (k + 2) = utri θ a k := congrArg (convexHull ℝ) (utriSet_second θ a k)
theorem utri_third (θ : ℝ) (a : R2d) (k : ℕ) : utri θ (nbr θ a (k + 1)) (k + 4) = utri θ a k := congrArg (convexHull ℝ) (utriSet_third θ a k)
theorem dist_le_of_mem_utri {θ : ℝ} {a z : R2d} {k : ℕ} (h : z ∈ utri θ a k) : dist z a ≤ 1 := by
  have h1 : utri θ a k ⊆ Metric.closedBall a 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro q (rfl | rfl | rfl)
    · simp
    · exact (dist_nbr _ _ _).le
    · exact (dist_nbr _ _ _).le
  exact h1 h
theorem countable_unitLattice (θ : ℝ) (o : R2d) : (unitLattice θ o).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ => o + ((p.1 : ℝ) • e θ + (p.2 : ℝ) • e (θ + π / 3))).mono ?_
  rintro p ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩
namespace Cut
variable {Q : Cut} {𝒯 : Finset (Finset R2d)} {d : R2d}
def Mid (Q : Cut) (d : R2d) (k : ℕ) : Prop := 0 < cross (e (Q.θ + k * (π / 3))) d * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3)))
theorem mid_iff (k : ℕ) : Q.Mid d k ↔ cross d (e (Q.θ + k * (π / 3))) * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) < 0 := by
  rw [Mid, cross_swap d (e (Q.θ + k * (π / 3))), neg_mul, neg_pos]
theorem mem_D {a z : R2d} : z ∈ Q.D d a ↔ ∃ k, Q.Mid d k ∧ z ∈ utri Q.θ a k := Iff.rfl
theorem D_eq (a : R2d) : Q.D d a = ⋃ k, ⋃ _ : Q.Mid d k, utri Q.θ a k := by
  ext z
  rw [mem_D]
  simp only [Set.mem_iUnion, exists_prop]
theorem lat_nbr {a : R2d} (ha : a ∈ Q.lat) (k : ℕ) : nbr Q.θ a k ∈ Q.lat := by
  have h1 := E99Hoop.nbr_mem Q.θ a k
  rwa [unitLattice_eq_of_mem ha] at h1
theorem measurableSet_D (a : R2d) : MeasurableSet (Q.D d a) := by
  rw [D_eq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_utri _ _ _
theorem measurableSet_lowD (d : R2d) : MeasurableSet (Q.lowD d) :=
  MeasurableSet.biUnion ((countable_unitLattice Q.θ Q.o).mono fun _ h => h.1) fun a _ => measurableSet_D a
theorem measurableSet_lowTri : MeasurableSet Q.lowTri := by
  have h : Q.lowTri = ⋃ a ∈ Q.lat, ⋃ k : ℕ, ⋃ _ : Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c, utri Q.θ a k := by
    ext z
    simp only [lowTri, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, utri, and_assoc]
  rw [h]
  exact MeasurableSet.biUnion (countable_unitLattice Q.θ Q.o) fun a _ => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_utri _ _ _
theorem measurableSet_upSet : MeasurableSet (Q.upSet 𝒯) :=
  Finset.measurableSet_biUnion _ fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet
theorem mid_cases {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : q - p ≠ 0) : p * q < 0 ∨ (q - p) * -p < 0 ∨ -q * -(q - p) < 0 := by
  rcases lt_or_gt_of_ne hp with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2 <;> rcases lt_or_gt_of_ne hpq with h3 | h3
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inr (Or.inl (by nlinarith))
theorem Skew.ne (h : Q.Skew d) (k : ℕ) : cross d (e (Q.θ + k * (π / 3))) ≠ 0 := by
  intro h0
  have := h.2 k
  rw [h0, abs_zero] at this
  norm_num at this
theorem utri_subset_D (h : Q.Skew d) (a : R2d) (k : ℕ) :
    utri Q.θ a k ⊆ Q.D d a ∨ utri Q.θ a k ⊆ Q.D d (nbr Q.θ a k) ∨ utri Q.θ a k ⊆ Q.D d (nbr Q.θ a (k + 1)) := by
  have e2 : cross d (e (Q.θ + (k + 2 : ℕ) * (π / 3))) = cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) - cross d (e (Q.θ + k * (π / 3))) := by
    rw [e_step, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]
  have e3 : ∀ j : ℕ, cross d (e (Q.θ + (j + 3 : ℕ) * (π / 3))) = -cross d (e (Q.θ + j * (π / 3))) := by
    intro j
    rw [e_opp, cross_neg_right]
  have h2 := h.ne (k + 2)
  rw [e2] at h2
  rcases mid_cases (h.ne k) (h.ne (k + 1)) h2 with h1 | h1 | h1
  · exact Or.inl fun z hz => mem_D.2 ⟨k, (mid_iff k).2 h1, hz⟩
  · refine Or.inr (Or.inl fun z hz => mem_D.2 ⟨k + 2, (mid_iff _).2 ?_, by rwa [utri_second]⟩)
    rw [show k + 2 + 1 = k + 3 from rfl, e2, e3]
    exact h1
  · refine Or.inr (Or.inr fun z hz => mem_D.2 ⟨k + 4, (mid_iff _).2 ?_, by rwa [utri_third]⟩)
    rw [show k + 4 + 1 = (k + 2) + 3 from rfl, show k + 4 = k + 1 + 3 from rfl, e3, e3, e2]
    exact h1
theorem lowTri_subset_lowD (h : Q.Skew d) : Q.lowTri ⊆ Q.lowD d := by
  rintro z ⟨a, ha, k, h1, h2, h3, hz⟩
  rcases utri_subset_D h a k with k1 | k1 | k1
  · exact Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨ha, h1⟩) (k1 hz)
  · exact Set.mem_biUnion (show nbr Q.θ a k ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨lat_nbr ha k, h2⟩) (k1 hz)
  · exact Set.mem_biUnion (show nbr Q.θ a (k + 1) ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨lat_nbr ha (k + 1), h3⟩) (k1 hz)
theorem dist_le_of_mem_D {a z : R2d} (h : z ∈ Q.D d a) : dist z a ≤ 1 := by
  obtain ⟨k, -, hz⟩ := mem_D.1 h
  exact dist_le_of_mem_utri hz
theorem lv_le_of_mem_lowD {z : R2d} (h : z ∈ Q.lowD d) : Q.lv z ≤ Q.c + 1 := by
  obtain ⟨a, ⟨-, ha⟩, hz⟩ := Set.mem_iUnion₂.1 h
  have h1 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z a)).2
  change Q.lv z - Q.lv a ≤ _ at h1
  linarith [dist_le_of_mem_D hz]
end Cut
theorem exists_coord (θ : ℝ) (o z : R2d) : ∃ X Y : ℝ, z = o + (X • e θ + Y • e (θ + π / 3)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hD : cross (e θ) (e (θ + π / 3)) = √3 / 2 := by rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
  have h1 : cross (e θ) (e (θ + π / 3)) • (z - o) = cross (z - o) (e (θ + π / 3)) • e θ + cross (e θ) (z - o) • e (θ + π / 3) := by
    apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
  rw [hD] at h1
  refine ⟨(√3 / 2)⁻¹ * cross (z - o) (e (θ + π / 3)), (√3 / 2)⁻¹ * cross (e θ) (z - o), ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, ← h1, inv_smul_smul₀ (by positivity)]
  abel
theorem nbr_zero (θ : ℝ) (a : R2d) : nbr θ a 0 = a + e θ := by
  rw [nbr, Nat.cast_zero, zero_mul, add_zero]
theorem nbr_one (θ : ℝ) (a : R2d) : nbr θ a 1 = a + e (θ + π / 3) := by
  rw [nbr, Nat.cast_one, one_mul]
theorem nbr_two (θ : ℝ) (a : R2d) : nbr θ a 2 = a + (e (θ + π / 3) - e θ) := by
  have h := e_step θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add, zero_add, Nat.cast_one, one_mul] at h
  rw [nbr, h]
theorem utriSet_type {θ : ℝ} {o a : R2d} (ha : a ∈ unitLattice θ o) (k : ℕ) :
    ∃ b ∈ unitLattice θ o, utriSet θ a k = utriSet θ b 0 ∨ utriSet θ a k = utriSet θ b 1 := by
  have hn : ∀ j, nbr θ a j ∈ unitLattice θ o := fun j => by
    have h1 := E99Hoop.nbr_mem θ a j
    rwa [unitLattice_eq_of_mem ha] at h1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k 6 with hk | hk
    · interval_cases k
      · exact ⟨a, ha, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inr rfl⟩
      · exact ⟨_, hn 3, Or.inl (by rw [← utriSet_third θ a 2, ← utriSet_add_six θ _ 0])⟩
      · exact ⟨_, hn 4, Or.inr (by rw [← utriSet_third θ a 3, ← utriSet_add_six θ _ 1])⟩
      · exact ⟨_, hn 4, Or.inl (by rw [← utriSet_second θ a 4, ← utriSet_add_six θ _ 0])⟩
      · exact ⟨_, hn 5, Or.inr (by rw [← utriSet_second θ a 5, ← utriSet_add_six θ _ 1])⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 6 + m = m + 6 by ring, utriSet_add_six]
      exact ih m (by omega)
theorem interior_type_zero {θ X Y i j : ℝ} {o : R2d}
    (h : o + (X • e θ + Y • e (θ + π / 3)) ∈ interior (convexHull ℝ (utriSet θ (o + (i • e θ + j • e (θ + π / 3))) 0))) :
    i < X ∧ j < Y ∧ X + Y < i + j + 1 := by
  have hD : 0 < cross (e θ) (e (θ + π / 3)) := by
    rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
    positivity
  obtain ⟨h1, h2, h3⟩ := (mem_interior_tri (ori_utri_pos θ _ 0)).1 h
  rw [zero_add, nbr_zero, nbr_one] at *
  generalize e θ = u at *
  generalize e (θ + π / 3) = v at *
  have e1 : ori (o + (i • u + j • v)) (o + (i • u + j • v) + u) (o + (X • u + Y • v)) = (Y - j) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : ori (o + (i • u + j • v) + u) (o + (i • u + j • v) + v) (o + (X • u + Y • v)) = (i + j + 1 - (X + Y)) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e3 : ori (o + (i • u + j • v) + v) (o + (i • u + j • v)) (o + (X • u + Y • v)) = (X - i) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have k1 := pos_of_mul_pos_left h1 hD.le
  have k2 := pos_of_mul_pos_left h2 hD.le
  have k3 := pos_of_mul_pos_left h3 hD.le
  exact ⟨by linarith, by linarith, by linarith⟩
theorem interior_type_one {θ X Y i j : ℝ} {o : R2d}
    (h : o + (X • e θ + Y • e (θ + π / 3)) ∈ interior (convexHull ℝ (utriSet θ (o + (i • e θ + j • e (θ + π / 3))) 1))) :
    X < i ∧ Y < j + 1 ∧ i + j < X + Y := by
  have hD : 0 < cross (e θ) (e (θ + π / 3)) := by
    rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
    positivity
  obtain ⟨h1, h2, h3⟩ := (mem_interior_tri (ori_utri_pos θ _ 1)).1 h
  rw [show 1 + 1 = 2 from rfl, nbr_one, nbr_two] at *
  generalize e θ = u at *
  generalize e (θ + π / 3) = v at *
  have e1 : ori (o + (i • u + j • v)) (o + (i • u + j • v) + v) (o + (X • u + Y • v)) = (i - X) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : ori (o + (i • u + j • v) + v) (o + (i • u + j • v) + (v - u)) (o + (X • u + Y • v)) = (j + 1 - Y) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e3 : ori (o + (i • u + j • v) + (v - u)) (o + (i • u + j • v)) (o + (X • u + Y • v)) = (X + Y - (i + j)) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have k1 := pos_of_mul_pos_left h1 hD.le
  have k2 := pos_of_mul_pos_left h2 hD.le
  have k3 := pos_of_mul_pos_left h3 hD.le
  exact ⟨by linarith, by linarith, by linarith⟩
theorem utriSet_eq_of_interior {θ : ℝ} {o a b z : R2d} (ha : a ∈ unitLattice θ o) (hb : b ∈ unitLattice θ o) {k l : ℕ}
    (h1 : z ∈ interior (utri θ a k)) (h2 : z ∈ interior (utri θ b l)) : utriSet θ a k = utriSet θ b l := by
  obtain ⟨X, Y, rfl⟩ := exists_coord θ o z
  obtain ⟨a', ⟨i, j, rfl⟩, ha'⟩ := utriSet_type ha k
  obtain ⟨b', ⟨m, n, rfl⟩, hb'⟩ := utriSet_type hb l
  change _ ∈ interior (convexHull ℝ (utriSet θ a k)) at h1
  change _ ∈ interior (convexHull ℝ (utriSet θ b l)) at h2
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rw [ha'] at h1 ⊢ <;> rw [hb'] at h2 ⊢
  · obtain ⟨p1, p2, p3⟩ := interior_type_zero h1
    obtain ⟨q1, q2, q3⟩ := interior_type_zero h2
    have k1 : i < m + 1 := by exact_mod_cast (show (i : ℝ) < m + 1 by linarith)
    have k2 : m < i + 1 := by exact_mod_cast (show (m : ℝ) < i + 1 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    rw [show i = m by omega, show j = n by omega]
  · exfalso
    obtain ⟨p1, p2, p3⟩ := interior_type_zero h1
    obtain ⟨q1, q2, q3⟩ := interior_type_one h2
    have k1 : i < m := by exact_mod_cast (show (i : ℝ) < m by linarith)
    have k2 : m < i + 2 := by exact_mod_cast (show (m : ℝ) < i + 2 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k5 : m + n < i + j + 1 := by exact_mod_cast (show (m : ℝ) + n < i + j + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    omega
  · exfalso
    obtain ⟨p1, p2, p3⟩ := interior_type_zero h2
    obtain ⟨q1, q2, q3⟩ := interior_type_one h1
    have k1 : m < i := by exact_mod_cast (show (m : ℝ) < i by linarith)
    have k3 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    have k5 : i + j < m + n + 1 := by exact_mod_cast (show (i : ℝ) + j < m + n + 1 by linarith)
    have k4 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    omega
  · obtain ⟨p1, p2, p3⟩ := interior_type_one h1
    obtain ⟨q1, q2, q3⟩ := interior_type_one h2
    have k1 : i < m + 1 := by exact_mod_cast (show (i : ℝ) < m + 1 by linarith)
    have k2 : m < i + 1 := by exact_mod_cast (show (m : ℝ) < i + 1 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    rw [show i = m by omega, show j = n by omega]
theorem aedisjoint_utri {θ : ℝ} {o a b : R2d} (ha : a ∈ unitLattice θ o) (hb : b ∈ unitLattice θ o) {k l : ℕ}
    (h : utriSet θ a k ≠ utriSet θ b l) : AEDisjoint volume (utri θ a k) (utri θ b l) := by
  have hsub : utri θ a k ∩ utri θ b l ⊆ frontier (utri θ a k) ∪ frontier (utri θ b l) := by
    rintro x ⟨hx1, hx2⟩
    by_cases h1 : x ∈ interior (utri θ a k)
    · exact Or.inr ⟨subset_closure hx2, fun h2 => h (utriSet_eq_of_interior ha hb h1 h2)⟩
    · exact Or.inl ⟨subset_closure hx1, h1⟩
  exact measure_mono_null hsub (measure_union_null ((convex_convexHull ℝ _).addHaar_frontier volume)
    ((convex_convexHull ℝ _).addHaar_frontier volume))
theorem exists_utri (θ : ℝ) (o z : R2d) : ∃ a ∈ unitLattice θ o, ∃ k, z ∈ utri θ a k := by
  obtain ⟨X, Y, rfl⟩ := exists_coord θ o z
  have hX := Int.floor_add_fract X
  have hY := Int.floor_add_fract Y
  have hα0 := Int.fract_nonneg X
  have hα1 := Int.fract_lt_one X
  have hβ0 := Int.fract_nonneg Y
  have hβ1 := Int.fract_lt_one Y
  rcases le_total (Int.fract X + Int.fract Y) 1 with h | h
  · refine ⟨o + ((⌊X⌋ : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, 0, ?_⟩
    have hs := subset_convexHull ℝ (utriSet θ (o + ((⌊X⌋ : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3))) 0)
    have h1 := comb3_mem (convex_convexHull ℝ _) (hs (Or.inl rfl)) (hs (Or.inr (Or.inl rfl))) (hs (Or.inr (Or.inr rfl)))
      (s := 1 - Int.fract X - Int.fract Y) (t := Int.fract X) (u := Int.fract Y) (by linarith) hα0 hβ0 (by ring)
    rw [zero_add, nbr_zero, nbr_one] at h1
    change _ ∈ convexHull ℝ (utriSet θ _ 0)
    convert h1 using 1
    nth_rewrite 1 [← hX, ← hY]
    module
  · refine ⟨o + (((⌊X⌋ + 1 : ℤ) : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, 1, ?_⟩
    have hs := subset_convexHull ℝ (utriSet θ (o + (((⌊X⌋ + 1 : ℤ) : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3))) 1)
    have h1 := comb3_mem (convex_convexHull ℝ _) (hs (Or.inl rfl)) (hs (Or.inr (Or.inl rfl))) (hs (Or.inr (Or.inr rfl)))
      (s := 1 - Int.fract Y) (t := Int.fract X + Int.fract Y - 1) (u := 1 - Int.fract X) (by linarith) (by linarith) (by linarith) (by ring)
    rw [show 1 + 1 = 2 from rfl, nbr_one, nbr_two] at h1
    change _ ∈ convexHull ℝ (utriSet θ _ 1)
    convert h1 using 1
    nth_rewrite 1 [← hX, ← hY]
    push_cast
    module
namespace Cut
variable {Q : Cut} {d : R2d}
theorem iUnion_D (h : Q.Skew d) : ⋃ a ∈ Q.lat, Q.D d a = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨a, ha, k, hz⟩ := exists_utri Q.θ Q.o z
  rcases utri_subset_D h a k with k1 | k1 | k1
  · exact Set.mem_biUnion ha (k1 hz)
  · exact Set.mem_biUnion (lat_nbr ha k) (k1 hz)
  · exact Set.mem_biUnion (lat_nbr ha (k + 1)) (k1 hz)
theorem mid_unique {a b : R2d} {k l : ℕ} (hk : Q.Mid d k) (hl : Q.Mid d l) (h : utriSet Q.θ a k = utriSet Q.θ b l) : a = b := by
  have key : ∀ (c : R2d) (j : ℕ), Q.Mid d j → ∃ x ∈ utriSet Q.θ c j, ∃ y ∈ utriSet Q.θ c j, cross d x < cross d c ∧ cross d c < cross d y := by
    intro c j hj
    have h1 : cross d (nbr Q.θ c j) = cross d c + cross d (e (Q.θ + j * (π / 3))) := cross_add_right _ _ _
    have h2 : cross d (nbr Q.θ c (j + 1)) = cross d c + cross d (e (Q.θ + (j + 1 : ℕ) * (π / 3))) := cross_add_right _ _ _
    rcases mul_neg_iff.1 ((mid_iff j).1 hj) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inl rfl), by rw [h2]; linarith, by rw [h1]; linarith⟩
    · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl), by rw [h1]; linarith, by rw [h2]; linarith⟩
  obtain ⟨x, hx, y, hy, h1, h2⟩ := key a k hk
  obtain ⟨x', hx', y', hy', h1', h2'⟩ := key b l hl
  rw [← h] at hx' hy'
  have hb : b ∈ utriSet Q.θ a k := h ▸ Or.inl rfl
  by_contra hne
  rw [utriSet] at hx hy hx' hy' hb
  generalize nbr Q.θ a k = p at *
  generalize nbr Q.θ a (k + 1) = q at *
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hx' hy' hb
  rcases hb with rfl | rfl | rfl
  · exact hne rfl
  all_goals
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> linarith
theorem aedisjoint_D {a b : R2d} (ha : a ∈ Q.lat) (hb : b ∈ Q.lat) (hab : a ≠ b) : AEDisjoint volume (Q.D d a) (Q.D d b) := by
  have hsub : Q.D d a ∩ Q.D d b ⊆ ⋃ (k : ℕ) (l : ℕ) (_ : Q.Mid d k ∧ Q.Mid d l), utri Q.θ a k ∩ utri Q.θ b l := by
    rintro z ⟨h1, h2⟩
    obtain ⟨k, hk, hz⟩ := mem_D.1 h1
    obtain ⟨l, hl, hz'⟩ := mem_D.1 h2
    simp only [Set.mem_iUnion]
    exact ⟨k, l, ⟨hk, hl⟩, hz, hz'⟩
  refine measure_mono_null hsub ?_
  simp only [measure_iUnion_null_iff]
  exact fun k l hkl => aedisjoint_utri ha hb fun h => hab (mid_unique hkl.1 hkl.2 h)
theorem mid_add_three (k : ℕ) : Q.Mid d (k + 3) ↔ Q.Mid d k := by
  rw [mid_iff, mid_iff, show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp, cross_neg_right, cross_neg_right, neg_mul_neg]
theorem exists_D_eq (h : Q.Skew d) : ∃ k : ℕ, Q.Mid d k ∧ ∀ a, Q.D d a = utri Q.θ a k ∪ utri Q.θ a (k + 3) := by
  have e2 : cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) = cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) - cross d (e (Q.θ + (0 : ℕ) * (π / 3))) := by
    rw [e_step, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]
  have e3 : cross d (e (Q.θ + (0 + 3 : ℕ) * (π / 3))) = -cross d (e (Q.θ + (0 : ℕ) * (π / 3))) := by
    rw [e_opp, cross_neg_right]
  have n0 := h.ne 0
  have n1 := h.ne (0 + 1)
  have n2 := h.ne (0 + 2)
  have m0 := mid_iff (Q := Q) (d := d) 0
  have m1 := mid_iff (Q := Q) (d := d) 1
  have m2 := mid_iff (Q := Q) (d := d) 2
  change _ ↔ cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) * cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) < 0 at m1
  change _ ↔ cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) * cross d (e (Q.θ + (0 + 3 : ℕ) * (π / 3))) < 0 at m2
  rw [e2] at m1 m2 n2
  rw [e3] at m2
  have huniq : ∃ r, Q.Mid d r ∧ ∀ s < 3, Q.Mid d s → s = r := by
    generalize cross d (e (Q.θ + (0 : ℕ) * (π / 3))) = p at *
    generalize cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) = q at *
    have x01 : ¬ (p * q < 0 ∧ q * (q - p) < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg q]
    have x02 : ¬ (p * q < 0 ∧ (q - p) * -p < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg p]
    have x12 : ¬ (q * (q - p) < 0 ∧ (q - p) * -p < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg (q - p)]
    rcases mid_cases n0 n1 n2 with h1 | h1 | h1
    · refine ⟨0, m0.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · rfl
      · exact absurd ⟨h1, m1.1 hm⟩ x01
      · exact absurd ⟨h1, m2.1 hm⟩ x02
    · refine ⟨2, m2.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · exact absurd ⟨m0.1 hm, h1⟩ x02
      · exact absurd ⟨m1.1 hm, h1⟩ x12
      · rfl
    · have h1 : q * (q - p) < 0 := by linarith
      refine ⟨1, m1.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · exact absurd ⟨m0.1 hm, h1⟩ x01
      · rfl
      · exact absurd ⟨h1, m2.1 hm⟩ x12
  obtain ⟨r, hr, hu⟩ := huniq
  have hmod : ∀ s m : ℕ, Q.Mid d (s + 3 * m) ↔ Q.Mid d s := by
    intro s m
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih, show s + 3 * (m + 1) = s + 3 * m + 3 by ring, mid_add_three]
  have htri : ∀ (a : R2d) (m : ℕ), utri Q.θ a (r + 3 * m) = utri Q.θ a r ∨ utri Q.θ a (r + 3 * m) = utri Q.θ a (r + 3) := by
    intro a m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m
        · exact Or.inl rfl
        · exact Or.inr rfl
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
        have h6 : utri Q.θ a (r + 3 * (2 + n)) = utri Q.θ a (r + 3 * n) := by
          rw [show r + 3 * (2 + n) = r + 3 * n + 6 by ring]
          exact congrArg (convexHull ℝ) (utriSet_add_six _ _ _)
        rw [h6]
        exact ih n (by omega)
  refine ⟨r, hr, fun a => ?_⟩
  ext z
  rw [mem_D]
  constructor
  · rintro ⟨k, hk, hz⟩
    have hk' : k % 3 = r := hu _ (Nat.mod_lt _ (by norm_num)) ((hmod (k % 3) (k / 3)).1 (by rwa [Nat.mod_add_div]))
    rw [← Nat.mod_add_div k 3, hk'] at hz
    rcases htri a (k / 3) with h1 | h1 <;> rw [h1] at hz
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨r, hr, hz⟩
    · exact ⟨r + 3, (mid_add_three r).2 hr, hz⟩
theorem volume_D (h : Q.Skew d) (a : R2d) : volume (Q.D d a) = ENNReal.ofReal (√3 / 2) := by
  obtain ⟨k, -, hk⟩ := exists_D_eq h
  have hne : utriSet Q.θ a k ≠ utriSet Q.θ a (k + 3) := by
    intro h1
    have h2 : nbr Q.θ a k ∈ utriSet Q.θ a (k + 3) := h1 ▸ Or.inr (Or.inl rfl)
    have hn := norm_e (Q.θ + k * (π / 3))
    rw [utriSet, nbr, nbr, nbr, show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp] at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, add_eq_left, add_right_inj] at h2
    rcases h2 with h2 | h2 | h2
    · rw [h2, norm_zero] at hn
      exact zero_ne_one hn
    · have h3 := cross_dir Q.θ k
      have h4 := congrArg (fun w => cross w (e (Q.θ + (k + 1 : ℕ) * (π / 3)))) h2
      simp only [cross_neg_left, h3] at h4
      have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
      linarith
    · have h3 := cross_dir Q.θ k
      rw [h2, cross_swap, cross_neg_right, cross_self] at h3
      have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
      linarith
  rw [hk, measure_union₀ (measurableSet_utri _ _ _).nullMeasurableSet
    (aedisjoint_utri (self_mem_unitLattice Q.θ a) (self_mem_unitLattice Q.θ a) hne), volume_utri, volume_utri,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring
end Cut
end
end E99Hoop
end

section -- E99Hoop.Cut.Path
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem lvl_add_e (z₀ : R2d) (φ : ℝ) (z : R2d) (α : ℝ) : lvl z₀ φ (z + e α) = lvl z₀ φ z + Real.sin (α - φ) := by
  rw [lvl_add, inner_e_e, ← Real.cos_sub_pi_div_two]
  congr 2
  ring
theorem pos_add_e (z₀ : R2d) (φ : ℝ) (z : R2d) (α : ℝ) : pos z₀ φ (z + e α) = pos z₀ φ z + Real.cos (α - φ) := by
  rw [pos_add, inner_e_e]
theorem lvl_add_smul_e (z₀ : R2d) (φ : ℝ) (z : R2d) (r α : ℝ) :
    lvl z₀ φ (z + r • e α) = lvl z₀ φ z + r * Real.sin (α - φ) := by
  rw [lvl_add, real_inner_smul_left, inner_e_e, ← Real.cos_sub_pi_div_two]
  congr 3
  ring
theorem e_sub_e_add (θ : ℝ) : e θ - e (θ + π / 3) = e (θ - π / 3) := by
  have h := e_add_two_pi_div_three (θ - π / 3)
  rw [sub_add_cancel] at h
  rw [h, sub_sub_cancel]
theorem rot_add_rot_neg (v : R2d) : rot (π / 3) v + rot (-(π / 3)) v = v := by
  rw [rot, rot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
  module
theorem sin_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 3) :
    0 ≤ Real.sin t ∧ 0 < Real.sin (t + π / 3) ∧ 0 < Real.sin (t + 2 * (π / 3)) ∧
      Real.sin (t + π / 3) = Real.sin t + Real.sin (t + 2 * (π / 3)) := by
  have hπ := Real.pi_pos
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩
  have h2 : Real.sin (t + 2 * (π / 3)) = Real.sin (π / 3 - t) := by
    rw [← Real.sin_pi_sub]
    congr 1
    ring
  rw [h2, Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]
  ring
theorem cos_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 3) :
    1 / 2 ≤ Real.cos t ∧ 1 / 2 ≤ Real.cos (t - π / 3) := by
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1.le
  · rw [← Real.cos_neg (t - π / 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
theorem exists_topLine (θ φ c : ℝ) (o z₀ : R2d) : ∃ Z : ℤ → R2d,
    (∀ j, Z j ∈ unitLattice θ o) ∧ (∀ j, dist (Z j) (Z (j + 1)) = 1) ∧ (∀ j, c - 1 < lvl z₀ φ (Z j) ∧ lvl z₀ φ (Z j) ≤ c) ∧
    (∀ j, 1 / 2 ≤ pos z₀ φ (Z (j + 1)) - pos z₀ φ (Z j) ∧ pos z₀ φ (Z (j + 1)) - pos z₀ φ (Z j) ≤ 1) ∧
    (∀ j, c < lvl z₀ φ (Z j + rot (π / 3) (Z (j + 1) - Z j))) ∧
    ∀ a ∈ unitLattice θ o, ∀ b ∈ unitLattice θ o, dist a b = 1 → lvl z₀ φ a ≤ c → lvl z₀ φ b ≤ c →
      c < lvl z₀ φ (a + rot (π / 3) (b - a)) → ∃ j, Z j = a ∧ Z (j + 1) = b := by
  obtain ⟨k, ⟨hk0, hk1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < π / 3 by positivity) (θ - φ) 0
  rw [← unitLattice_add_int_mul θ o k]
  rw [zsmul_eq_mul] at hk0 hk1
  generalize hθ : θ + k * (π / 3) = ψ
  have ht0 : 0 ≤ ψ - φ := by linarith
  have ht1 : ψ - φ < π / 3 := by linarith
  clear hθ hk0 hk1
  obtain ⟨s0, s1, s2, s3⟩ := sin_facts ht0 ht1
  obtain ⟨c0, c1⟩ := cos_facts ht0 ht1
  have r1 : ψ + π / 3 - φ = ψ - φ + π / 3 := by ring
  have r2 : ψ - π / 3 - φ = ψ - φ - π / 3 := by ring
  set S0 := Real.sin (ψ - φ) with hS0
  set S1 := Real.sin (ψ - φ + π / 3) with hS1
  set A : ℤ → ℤ → R2d := fun j n => o + ((j : ℝ) • e ψ + (n : ℝ) • e (ψ + π / 3)) with hA
  have hAl : ∀ j n, lvl z₀ φ (A j n) = lvl z₀ φ o + j * S0 + n * S1 := by
    intro j n
    simp only [hA]
    rw [← add_assoc, lvl_add_smul_e, lvl_add_smul_e, r1]
  have hu3 : ∀ z, lvl z₀ φ (z + e (ψ + π / 3)) = lvl z₀ φ z + S1 := fun z => by rw [lvl_add_e, r1]
  have hu1 : ∀ z, lvl z₀ φ (z + e ψ) = lvl z₀ φ z + S0 := fun z => lvl_add_e _ _ _ _
  set N : ℤ → ℤ := fun j => ⌊(c - lvl z₀ φ o - j * S0) / S1⌋ with hN
  have hN1 : ∀ j, (N j : ℝ) * S1 ≤ c - lvl z₀ φ o - j * S0 := fun j => (le_div_iff₀ s1).1 (Int.floor_le _)
  have hN2 : ∀ j, c - lvl z₀ φ o - j * S0 < (N j + 1) * S1 := fun j => (div_lt_iff₀ s1).1 (Int.lt_floor_add_one _)
  have hlow : ∀ j, lvl z₀ φ (A j (N j)) ≤ c := fun j => by rw [hAl]; linarith [hN1 j]
  have hhigh : ∀ j, c < lvl z₀ φ (A j (N j)) + S1 := fun j => by rw [hAl]; linarith [hN2 j]
  have huniq : ∀ j n, lvl z₀ φ (A j n) ≤ c → c < lvl z₀ φ (A j n) + S1 → n = N j := by
    intro j n h1 h2
    rw [hAl] at h1 h2
    symm
    rw [hN]
    refine Int.floor_eq_iff.2 ⟨(le_div_iff₀ s1).2 (by linarith), (div_lt_iff₀ s1).2 (by linarith)⟩
  have hstep : ∀ j, (A (j + 1) (N (j + 1)) = A j (N j) + e ψ ∧ lvl z₀ φ (A j (N j) + e ψ) ≤ c) ∨
      (A (j + 1) (N (j + 1)) = A j (N j) + e (ψ - π / 3) ∧ c < lvl z₀ φ (A j (N j) + e ψ)) := by
    intro j
    have k1 : A (j + 1) (N j) = A j (N j) + e ψ := by
      simp only [hA]
      push_cast
      module
    have k2 : A (j + 1) (N j - 1) = A j (N j) + e (ψ - π / 3) := by
      rw [← e_sub_e_add]
      simp only [hA]
      push_cast
      module
    rcases le_or_gt (lvl z₀ φ (A j (N j) + e ψ)) c with h | h
    · refine Or.inl ⟨?_, h⟩
      rw [← huniq (j + 1) (N j) (by rw [k1]; exact h) (by rw [k1, hu1]; linarith [hhigh j]), k1]
    · refine Or.inr ⟨?_, h⟩
      have k3 : lvl z₀ φ (A (j + 1) (N j - 1)) + S1 = lvl z₀ φ (A j (N j) + e ψ) := by
        rw [← k1, hAl, hAl]
        push_cast
        ring
      have k4 : lvl z₀ φ (A (j + 1) (N j - 1)) = lvl z₀ φ (A j (N j)) + (S0 - S1) := by
        rw [hAl, hAl]
        push_cast
        ring
      rw [← huniq (j + 1) (N j - 1) (by rw [k4]; linarith [hlow j]) (by rw [k3]; exact h), k2]
  have hS1le : S1 ≤ 1 := Real.sin_le_one _
  refine ⟨fun j => A j (N j), fun j => ⟨j, N j, rfl⟩, ?_, fun j => ⟨by linarith [hhigh j], hlow j⟩, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, dist_self_add_right, norm_e]
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, pos_add_e, add_sub_cancel_left]
    · exact ⟨c0, Real.cos_le_one _⟩
    · rw [r2]
      exact ⟨c1, Real.cos_le_one _⟩
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h, add_sub_cancel_left, rot_e]
    · rw [hu3]
      exact hhigh j
    · rw [sub_add_cancel]
      exact h'
  · intro a ha b hb hab hac hbc hap
    have hv := sub_mem_latVec hb ha
    have hn : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
    obtain ⟨n, hn6, hn⟩ := exists_e_of_mem_latVec hv hn
    have hb' : b = a + e (ψ + n * (π / 3)) := by rw [← hn, add_sub_cancel]
    rw [hn, rot_e, lvl_add_e] at hap
    rw [hb', lvl_add_e] at hbc
    have htop : c < lvl z₀ φ a + S1 → ∃ j, A j (N j) = a := by
      intro h
      obtain ⟨j, i, hji⟩ := ha
      have hji' : a = A j i := hji
      refine ⟨j, ?_⟩
      rw [← huniq j i (by rw [← hji']; exact hac) (by rw [← hji']; exact h), ← hji']
    have p3 : Real.sin (ψ - φ + π) = -S0 := Real.sin_add_pi _
    have p4 : Real.sin (ψ - φ + π / 3 + π) = -S1 := Real.sin_add_pi _
    have p5 : Real.sin (ψ - φ + 2 * (π / 3) + π) = -Real.sin (ψ - φ + 2 * (π / 3)) := Real.sin_add_pi _
    interval_cases n
    · rw [show ψ + ((0 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π / 3 by push_cast; ring] at hap
      obtain ⟨j, hj⟩ := htop hap
      have hb0 : b = a + e ψ := by rw [hb']; congr 2; push_cast; ring
      rw [show ψ + ((0 : ℕ) : ℝ) * (π / 3) - φ = ψ - φ by push_cast; ring] at hbc
      refine ⟨j, hj, ?_⟩
      dsimp only
      rcases hstep j with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h, hj, hb0]
      · rw [hj, hu1] at h
        linarith
    · exfalso
      rw [show ψ + ((1 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * (π / 3) by push_cast; ring] at hap
      rw [show ψ + ((1 : ℕ) : ℝ) * (π / 3) - φ = ψ - φ + π / 3 by push_cast; ring] at hbc
      linarith
    · exfalso
      rw [show ψ + ((2 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π by push_cast; ring] at hap
      linarith
    · exfalso
      rw [show ψ + ((3 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π / 3 + π by push_cast; ring] at hap
      linarith
    · exfalso
      rw [show ψ + ((4 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * (π / 3) + π by push_cast; ring] at hap
      linarith
    · rw [show ψ + ((5 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * π by push_cast; ring, Real.sin_add_two_pi] at hap
      obtain ⟨j, hj⟩ := htop (by linarith)
      have hb5 : b = a + e (ψ - π / 3) := by
        rw [hb', ← e_add_two_pi (ψ - π / 3)]
        congr 2
        push_cast
        ring
      refine ⟨j, hj, ?_⟩
      dsimp only
      rcases hstep j with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hj, hu1] at h
        linarith
      · rw [h, hj, hb5]
theorem exists_window {P : ℤ → ℝ} (hP : ∀ j, 1 / 2 ≤ P (j + 1) - P j ∧ P (j + 1) - P j ≤ 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    ∃ (i : ℤ) (m : ℕ), (-r ≤ P i ∧ P i < -r + 1) ∧ (r - 1 < P (i + m) ∧ P (i + m) ≤ r) ∧ ∀ j, -r ≤ P j → P j ≤ r → i ≤ j ∧ j ≤ i + m := by
  have hgrow : ∀ (i : ℤ) (n : ℕ), (n : ℝ) / 2 ≤ P (i + n) - P i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (hP (i + n)).1
      push_cast
      rw [← add_assoc]
      linarith
  have hgrow' : ∀ i j : ℤ, i ≤ j → ((j : ℝ) - i) / 2 ≤ P j - P i := by
    intro i j hij
    obtain ⟨n, rfl⟩ := Int.le.dest hij
    have := hgrow i n
    push_cast
    linarith
  have hmono : ∀ i j : ℤ, P i < P j → i < j := by
    intro i j h
    by_contra hij
    have h1 := hgrow' j i (not_lt.1 hij)
    have h2 : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 hij
    linarith
  have hup : ∀ x : ℝ, ∃ j, x ≤ P j := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * (x - P 0))
    refine ⟨0 + n, ?_⟩
    linarith [hgrow 0 n]
  have hdown : ∀ x : ℝ, ∃ j, P j < x := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (P 0 - x))
    refine ⟨-n, ?_⟩
    have h := hgrow (-n) n
    rw [neg_add_cancel] at h
    linarith
  obtain ⟨i, hi, himin⟩ : ∃ i, -r ≤ P i ∧ ∀ j, -r ≤ P j → i ≤ j := by
    obtain ⟨b, hb⟩ := hdown (-r)
    exact Int.exists_least_of_bdd ⟨b, fun j hj => (hmono b j (by linarith)).le⟩ (hup (-r))
  obtain ⟨k, hk, hkmax⟩ : ∃ k, P k ≤ r ∧ ∀ j, P j ≤ r → j ≤ k := by
    obtain ⟨b, hb⟩ := hup (r + 1)
    obtain ⟨j, hj⟩ := hdown r
    exact Int.exists_greatest_of_bdd ⟨b, fun j hj => (hmono j b (by linarith)).le⟩ ⟨j, hj.le⟩
  have hi1 : P i < -r + 1 := by
    by_contra h
    have h1 := (hP (i - 1)).2
    rw [sub_add_cancel] at h1
    have := himin (i - 1) (by linarith)
    linarith
  have hk1 : r - 1 < P k := by
    by_contra h
    have := hkmax (k + 1) (by linarith [(hP k).2])
    linarith
  obtain ⟨m, hm⟩ := Int.le.dest (hkmax i (by linarith))
  refine ⟨i, m, ⟨hi, hi1⟩, ?_, fun j h1 h2 => ⟨himin j h1, ?_⟩⟩
  · rw [hm]
    exact ⟨hk1, hk⟩
  · rw [hm]
    exact hkmax j h2
namespace Cut
theorem TopPath.grow {Q : Cut} {z : ℕ → R2d} {m : ℕ} (h : Q.TopPath z m) {i : ℕ} :
    ∀ n : ℕ, i + n ≤ m → (n : ℝ) / 2 ≤ Q.ps (z (i + n)) - Q.ps (z i) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := h.forth (i + n) (by omega)
    rw [← add_assoc]
    push_cast
    linarith
theorem exists_topPath (Q : Cut) (hℓ : 1 ≤ Q.ℓ) : ∃ (z : ℕ → R2d) (m : ℕ), Q.TopPath z m ∧ (m : ℝ) ≤ 2 * Q.ℓ ∧
    ∀ a ∈ Q.lat, ∀ b ∈ Q.lat, dist a b = 1 → Q.lv a ≤ Q.c → Q.lv b ≤ Q.c → Q.c < Q.lv (a + rot (π / 3) (b - a)) →
      |Q.ps a| ≤ Q.ℓ / 2 → |Q.ps b| ≤ Q.ℓ / 2 → ∃ j < m, z j = a ∧ z (j + 1) = b := by
  obtain ⟨Z, h1, h2, h3, h4, h5, h6⟩ := exists_topLine Q.θ Q.φ Q.c Q.o Q.z₀
  obtain ⟨i, m, hi, hm, hw⟩ := exists_window (P := fun j => Q.ps (Z j)) h4 (r := Q.ℓ / 2) (by linarith)
  have hs : ∀ j : ℕ, i + ((j + 1 : ℕ) : ℤ) = i + j + 1 := fun j => by push_cast; ring
  have hT : Q.TopPath (fun j => Z (i + j)) m :=
    { site := fun j _ => h1 _
      step := fun j _ => by
        rw [hs]
        exact h2 _
      level := fun j _ => h3 _
      forth := fun j _ => by
        rw [hs]
        exact (h4 _).1
      apex := fun j _ => by
        rw [hs]
        exact h5 _
      first := by simpa using hi
      last := hm }
  refine ⟨_, m, hT, ?_, ?_⟩
  · have h := hT.grow (i := 0) m (by omega)
    rw [zero_add] at h
    linarith [hT.first.1, hT.last.2]
  · intro a ha b hb hab hac hbc hap hpa hpb
    obtain ⟨j, rfl, rfl⟩ := h6 a ha b hb hab hac hbc hap
    obtain ⟨n, hn⟩ := Int.le.dest (hw j (abs_le.1 hpa).1 (abs_le.1 hpa).2).1
    have h7 := (hw (j + 1) (abs_le.1 hpb).1 (abs_le.1 hpb).2).2
    refine ⟨n, by omega, ?_, ?_⟩
    · rw [hn]
    · rw [hs, hn]
theorem TopPath.right {Q : Cut} {z : ℕ → R2d} {m : ℕ} (h : Q.TopPath z m) {j : ℕ} (hj : j < m) :
    Q.lv (z j + rot (-(π / 3)) (z (j + 1) - z j)) < Q.c := by
  have h1 := h.apex j hj
  have h2 := (h.level j hj.le).2
  have h3 := (h.level (j + 1) hj).2
  have h4 := lvl_add Q.z₀ Q.φ (z j) (z (j + 1) - z j)
  rw [add_sub_cancel] at h4
  have h5 := congrArg (fun v => inner ℝ v (e (Q.φ + π / 2))) (rot_add_rot_neg (z (j + 1) - z j))
  simp only [inner_add_left] at h5
  simp only [Cut.lv] at h1 h2 h3 ⊢
  rw [lvl_add] at h1 ⊢
  linarith
theorem TopPath.injOn {Q : Cut} {z : ℕ → R2d} {m : ℕ} (h : Q.TopPath z m) : Set.InjOn z (Set.Iic m) := by
  have key : ∀ i j : ℕ, i < j → j ≤ m → z i ≠ z j := by
    intro i j hij hj he
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h1 := h.grow (i := i) (n + 1) (by omega)
    rw [← add_assoc, ← he, sub_self] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  intro i hi j hj he
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (key i j h1 hj)
  · exact h1
  · exact absurd he.symm (key j i h1 hi)
theorem TopPath.end_to_end {Q : Cut} {z : ℕ → R2d} {m : ℕ} (h : Q.TopPath z m) : ‖z m - z 0 - Q.ℓ • e Q.φ‖ ≤ 4 := by
  have h1 := dist_sq_pos_lvl Q.z₀ Q.φ (z m) (z 0 + Q.ℓ • e Q.φ)
  have h2 : pos Q.z₀ Q.φ (z 0 + Q.ℓ • e Q.φ) = Q.ps (z 0) + Q.ℓ := by
    rw [pos_add, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have h3 : lvl Q.z₀ Q.φ (z 0 + Q.ℓ • e Q.φ) = Q.lv (z 0) := by
    rw [lvl_add_smul_e, sub_self, Real.sin_zero, mul_zero, add_zero]
  rw [h2, h3, dist_eq_norm, ← sub_sub] at h1
  obtain ⟨a1, a2⟩ := h.first
  obtain ⟨b1, b2⟩ := h.last
  obtain ⟨c1, c2⟩ := h.level 0 (Nat.zero_le _)
  obtain ⟨d1, d2⟩ := h.level m le_rfl
  have k1 : (Q.ps (z m) - (Q.ps (z 0) + Q.ℓ)) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have k2 : (Q.lv (z m) - Q.lv (z 0)) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  linarith
end Cut
end
end E99Hoop
end

section -- E99Hoop.Cut.Separate
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem Cut.Above.one_le_dist {Q : Cut} {p a y v : R2d} {δ ρ : ℝ} (hp : Q.Above p) (ha : a ∈ Q.lat) (hac : Q.lv a ≤ Q.c) (hδ : 0 ≤ δ)
    (hρ : ρ ≤ 2) (hy : ‖a + v - y - δ • e (Q.φ + π / 2)‖ ≤ ρ) (hroom : (1 + Q.σ + ρ) ^ 2 ≤ 1 + δ ^ 2) : 1 ≤ dist (p + v) y := by
  set n := e (Q.φ + π / 2) with hn
  set w := a + v - y - δ • n with hw
  have hn1 : ‖n‖ = 1 := norm_e _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  rcases hp with h | ⟨x, hx, hd, hxc⟩
  ·
    have e1 : p + v - y = (p - a) + δ • n + w := by
      rw [hw]
      abel
    have h1 : inner ℝ (p + v - y) n = (Q.lv p - Q.lv a) + δ + inner ℝ w n := by
      rw [e1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1, ← lvl_sub]
      ring
    have h2 := abs_le.1 (abs_real_inner_le_norm w n)
    rw [hn1, mul_one] at h2
    have h3 := (le_abs_self _).trans (abs_real_inner_le_norm (p + v - y) n)
    rw [hn1, mul_one, h1] at h3
    rw [dist_eq_norm]
    linarith [h2.1]
  ·
    set u := x - a with hu
    have hun : 0 < (inner ℝ u n : ℝ) := by
      rw [hu, hn, ← lvl_sub Q.z₀ Q.φ]
      have h1 : Q.c < lvl Q.z₀ Q.φ x := hxc
      have h2 : lvl Q.z₀ Q.φ a ≤ Q.c := hac
      linarith
    have hu1 : 1 ≤ ‖u‖ := by
      rw [hu, ← dist_eq_norm]
      refine sep_unitLattice Q.θ Q.o x hx a ha ?_
      rintro rfl
      exact absurd hxc (not_lt.2 hac)
    have h1 : 1 + δ ^ 2 ≤ ‖u + δ • n‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hn1, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hδ hun.le]
    have h2 : 1 + Q.σ + ρ ≤ ‖u + δ • n‖ := le_of_sq_le_sq (hroom.trans h1) (norm_nonneg _)
    have e1 : u + δ • n = (p + v - y) - ((p - x) + w) := by
      rw [hu, hw]
      abel
    have h3 := norm_sub_le (p + v - y) ((p - x) + w)
    have h4 := norm_add_le (p - x) w
    rw [← e1] at h3
    rw [dist_eq_norm] at hd ⊢
    linarith
theorem room_five {σ ε δ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ ε) (h2 : ε ≤ 1 / 1024) (h3 : δ ^ 2 = 16 * ε) : (1 + σ + 2 * ε) ^ 2 ≤ 1 + δ ^ 2 := by
  rw [h3]
  have h4 : 1 + σ + 2 * ε ≤ 1 + 3 * ε := by linarith
  have h5 : (1 + σ + 2 * ε) ^ 2 ≤ (1 + 3 * ε) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith
theorem room_six {σ η δ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ η) (h2 : η ≤ 1 / 1024) (h3 : δ ^ 2 = 64 * η) : (1 + σ + 22 * η) ^ 2 ≤ 1 + δ ^ 2 := by
  rw [h3]
  have h4 : 1 + σ + 22 * η ≤ 1 + 23 * η := by linarith
  have h5 : (1 + σ + 22 * η) ^ 2 ≤ (1 + 23 * η) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith
end
end E99Hoop
end

section -- E99Hoop.Exchange.RimWindow
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {o : R2d}
namespace RimWin
theorem wpos_inner (A : Finset R2d) (o : R2d) (x : ℝ) (z : R2d) : wpos A o x z = inner ℝ (z - o) (e (x - π / 2)) := by
  rw [wpos, pos, ← sub_sub, inner_sub_left, real_inner_smul_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, mul_zero, sub_zero]
theorem wlvl_inner (A : Finset R2d) (o : R2d) (x : ℝ) (z : R2d) : wlvl A o x z + radius A = inner ℝ (z - o) (e x) := by
  rw [wlvl, lvl, ← sub_sub, inner_sub_left, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero, mul_one, sub_add_cancel]
theorem inner_window (A : Finset R2d) (o : R2d) (x ψ : ℝ) (z : R2d) :
    inner ℝ (z - o) (e ψ) = wpos A o x z * Real.sin (x - ψ) + (wlvl A o x z + radius A) * Real.cos (x - ψ) := by
  have h := Real.sin_sq_add_cos_sq x
  rw [wpos_inner, wlvl_inner, Real.sin_sub, Real.cos_sub]
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  linear_combination (-((z - o) 0 * Real.cos ψ + (z - o) 1 * Real.sin ψ)) * h
theorem abs_inner_e_le (w : R2d) (ψ : ℝ) : |inner ℝ w (e ψ)| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm w (e ψ)
  rwa [norm_e, mul_one] at h
theorem abs_inner_sub_le (o p q : R2d) (ψ : ℝ) : |inner ℝ (p - o) (e ψ) - inner ℝ (q - o) (e ψ)| ≤ dist p q := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right, dist_eq_norm]
  exact abs_inner_e_le _ _
theorem norm_le_frame (γ : ℝ) (w : R2d) {a b : ℝ} (ha : |inner ℝ w (e γ)| ≤ a) (hb : |inner ℝ w (e (γ + π / 2))| ≤ b) : ‖w‖ ≤ a + b := by
  have h := Real.sin_sq_add_cos_sq γ
  have h1 : ‖w‖ ^ 2 = inner ℝ w (e γ) ^ 2 + inner ℝ w (e (γ + π / 2)) ^ 2 := by
    rw [norm_sq_eq]
    simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(w 0 ^ 2 + w 1 ^ 2)) * h
  have a0 := (abs_nonneg _).trans ha
  have b0 := (abs_nonneg _).trans hb
  have h2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h3 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h4 : ‖w‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [h1, add_sq]
    linarith [mul_nonneg a0 b0]
  exact (abs_le.1 (abs_le_of_sq_le_sq h4 (add_nonneg a0 b0))).2
theorem le_mul_radius {ε M : ℝ} (hε : 0 < ε) (hD : 2 * M / ε ≤ Metric.diam (A : Set R2d)) : M ≤ ε * radius A := by
  rw [div_le_iff₀ hε] at hD
  rw [radius]
  linarith
theorem corner_near {ε M : ℝ} (hε : 0 < ε) : ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ),
    Hoop A k v → RoundAt A o → IsPolar A v α o φ → D₀ ≤ Metric.diam (A : Set R2d) → ∀ (i : ℤ) (z : R2d), dist z (v (i : ZMod k)) ≤ M → ∀ ψ : ℝ,
      |inner ℝ (z - o) (e ψ) - radius A * Real.cos (α i - π / 2 - ψ)| ≤ ε * radius A := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨D₁, hD1, hD2⟩ := RimBlock.exists_diam hε3
  refine ⟨max D₁ (max (2 * M / (ε / 3)) ((33 / 5 / ε) ^ 2)), hD1.trans (le_max_left _ _), fun A k v α o φ h ho hφ hD i z hz ψ => ?_⟩
  have d1 := hD2 _ ((le_max_left _ _).trans hD)
  have d2 : M ≤ ε / 3 * radius A := le_mul_radius hε3 (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have d3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  have d4 : 11 / 10 * √(Metric.diam (A : Set R2d)) ≤ ε / 3 * radius A := by
    have k1 : 33 / 5 / ε ≤ √(Metric.diam (A : Set R2d)) := Real.le_sqrt_of_sq_le d3
    rw [div_le_iff₀ hε] at k1
    have k2 := mul_le_mul_of_nonneg_right k1 (Real.sqrt_nonneg (Metric.diam (A : Set R2d)))
    have k3 := Real.mul_self_sqrt (Metric.diam_nonneg (s := (A : Set R2d)))
    rw [radius]
    linear_combination k2 / 6 + ε / 6 * k3
  have hR : 0 ≤ radius A := by
    rw [radius]
    linarith [Metric.diam_nonneg (s := (A : Set R2d))]
  have r1 : Metric.diam (A : Set R2d) / 2 - 11 / 10 * √(Metric.diam (A : Set R2d)) ≤ ‖v (i : ZMod k) - o‖ := by
    rw [← dist_eq_norm]
    exact ho.le_dist_frontier (h.segment_subset_frontier _ (left_mem_segment ℝ _ _))
  have r2 : ‖v (i : ZMod k) - o‖ ≤ Metric.diam (A : Set R2d) / 2 + 11 / 10 * √(Metric.diam (A : Set R2d)) := by
    rw [← dist_eq_norm]
    exact ho.outer _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem _)))
  have r3 : |‖v (i : ZMod k) - o‖ - radius A| ≤ ε / 3 * radius A := by
    rw [abs_le]
    rw [radius] at d4 ⊢
    constructor <;> linarith
  have e1 : inner ℝ (z - o) (e ψ) = inner ℝ (z - v (i : ZMod k)) (e ψ) + ‖v (i : ZMod k) - o‖ * Real.cos (φ i - ψ) := by
    have k1 : z - o = (z - v (i : ZMod k)) + (v (i : ZMod k) - o) := by abel
    rw [k1, inner_add_left]
    congr 1
    rw [hφ.polar i, real_inner_smul_left, inner_e_e, norm_smul, norm_e, norm_norm, mul_one]
  have e2 : |inner ℝ (z - v (i : ZMod k)) (e ψ)| ≤ ε / 3 * radius A := by
    refine (abs_inner_e_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact hz.trans d2
  have e3 : |(‖v (i : ZMod k) - o‖ - radius A) * Real.cos (φ i - ψ)| ≤ ε / 3 * radius A := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans r3
  have e4 : |radius A * (Real.cos (φ i - ψ) - Real.cos (α i - π / 2 - ψ))| ≤ ε / 3 * radius A := by
    rw [abs_mul, abs_of_nonneg hR, mul_comm (ε / 3)]
    refine mul_le_mul_of_nonneg_left ?_ hR
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (hφ.near i).trans d1
  rw [e1]
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 e3
  have a4 := abs_le.1 e4
  rw [abs_le]
  constructor <;> linarith
theorem near_wpos {ε a x : ℝ} {z : R2d} (h : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ ε * radius A) :
    |wpos A o x z + radius A * Real.sin (a - π / 2 - x)| ≤ ε * radius A := by
  have h1 := h (x - π / 2)
  rwa [← wpos_inner A, show a - π / 2 - (x - π / 2) = a - π / 2 - x + π / 2 by ring, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at h1
theorem near_wlvl {ε a x : ℝ} {z : R2d} (h : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ ε * radius A) :
    |wlvl A o x z + radius A - radius A * Real.cos (a - π / 2 - x)| ≤ ε * radius A := by
  rw [wlvl_inner]
  exact h x
theorem exists_reduced (ω : ℝ) : ∃ m : ℤ, |ω - 2 * π * m| ≤ π := by
  refine ⟨round (ω / (2 * π)), ?_⟩
  have h1 := abs_sub_round (ω / (2 * π))
  have h2 : ω - 2 * π * round (ω / (2 * π)) = 2 * π * (ω / (2 * π) - round (ω / (2 * π))) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π)
  linarith
theorem sin_reduce (ω : ℝ) (m : ℤ) : Real.sin (ω - 2 * π * m) = Real.sin ω := by
  rw [mul_comm (2 * π)]
  exact Real.sin_sub_int_mul_two_pi ω m
theorem cos_reduce (ω : ℝ) (m : ℤ) : Real.cos (ω - 2 * π * m) = Real.cos ω := by
  rw [mul_comm (2 * π)]
  exact Real.cos_sub_int_mul_two_pi ω m
theorem le_sin_half {ρ h : ℝ} (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) : ρ / 2 - h * ρ / 100 ≤ Real.sin (ρ / 2) := by
  have h2 := Real.sin_gt_sub_cube (x := ρ / 2) (by linarith)
  have h3 : ρ * ρ ≤ h / 10 * (1 / 80) := mul_le_mul ρ1 (by linarith) ρ0.le (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 ρ0.le
  have h5 : (ρ / 2) ^ 3 / 6 = ρ * ρ * ρ / 48 := by ring
  have h6 : 0 ≤ h * ρ := mul_nonneg (by linarith) ρ0.le
  rw [h5] at h2
  linarith
theorem le_sin {ρ t : ℝ} (ρ0 : 0 < ρ) (t1 : ρ / 2 ≤ t) (t2 : t ≤ π - ρ / 2) : Real.sin (ρ / 2) ≤ Real.sin t := by
  rcases le_total t (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h t1
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
theorem le_abs_sin {ρ ω : ℝ} (ρ0 : 0 < ρ) (hω : ∀ m : ℤ, ρ / 2 ≤ |ω - 2 * π * m|) (hc : 0 < Real.cos ω) : Real.sin (ρ / 2) ≤ |Real.sin ω| := by
  obtain ⟨m, hm⟩ := exists_reduced ω
  have h1 := hω m
  rw [← sin_reduce ω m, Real.abs_sin_eq_sin_abs_of_abs_le_pi hm]
  rw [← cos_reduce ω m, ← Real.cos_abs] at hc
  refine le_sin ρ0 h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have h2 : |ω - 2 * π * m| < π / 2 := by
    by_contra h3
    rw [not_lt] at h3
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [pi_pos])]
  linarith
def Cone (A : Finset R2d) (o : R2d) (S h ρ x : ℝ) (p : R2d) : Prop :=
  |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p
theorem Cone.one_le {S h ρ x : ℝ} {p : R2d} (hp : Cone A o S h ρ x p) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (hS0 : 0 ≤ S)
    (hS : S + 2 ≤ h * ρ / 10 * radius A) {c t : ℝ} (hc : |c| ≤ 1) (t1 : ρ / 2 ≤ t) (t2 : t ≤ π - ρ / 2) :
    1 ≤ (wlvl A o x p + radius A) * Real.sin t + wpos A o x p * c := by
  obtain ⟨p1, p2⟩ := hp
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have hR : 0 < radius A := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ h * ρ / 10) hcon
    linarith
  have s1 := (le_sin_half h1 ρ0 ρ1).trans (le_sin ρ0 t1 t2)
  have s2 : |wpos A o x p * c| ≤ radius A * ρ * (1 / 2 - h) + S + 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans p1
  have s3 := (abs_le.1 s2).1
  have hρ : ρ ≤ 1 / 80 := by linarith
  have u1 : h * ρ ≤ 1 / 640 := by
    calc h * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul h1 hρ ρ0.le (by norm_num)
      _ = _ := by norm_num
  have u2 : 0 ≤ ρ / 2 - h * ρ / 100 := by
    have := mul_le_mul_of_nonneg_right h1 ρ0.le
    linarith
  have u3 : radius A * (1 - 4 * (h * ρ)) * (ρ / 2 - h * ρ / 100) ≤ (wlvl A o x p + radius A) * Real.sin t :=
    mul_le_mul (by linarith) s1 u2 (by linarith [mul_le_mul_of_nonneg_left u1 hR.le])
  have u4 : ρ / 2 - 4 / 100 * (h * ρ) ≤ (1 - 4 * (h * ρ)) * (ρ / 2 - h * ρ / 100) := by
    have := mul_le_mul_of_nonneg_left hρ hh.le
    linarith [mul_nonneg hh.le hh.le]
  have u5 := mul_le_mul_of_nonneg_left u4 hR.le
  have u6 : 0 ≤ radius A * (h * ρ) := by positivity
  linarith
theorem cone_apart_aux {S h ρ ρ' x x' : ℝ} {p q : R2d} (hp : Cone A o S h ρ x p) (hq : Cone A o S h ρ' x' q) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (ρ0' : 0 < ρ') (ρ1' : ρ' ≤ h / 10) (hS0 : 0 ≤ S) (hS : S + 2 ≤ h * ρ / 10 * radius A)
    (hS' : S + 2 ≤ h * ρ' / 10 * radius A) (m : ℤ) (d1 : (ρ + ρ') / 2 ≤ x - x' - 2 * π * m) (d2 : x - x' - 2 * π * m ≤ π / 2) : 1 ≤ dist p q := by
  have hpi := Real.pi_gt_three
  have a1 := abs_inner_sub_le o p q (x - ρ / 2 + π / 2)
  have b1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := -Real.cos (ρ / 2)) (t := ρ / 2) (by rw [abs_neg]; exact Real.abs_cos_le_one _) le_rfl (by linarith)
  have b2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := Real.cos (x - x' - 2 * π * m - ρ / 2)) (t := x - x' - 2 * π * m - ρ / 2)
    (Real.abs_cos_le_one _) (by linarith) (by linarith)
  have c1 : inner ℝ (p - o) (e (x - ρ / 2 + π / 2)) = (wlvl A o x p + radius A) * Real.sin (ρ / 2) + wpos A o x p * -Real.cos (ρ / 2) := by
    rw [inner_window A o x, show x - (x - ρ / 2 + π / 2) = ρ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    ring
  have c2 : inner ℝ (q - o) (e (x - ρ / 2 + π / 2)) = -((wlvl A o x' q + radius A) * Real.sin (x - x' - 2 * π * m - ρ / 2) +
      wpos A o x' q * Real.cos (x - x' - 2 * π * m - ρ / 2)) := by
    have k1 : x' - (x - ρ / 2 + π / 2) = -(x - x' - 2 * π * m - ρ / 2 + π / 2) - 2 * π * m := by ring
    rw [inner_window A o x', k1, sin_reduce, cos_reduce, Real.sin_neg, Real.cos_neg, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  rw [c1, c2] at a1
  have a2 := (abs_le.1 a1).2
  linarith
theorem cone_apart {S h ρ ρ' x x' : ℝ} {p q : R2d} (hp : Cone A o S h ρ x p) (hq : Cone A o S h ρ' x' q) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (ρ0' : 0 < ρ') (ρ1' : ρ' ≤ h / 10) (hS0 : 0 ≤ S) (hS : S + 2 ≤ h * ρ / 10 * radius A)
    (hS' : S + 2 ≤ h * ρ' / 10 * radius A) (hx : ∀ m : ℤ, (ρ + ρ') / 2 ≤ |x - x' - 2 * π * m|) : 1 ≤ dist p q := by
  have hpi := Real.pi_gt_three
  obtain ⟨m, hm⟩ := exists_reduced (x - x')
  have hxm := hx m
  rcases le_total |x - x' - 2 * π * m| (π / 2) with hn | hf
  · rcases le_total 0 (x - x' - 2 * π * m) with hs | hs
    · rw [abs_of_nonneg hs] at hxm hn
      exact cone_apart_aux hp hq h0 h1 ρ0 ρ1 ρ0' ρ1' hS0 hS hS' m hxm hn
    · rw [abs_of_nonpos hs] at hxm hn
      rw [dist_comm]
      refine cone_apart_aux hq hp h0 h1 ρ0' ρ1' ρ0 ρ1 hS0 hS' hS (-m) ?_ ?_ <;> push_cast <;> linarith
  ·
    have hc : Real.cos (x - x') ≤ 0 := by
      rw [← cos_reduce _ m, ← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hf (by linarith)
    have hc' : Real.cos (x' - x) ≤ 0 := by rwa [← Real.cos_neg, neg_sub]
    have b1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := -Real.sin (x - x')) (t := π / 2) (by rw [abs_neg]; exact Real.abs_sin_le_one _) (by linarith)
      (by linarith)
    have b2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := -Real.sin (x' - x)) (t := π / 2) (by rw [abs_neg]; exact Real.abs_sin_le_one _) (by linarith)
      (by linarith)
    have l1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := 0) (t := π / 2) (by simp) (by linarith) (by linarith)
    have l2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := 0) (t := π / 2) (by simp) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two, mul_one] at b1 b2 l1 l2
    rw [mul_zero, add_zero] at l1 l2
    have a1 := (abs_le.1 (abs_inner_sub_le o p q x)).2
    have a2 := (abs_le.1 (abs_inner_sub_le o p q x')).1
    rw [← wlvl_inner A o x p, inner_window A o x' x q] at a1
    rw [← wlvl_inner A o x' q, inner_window A o x x' p] at a2
    have n1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ wlvl A o x p + radius A) hc
    have n2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ wlvl A o x' q + radius A) hc'
    linarith
theorem dist_corner_le {N j : ℕ} {B η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hB : 0 ≤ B) {p : R2d} (p1 : 1 ≤ bf v α N η j p 0) (p2 : bf v α N η j p 0 ≤ N - 1)
    (p3 : -B ≤ bf v α N η j p 1) (p4 : bf v α N η j p 1 ≤ 0) : dist p (bv v N j) ≤ N + B + 8 := by
  rw [RimBlock.bf_zero] at p1 p2
  rw [RimBlock.bf_one] at p3 p4
  rw [dist_eq_norm]
  have h := norm_le_frame (bd α N j) (p - bv v N j) (a := N) (b := B + 1) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith
theorem rim_apart {S h ρ x a : ℝ} {p q : R2d} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (hS0 : 0 ≤ S)
    (hS : S + 2 ≤ h * ρ / 10 * radius A) (hp : ∀ ψ : ℝ, |inner ℝ (p - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ h * ρ / 10 * radius A)
    (ha : ∀ m : ℤ, ρ / 2 ≤ |a - π / 2 - x - 2 * π * m|) (hq : Cone A o S h ρ x q) : 1 ≤ dist p q := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q1, q2⟩ := hq
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have hR : 0 < radius A := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ h * ρ / 10) hcon
    linarith
  have u1 : h * ρ ≤ 1 / 640 := by
    calc h * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul h1 (by linarith) ρ0.le (by norm_num)
      _ = _ := by norm_num
  have u2 := mul_le_mul_of_nonneg_left u1 hR.le
  have a1 := abs_le.1 (abs_inner_sub_le o p q (x - π / 2))
  have a2 := abs_le.1 (abs_inner_sub_le o p q x)
  rw [← wpos_inner A, ← wpos_inner A] at a1
  rw [← wlvl_inner A, ← wlvl_inner A] at a2
  have b1 := abs_le.1 (near_wpos (x := x) hp)
  have b2 := abs_le.1 (near_wlvl (x := x) hp)
  have q3 := abs_le.1 q1
  have hc : 0 < Real.cos (a - π / 2 - x) := by
    have : 0 < radius A * Real.cos (a - π / 2 - x) := by linarith
    exact pos_of_mul_pos_right this hR.le
  have s1 := (le_sin_half h1 ρ0 ρ1).trans (le_abs_sin ρ0 ha hc)
  have s2 := mul_le_mul_of_nonneg_left s1 hR.le
  have s3 : radius A * |Real.sin (a - π / 2 - x)| ≤ radius A * ρ * (1 / 2 - h) + 2 * (h * ρ / 10 * radius A) := by
    rw [← abs_of_pos hR, ← abs_mul, abs_of_pos hR, abs_le]
    constructor <;> linarith
  have u3 : 0 < radius A * (h * ρ) := by positivity
  linarith
theorem rim_inside {h ρ x a : ℝ} {z : R2d} (h0 : 0 < h) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10)
    (hz : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ h * ρ / 10 * radius A)
    (ha : ∃ m : ℤ, |a - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) :
    |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) ∧ -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z := by
  obtain ⟨m, hm⟩ := ha
  have hR : 0 ≤ radius A := by
    rw [radius]
    linarith [Metric.diam_nonneg (s := (A : Set R2d))]
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have u3 : 0 ≤ radius A * (h * ρ) := by positivity
  have b1 := abs_le.1 (near_wpos (x := x) hz)
  have b2 := abs_le.1 (near_wlvl (x := x) hz)
  have s1 : |radius A * Real.sin (a - π / 2 - x)| ≤ radius A * (ρ * (1 / 2 - 2 * h)) := by
    rw [abs_mul, abs_of_nonneg hR, ← sin_reduce _ m]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hm) hR
  have s2 := abs_le.1 s1
  have c1 : 1 - h * ρ / 80 ≤ Real.cos (a - π / 2 - x) := by
    rw [← cos_reduce _ m]
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have k1 : |a - π / 2 - x - 2 * π * m| ≤ ρ / 2 := by linarith
    have k2 := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
    have k3 := mul_le_mul_of_nonneg_right ρ1 ρ0.le
    linarith [sq ρ, div_pow ρ 2 2]
  have c2 := mul_le_mul_of_nonneg_left c1 hR
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · linarith
theorem rim_count (h : Hoop A k v) (hα : IsAngles k v α) {N : ℕ} (hN : 0 < N) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < k / N) {G : Finset R2d}
    (hG : ∀ j ∈ J, ∀ z ∈ A, z ∈ frontier (hull A) → dist z (bv v N j) ≤ N → z ∈ G) : N * J.card ≤ G.card := by
  have hc : (J ×ˢ Finset.range N).card = N * J.card := by rw [Finset.card_product, Finset.card_range, mul_comm]
  rw [← hc]
  have hlt : ∀ j ∈ J, ∀ i < N, j * N + i < k := fun j hj i hi => by
    have h1 : (j + 1) * N ≤ k := (Nat.mul_le_mul_right N (hJ j hj)).trans (Nat.div_mul_le_self k N)
    have h2 : (j + 1) * N = j * N + N := Nat.succ_mul j N
    omega
  refine Finset.card_le_card_of_injOn (fun p => v ((p.1 * N + p.2 : ℕ) : ZMod k)) ?_ ?_
  · intro p hp
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    rw [Finset.mem_range] at p2
    refine Finset.mem_coe.2 (hG p.1 p1 _ (h.mem _) (h.segment_subset_frontier _ (left_mem_segment ℝ _ _)) ?_)
    have h1 := cov_norm_chord hα ((p.1 * N : ℕ) : ℤ) p.2
    have h2 : (((p.1 * N : ℕ) : ℤ) + (p.2 : ℤ) : ℤ) = ((p.1 * N + p.2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, Int.cast_natCast (R := ZMod k) (p.1 * N + p.2)] at h1
    rw [dist_eq_norm]
    refine le_trans h1 ?_
    exact_mod_cast p2.le
  · intro p hp q hq hpq
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨q1, q2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    rw [Finset.mem_range] at p2 q2
    have h1 := h.inj hpq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ p1 _ p2), Nat.mod_eq_of_lt (hlt _ q1 _ q2)] at h1
    have h3 : ∀ j i : ℕ, i < N → (j * N + i) / N = j := fun j i hi => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi, Nat.zero_add]
    have h4 : p.1 = q.1 := by rw [← h3 p.1 p.2 p2, h1, h3 q.1 q.2 q2]
    rw [h4] at h1
    exact Prod.ext h4 (Nat.add_left_cancel h1)
end RimWin
open RimWin
theorem windowRim : WindowRim := by
  intro N B S h hN4 hB hS0 h0 h1 ρ ρ' ρ0 ρ1 ρ0' ρ1'
  have hε : 0 < h * ρ / 10 := by positivity
  have hε' : 0 < h * ρ' / 10 := by positivity
  obtain ⟨D₁, hD1, hD2⟩ := corner_near (M := N + B + 8) hε
  refine ⟨max D₁ (max (2 * (S + 2) / (h * ρ / 10)) (2 * (S + 2) / (h * ρ' / 10))), hD1.trans (le_max_left _ _), ?_⟩
  intro A k v α o φ hA hα ho hφ hD x
  have near : ∀ (j : ℕ) (z : R2d), dist z (bv v N j) ≤ N + B + 8 → ∀ ψ : ℝ,
      |inner ℝ (z - o) (e ψ) - radius A * Real.cos (bd α N j - π / 2 - ψ)| ≤ h * ρ / 10 * radius A := fun j z hz =>
    hD2 A k v α o φ hA ho hφ ((le_max_left _ _).trans hD) ((j * N : ℕ) : ℤ) z hz
  have hS : S + 2 ≤ h * ρ / 10 * radius A := le_mul_radius hε (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have hS' : S + 2 ≤ h * ρ' / 10 * radius A := le_mul_radius hε' (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη0 hη j hj p q p1 p2 p3 p4 q1 q2
    exact rim_apart h0 h1 ρ0 ρ1 hS0 hS (near j p (dist_corner_le hη0 hη hB p1 p2 p3 p4)) hj ⟨q1, q2⟩
  · intro j hj z hz
    exact rim_inside h0 ρ0 ρ1 (near j z (by linarith)) hj
  · intro J hJ G hG
    refine rim_count hA hα (by omega) (fun j hj => (hJ j hj).1) fun j hj z hzA hzf hz => ?_
    obtain ⟨z1, z2⟩ := rim_inside (x := x) h0 ρ0 ρ1 (near j z (by linarith)) (hJ j hj).2
    exact hG z hzA hzf z1 z2
  · intro x' hx' p q p1 p2 q1 q2
    exact cone_apart ⟨p1, p2⟩ ⟨q1, q2⟩ h0 h1 ρ0 ρ1 ρ0' ρ1' hS0 hS hS' hx'
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Exchange.WindowJoin
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
def Recenter : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, ∃ L' : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L'.o n)) ∧ L'.mass = L.mass ∧ L'.a = L.a ∧
    ∃ f : L.ι → L'.ι, ∀ i, L'.K (f i) = L.K i ∧ L'.θ (f i) = L.θ i
def WindowStep (A : Finset R2d) (o : R2d) (x ρ h S θ c : ℝ) : Prop :=
  ∃ t : ℝ, ∀ o₀ d : R2d, (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d) → GenDir A (rot t d) →
    ∃ (K : Finset R2d) (Kb : Set R2d) (G : Finset R2d), Sep (K : Set R2d) ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
      (∀ p ∈ K, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p) ∧ volume Kb ≠ ⊤ ∧
      (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
      (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) →
        -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z → z ∈ Kb) ∧
      (∀ p ∈ A, p ∈ frontier (hull A) → |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) → -(h / 4 * (radius A * ρ)) ≤ wlvl A o x p → p ∈ G) ∧
      volume.real Kb - √3 / 2 * (K.card : ℝ) + √3 / 4 * (G.card : ℝ) ≤ c * radius A
def WindowAt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ A : ℕ → Finset R2d, HoopSeq A → ∀ L : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L.o n)) → ∀ i : L.ι,
    ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (L.θ i)) → (∀ n, tiltDist (θ n) (L.dir i n) = 0) → ∀ᵐ x : ℝ, x ∈ L.K i → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S : ℝ, 0 ≤ S ∧
      ∀ᶠ n in atTop, WindowStep (A n) (L.o n) x ρ h S (θ n) (L.μ.real (Metric.closedBall (e x) ((1 / 2 + 8 * h) * ρ)) + C * h * ρ)
def farCell (a : ℝ) (Q : ℕ) {M : ℕ} (x r : Fin M → ℝ) (q : ℕ) : Prop :=
  ∀ y, a + q * (2 * π / Q) ≤ y → y ≤ a + (q + 1) * (2 * π / Q) → ∀ (l : Fin M) (m : ℤ), r l / 2 ≤ |y - π / 2 - x l - 2 * π * m|
def nearCell (h a : ℝ) (Q : ℕ) {M : ℕ} (x r : Fin M → ℝ) (q : ℕ) : Prop :=
  ∃ (l : Fin M) (m : ℤ), ∀ y, a + q * (2 * π / Q) ≤ y → y ≤ a + (q + 1) * (2 * π / Q) → |y - π / 2 - x l - 2 * π * m| ≤ r l * (1 / 2 - 2 * h)
open Classical in
def CellCount : Prop :=
  ∀ (M : ℕ) (x r : Fin M → ℝ) (h : ℝ), 0 < h → h ≤ 1 / 8 → (∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) →
    (Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) →
    ∀ ε > 0, ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 0 < Q → ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π →
      2 * π / Q * (((Finset.range Q).filter fun q => ¬ farCell a Q x r q ∧ ¬ nearCell h a Q x r q).card : ℝ) ≤ 200 * h + ε ∧
      ∀ F : ℝ → ℝ, Measurable F → Function.Periodic F (2 * π) → (∀ t, 0 ≤ F t ∧ F t ≤ 1) → ∀ S : Set ℝ, MeasurableSet S → S ⊆ turn →
        volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε →
        ∑ q ∈ (Finset.range Q).filter (farCell a Q x r), ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) ≤
          (∫ t in turn \ S, F t) + ε
end
end E99Hoop.Exchange
end

section -- E99Hoop.Box.Local
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
theorem mem_disk {R : ℝ} (hR : 0 < R) {o y z : R2d} {s : ℝ} : z ∈ disk R o y s ↔ R⁻¹ • (z - o) ∈ Metric.closedBall y s := by
  have h1 : z - (o + R • y) = R • (R⁻¹ • (z - o) - y) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [disk, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR
theorem disk_mono {R : ℝ} (hR : 0 < R) {o y y' : R2d} {s s' : ℝ} (h : Metric.closedBall y s ⊆ Metric.closedBall y' s') : disk R o y s ⊆ disk R o y' s' :=
  fun _ hz => (mem_disk hR).2 (h ((mem_disk hR).1 hz))
theorem cleanOn_mono {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (h : CleanOn 𝒯 V) (hUV : U ⊆ V) : CleanOn 𝒯 U :=
  ⟨fun T hT ⟨z, h1, h2⟩ => h.1 T hT ⟨z, h1, hUV h2⟩, hUV.trans h.2⟩
theorem FitsAt.weaken {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {y : R2d} {s : ℝ} (h : FitsAt R Y o σ ε d y s) (hσ : σ ≤ σ')
    (hε : ε ≤ ε') : FitsAt R Y o σ' ε' d y s :=
  h.mono fun _ ⟨oL, hn⟩ => ⟨oL, hn.mono subset_rfl hσ (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩
theorem FitsAt.comp {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε : ℝ} {d : ℕ → ℝ} {y : R2d} {s : ℝ} (h : FitsAt R Y o σ ε d y s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : FitsAt (R ∘ φ) (Y ∘ φ) (o ∘ φ) σ ε (d ∘ φ) y s := hφ.tendsto_atTop.eventually h
namespace Lim
variable {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d}
theorem comp (h : Lim G R Y o tri μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Lim G (R ∘ φ) (Y ∘ φ) (o ∘ φ) (tri ∘ φ) μ where
  isOpen := h.isOpen
  sep := fun n => h.sep (φ n)
  del := fun n => h.del (φ n)
  top := h.top.comp hφ.tendsto_atTop
  clean := fun y s hs hG => hφ.tendsto_atTop.eventually (h.clean y s hs hG)
  weak := fun f h1 h2 h3 => (h.weak f h1 h2 h3).comp hφ.tendsto_atTop
theorem pos (h : Lim G R Y o tri μ) : ∀ᶠ n in atTop, 0 < R n := h.top.eventually_gt_atTop 0
theorem exMeet_lt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {y : R2d} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ G) :
    ∀ᶠ n in atTop, exMeet (tri n) (disk (R n) (o n) y s) < (μ.real (Metric.closedBall y s) + η) * R n := by
  classical
  obtain ⟨δ, hδ, hδ2, hδG⟩ : ∃ δ > 0, μ.real (Metric.closedBall y (s + 2 * δ)) < μ.real (Metric.closedBall y s) + η ∧ Metric.closedBall y (s + 2 * δ) ⊆ G := by
    have h1 : Tendsto (fun r => μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (μ (Metric.cthickening r (Metric.closedBall y s))).toReal < μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨ρ', hρ', h6⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open h.isOpen hG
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
  have hf3 : ∀ x ∈ Metric.closedBall y (s + δ), f x = 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have : 1 ≤ (s + 2 * δ - ‖x - y‖) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    change max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ)) = 1
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y (s + 2 * δ)) hf2
  have hfG : tsupport f ⊆ G := (closure_minimal (fun x hx => by
    by_contra hcon
    exact hx (hf2 x hcon)) Metric.isClosed_closedBall).trans hδG
  have hint : ∫ x, f x ∂μ < μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← MeasureTheory.integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  filter_upwards [(h.weak f hf hfc hfG).eventually_lt_const hint, h.top.eventually_ge_atTop (2 / δ), h.pos, h.clean y (s + 2 * δ) (by linarith) hδG] with n h1 h2 hR hcl
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine lt_of_le_of_lt ?_ h1
  have hcen : ∀ T ∈ tri n, centroid T ∈ hull T := fun T hT => Price.centroid_mem_hull ((h.del n).triple T hT).2.1
  rw [exMeet, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split_ifs with hm
  · obtain ⟨z, hz1, hz2⟩ := hm
    have had : AdmissibleF T := hcl.1 T hT ⟨z, hz1, disk_mono hR (Metric.closedBall_subset_closedBall (by linarith)) hz2⟩
    have h3 := had.dist_le_two_of_mem (hcen T hT) hz1
    have h4 : (R n)⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + δ) := by
      rw [← mem_disk hR]
      rw [disk, Metric.mem_closedBall] at hz2 ⊢
      rw [div_le_iff₀ hδ] at h2
      have := dist_triangle (centroid T) z (o n + R n • y)
      linarith
    rw [hf3 _ h4, mul_one]
  · by_cases h5 : (R n)⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + 2 * δ)
    · exact mul_nonneg (hcl.1 T hT ⟨_, hcen T hT, (mem_disk hR).2 h5⟩).exF_nonneg (hf0 _)
    · rw [hf2 _ h5, mul_zero]
theorem exIn_lt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {y : R2d} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ G) {U : ℕ → Set R2d}
    (hU : ∀ᶠ n in atTop, U n ⊆ disk (R n) (o n) y s) : ∀ᶠ n in atTop, exIn (tri n) (U n) < (μ.real (Metric.closedBall y s) + η) * R n := by
  classical
  filter_upwards [hU, h.exMeet_lt hs hη hG, h.clean y s hs hG] with n h1 h2 h3
  refine lt_of_le_of_lt ?_ h2
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_
  · obtain ⟨hT, h4⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_filter.2 ⟨hT, _, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, h1 h4⟩
  · obtain ⟨hT, h4⟩ := Finset.mem_filter.1 hT
    exact (h3.1 T hT h4).exF_nonneg
end Lim
theorem exists_near_const (D5 : LatticeUnique) : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set R2d)) → ∀ {σ ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : R2d} {s s' t : ℝ}, 0 ≤ σ → σ ≤ σa → FitsAt R Y o σ ε d y s → FitsAt R Y o σ ε' d' y' s' →
      0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C * σ / t := by
  obtain ⟨σa, hσa, Ha, C, hD⟩ := D5
  refine ⟨σa, hσa, |C|, abs_nonneg C, fun {R Y o} hR hsep {σ ε ε' d d' y y' w s s' t} hσ0 hσ h1 h2 ht hw hw' hε hε' => ?_⟩
  filter_upwards [h1, h2, hR.eventually_ge_atTop (Ha / t), hR.eventually_gt_atTop 0] with n h1 h2 h3 hR
  obtain ⟨oL, h1⟩ := h1
  obtain ⟨oL', h2⟩ := h2
  have hsc : ∀ {a u : ℝ}, a * u ^ 2 ≤ t ^ 2 / 100 → a * (R n * u) ^ 2 ≤ (R n * t) ^ 2 / 100 := by
    intro a u hau
    have := mul_le_mul_of_nonneg_left hau (sq_nonneg (R n))
    calc a * (R n * u) ^ 2 = R n ^ 2 * (a * u ^ 2) := by ring
      _ ≤ R n ^ 2 * (t ^ 2 / 100) := this
      _ = _ := by ring
  have h4 := hD (Y n) (o n + R n • w) (R n * t) σ (d n) (d' n) oL oL' ((div_le_iff₀ ht).1 h3) (by positivity) hσ0 hσ
    (hsep n) (h1.mono (disk_mono hR hw) le_rfl (hsc hε)) (h2.mono (disk_mono hR hw') le_rfl (hsc hε'))
  have h5 : C * σ / (R n * t) ≤ |C| * σ / (R n * t) := by
    have := le_abs_self C
    gcongr
  calc R n * tiltDist (d n) (d' n) ≤ R n * (|C| * σ / (R n * t)) := mul_le_mul_of_nonneg_left (h4.trans h5) hR.le
    _ = |C| * σ / t := by field_simp
theorem exists_near (D5 : LatticeUnique) : ∃ σa > 0, ∀ {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set R2d)) → ∀ {ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : R2d} {s s' t : ℝ}, FitsAt R Y o σa ε d y s → FitsAt R Y o σa ε' d' y' s' →
      0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → Limit.Near R d d' := by
  obtain ⟨σa, hσa, C, -, h⟩ := exists_near_const D5
  exact ⟨σa, hσa, fun {R Y o} hR hsep {ε ε' d d' y y' w s s' t} h1 h2 ht hw hw' hε hε' => ⟨C * σa / t, h hR hsep hσa.le le_rfl h1 h2 ht hw hw' hε hε'⟩⟩
end
end E99Hoop.Box
end

section -- E99Hoop.Box.Move
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Mo
open Classical in
def mv (f : R2d ≃ᵃⁱ[ℝ] R2d) (T : Finset R2d) : Finset R2d := T.image f
open Classical in
def mvT (f : R2d ≃ᵃⁱ[ℝ] R2d) (𝒯 : Finset (Finset R2d)) : Finset (Finset R2d) := 𝒯.image (mv f)
variable {f : R2d ≃ᵃⁱ[ℝ] R2d} {Y : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem coe_mv (f : R2d ≃ᵃⁱ[ℝ] R2d) (T : Finset R2d) : ((mv f T : Finset R2d) : Set R2d) = f '' (T : Set R2d) := by
  classical
  unfold mv
  exact Finset.coe_image
theorem mem_mv {T : Finset R2d} {x : R2d} : x ∈ mv f T ↔ ∃ t ∈ T, f t = x := by
  classical
  unfold mv
  exact Finset.mem_image
theorem mem_mv_of {T : Finset R2d} {x : R2d} (h : x ∈ T) : f x ∈ mv f T := mem_mv.2 ⟨x, h, rfl⟩
theorem mem_mvT {T : Finset R2d} : T ∈ mvT f 𝒯 ↔ ∃ S ∈ 𝒯, mv f S = T := by
  classical
  unfold mvT
  exact Finset.mem_image
theorem mv_injective (f : R2d ≃ᵃⁱ[ℝ] R2d) : Function.Injective (mv f) := by
  classical
  exact Finset.image_injective f.injective
theorem card_mv (f : R2d ≃ᵃⁱ[ℝ] R2d) (T : Finset R2d) : (mv f T).card = T.card := by
  classical
  exact Finset.card_image_of_injective _ f.injective
theorem apply_eq (f : R2d ≃ᵃⁱ[ℝ] R2d) (z : R2d) : f z = f.linearIsometryEquiv z + f 0 := by
  have h := f.map_vadd 0 z
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h
theorem hull_mv (f : R2d ≃ᵃⁱ[ℝ] R2d) (T : Finset R2d) : hull (mv f T) = f '' hull T := by
  rw [hull, coe_mv]
  exact (f.toAffineEquiv.toAffineMap.image_convexHull (T : Set R2d)).symm
theorem interior_image (f : R2d ≃ᵃⁱ[ℝ] R2d) (s : Set R2d) : interior (f '' s) = f '' interior s := (f.toHomeomorph.image_interior s).symm
theorem volume_image (f : R2d ≃ᵃⁱ[ℝ] R2d) (s : Set R2d) : volume (f '' s) = volume s := by
  have h1 : f '' s = (fun z => z + f 0) '' (f.linearIsometryEquiv '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ => apply_eq f z
  rw [h1, Set.image_add_right, measure_preimage_add_right, LinearIsometryEquiv.image_eq_preimage_symm]
  exact MeasurePreserving.measure_preimage_equiv (f := f.linearIsometryEquiv.symm.toMeasurableEquiv) f.linearIsometryEquiv.symm.measurePreserving s
theorem exF_mv (f : R2d ≃ᵃⁱ[ℝ] R2d) (T : Finset R2d) : exF (mv f T) = exF T := by
  have h := hull_mv f T
  unfold hull at h
  rw [exF, exF, triVol, triVol, h, volume_image]
theorem centroid_mv (f : R2d ≃ᵃⁱ[ℝ] R2d) {T : Finset R2d} (hT : T.card = 3) : centroid (mv f T) = f (centroid T) := by
  classical
  have h : ∑ t ∈ mv f T, t = f.linearIsometryEquiv (∑ t ∈ T, t) + (3 : ℝ) • f 0 := by
    unfold mv
    rw [Finset.sum_image fun x _ y _ h => f.injective h, map_sum, Finset.sum_congr rfl fun t _ => apply_eq f t, Finset.sum_add_distrib, Finset.sum_const, hT]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [centroid, centroid, h, apply_eq f (_ • _), map_smul, smul_add, smul_smul]
  norm_num
theorem admissibleF_mv {T : Finset R2d} (h : AdmissibleF T) : AdmissibleF (mv f T) := by
  obtain ⟨p, q, r, h1, h2⟩ := h
  refine ⟨f p, f q, f r, ?_, h2.map f f.dist_map⟩
  rw [coe_mv, h1, Set.image_insert_eq, Set.image_pair]
theorem sep_mv (h : Sep (Y : Set R2d)) : Sep ((mv f Y : Finset R2d) : Set R2d) := by
  rw [coe_mv]
  exact h.image f.dist_map
theorem iUnion_mvT (f : R2d ≃ᵃⁱ[ℝ] R2d) (𝒯 : Finset (Finset R2d)) : ⋃ T ∈ mvT f 𝒯, hull T = f '' ⋃ T ∈ 𝒯, hull T := by
  ext z
  simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨T, hT, hz⟩
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    rw [hull_mv] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
  · rintro ⟨x, ⟨S, hS, hx⟩, rfl⟩
    refine ⟨_, mem_mvT.2 ⟨S, hS, rfl⟩, ?_⟩
    rw [hull_mv]
    exact ⟨x, hx, rfl⟩
theorem isDelaunay_mv (h : IsDelaunay Y 𝒯) : IsDelaunay (mv f Y) (mvT f 𝒯) where
  triple := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    obtain ⟨h1, h2, h3⟩ := h.triple S hS
    refine ⟨fun x hx => ?_, by rw [card_mv, h2], ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_mv.1 hx
      exact mem_mv_of (h1 ht)
    · have h4 := hull_mv f S
      unfold hull at h4
      rw [h4, interior_image]
      exact h3.image _
  cover := by
    have h1 := iUnion_mvT f 𝒯
    have h2 := hull_mv f Y
    unfold hull at h1 h2
    rw [h1, h.cover, h2]
  disj := by
    intro S hS T hT hne
    obtain ⟨S', hS', rfl⟩ := mem_mvT.1 hS
    obtain ⟨T', hT', rfl⟩ := mem_mvT.1 hT
    have h1 := hull_mv f S'
    have h2 := hull_mv f T'
    unfold hull at h1 h2
    rw [h1, h2, interior_image, interior_image]
    exact (Set.disjoint_image_iff f.injective).2 (h.disj S' hS' T' hT' fun h1 => hne (by rw [h1]))
  empty := by
    intro T hT c r hc y hy
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    obtain ⟨z, hz, rfl⟩ := mem_mv.1 hy
    have h1 : ∀ x, dist (f x) c = dist x (f.symm c) := fun x => by
      conv_lhs => rw [← f.apply_symm_apply c, f.dist_map]
    rw [h1]
    exact h.empty S hS _ r (fun t ht => by rw [← h1]; exact hc _ (mem_mv_of ht)) z hz
theorem exIn_mv (h : IsDelaunay Y 𝒯) (U : Set R2d) : exIn (mvT f 𝒯) (f '' U) = exIn 𝒯 U := by
  classical
  unfold exIn
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold mvT
  rw [Finset.sum_image fun x _ y _ h => mv_injective f h]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [centroid_mv f (h.triple T hT).2.1, exF_mv, if_congr f.injective.mem_set_image rfl rfl]
theorem cleanOn_mv {U : Set R2d} (h : CleanOn 𝒯 U) : CleanOn (mvT f 𝒯) (f '' U) := by
  constructor
  · intro T hT hne
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    rw [hull_mv, ← Set.image_inter f.injective] at hne
    exact admissibleF_mv (h.1 S hS (Set.image_nonempty.1 hne))
  · rw [iUnion_mvT]
    exact Set.image_mono h.2
theorem fits_mv {L U : Set R2d} {σ m : ℝ} (h : Fits L Y U σ m) : Fits (f '' L) (mv f Y : Finset R2d) (f '' U) σ m := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨mv f B, mv f B', by rwa [card_mv], by rwa [card_mv], ?_, ?_⟩
  · rintro y ⟨hy, hy1⟩ hB
    obtain ⟨z, hz, rfl⟩ := mem_mv.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, hd⟩ := h3 z ⟨hz, f.injective.mem_set_image.1 hy1⟩ fun h5 => hB (mem_mv_of h5)
    exact ⟨f x, ⟨x, hx, rfl⟩, by rwa [f.dist_map]⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx1⟩ hB
    obtain ⟨y, hy, hd⟩ := h4 x ⟨hx, f.injective.mem_set_image.1 hx1⟩ fun h6 => hB (mem_mv_of h6)
    exact ⟨f y, mem_mv_of hy, by rwa [f.dist_map]⟩
theorem image_eq_of {U V : Set R2d} (h : ∀ z, f z ∈ V ↔ z ∈ U) : f '' U = V := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · intro hw
    refine ⟨f.symm w, (h _).1 ?_, f.apply_symm_apply w⟩
    rwa [f.apply_symm_apply]
theorem cthickening_image (f : R2d ≃ᵃⁱ[ℝ] R2d) (δ : ℝ) (U : Set R2d) : f '' Metric.cthickening δ U = Metric.cthickening δ (f '' U) := by
  refine image_eq_of fun z => ?_
  rw [Metric.mem_cthickening_iff, Metric.mem_cthickening_iff, Metric.infEDist_image f.isometry]
def shift (v : R2d) : R2d ≃ᵃⁱ[ℝ] R2d := AffineIsometryEquiv.constVAdd ℝ R2d v
@[simp] theorem shift_apply (v z : R2d) : shift v z = v + z := rfl
theorem rot_neg_rot' (t : ℝ) (z : R2d) : rot (-t) (rot t z) = z := by
  have h := Real.sin_sq_add_cos_sq t
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination z 0 * h
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination z 1 * h
def turnL (β : ℝ) : R2d ≃ₗᵢ[ℝ] R2d where
  toFun := rot β
  invFun := rot (-β)
  map_add' := rot_add β
  map_smul' c v := rot_smul β c v
  left_inv z := rot_neg_rot' β z
  right_inv z := by
    have h := rot_neg_rot' (-β) z
    rwa [neg_neg] at h
  norm_map' := norm_rot β
def turn (β : ℝ) : R2d ≃ᵃⁱ[ℝ] R2d := (turnL β).toAffineIsometryEquiv
@[simp] theorem turn_apply (β : ℝ) (z : R2d) : turn β z = rot β z := rfl
def mirrL : R2d ≃ₗᵢ[ℝ] R2d where
  toFun := mir
  invFun := mir
  map_add' v w := ext2 (by simp; ring) (by simp)
  map_smul' c v := ext2 (by simp) (by simp)
  left_inv z := mir_mir z
  right_inv z := mir_mir z
  norm_map' z := by
    change ‖mir z‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, mir_zero_coord, mir_one_coord, neg_sq]
def mirr : R2d ≃ᵃⁱ[ℝ] R2d := mirrL.toAffineIsometryEquiv
@[simp] theorem mirr_apply (z : R2d) : mirr z = mir z := rfl
theorem inner_rot_rot (β : ℝ) (v w : R2d) : (inner ℝ (rot β v) (rot β w) : ℝ) = inner ℝ v w := (turnL β).inner_map_map v w
theorem inner_rot_e (β φ : ℝ) (z z₀ : R2d) : (inner ℝ (rot β z - rot β z₀) (e (φ + β)) : ℝ) = inner ℝ (z - z₀) (e φ) := by
  rw [← rot_e, ← rot_sub, inner_rot_rot]
theorem shift_lattice (v : R2d) (θ : ℝ) (o : R2d) : shift v '' unitLattice θ o = unitLattice θ (v + o) :=
  image_eq_of fun z => by rw [shift_apply, mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_add_left_eq_sub]
theorem turn_lattice (β θ : ℝ) (o : R2d) : turn β '' unitLattice θ o = unitLattice (θ + β) (rot β o) :=
  image_eq_of fun z => by
    rw [turn_apply]
    refine ⟨fun h => ?_, rot_mem_unitLattice β⟩
    have h1 := rot_mem_unitLattice (-β) h
    rwa [add_neg_cancel_right, rot_neg_rot', rot_neg_rot'] at h1
theorem mirr_lattice (θ : ℝ) (o : R2d) : mirr '' unitLattice θ o = unitLattice (-θ) (mir o) :=
  image_eq_of fun z => by
    rw [mirr_apply]
    refine ⟨fun h => ?_, mir_mem⟩
    have h1 := mir_mem h
    rwa [neg_neg, mir_mir, mir_mir] at h1
theorem shift_slab (v z₀ : R2d) (φ l a c : ℝ) : shift v '' slab z₀ φ l a c = slab (v + z₀) φ l a c :=
  image_eq_of fun z => by
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shift_apply, add_sub_add_left_eq_sub]
theorem turn_slab (β : ℝ) (z₀ : R2d) (φ l a c : ℝ) : turn β '' slab z₀ φ l a c = slab (rot β z₀) (φ + β) l a c :=
  image_eq_of fun z => by
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, turn_apply, add_right_comm φ β, inner_rot_e, inner_rot_e]
theorem mirr_slab (z₀ : R2d) (φ l a c : ℝ) : mirr '' slab z₀ φ l a c = slab (mir z₀) (-φ) l a c :=
  image_eq_of fun z => by
    have h1 : (inner ℝ (mir z - mir z₀) (e (-φ)) : ℝ) = -inner ℝ (z - z₀) (e φ) := by
      simp only [inner_eq, PiLp.sub_apply, mir_zero_coord, mir_one_coord, e_zero_coord, e_one_coord, Real.cos_neg, Real.sin_neg]
      ring
    have h2 : (inner ℝ (mir z - mir z₀) (e (-φ + π / 2)) : ℝ) = inner ℝ (z - z₀) (e (φ + π / 2)) := by
      simp only [inner_eq, PiLp.sub_apply, mir_zero_coord, mir_one_coord, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg]
      ring
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mirr_apply, h1, h2, abs_neg]
theorem shift_boxPart (v a : R2d) (β ℓ y₁ y₂ : ℝ) : shift v '' boxPart a β ℓ y₁ y₂ = boxPart (v + a) β ℓ y₁ y₂ :=
  image_eq_of fun z => by
    unfold boxPart
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shift_apply, add_sub_add_left_eq_sub]
theorem turn_boxPart (γ : ℝ) (a : R2d) (β ℓ y₁ y₂ : ℝ) : turn γ '' boxPart a β ℓ y₁ y₂ = boxPart (rot γ a) (β + γ) ℓ y₁ y₂ :=
  image_eq_of fun z => by
    unfold boxPart
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, turn_apply, add_right_comm β γ, inner_rot_e, inner_rot_e]
theorem tiltDist_neg_neg (θ θ' : ℝ) : tiltDist (-θ) (-θ') = tiltDist θ θ' := by
  rw [tiltDist, tiltDist, show -θ - -θ' = -(θ - θ') by ring, AddCircle.coe_neg, norm_neg]
theorem tiltDist_add_right (θ θ' β : ℝ) : tiltDist (θ + β) (θ' + β) = tiltDist θ θ' := by
  rw [tiltDist, tiltDist, add_sub_add_right_eq_sub]
theorem tiltDist_neg_pi_six (θ : ℝ) : tiltDist (-θ) (π / 6) = tiltDist θ (π / 6) := by
  rw [← tiltDist_neg_neg θ (π / 6), ← tiltDist_add_int (-θ) (π / 6) 1, tiltDist, tiltDist]
  congr 2
  push_cast
  ring
theorem tiltDist_neg_zero (θ : ℝ) : tiltDist (-θ) 0 = tiltDist θ 0 := by
  rw [← tiltDist_neg_neg θ 0, neg_zero]
theorem goodBox_turn {κ ϑ η₂ η x : ℝ} {a : R2d} {β ℓ H : ℝ} (γ : ℝ) (hd : IsDelaunay Y 𝒯) (h : GoodBox κ ϑ η₂ η x Y 𝒯 a β ℓ H) :
    GoodBox κ ϑ η₂ η x (mv (turn γ) Y) (mvT (turn γ) 𝒯) (rot γ a) (β + γ) ℓ H where
  low := h.low
  high := h.high
  clean := by
    rw [← turn_boxPart, ← cthickening_image]
    exact cleanOn_mv h.clean
  exTop := by
    rw [← turn_boxPart, exIn_mv hd]
    exact h.exTop
  exBot := by
    rw [← turn_boxPart, exIn_mv hd]
    exact h.exBot
  top := by
    obtain ⟨θ, o, h1, h2⟩ := h.top
    refine ⟨θ + γ, rot γ o, by rwa [tiltDist_add_right], ?_⟩
    rw [← turn_boxPart, ← turn_lattice]
    exact fits_mv h2
  bot := by
    obtain ⟨θ, o, h1, h2⟩ := h.bot
    refine ⟨θ + γ, rot γ o, by rwa [show β + γ + π / 6 + x = β + π / 6 + x + γ by ring, tiltDist_add_right], ?_⟩
    rw [← turn_boxPart, ← turn_lattice]
    exact fits_mv h2
theorem goodBox_zero {κ ϑ η₂ η x : ℝ} {a : R2d} {β ℓ H : ℝ} (hd : IsDelaunay Y 𝒯) (h : GoodBox κ ϑ η₂ η x Y 𝒯 a β ℓ H) :
    GoodBox κ ϑ η₂ η x (mv (turn (-β)) Y) (mvT (turn (-β)) 𝒯) (rot (-β) a) 0 ℓ H := by
  have h1 := goodBox_turn (-β) hd h
  rwa [add_neg_cancel] at h1
theorem exIn_box_zero {a : R2d} {β ℓ y₁ y₂ : ℝ} (hd : IsDelaunay Y 𝒯) :
    exIn (mvT (turn (-β)) 𝒯) (boxPart (rot (-β) a) 0 ℓ y₁ y₂) = exIn 𝒯 (boxPart a β ℓ y₁ y₂) := by
  rw [← exIn_mv (f := turn (-β)) hd, turn_boxPart, add_neg_cancel]
end Mo
end
end E99Hoop.Box
end
