import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part070
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part102
import Conjectures.Erdos.P99.Part104
import Conjectures.Erdos.P99.Part105
import Conjectures.Erdos.P99.Part106
import Conjectures.Erdos.P99.Part107
import Conjectures.Erdos.P99.Part108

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

section -- E99Hoop.Zigzag.GeomSides
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Ge
noncomputable section
structure Kind where
  φ : ℝ
  ℓ : ℝ
  k : ℝ
  R : ℝ
  A : ℝ
  V : Finset R2d
  G : R2d → Prop
structure Kind.Ok (K : Kind) (τ : ℝ) (P₀ P₁ : Set R2d) : Prop where
  piece : Piece τ P₀ P₁ K.φ K.ℓ K.k K.R K.A K.V K.G
  low : ∀ p ∈ K.V, |lvl 0 K.φ p| ≤ 4 * K.k - 2
  hℓ : 1 ≤ K.ℓ
  hR : 0 ≤ K.R
  hk : K.R + 10 ≤ K.k
  hA : 0 ≤ K.A
def Kind.p (K : Kind) : ℝ := K.ℓ + 2 * K.R + 10
def Kind.J (K : Kind) (a m : ℝ) : ℕ := ⌊(a - 2 * m) / K.p⌋₊
variable {κ : Type} [Fintype κ]
def reg (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → R2d) (m : ℝ) (i : ℤ) (q : κ) : Set R2d :=
  {z | (m ≤ pos (c i q) (K q).φ z ∧ pos (c i q) (K q).φ z ≤ a q - m) ∧ |lvl (c i q) (K q).φ z| ≤ 4 * (K q).k + (K q).R + 3}
structure Sides (g : R2d → ℝ) (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → R2d) (m M E D : ℝ) : Prop where
  lip : ∀ p q, |g p - g q| ≤ dist p q
  top : ∀ p : R2d, -2 ≤ p 1 → 1 / 2 ≤ g p
  bot : ∀ p : R2d, p 1 ≤ -D → g p ≤ -(1 / 2)
  D_ge : 3 ≤ D
  hm : 0 ≤ m
  ha : ∀ q, 0 ≤ a q
  hM : 0 < M
  hE : 0 ≤ E
  lev : ∀ i q, ∀ z ∈ reg K a c m i q, g z = lvl (c i q) (K q).φ z
  disj : ∀ i q i' q' z, z ∈ reg K a c m i q → z ∈ reg K a c m i' q' → i = i' ∧ q = q'
  dep : ∀ i q, ∀ z ∈ reg K a c m i q, -(D - 2) ≤ z 1 ∧ z 1 ≤ -3
  cov : ∀ z, |g z| ≤ 3 / 2 → ∃ i q, (-m ≤ pos (c i q) (K q).φ z ∧ pos (c i q) (K q).φ z ≤ a q + m) ∧ |lvl (c i q) (K q).φ z| ≤ 2
  per : ∀ i q, |c i q 0 - i * M| ≤ E
def Placed (K : κ → Kind) (c : ℤ → κ → R2d) (m : ℝ) (v : ℤ → κ → ℕ → R2d) : Prop :=
  ∀ i q j, dist (v i q j) (c i q + (m + (j + 1 / 2) * (K q).p) • e (K q).φ) ≤ (K q).R ∧ (K q).G (v i q j)
def Near (K : κ → Kind) (v : ℤ → κ → ℕ → R2d) (i : ℤ) (q : κ) (j : ℕ) (x : R2d) : Prop :=
  |pos (v i q j) (K q).φ x| ≤ (K q).ℓ / 2 + 3 ∧ |lvl (v i q j) (K q).φ x| ≤ 4 * (K q).k + 3
def cop (K : κ → Kind) (a : κ → ℝ) (m : ℝ) (v : ℤ → κ → ℕ → R2d) (i : ℤ) : Finset R2d :=
  open Classical in Finset.univ.biUnion fun q => (Finset.range ((K q).J (a q) m)).biUnion fun j => (K q).V.image fun x => x + v i q j
def allW (K : κ → Kind) (a : κ → ℝ) (m : ℝ) (v : ℤ → κ → ℕ → R2d) : Set R2d := {x | ∃ i, x ∈ cop K a m v i}
variable {τ : ℝ} {P₀ P₁ : Set R2d} {g : R2d → ℝ} {K : κ → Kind} {a : κ → ℝ} {c : ℤ → κ → R2d} {m M E D : ℝ} {v : ℤ → κ → ℕ → R2d}
theorem mem_cop {i : ℤ} {x : R2d} : x ∈ cop K a m v i ↔ ∃ q, ∃ j < (K q).J (a q) m, ∃ y ∈ (K q).V, y + v i q j = x := by
  simp only [cop, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_image]
theorem Kind.Ok.p_pos {K : Kind} (h : K.Ok τ P₀ P₁) : 0 < K.p := by
  have := h.hℓ; have := h.hR; unfold Kind.p; linarith
theorem J_le {K : Kind} (h : K.Ok τ P₀ P₁) {a m : ℝ} {j : ℕ} (hj : j < K.J a m) : (j + 1) * K.p ≤ a - 2 * m := by
  have h1 : 0 < ⌊(a - 2 * m) / K.p⌋₊ := (Nat.zero_le j).trans_lt hj
  have h2 := Nat.floor_le (Nat.pos_of_floor_pos h1).le
  have h3 : ((j : ℝ) + 1) ≤ (K.J a m : ℝ) := by exact_mod_cast hj
  rw [← le_div_iff₀ h.p_pos]
  exact h3.trans h2
theorem placed_pos (h : Placed K c m v) (i : ℤ) (q : κ) (j : ℕ) :
    |pos (c i q) (K q).φ (v i q j) - (m + (j + 1 / 2) * (K q).p)| ≤ (K q).R ∧ |lvl (c i q) (K q).φ (v i q j)| ≤ (K q).R := by
  set s := m + (j + 1 / 2) * (K q).p with hs
  have e1 : pos (c i q) (K q).φ (c i q + s • e (K q).φ) = s := by
    rw [pos, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have e2 : lvl (c i q) (K q).φ (c i q + s • e (K q).φ) = 0 := by
    rw [lvl, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have h1 := (Price.abs_pos_sub_le (c i q) (K q).φ (v i q j) (c i q + s • e (K q).φ)).trans (h i q j).1
  have h2 := (Price.abs_lvl_sub_le (c i q) (K q).φ (v i q j) (c i q + s • e (K q).φ)).trans (h i q j).1
  rw [e1] at h1
  rw [e2, sub_zero] at h2
  exact ⟨h1, h2⟩
theorem slot_of_near (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hm : 0 ≤ m) {i : ℤ} {q : κ} {j : ℕ} (hj : j < (K q).J (a q) m) {x : R2d}
    (hx : Near K v i q j x) : x ∈ reg K a c m i q ∧ m + j * (K q).p < pos (c i q) (K q).φ x ∧ pos (c i q) (K q).φ x < m + (j + 1) * (K q).p := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := placed_pos h i q j
  have h5 := J_le (hK q) hj
  have p0 := (hK q).p_pos
  have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
  have j0 : 0 ≤ (j : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg j) p0.le
  rw [pos_shift _ (c i q), abs_le] at h1
  rw [lvl_shift _ (c i q), abs_le] at h2
  rw [abs_le] at h3 h4
  have e1 : ((j : ℝ) + 1 / 2) * (K q).p = j * (K q).p + (K q).p / 2 := by ring
  have e2 : ((j : ℝ) + 1) * (K q).p = j * (K q).p + (K q).p := by ring
  rw [e1] at h3
  rw [e2] at h5 ⊢
  have a1 : m + j * (K q).p < pos (c i q) (K q).φ x := by linarith [h1.1, h3.1]
  have a2 : pos (c i q) (K q).φ x < m + (j * (K q).p + (K q).p) := by linarith [h1.2, h3.2]
  exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩⟩, a1, a2⟩
theorem near_unique (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) {i i' : ℤ} {q q' : κ} {j j' : ℕ}
    (hj : j < (K q).J (a q) m) (hj' : j' < (K q').J (a q') m) {x : R2d} (hx : Near K v i q j x) (hx' : Near K v i' q' j' x) : i = i' ∧ q = q' ∧ j = j' := by
  obtain ⟨a1, a2, a3⟩ := slot_of_near hK h hS.hm hj hx
  obtain ⟨b1, b2, b3⟩ := slot_of_near hK h hS.hm hj' hx'
  obtain ⟨rfl, rfl⟩ := hS.disj i q i' q' x a1 b1
  have p0 := (hK q).p_pos
  have c1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (by linarith) p0.le
  have c2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) p0.le
  have c3 : j < j' + 1 := by exact_mod_cast c1
  have c4 : j' < j + 1 := by exact_mod_cast c2
  exact ⟨rfl, rfl, by omega⟩
theorem copy_mem (hK : ∀ q, (K q).Ok τ P₀ P₁) (i : ℤ) (q : κ) (j : ℕ) {y : R2d} (hy : y ∈ (K q).V) :
    |pos (v i q j) (K q).φ (y + v i q j)| ≤ (K q).ℓ / 2 ∧ |lvl (v i q j) (K q).φ (y + v i q j)| ≤ 4 * (K q).k - 2 := by
  rw [pos_add_self, lvl_add_self]
  exact ⟨((hK q).piece.mem y hy).1, (hK q).low y hy⟩
theorem near_of_dist (hK : ∀ q, (K q).Ok τ P₀ P₁) {i : ℤ} {q : κ} {j : ℕ} {y x : R2d} (hy : y ∈ (K q).V) (hx : dist x (y + v i q j) ≤ 3) : Near K v i q j x := by
  obtain ⟨h1, h2⟩ := copy_mem (v := v) hK i q j hy
  have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ x (y + v i q j)).trans hx
  have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ x (y + v i q j)).trans hx
  rw [abs_le] at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2]⟩, abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩⟩
theorem sawData (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) : SawData g (allW K a m v) D := by
  have key : ∀ x ∈ allW K a m v, -(D - 2) ≤ x 1 ∧ x 1 ≤ -3 := by
    rintro x ⟨i, hx⟩
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
    exact hS.dep i q _ (slot_of_near hK h hS.hm hj (near_of_dist hK hy (by rw [dist_self]; norm_num))).1
  refine ⟨hS.lip, hS.top, hS.bot, ?_, fun x hx => (key x hx).2, fun x hx => (key x hx).1, hS.D_ge⟩
  rintro x ⟨i, hx⟩ x' ⟨i', hx'⟩ hne
  obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
  obtain ⟨q', j', hj', y', hy', rfl⟩ := mem_cop.1 hx'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨rfl, rfl, rfl⟩ := near_unique hK h hS hj hj' (near_of_dist hK hy (by rw [dist_self]; norm_num)) (near_of_dist hK hy' (by linarith))
  rw [dist_add_right] at hlt
  exact hne (by rw [(hK q).piece.sep.eq_of_dist_lt hy hy' hlt])
theorem mem_badSet (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h0 : Exchange.Tile 0 P₀) (h1 : Exchange.Tile τ P₁) (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v)
    (hS : Sides g K a c m M E D) {i : ℤ} {q : κ} {j : ℕ} (hj : j < (K q).J (a q) m) {z : R2d} (hz : z ∈ unc τ P₀ P₁ g (allW K a m v))
    (hz1 : |pos (v i q j) (K q).φ z| ≤ (K q).ℓ / 2) (hz2 : |lvl (v i q j) (K q).φ z| ≤ 4 * (K q).k) :
    z ∈ badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j) := by
  obtain ⟨hz0, hzP, hzQ⟩ := hz
  have hk := (hK q).hk
  have site : ∀ p : R2d, ‖z - p‖ ≤ 1 → (∀ w ∈ (K q).V, 1 ≤ dist p (w + v i q j)) →
      (∀ w ∈ allW K a m v, 1 ≤ dist p w) ∧ |g p - lvl (v i q j) (K q).φ p| ≤ (K q).R := by
    intro p hp hfar
    rw [← dist_eq_norm, dist_comm] at hp
    have np : Near K v i q j p := by
      have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ p z).trans hp
      have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ p z).trans hp
      rw [abs_le] at hz1 hz2 h3 h4
      exact ⟨abs_le.2 ⟨by linarith [hz1.1, h3.1], by linarith [hz1.2, h3.2]⟩, abs_le.2 ⟨by linarith [hz2.1, h4.1], by linarith [hz2.2, h4.2]⟩⟩
    refine ⟨?_, ?_⟩
    · rintro w ⟨i', hw⟩
      obtain ⟨q', j', hj', y, hy, rfl⟩ := mem_cop.1 hw
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨rfl, rfl, rfl⟩ := near_unique hK h hS hj hj' np (near_of_dist hK hy (by linarith))
      exact absurd (hfar y hy) (not_le.2 hlt)
    · rw [hS.lev i q p (slot_of_near hK h hS.hm hj np).1, lvl_shift (v i q j) (c i q), sub_sub_cancel]
      exact (placed_pos h i q j).2
  refine ⟨⟨hz1, abs_le.1 hz2⟩, fun p hp hkp hfar hzp => ?_, fun p hp hkp hfar hzp => ?_⟩
  · obtain ⟨s1, s2⟩ := site p (h0.small _ hzp) hfar
    refine hzP p ⟨hp, ?_, by linarith [(abs_le.1 s2).1], s1⟩ hzp
    by_contra hpos
    have h5 := site_above hp (not_le.1 hpos)
    have h6 := (abs_le.1 (hP _ hzp)).1
    rw [PiLp.sub_apply] at h6
    linarith
  · obtain ⟨s1, s2⟩ := site p (h1.small _ hzp) hfar
    exact hzQ p ⟨hp, by linarith [(abs_le.1 s2).2], s1⟩ hzp
def slotSet (τ : ℝ) (P₀ P₁ : Set R2d) (K : κ → Kind) (c : ℤ → κ → R2d) (m : ℝ) (v : ℤ → κ → ℕ → R2d) (i : ℤ) (q : κ) (j : ℕ) : Set R2d :=
  badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j) ∪
    ((bx (v i q j) (K q).φ (-((K q).ℓ / 2) - 2) (-((K q).ℓ / 2)) (-(4 * (K q).k)) (4 * (K q).k) ∪
      bx (v i q j) (K q).φ ((K q).ℓ / 2) ((K q).ℓ / 2 + 2) (-(4 * (K q).k)) (4 * (K q).k)) ∪
    (bx (c i q) (K q).φ (m + j * (K q).p) (m + j * (K q).p + (2 * (K q).R + 5)) (-2) 2 ∪
      bx (c i q) (K q).φ (m + (j + 1) * (K q).p - (2 * (K q).R + 5)) (m + (j + 1) * (K q).p) (-2) 2))
def endSet (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → R2d) (m : ℝ) (i : ℤ) (q : κ) : Set R2d :=
  bx (c i q) (K q).φ (-m) m (-2) 2 ∪ bx (c i q) (K q).φ (m + (K q).J (a q) m * (K q).p) (a q + m) (-2) 2
def perSet (τ : ℝ) (P₀ P₁ : Set R2d) (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → R2d) (m : ℝ) (v : ℤ → κ → ℕ → R2d) (i : ℤ) : Set R2d :=
  ⋃ q ∈ (Finset.univ : Finset κ), ((⋃ j ∈ Finset.range ((K q).J (a q) m), slotSet τ P₀ P₁ K c m v i q j) ∪ endSet K a c m i q)
theorem unc_cover (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h0 : Exchange.Tile 0 P₀) (h1 : Exchange.Tile τ P₁) (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v)
    (hS : Sides g K a c m M E D) {z : R2d} (hz : z ∈ unc τ P₀ P₁ g (allW K a m v)) : ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := by
  have inSlot : ∀ i q, ∀ j < (K q).J (a q) m, z ∈ slotSet τ P₀ P₁ K c m v i q j → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := fun i q j hj hzs =>
    ⟨i, Set.mem_iUnion₂.2 ⟨q, Finset.mem_univ q, Or.inl (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hzs⟩)⟩⟩
  have close : ∀ w ∈ allW K a m v, dist z w ≤ 2 → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := by
    rintro w ⟨i, hw⟩ hd
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hw
    obtain ⟨c1, c2⟩ := copy_mem (v := v) hK i q j hy
    have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ z _).trans hd
    have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ z _).trans hd
    rw [abs_le] at c1 c2 h3 h4
    have l1 : -(4 * (K q).k) ≤ lvl (v i q j) (K q).φ z := by linarith [c2.1, h4.1]
    have l2 : lvl (v i q j) (K q).φ z ≤ 4 * (K q).k := by linarith [c2.2, h4.2]
    refine inSlot i q j hj ?_
    by_cases a1 : pos (v i q j) (K q).φ z < -((K q).ℓ / 2)
    · exact Or.inr (Or.inl (Or.inl ⟨⟨by linarith [c1.1, h3.1], a1.le⟩, l1, l2⟩))
    by_cases a2 : (K q).ℓ / 2 < pos (v i q j) (K q).φ z
    · exact Or.inr (Or.inl (Or.inr ⟨⟨a2.le, by linarith [c1.2, h3.2]⟩, l1, l2⟩))
    exact Or.inl (mem_badSet hP h0 h1 hK h hS hj hz (abs_le.2 ⟨not_lt.1 a1, not_lt.1 a2⟩) (abs_le.2 ⟨l1, l2⟩))
  obtain ⟨hz0, hzP, hzQ⟩ := id hz
  obtain ⟨p, hp, hzp⟩ := h0.cover 0 z
  obtain ⟨p', hp', hzp'⟩ := h1.cover 0 z
  have d1 : dist z p ≤ 1 := by rw [dist_eq_norm]; exact h0.small _ hzp
  have d2 : dist z p' ≤ 1 := by rw [dist_eq_norm]; exact h1.small _ hzp'
  by_cases f1 : ∃ w ∈ allW K a m v, dist p w < 1
  · obtain ⟨w, hw, hd⟩ := f1
    exact close w hw (by linarith [dist_triangle z p w])
  by_cases f2 : ∃ w ∈ allW K a m v, dist p' w < 1
  · obtain ⟨w, hw, hd⟩ := f2
    exact close w hw (by linarith [dist_triangle z p' w])
  push Not at f1 f2
  have g1 : g p < 1 / 2 := by
    by_contra hge
    refine hzP p ⟨hp, ?_, not_lt.1 hge, f1⟩ hzp
    by_contra hpos
    have h5 := site_above hp (not_le.1 hpos)
    have h6 := (abs_le.1 (hP _ hzp)).1
    rw [PiLp.sub_apply] at h6
    linarith
  have g2 : -(1 / 2) < g p' := by
    by_contra hge
    exact hzQ p' ⟨hp', not_lt.1 hge, f2⟩ hzp'
  have g3 := abs_le.1 ((hS.lip z p).trans d1)
  have g4 := abs_le.1 ((hS.lip z p').trans d2)
  obtain ⟨i, q, ⟨b1, b2⟩, b3⟩ := hS.cov z (abs_le.2 ⟨by linarith [g4.1], by linarith [g3.2]⟩)
  have b4 := abs_le.1 b3
  have p0 := (hK q).p_pos
  have inEnd : z ∈ endSet K a c m i q → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := fun hzs =>
    ⟨i, Set.mem_iUnion₂.2 ⟨q, Finset.mem_univ q, Or.inr hzs⟩⟩
  set x := pos (c i q) (K q).φ z with hx
  by_cases e1 : x ≤ m
  · exact inEnd (Or.inl ⟨⟨b1, e1⟩, b4⟩)
  by_cases e2 : m + (K q).J (a q) m * (K q).p ≤ x
  · exact inEnd (Or.inr ⟨⟨e2, b2⟩, b4⟩)
  rw [not_le] at e1 e2
  set j := ⌊(x - m) / (K q).p⌋₊ with hjdef
  have j1 : j * (K q).p ≤ x - m := by
    rw [← le_div_iff₀ p0]
    exact Nat.floor_le (div_nonneg (by linarith) p0.le)
  have j2 : x - m < (j + 1) * (K q).p := by
    rw [← div_lt_iff₀ p0]
    exact Nat.lt_floor_add_one _
  have hj : j < (K q).J (a q) m := by
    have : (j : ℝ) < (K q).J (a q) m := lt_of_mul_lt_mul_right (by linarith) p0.le
    exact_mod_cast this
  refine inSlot i q j hj ?_
  obtain ⟨c1, c2⟩ := placed_pos h i q j
  have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
  have t1 : ((j : ℝ) + 1 / 2) * (K q).p = j * (K q).p + (K q).p / 2 := by ring
  have t2 : ((j : ℝ) + 1) * (K q).p = j * (K q).p + (K q).p := by ring
  have hk := (hK q).hk
  have hR := (hK q).hR
  rw [t1, abs_le] at c1
  rw [t2] at j2
  rw [abs_le] at c2
  by_cases a1 : pos (v i q j) (K q).φ z < -((K q).ℓ / 2)
  · refine Or.inr (Or.inr (Or.inl ⟨⟨by linarith, ?_⟩, b4⟩))
    rw [pos_shift _ (c i q)] at a1
    linarith [c1.2]
  by_cases a2 : (K q).ℓ / 2 < pos (v i q j) (K q).φ z
  · refine Or.inr (Or.inr (Or.inr ⟨⟨?_, by rw [t2]; linarith⟩, b4⟩))
    rw [pos_shift _ (c i q)] at a2
    rw [t2]
    linarith [c1.1]
  refine Or.inl (mem_badSet hP h0 h1 hK h hS hj hz (abs_le.2 ⟨not_lt.1 a1, not_lt.1 a2⟩) ?_)
  rw [lvl_shift _ (c i q), abs_le]
  constructor <;> linarith [b4.1, b4.2, c2.1, c2.2]
theorem volume_slotSet_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (i : ℤ) (q : κ) (j : ℕ) :
    volume (slotSet τ P₀ P₁ K c m v i q j) ≤ ENNReal.ofReal (√3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k) := by
  have hk := (hK q).hk
  have hR := (hK q).hR
  have hℓ := (hK q).hℓ
  have hA := (hK q).hA
  have b0 : volume (badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j)) ≤ ENNReal.ofReal (√3 / 2 * (K q).V.card + (K q).A) := by
    have fin : volume (badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono fun z hz => hz.1)
      rw [slab_eq, vol_bx _ _ (by linarith) (by linarith)]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.le_ofReal_iff_toReal_le fin (by positivity)).2 ((hK q).piece.bad _ (h i q j).2)
  have b1 := vol_bx (v i q j) (K q).φ (a := -((K q).ℓ / 2) - 2) (b := -((K q).ℓ / 2)) (c := -(4 * (K q).k)) (d := 4 * (K q).k) (by linarith) (by linarith)
  have b2 := vol_bx (v i q j) (K q).φ (a := (K q).ℓ / 2) (b := (K q).ℓ / 2 + 2) (c := -(4 * (K q).k)) (d := 4 * (K q).k) (by linarith) (by linarith)
  have b3 := vol_bx (c i q) (K q).φ (a := m + j * (K q).p) (b := m + j * (K q).p + (2 * (K q).R + 5)) (c := -2) (d := 2) (by linarith) (by norm_num)
  have b4 := vol_bx (c i q) (K q).φ (a := m + (j + 1) * (K q).p - (2 * (K q).R + 5)) (b := m + (j + 1) * (K q).p) (c := -2) (d := 2) (by linarith)
    (by norm_num)
  refine (measure_union_le _ _).trans ((add_le_add b0 ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add b1.le b2.le))
    ((measure_union_le _ _).trans (add_le_add b3.le b4.le))))).trans ?_)
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_add (by positivity) (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
theorem J_mul_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (hS : Sides g K a c m M E D) (q : κ) :
    (K q).J (a q) m * (K q).p ≤ a q ∧ a q - 2 * m < (K q).J (a q) m * (K q).p + (K q).p := by
  have p0 := (hK q).p_pos
  have hm := hS.hm
  constructor
  · rcases Nat.eq_zero_or_pos ((K q).J (a q) m) with h | h
    · rw [h, Nat.cast_zero, zero_mul]; exact hS.ha q
    · have h1 := J_le (hK q) (a := a q) (m := m) (j := (K q).J (a q) m - 1) (by omega)
      rw [Nat.cast_sub h, Nat.cast_one, sub_add_cancel] at h1
      linarith
  · have h1 := Nat.lt_floor_add_one ((a q - 2 * m) / (K q).p)
    rw [div_lt_iff₀ p0, add_mul, one_mul] at h1
    exact h1
theorem volume_endSet_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (hS : Sides g K a c m M E D) (i : ℤ) (q : κ) :
    volume (endSet K a c m i q) ≤ ENNReal.ofReal (4 * (4 * m + (K q).p)) := by
  have hm := hS.hm
  obtain ⟨j1, j2⟩ := J_mul_le hK hS q
  have b1 := vol_bx (c i q) (K q).φ (a := -m) (b := m) (c := -2) (d := 2) (by linarith) (by norm_num)
  have b2 := vol_bx (c i q) (K q).φ (a := m + (K q).J (a q) m * (K q).p) (b := a q + m) (c := -2) (d := 2) (by linarith) (by norm_num)
  refine (measure_union_le _ _).trans ((add_le_add b1.le b2.le).trans ?_)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem card_cop (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) (i : ℤ) :
    (cop K a m v i).card = ∑ q, (K q).J (a q) m * (K q).V.card := by
  classical
  have nr : ∀ {q : κ} {j : ℕ} {x : R2d}, x ∈ (K q).V.image (fun y => y + v i q j) → Near K v i q j x := fun hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact near_of_dist hK hy (by rw [dist_self]; norm_num)
  unfold cop
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (add_left_injective (v i q j)), Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro j hj j' hj' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      exact hne (near_unique hK h hS (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') (nr hx) (nr hx')).2.2
  · intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨j', hj', hx'⟩ := Finset.mem_biUnion.1 hx'
    exact hne (near_unique hK h hS (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') (nr hx) (nr hx')).2.1
theorem Sides.eRim_le (hS : Sides g K a c m M E D) (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁)
    (hK : ∀ q, (K q).Ok τ P₀ P₁) :
    eRim τ ≤ (∑ q, (a q * (((K q).A + 48 * (K q).k) / (K q).ℓ) + 4 * (4 * m + (K q).p))) / M := by
  classical
  have hv : ∃ v, Placed K c m v := by
    choose v hv using fun (i : ℤ) (q : κ) (j : ℕ) => (hK q).piece.near (c i q + (m + (j + 1 / 2) * (K q).p) • e (K q).φ)
    exact ⟨v, hv⟩
  obtain ⟨v, h⟩ := hv
  have hm := hS.hm
  have kpos : ∀ q, 0 < (K q).k := fun q => by linarith [(hK q).hk, (hK q).hR]
  set F : κ → ℝ := fun q => E + (a q + m + (4 * (K q).k + (K q).R + 3)) with hF
  have F0 : ∀ q, 0 ≤ F q := fun q => by
    have := kpos q; have := (hK q).hR; have := hS.ha q; have := hS.hE
    simp only [hF]; linarith
  have wide : ∀ i q, ∀ z : R2d, -m ≤ pos (c i q) (K q).φ z → pos (c i q) (K q).φ z ≤ a q + m → |lvl (c i q) (K q).φ z| ≤ 4 * (K q).k + (K q).R + 3 →
      |z 0 - i * M| ≤ ∑ q, F q := by
    intro i q z b1 b2 b3
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => F0 q) (Finset.mem_univ q))
    have b4 := Price.dist_le_pos_lvl (c i q) (K q).φ z (c i q)
    have e1 : pos (c i q) (K q).φ (c i q) = 0 := by rw [pos, sub_self, inner_zero_left]
    have e2 : lvl (c i q) (K q).φ (c i q) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [e1, e2, sub_zero, sub_zero] at b4
    have b5 : |pos (c i q) (K q).φ z| ≤ a q + m := abs_le.2 ⟨by linarith [hS.ha q], b2⟩
    have b6 := (LatK.abs_coord_le (z - c i q)).1
    rw [PiLp.sub_apply, ← dist_eq_norm] at b6
    have b7 := abs_add_le (z 0 - c i q 0) (c i q 0 - i * M)
    rw [sub_add_sub_cancel] at b7
    have b8 := hS.per i q
    simp only [hF]
    linarith
  have wideR : ∀ i q, ∀ z ∈ reg K a c m i q, |z 0 - i * M| ≤ ∑ q, F q := fun i q z hz => wide i q z (by linarith [hz.1.1]) (by linarith [hz.1.2]) hz.2
  have hnear : ∀ i, ∀ x ∈ cop K a m v i, ∃ q, ∃ j < (K q).J (a q) m, Near K v i q j x := fun i x hx => by
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
    exact ⟨q, j, hj, near_of_dist hK hy (by rw [dist_self]; norm_num)⟩
  set B : ℝ := ∑ q, ((K q).J (a q) m * ((K q).A + 48 * (K q).k) + 4 * (4 * m + (K q).p)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun q _ => by
    have := (hK q).hA; have := kpos q; have := (hK q).p_pos
    positivity
  have main := eRim_le_of_periods h0 hP h1 (sawData hK h hS) (M := M) (E := ∑ q, F q) (B := B) (n := ∑ q, (K q).J (a q) m * (K q).V.card) hS.hM
    (Finset.sum_nonneg fun q _ => F0 q) hB0 (perSet τ P₀ P₁ K a c m v) (cop K a m v) (fun i x hx => ⟨i, hx⟩) (card_cop hK h hS) ?_ ?_
    (fun z hz => unc_cover hP h0 h1 hK h hS hz) ?_ ?_
  · refine main.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => add_le_add ?_ le_rfl) hS.hM.le)
    have hℓ := (hK q).hℓ
    have hA := (hK q).hA
    have hR := (hK q).hR
    have k0 := kpos q
    have j1 := (J_mul_le hK hS q).1
    have j2 : (K q).J (a q) m * (K q).ℓ ≤ a q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) j1
      unfold Kind.p; linarith
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right j2 (show 0 ≤ (K q).A + 48 * (K q).k by positivity)
    linarith
  · intro i i' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨q, j, hj, hn⟩ := hnear i x hx
    obtain ⟨q', j', hj', hn'⟩ := hnear i' x hx'
    exact hne (near_unique hK h hS hj hj' hn hn').1
  · intro i x hx
    obtain ⟨q, j, hj, hn⟩ := hnear i x hx
    exact wideR i q x (slot_of_near hK h hm hj hn).1
  · intro i z hz
    obtain ⟨q, -, hz⟩ := Set.mem_iUnion₂.1 hz
    have k0 := kpos q
    have hR := (hK q).hR
    have p0 := (hK q).p_pos
    have hℓ := (hK q).hℓ
    have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
    have ha := hS.ha q
    have lv2 : ∀ {t : ℝ}, -2 ≤ t ∧ t ≤ 2 → |t| ≤ 4 * (K q).k + (K q).R + 3 := fun ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hz with hz | hz | hz
    · obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hz
      have hj := Finset.mem_range.1 hj
      have hjl := J_le (hK q) hj
      have j0 : 0 ≤ (j : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg j) p0.le
      rw [add_mul, one_mul] at hjl
      have nw : Near K v i q j z → |z 0 - i * M| ≤ ∑ q, F q := fun hn => wideR i q z (slot_of_near hK h hm hj hn).1
      rcases hz with hz | (hz | hz) | hz | hz
      · obtain ⟨⟨c1, c2, c3⟩, -⟩ := hz
        exact nw ⟨by change |pos _ _ _| ≤ _ at c1; linarith, abs_le.2 ⟨by change _ ≤ lvl _ _ _ at c2; linarith, by change lvl _ _ _ ≤ _ at c3; linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hz
        exact nw ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hz
        exact nw ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
        exact wide i q z (by linarith) (by linarith) (lv2 c3)
      · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
        rw [add_mul, one_mul] at c1 c2
        exact wide i q z (by linarith) (by linarith) (lv2 c3)
    · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
      exact wide i q z c1 (by linarith) (lv2 c3)
    · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
      have j0 : 0 ≤ ((K q).J (a q) m : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg _) p0.le
      exact wide i q z (by linarith) c2 (lv2 c3)
  · intro i
    have t0 : ∀ q, 0 ≤ √3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k := fun q => by
      have := (hK q).hA; have := kpos q
      positivity
    have t1 : ∀ q, 0 ≤ 4 * (4 * m + (K q).p) := fun q => by
      have := (hK q).p_pos
      positivity
    have one : ∀ q, volume ((⋃ j ∈ Finset.range ((K q).J (a q) m), slotSet τ P₀ P₁ K c m v i q j) ∪ endSet K a c m i q) ≤
        ENNReal.ofReal ((K q).J (a q) m * (√3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k) + 4 * (4 * m + (K q).p)) := by
      intro q
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (t0 q)) (t1 q)]
      refine (measure_union_le _ _).trans (add_le_add ?_ (volume_endSet_le hK hS i q))
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => volume_slotSet_le hK h i q j).trans ?_)
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.card_range]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun q _ => one q).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (t0 q)) (t1 q)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hB, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
end
end Ge
end Zigzag
end E99Hoop
end

section -- E99Hoop.Block.Price
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Pr
theorem tilt_neg (α β : ℝ) : tiltDist (-α) (-β) = tiltDist α β := by
  rw [tiltDist, tiltDist, show -α - -β = -(α - β) by ring, AddCircle.coe_neg, norm_neg]
theorem tilt_sub (α β γ : ℝ) : tiltDist (α - β) (-γ) = tiltDist (β - α) γ := by
  rw [← tilt_neg (β - α) γ, neg_sub]
theorem eRim_add_int (τ : ℝ) (k : ℤ) : eRim (τ + k * (π / 3)) = eRim τ := eRim_periodic.int_mul k τ
theorem exists_para (S : Runs) (hR : Tendsto S.R atTop atTop) {θ τ : ℕ → ℝ} {τ₀ r η L B₀ : ℝ} (hη : 0 < η) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r)
    (hτ : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) :
    ∃ Z : Zigzag.Para, Z.η = η ∧ Z.h = η ∧ 0 ≤ Z.B ∧ (Z.𝒰 : Filter ℕ) ≤ atTop ∧ (∀ n, Z.H n = S.R n) ∧ (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) ∧
      (∀ η₁ L₁ r₁, η ≤ η₁ → L₁ ≤ L → r ≤ r₁ → Z.Ok (-τ₀) η₁ L₁ r₁) ∧ ∀ W : ℝ, (∀ᶠ n in atTop, W ≤ w (τ n)) → Z.Floor W := by
  choose x k h1 h2 using fun n => exists_offset (θ n - S.β n) (-τ₀)
  have h3 : ∀ n, |x n| ≤ r := fun n => by
    rw [← h2, tilt_sub]
    exact hr n
  have h4 : ∀ n, tiltDist (-τ₀ + x n) (θ n - S.β n) = 0 := fun n => by
    rw [h1 n, tiltDist_comm, tiltDist_add_int, tiltDist_self]
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  refine ⟨⟨η, η, L, |B₀|, fun n => -τ₀ + x n, S.R, hyperfilter ℕ⟩, rfl, rfl, abs_nonneg _, hU, fun _ => rfl, h4, fun η₁ L₁ r₁ a1 a2 a3 => ?_, fun W hW => ?_⟩
  · exact ⟨hη, a1, hη, le_rfl, by change η ≤ 2 * η; linarith, a2, abs_nonneg _, hR.mono_left hU, Eventually.of_forall fun n => by
      change |-τ₀ + x n - -τ₀| ≤ r₁
      rw [add_sub_cancel_left]
      exact (h3 n).trans a3⟩
  · refine hU ?_
    filter_upwards [hW, hR.eventually_gt_atTop 0] with n h5 h6
    obtain ⟨y, l, h7, h8⟩ := exists_offset (-τ n) (-τ₀ + x n)
    refine ⟨-τ₀ + x n + y, ?_, ?_⟩
    · rw [add_sub_cancel_left, ← h8, le_div_iff₀ h6, mul_comm]
      refine (mul_le_mul_of_nonneg_left ?_ h6.le).trans ((hτ n).trans (le_abs_self _))
      refine (tiltDist_triangle _ (θ n - S.β n) _).trans ?_
      rw [tiltDist_comm (θ n - S.β n) (-τ₀ + x n), h4, add_zero, tiltDist_comm, tilt_sub, tiltDist_comm]
    · rw [← eRim_add_int _ l, ← h7, eRim_neg]
      exact h5.trans (w_le_eRim _)
theorem price_le {Z : Zigzag.Para} {ν : R2d} {c b : ℝ} (hb : 0 < b) (h : b ≤ Z.price ν) (hc : Z.Supplied ν c) : Z.price ν ≤ c := by
  refine csInf_le ?_ hc
  by_contra h1
  have h2 : Z.price ν = 0 := Real.sInf_of_not_bddBelow h1
  linarith
theorem not_along {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {τ₀ : ℝ} (hτ₀ : 0 < tiltDist τ₀ 0) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ tiltDist τ₀ 0 / 2) :
    ¬ S.Along (B.K.dir B.p) := by
  rintro ⟨C₁, h1⟩
  obtain ⟨C₂, h2⟩ := B.near
  have hR : Tendsto S.R atTop atTop := B.lim.top
  obtain ⟨n, h1, h2, h3, h4⟩ := (h1.and (h2.and ((hR.eventually_gt_atTop 0).and (hR.eventually_gt_atTop ((C₁ + C₂) / (tiltDist τ₀ 0 / 2)))))).exists
  rw [div_lt_iff₀ (by positivity)] at h4
  have h5 := tiltDist_triangle (S.β n) (B.K.dir B.p n) (θ n)
  rw [tiltDist_comm (S.β n) (B.K.dir B.p n)] at h5
  have h6: tiltDist (S.β n) (θ n) = tiltDist (S.β n - θ n) 0 := by rw [tiltDist, tiltDist, sub_zero]
  have h7 := tiltDist_triangle τ₀ (S.β n - θ n) 0
  rw [tiltDist_comm τ₀ (S.β n - θ n)] at h7
  have h8 : S.R n * (tiltDist τ₀ 0 / 2) ≤ S.R n * (tiltDist (B.K.dir B.p n) (S.β n) + tiltDist (B.K.dir B.p n) (θ n)) :=
    mul_le_mul_of_nonneg_left (by linarith [hr n]) h3.le
  rw [mul_add] at h8
  linarith
theorem limit_price {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hP : Zigzag.PriceBounds b) (hS : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b) (hW : RimOwn)
    (hC : Calibration) (hV : VectorExists) (hU : PairSupply) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
      ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (W B₀ : ℝ), 0 < ι → ι ≤ 1 / 100 → volume.real (S.strip ι \ B.K.E B.p) ≤ C₁ * η * ι * S.lam ^ 2 →
        (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, GoodTilt (τ n)) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) →
        (∀ᶠ n in atTop, W ≤ w (τ n)) → W ≤ √3 * b → (W - C * (ι + √η)) * S.lam ≤ B.μ.real Set.univ := by
  obtain ⟨C₂, hC₂, η₂, hη₂, hW⟩ := hW
  obtain ⟨C₃, hC₃, hC⟩ := hC
  obtain ⟨η₃, hη₃, Cp, hP⟩ := hP
  obtain ⟨η₄, hη₄, C₄, hS⟩ := hS
  refine ⟨C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1), by positivity, min (min η₂ η₃) (min η₄ (1 / 8)), by positivity, fun τ₀ hg hτ₀ η hη hη0 => ?_⟩
  have e2 : η ≤ η₂ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : η ≤ η₃ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : η ≤ η₄ := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : η ≤ 1 / 8 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r₂, hr₂, hW⟩ := hW τ₀ hg η hη e2
  obtain ⟨L₃, r₃, hr₃, hP⟩ := hP (-τ₀) (noCoincidence_neg hτ₀) η hη e3
  obtain ⟨L₄, r₄, hr₄, hS⟩ := hS (-τ₀) (noCoincidence_neg hτ₀) η hη e4
  have hω : 0 < tiltDist τ₀ 0 := Zigzag.Rd.tilt_pos hτ₀
  refine ⟨min (min r₂ r₃) (min r₄ (tiltDist τ₀ 0 / 2)), by positivity, fun S ι θ τ B W B₀ hι hι1 hvol hr hgood hτ hWw hWb => ?_⟩
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hlam := S.lam_pos
  have hμ : 0 ≤ B.μ.real Set.univ := measureReal_nonneg
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := by
    rw [Real.le_sqrt hη.le hη.le]
    nlinarith
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = W - (C₂ + |C₄|) * √η := ⟨_, rfl⟩
  have k1 : 0 ≤ (C₂ + |C₄|) * ι := by positivity
  have k2 : 0 ≤ C₃ * √η := by positivity
  have k3 : 0 ≤ C₃ * (C₁ + 1) * ι := by positivity
  have k4 : C₃ * (C₁ + 1) * η ≤ C₃ * (C₁ + 1) * √η := mul_le_mul_of_nonneg_left hηs (by positivity)
  have k5 : 0 ≤ C₂ * √η := by positivity
  have k6 : C₄ * √η ≤ |C₄| * √η := mul_le_mul_of_nonneg_right (le_abs_self _) hsη.le
  have k7 : 0 ≤ |C₄| * √η := by positivity
  have hsum : W - (C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1)) * (ι + √η) ≤ m₀ - (8 * η + C₃ * (ι + (C₁ + 1) * η)) := by
    rw [hm₀]
    linarith
  rcases le_or_gt m₀ 0 with h0 | h0
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (hsum.trans ?_) hlam.le) hμ
    have : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
    linarith
  obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := exists_para S hR (L := max L₃ L₄) hη hr hτ
  have hP := hP Z z1 (z7 _ _ _ e3 (le_max_left _ _) ((min_le_left _ _).trans (min_le_right _ _)))
  have hS := hS Z z1 (z7 _ _ _ e4 (le_max_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨v', v1, v2, v3⟩ := hV Z.price (b / 2) Cp m₀ (by positivity) (fun ν hν => (hP ν hν).2) (Zigzag.Rd.price_turn Z) h0.le fun k lam ν a1 a2 a3 => by
    refine le_trans ?_ (hS W k lam ν (z8 W hWw) a1 a2 a3)
    rw [hm₀]
    linarith
  have s3 : (0 : ℝ) < √3 := by positivity
  have hm₀W : m₀ ≤ √3 * b := by
    rw [hm₀]
    linarith
  have hv2 : ‖v'‖ ≤ 2 * b := v2.trans (by
    calc 2 / √3 * m₀ ≤ 2 / √3 * (√3 * b) := mul_le_mul_of_nonneg_left hm₀W (by positivity)
      _ = 2 * b := by field_simp)
  have hin : ∀ α, (inner ℝ (rot S.φ v') (e α) : ℝ) = inner ℝ v' (e (α - S.φ)) := fun α => by
    rw [Ve.inner_rot_left, rot_e, sub_eq_add_neg]
  classical
  obtain ⟨co, hco⟩ : ∃ co : B.K.ι → ℝ, co = fun i => if i = B.p then 1 else if S.Along (B.K.dir i) then 0 else 1 / 2 := ⟨_, rfl⟩
  have hna : ¬ S.Along (B.K.dir B.p) := not_along B hω fun n => (hr n).trans ((min_le_right _ _).trans (min_le_right _ _))
  have cp : co B.p = 1 := by rw [hco]; simp
  have ca : ∀ i, S.Along (B.K.dir i) → co i = 0 := fun i hi => by
    have : i ≠ B.p := fun h => hna (h ▸ hi)
    rw [hco]
    simp [this, hi]
  have cn : ∀ i, i ≠ B.p → ¬ S.Along (B.K.dir i) → co i = 1 / 2 := fun i h1 h2 => by
    rw [hco]
    simp [h1, h2]
  have hcal := hC S ι ((C₁ + 1) * η) m₀ (1 + 8 * η) 0 B.μ B.K.E B.p co (rot S.φ v') hι hι1 (by positivity) h0.le (by linarith) le_rfl B.K.part B.K.iso
    (hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη.le) hι.le) (sq_nonneg _)))
    (fun i => by
      rw [hco]
      dsimp only
      split_ifs <;> norm_num) cp (by rw [norm_rot]; linarith) (by
      rw [show S.ν = e (S.φ + π / 2) from rfl, hin, add_sub_cancel_left]
      exact v1) (Eventually.of_forall fun x i j c hx hij hc hflat hi hj => ?_) fun x i D hx hD => ?_
  ·
    rw [zero_add] at hcal
    rcases le_or_gt S.lam (B.μ.real Set.univ) with h1 | h1
    · refine le_trans (mul_le_mul_of_nonneg_right (hsum.trans ?_) hlam.le) ((one_mul S.lam).le.trans h1)
      have h2 : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
      have h3 : √3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      nlinarith
    · have h2 : 8 * η * B.μ.real Set.univ ≤ 8 * η * S.lam := mul_le_mul_of_nonneg_left h1.le (by positivity)
      refine (mul_le_mul_of_nonneg_right hsum hlam.le).trans ?_
      linarith
  ·
    have hc0 := norm_pos_iff.2 hc
    obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
    have hsupply : ∀ (j : B.K.ι) (c : R2d), S.Along (B.K.dir j) → c ≠ 0 → Dens.FlatAt (B.μ.restrict (S.G ι)) x c → Dens.FillsHalf (B.K.E B.p) x (-c) →
        Dens.FillsHalf (B.K.E j) x c → (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro j c hj hc hflat hp hj'
      have hc0 := norm_pos_iff.2 hc
      obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
      have hγ' : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
      have h1 := hU S ι θ B Z j x c (γ - π / 2) hι hj hx (fun h => hna (h ▸ hj)) hc hγ' hflat hp hj' (by rw [z1]; exact hη) (by rw [z2]; exact hη)
        (by rw [z2]; exact e5) z3 z4 z5 z6
      rw [z2, show γ - π / 2 - S.φ + π / 2 = γ - S.φ by ring] at h1
      have h2 := price_le (b := b / 2) (by positivity) (hP _ (norm_e _)).2.1 h1
      have h3 := (v3 _ (norm_e (γ - S.φ))).trans h2
      have h4 : c = ‖c‖ • e γ := by rw [← hγ, smul_inv_smul₀ hc0.ne']
      rw [le_div_iff₀ hc0] at h3
      calc (inner ℝ (rot S.φ v') c : ℝ) = ‖c‖ * inner ℝ v' (e (γ - S.φ)) := by
            conv_lhs => rw [h4]
            rw [inner_smul_right, hin]
        _ ≤ _ := by linarith
    have hhalf : |co i - co j| ≤ 1 / 2 → (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro h1
      have h2 := hF B.lim B.K i j x c hx hij hc hflat hi hj
      have h3 := abs_real_inner_le_norm (rot S.φ v') c
      rw [norm_rot] at h3
      have h4 : ‖v'‖ * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hv2 hc0.le
      calc (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ |(co i - co j) * (inner ℝ (rot S.φ v') c : ℝ)| := le_abs_self _
        _ = |co i - co j| * |(inner ℝ (rot S.φ v') c : ℝ)| := abs_mul _ _
        _ ≤ 1 / 2 * (2 * b * ‖c‖) := mul_le_mul h1 (h3.trans h4) (abs_nonneg _) (by norm_num)
        _ ≤ 1 + 8 * η := by linarith
    by_cases hip : i = B.p
    · subst hip
      by_cases hja : S.Along (B.K.dir j)
      · rw [cp, ca j hja, sub_zero, one_mul]
        exact hsupply j c hja hc hflat hi hj
      · exact hhalf (by rw [cp, cn j hij.symm hja]; norm_num)
    · by_cases hia : S.Along (B.K.dir i)
      · by_cases hjp : j = B.p
        · subst hjp
          rw [cp, ca i hia, zero_sub, neg_one_mul, ← inner_neg_right]
          exact hsupply i (-c) hia (neg_ne_zero.2 hc) (Box.flatAt_neg hflat) (by rwa [neg_neg]) hi
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [ca i hia, ca j hja]; norm_num)
          · exact hhalf (by rw [ca i hia, cn j hjp hja, zero_sub, abs_neg, abs_of_pos] <;> norm_num)
      · by_cases hjp : j = B.p
        · subst hjp
          exact hhalf (by rw [cp, cn i hip hia, abs_le]; constructor <;> norm_num)
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [cn i hip hia, ca j hja, sub_zero, abs_of_pos] <;> norm_num)
          · exact hhalf (by rw [cn i hip hia, cn j hjp hja]; norm_num)
  ·
    rw [add_zero]
    by_cases hip : i = B.p
    · subst hip
      have h1 := hW S ι θ τ B x D W B₀ hι hx hD (fun n => (hr n).trans ((min_le_left _ _).trans (min_le_left _ _))) hgood hτ hWw
      rw [cp, one_mul, hm₀]
      linarith
    · by_cases hia : S.Along (B.K.dir i)
      · rw [ca i hia, zero_mul]
        refine ge_of_tendsto hD ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : 0 < r := hr
        exact div_nonneg measureReal_nonneg (by positivity)
      · rw [cn i hip hia]
        have h1 := hO S ι θ B i x D hι hia hx hD
        have h3 : √3 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h4 : √3 * b ≤ 2 * b := mul_le_mul_of_nonneg_right h3 hb.le
        linarith
end Pr
end
end E99Hoop.Block
end

section -- E99Hoop.Slim.S06.Vector
open scoped EuclideanGeometry Topology
open Real Filter
namespace E99Hoop.Slim.S06
open Block Block.Ve
noncomputable section
def Pull (ρ W W' : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ W' ≤ W * (1 - s * (1 - t) / 2) ∧ W ^ 2 * ((1 + t ^ 2 / 3) * (1 - s + s ^ 2)) ≤ ρ ^ 2
theorem Pull.le {ρ W W' : ℝ} (h : Pull ρ W W') : W' ≤ W := by
  obtain ⟨s, -, -, h1, -⟩ := h 1 zero_le_one le_rfl
  linarith
theorem quad_nonneg (s : ℝ) : 0 ≤ 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
theorem Pull.shift {ρ W W' δ : ℝ} (h : Pull ρ W W') (hδ : 0 ≤ δ) (hW : δ ≤ W) : Pull ρ (W - δ) (W' - δ) := by
  intro t h0 h1
  obtain ⟨s, s0, s1, a, b⟩ := h t h0 h1
  refine ⟨s, s0, s1, ?_, ?_⟩
  · have h3 : 0 ≤ δ * (s * (1 - t)) := mul_nonneg hδ (mul_nonneg s0 (by linarith))
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) ?_) b
    exact mul_nonneg (by positivity) (quad_nonneg s)
theorem vectorPulled {F : R2d → ℝ} {a C m m' ρ : ℝ} (ha : 0 < a) (hF : ∀ ν : R2d, ‖ν‖ = 1 → a ≤ F ν ∧ F ν ≤ C) (hrot : ∀ ν, F (rot (π / 3) ν) = F ν) (hm' : 0 < m')
    (hsum : ∀ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → R2d), (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) → m ≤ ∑ i, lam i * F (ν i))
    (hρ : 0 ≤ ρ) (hP : Pull ρ m m') :
    ∃ v : R2d, (inner ℝ v (e (π / 2)) : ℝ) = m' ∧ ‖v‖ ≤ ρ ∧ ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν := by
  have hm : 0 < m := hm'.trans_le hP.le
  obtain ⟨v, v1, v2, v3⟩ := vectorExists F a C m ha hF hrot hm.le hsum
  have hF0 : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν := fun ν hν => ha.le.trans (hF ν hν).1
  rw [inner_y] at v1
  have s3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := norm_sq_eq v
  obtain ⟨t, ht⟩ : ∃ t, t = √3 * |v 0| / m := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hx : √3 * |v 0| = t * m := by rw [ht]; field_simp
  have hx2 : (v 0) ^ 2 = m ^ 2 * (t ^ 2 / 3) := by
    have h1 : (√3 * |v 0|) ^ 2 = (t * m) ^ 2 := by rw [hx]
    rw [mul_pow, s3', sq_abs] at h1
    linarith
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hm]
    have h1 : ‖v‖ ^ 2 ≤ (2 / √3 * m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) v2 2
    rw [hsq, v1, mul_pow, div_pow, s3'] at h1
    refine le_of_sq_le_sq ?_ hm.le
    rw [mul_pow, s3', sq_abs]
    linarith
  obtain ⟨s, s0, s1, p1, p2⟩ := hP t ht0 ht1
  have hrot' : ∀ ν, F (rot (-(π / 3)) ν) = F ν := fun ν => by
    rw [← hrot (rot (-(π / 3)) ν)]
    congr 1
    apply ext2 <;> simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg] <;>
      linear_combination (ν _) * Real.sin_sq_add_cos_sq (π / 3)
  obtain ⟨v', w1, w2, w3, w4⟩ : ∃ v' : R2d, v' 1 = m * (1 + t) / 2 ∧ ‖v'‖ = ‖v‖ ∧ (inner ℝ v v' : ℝ) = ‖v‖ ^ 2 / 2 ∧
      ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ v' ν : ℝ) ≤ F ν := by
    rcases le_total 0 (v 0) with h | h
    · refine ⟨rot (π / 3) v, ?_, norm_rot _ _, ?_, fun ν hν => ?_⟩
      · rw [abs_of_nonneg h] at hx
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_pi_div_three, Real.sin_pi_div_three]
        linarith
      · rw [hsq, inner_eq]
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_pi_div_three]
        ring
      · rw [inner_rot_left, ← hrot' ν]
        exact v3 _ (by rw [norm_rot, hν])
    · refine ⟨rot (-(π / 3)) v, ?_, norm_rot _ _, ?_, fun ν hν => ?_⟩
      · rw [abs_of_nonpos h] at hx
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
        linarith
      · rw [hsq, inner_eq]
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.cos_pi_div_three]
        ring
      · rw [inner_rot_left, neg_neg, ← hrot ν]
        exact v3 _ (by rw [norm_rot, hν])
  obtain ⟨u, hu⟩ : ∃ u : R2d, u = (1 - s) • v + s • v' := ⟨_, rfl⟩
  have hs1 : 0 ≤ 1 - s := by linarith
  have u1 : u 1 = m * (1 - s * (1 - t) / 2) := by
    rw [hu, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, v1, w1]
    ring
  have u2 : ‖u‖ ^ 2 = ‖v‖ ^ 2 * (1 - s + s ^ 2) := by
    rw [hu, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, w2, w3, Real.norm_of_nonneg s0, Real.norm_of_nonneg hs1]
    ring
  have u3 : ‖u‖ ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ
    rw [u2, hsq, v1, hx2]
    exact le_trans (le_of_eq (by ring)) p2
  have u4 : ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ u ν : ℝ) ≤ F ν := fun ν hν => by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (v3 ν hν) hs1
    have h2 := mul_le_mul_of_nonneg_left (w4 ν hν) s0
    linarith
  have u5 : m' ≤ u 1 := by rw [u1]; exact p1
  have u6 : 0 < u 1 := hm'.trans_le u5
  have c1 : m' / u 1 ≤ 1 := (div_le_one u6).2 u5
  have c0 : 0 ≤ m' / u 1 := by positivity
  refine ⟨(m' / u 1) • u, ?_, ?_, fun ν hν => ?_⟩
  · rw [inner_y, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ u6.ne']
  · rw [norm_smul, Real.norm_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans u3
  · rw [real_inner_smul_left]
    calc m' / u 1 * (inner ℝ u ν : ℝ) ≤ m' / u 1 * F ν := mul_le_mul_of_nonneg_left (u4 ν hν) c0
      _ ≤ 1 * F ν := mul_le_mul_of_nonneg_right c1 (hF0 ν hν)
      _ = F ν := one_mul _
structure IsPrice (b c : ℝ) (G : ℝ → ℝ) : Prop where
  mono : ∀ x y, x ≤ y → G x ≤ G y
  lip : ∀ x y, x ≤ y → G y - G x ≤ y - x
  top : ∀ x, G x ≤ c * b
  pull : ∀ x, 0 ≤ x → ∃ W, 0 ≤ W ∧ W ≤ x ∧ Pull (2 * b) W (G x)
theorem IsPrice.le_self {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) {x : ℝ} (hx : 0 ≤ x) : G x ≤ x := by
  obtain ⟨W, -, h1, h2⟩ := h.pull x hx
  exact h2.le.trans h1
theorem Pull.chord {ρ h₀ F σ x : ℝ} (h0 : 0 < h₀) (h0ρ : 4 / 3 * h₀ ^ 2 ≤ ρ ^ 2) (hF : h₀ < F) (hP : Pull ρ F (F - σ * (F - h₀))) (hx0 : h₀ ≤ x) (hx : x ≤ F) :
    Pull ρ x (x - σ * (x - h₀)) := by
  intro t t0 t1
  obtain ⟨s, s0, s1, p1, p2⟩ := hP t t0 t1
  have hd : 0 < F - h₀ := sub_pos.2 hF
  have hxp : 0 < x := h0.trans_le hx0
  have hFp : 0 < F := h0.trans hF
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (x - h₀) / (F - h₀) := ⟨_, rfl⟩
  have m0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg (by linarith) hd.le
  have m1 : μ ≤ 1 := by rw [hμ, div_le_one hd]; linarith
  have hμ1 : μ * (F - h₀) = x - h₀ := by rw [hμ, div_mul_cancel₀ _ hd.ne']
  have hμx : x = (1 - μ) * h₀ + μ * F := by linarith
  obtain ⟨s', hs'⟩ : ∃ s', s' = μ * F * s / x := ⟨_, rfl⟩
  have e1 : x * s' = μ * F * s := by rw [hs']; field_simp
  have hA : 0 < 1 + t ^ 2 / 3 := by positivity
  have hA1 : 1 + t ^ 2 / 3 ≤ 4 / 3 := by nlinarith
  refine ⟨s', by rw [hs']; positivity, ?_, ?_, ?_⟩
  · rw [hs', div_le_one hxp]
    have h1 : μ * F * s ≤ μ * F * 1 := mul_le_mul_of_nonneg_left s1 (by positivity)
    have h2 : 0 ≤ (1 - μ) * h₀ := mul_nonneg (by linarith) h0.le
    linarith
  · have h1 : F * (s * (1 - t)) ≤ 2 * (σ * (F - h₀)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 m0
    have h3 : x * (1 - s' * (1 - t) / 2) = x - x * s' * (1 - t) / 2 := by ring
    have h4 : μ * (2 * (σ * (F - h₀))) = 2 * σ * (μ * (F - h₀)) := by ring
    rw [h3, e1]
    rw [h4, hμ1] at h2
    linarith
  · have h1 : x ^ 2 * ((1 + t ^ 2 / 3) * (1 - s' + s' ^ 2)) = (1 + t ^ 2 / 3) * (x ^ 2 - x * (x * s') + (x * s') ^ 2) := by ring
    have k1 : (1 + t ^ 2 / 3) * h₀ ^ 2 ≤ ρ ^ 2 := (mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)).trans h0ρ
    have k2 : (1 + t ^ 2 / 3) * h₀ * F * (2 - s) ≤ 2 * ρ ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have k4 : (1 + t ^ 2 / 3) * F ^ 2 * (2 - s) ^ 2 ≤ 4 * ρ ^ 2 := by
        have k5 : (2 - s) ^ 2 ≤ 4 * (1 - s + s ^ 2) := by nlinarith [sq_nonneg s]
        have k6 := mul_le_mul_of_nonneg_left k5 (show 0 ≤ (1 + t ^ 2 / 3) * F ^ 2 by positivity)
        linarith
      calc ((1 + t ^ 2 / 3) * h₀ * F * (2 - s)) ^ 2 = (1 + t ^ 2 / 3) * h₀ ^ 2 * ((1 + t ^ 2 / 3) * F ^ 2 * (2 - s) ^ 2) := by ring
        _ ≤ ρ ^ 2 * (4 * ρ ^ 2) := mul_le_mul k1 k4 (by positivity) (sq_nonneg _)
        _ = (2 * ρ ^ 2) ^ 2 := by ring
    have m2 : 0 ≤ 1 - μ := by linarith
    have q1 := mul_le_mul_of_nonneg_left k1 (sq_nonneg (1 - μ))
    have q2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg m2 m0)
    have q3 := mul_le_mul_of_nonneg_left p2 (sq_nonneg μ)
    rw [h1, e1, hμx]
    calc _ = (1 - μ) ^ 2 * ((1 + t ^ 2 / 3) * h₀ ^ 2) + (1 - μ) * μ * ((1 + t ^ 2 / 3) * h₀ * F * (2 - s)) +
          μ ^ 2 * (F ^ 2 * ((1 + t ^ 2 / 3) * (1 - s + s ^ 2))) := by ring
      _ ≤ (1 - μ) ^ 2 * ρ ^ 2 + (1 - μ) * μ * (2 * ρ ^ 2) + μ ^ 2 * ρ ^ 2 := by linarith
      _ = ρ ^ 2 := by ring
def pl (h₀ F σ h : ℝ) : ℝ := min h F - σ * max (min h F - h₀) 0
theorem pl_diff {h₀ F σ x y : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (h : x ≤ y) : pl h₀ F σ x ≤ pl h₀ F σ y ∧ pl h₀ F σ y - pl h₀ F σ x ≤ y - x := by
  have a1 : min x F ≤ min y F := min_le_min_right F h
  have a2 : min y F - min x F ≤ y - x := by
    rcases le_total x F with h2 | h2
    · rw [min_eq_left h2]
      linarith [min_le_left y F]
    · rw [min_eq_right h2]
      linarith [min_le_right y F]
  have a3 : max (min x F - h₀) 0 ≤ max (min y F - h₀) 0 := max_le_max_right 0 (by linarith)
  have a4 : max (min y F - h₀) 0 - max (min x F - h₀) 0 ≤ min y F - min x F := by
    rcases le_total (min y F - h₀) 0 with h2 | h2
    · rw [max_eq_right h2]
      linarith [le_max_right (min x F - h₀) 0]
    · rw [max_eq_left h2]
      linarith [le_max_left (min x F - h₀) 0]
  have a5 := mul_le_mul_of_nonneg_left a3 h0
  have a6 := mul_le_mul_of_nonneg_left a4 h0
  have a7 : σ * (min y F - min x F) ≤ 1 * (min y F - min x F) := mul_le_mul_of_nonneg_right h1 (by linarith)
  unfold pl
  constructor <;> linarith
theorem pl_top {h₀ F σ : ℝ} (hF : h₀ ≤ F) {x : ℝ} (h : F ≤ x) : pl h₀ F σ x = F - σ * (F - h₀) := by
  rw [pl, min_eq_right h, max_eq_left (by linarith)]
theorem isPrice_pl {b c h₀ F σ : ℝ} (h0 : 0 < h₀) (hb : 4 / 3 * h₀ ^ 2 ≤ (2 * b) ^ 2) (hF : h₀ < F) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hP : Pull (2 * b) F (F - σ * (F - h₀))) (hc : F - σ * (F - h₀) ≤ c * b) : IsPrice b c (pl h₀ F σ) where
  mono := fun _ _ h => (pl_diff hσ0 hσ1 h).1
  lip := fun _ _ h => (pl_diff hσ0 hσ1 h).2
  top := fun x => by
    rcases le_total F x with h | h
    · rw [pl_top hF.le h]
      exact hc
    · refine (pl_diff hσ0 hσ1 h).1.trans ?_
      rw [pl_top hF.le le_rfl]
      exact hc
  pull := fun x hx => by
    rcases le_total F x with h | h
    · exact ⟨F, (h0.trans hF).le, h, by rw [pl_top hF.le h]; exact hP⟩
    rcases le_total h₀ x with h' | h'
    · refine ⟨x, hx, le_rfl, ?_⟩
      rw [pl, min_eq_left h, max_eq_left (by linarith)]
      exact hP.chord h0 hb hF h' h
    · refine ⟨x, hx, le_rfl, fun t t0 t1 => ⟨0, le_rfl, zero_le_one, ?_, ?_⟩⟩
      · rw [pl, min_eq_left h, max_eq_right (by linarith)]
        linarith
      · have h1 : x ^ 2 ≤ h₀ ^ 2 := pow_le_pow_left₀ hx h' 2
        have h2 : (1 + t ^ 2 / 3) ≤ 4 / 3 := by nlinarith
        have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg h₀)
        linarith
end
end E99Hoop.Slim.S06
end

section -- E99Hoop.Slim.S12.RimOwn
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Slim.S12
noncomputable section
open Block Box Price
theorem Ro2.lat {G : Set R2d} {R D : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (j : K.ι) (hD : Limit.Near R (K.dir j) D) {x : R2d} {φ l a c σ ε : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : 2 * a < c)
    (hσ : 0 < σ) (hε : 0 < ε) (hsm : ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ G ∧
      μ.real (slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (-c * ρ) (-a * ρ) \ K.E j) ≤ l * (-a - -c) * ρ ^ 2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (D n) ≤ σ) ∧ FitsSlab R Y o σ ε d x φ l (-c) (-a) ρ := by
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := Co.step latticeUnique hl ha hac
  have lim0 : ∀ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), s * C ≤ σ / 2 := fun C =>
    nhdsWithin_le_nhds (((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).eventually_le_const (half_pos hσ))
  obtain ⟨σ₁, hs3, hσ₁, hs2⟩ := ((lim0 C).and (Ioc_mem_nhdsGT (lt_min hσ hσa))).exists
  obtain ⟨ϑ, hϑ, hfit⟩ := collarFits l (-c) (-a) (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) (lt_min hε hε₁)
  obtain ⟨ρ₀, hρ₀, hsm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hsm ϑ hϑ)
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ ∧ Limit.Near R d D := fun ρ hρ h1 => by
    obtain ⟨g1, g2, g3⟩ := hsm ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, (hn j g3).trans (h.top.eventually_ge_atTop 0) hD⟩
  have flip : ∀ {ρ : ℝ} {d : ℕ → ℝ}, 0 < ρ → FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ → FitsSlab R Y o σ₁ ε₁ d x (φ + π) l a c ρ :=
    fun hρ q => by simpa only [neg_neg] using fitsSlab_flip.2 (q.weaken h.top hρ.le le_rfl (min_le_right _ _) le_rfl)
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  filter_upwards [Ioc_mem_nhdsGT hρ₀, lim0 K₀] with ρ ⟨hρ, hρ'⟩ h2
  obtain ⟨d, hd, hd'⟩ := Co.halving h.top (by positivity) (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le (hs2.trans (min_le_right _ _)) g1 g3 g4 (flip g1 q1) (flip (by linarith) q2)) h0 hK₀ hρ hρ'
  refine ⟨d, hd'.mono fun n hn => ?_, hd.weaken h.top hρ.le (hs2.trans (min_le_left _ _)) (min_le_left _ _) le_rfl⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ.le
  rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at h3
  linarith
set_option maxHeartbeats 1000000 in
theorem rimOwn_of (h : RimSlab) : RimOwn := by
  obtain ⟨C, hC, η₁, hη₁, h⟩ := h
  refine ⟨4 + 5 / 2 * C, by positivity, min η₁ (1 / 100), by positivity, fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have hη1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, R₁, h⟩ := h (-τ₀) (noCoincidence_neg hτ₀) η hη (hη0.trans (min_le_left _ _))
  refine ⟨r / 2, by positivity, fun S ι θ τ B x D W B₀ hι hx hD hθ hB hW1 hW => ge_of_tendsto hD ?_⟩
  have hs0 := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hK := Ge.K₁_nonneg S
  obtain ⟨x1, x2, -, -⟩ := hx.mem
  set X := pos 0 S.φ x
  have hlat := Ro2.lat B.lim B.K B.p (D := fun n => S.β n - τ n) (B.near.trans (.of_forall fun n => (Ge.R_pos S n).le) ⟨B₀, .of_forall fun n => by
    have := hB n
    rwa [tiltDist, show τ n - (S.β n - θ n) = θ n - (S.β n - τ n) by ring] at this⟩) two_pos hη (c := 5 * η) (by linarith) hη (mul_pos hη hs0)
    fun ϑ hϑ => Ro.collar_small hx two_pos hη (by linarith) hϑ
  have sm : ∀ u : ℝ, 0 < u → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < u := fun u hu => nhdsWithin_le_nhds (eventually_lt_nhds hu)
  filter_upwards [hlat, Ro.ball_sub hx, self_mem_nhdsWithin, sm 1 one_pos, sm (X / 4) (by linarith), sm ((S.lam - X) / 4) (by linarith),
    sm (η / (2 * (Ge.K₁ S + 1))) (by positivity)] with ρ ⟨d, h1, h2⟩ h3 (hρ : 0 < ρ) r1 r2 r3 r4
  rw [lt_div_iff₀ (by positivity)] at r4
  obtain ⟨n, e1, ⟨oL, e2⟩, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := (h1.and (h2.and ((Ro.exIn_lt B hρ.le (mul_pos hs0 hρ) h3 (.of_forall fun n => subset_rfl)).and
    (hW.and ((Ge.near S S.lam_pos (κ := η * ρ / 100) (by positivity)).and ((Ge.ev_N S hρ).and ((Ge.turn_in S).and
    ((Ge.under_hull S (M := S.lam + 2) (by linarith) (half_pos hρ)).and ((Ge.ev_R S (1000 / (η * ρ))).and ((Ge.ev_R S (R₁ / (η * ρ))).and
    (Ge.ev_R S (B₀ / (r / 2))))))))))))).exists
  have hR := Ge.R_pos S n
  set R := S.R n
  set H := S.H n
  rw [div_le_iff₀ (by positivity)] at e9 e10 e11
  obtain ⟨Y, hY⟩ : ∃ Y, Y = R * ρ := ⟨_, rfl⟩
  have y1 : 1000 ≤ η * Y := by subst hY; linarith
  have y2 : η * Y ≤ 1 / 100 * Y := mul_le_mul_of_nonneg_right hη1 (by subst hY; positivity)
  have y3 : Y ≤ R := by subst hY; exact mul_le_of_le_one_right hR.le r1.le
  have x3 : 4 * Y ≤ R * X := by subst hY; linarith [mul_lt_mul_of_pos_left r2 hR]
  have x4 : R * X + 4 * Y ≤ S.lam * R := by subst hY; linarith [mul_lt_mul_of_pos_left r3 hR]
  have x5 : S.lam * R - Y ≤ S.N n := by subst hY; linarith [(abs_le.1 e6).1]
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ R * X ∧ R * X < m + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, Y + 20 ≤ s ∧ (s : ℝ) < Y + 20 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have ms : s < m := by exact_mod_cast (by linarith : (s : ℝ) < m)
  have msN : m + s ≤ S.N n := by exact_mod_cast (by linarith : (m : ℝ) + s ≤ S.N n)
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = S.a n + S.N n - m := ⟨_, rfl⟩
  have hl' : (S.a n + S.N n : ℝ) - l = m := by rw [hl]; push_cast; ring
  obtain ⟨n1, -, n3⟩ := e5 l (by rw [abs_sub_comm, hl', Nat.abs_cast]; linarith)
  rw [hl', show η * ρ / 100 * R = η * Y / 100 by rw [hY]; ring] at n3
  obtain ⟨n3, n4⟩ := Ge.coords n3
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = H.α l - π := ⟨_, rfl⟩
  have f1 : e φ' = -e (H.α l) := by rw [← neg_eq_iff_eq_neg, ← e_add_pi, hφ', sub_add_cancel]
  have f2 : φ' + π / 2 = H.α l - π / 2 := by rw [hφ']; ring
  set z₀ := H.c l
  have row : ∀ j : ℤ, -s ≤ j → j ≤ s → |pos z₀ φ' (H.c (l - j)) - j| ≤ η ∧ |lvl z₀ φ' (H.c (l - j))| ≤ η := fun j j1 j2 => by
    have k1 := Ge.chain_abs (f := H.c) (u := e (H.α l)) (p := l) (q := l - j) fun i hi => by
      rw [H.c_step]
      exact (dist_e_le _ _).trans (e7 i l (by omega) (by omega) (by omega) (by omega))
    rw [Int.cast_sub, sub_sub_cancel_left, neg_smul, ← smul_neg, ← f1, abs_neg] at k1
    refine Ge.coords (k1.trans ?_)
    have k2 : |(j : ℝ)| ≤ s := abs_le.2 ⟨by exact_mod_cast j1, by exact_mod_cast j2⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    refine (mul_le_mul_of_nonneg_left (k2.trans (by linarith : _ ≤ 2 * Y)) hK).trans ?_
    subst hY
    linarith [mul_lt_mul_of_pos_right r4 hR, mul_pos hR hρ]
  have sh : ∀ b z, pos (S.o n + R • x) b z = pos (S.o n) b z - R * pos 0 b x := fun b z => by
    rw [pos, pos, pos, sub_zero, ← real_inner_smul_left, ← inner_sub_left, sub_sub]
  have L : ∀ z, lvl (S.o n + R • x) S.φ z = lvl (S.o n) S.φ z := fun z =>
    (sh _ z).trans (by rw [show pos 0 (S.φ + π / 2) x = 0 from hx.rim, mul_zero, sub_zero]; rfl)
  have FR : ∀ {l a c}, l ≤ 2 * Y → -(2 * Y) ≤ a → c ≤ 2 * Y →
      slab z₀ φ' l a c ⊆ slab (S.o n + R • x) S.φ (l + η * Y / 2) (a - η * Y / 2) (c + η * Y / 2) := fun hl ha hc z hz => by
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    have k := mem_ball_of_slab hz ha hc (by linarith : _ ≤ 4 * Y)
    have fr : ∀ a b, ‖e a - e b‖ ≤ η * ρ / 100 → |pos z₀ a z - (pos (S.o n) b z - pos (S.o n) b z₀)| ≤ η * Y / 25 := fun a b h => by
      rw [Ge.pos_sub, pos, ← inner_sub_right]
      refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul (mem_closedBall_iff_norm.1 k) h (norm_nonneg _) (by linarith))).trans ?_
      linarith [mul_le_mul_of_nonneg_left r1.le (by linarith : 0 ≤ η * Y)]
    have k1 := abs_le.1 (fr φ' S.φ (by rwa [f1, ← neg_add', norm_neg]))
    have k2 : |lvl z₀ φ' z - (lvl (S.o n) S.φ z - lvl (S.o n) S.φ z₀)| ≤ _ := fr (φ' + π / 2) (S.φ + π / 2) (by rwa [f2, Ge.norm_e_half])
    rw [mem_slab, L, sh, abs_le]
    rw [abs_le] at z1 k2 n3 n4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨u, k, u1, u2⟩ := exists_offset (τ n) τ₀
  have hang : tiltDist (d n - φ') (-(τ₀ + u)) ≤ tiltDist (d n) (S.β n - τ n) + tiltDist (H.α l) (S.β n) := by
    rw [← tiltDist_add_int _ _ (k - 3), tiltDist, show d n - φ' + ((k - 3 : ℤ) : ℝ) * (π / 3) - -(τ₀ + u) = (d n - (S.β n - τ n)) - (H.α l - S.β n) by
      rw [u1, hφ']; push_cast; ring, AddCircle.coe_sub]
    exact norm_sub_le _ _
  have fit := e2.mono (m' := η * √η * Y ^ 2) ((FR (l := (2 - 12 * η) * Y / 2 + 10) (a := 9 - 4 * (η * Y)) (c := -(2 * (η * Y) + 1)) (by linarith) (by linarith)
    (by linarith)).trans (slab_mono (by subst hY; linarith) (by subst hY; linarith) (by subst hY; linarith))) le_rfl (by rw [hY])
  have key := h (S.A n) H.tri z₀ φ' ((2 - 12 * η) * Y) (η * Y) _ (d n) (-(τ₀ + u)) 0 oL H.hoop.sep H.del H.adm (by subst hY; linarith) (by linarith)
    (by positivity) (fun z hz _ => ?_) (fun z hz => ?_) fit (fun j hj => ?_) ?_ ?_
  rotate_left
  · rw [lvl, f2]
    linarith [H.side_normal l (left_mem_segment ℝ _ _) hz]
  · obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    obtain ⟨u1, u2⟩ := row (-s) le_rfl (by omega)
    obtain ⟨w1, w2⟩ := row s (by omega) le_rfl
    push_cast at u1 w1
    obtain ⟨y, y4, y5⟩ : ∃ y, pos z₀ φ' y = pos z₀ φ' z ∧ lvl z₀ φ' y = -Y := ⟨_, pos_pt _ _ _ _, lvl_pt _ _ _ _⟩
    have g := mem_slab.1 (FR (by linarith) (by linarith) (by linarith) (mem_slab.2 ⟨y4 ▸ z1, y5.ge, y5.le⟩))
    rw [L, sh, abs_le] at g
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
    rw [abs_le] at z1 u1 u2 w1 w2
    have hc := convex_convexHull ℝ (S.A n : Set R2d)
    obtain ⟨t, t0, t1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ') (x := pos z₀ φ' z) hc (H.c_mem_hull (l - -s)) (H.c_mem_hull (l - s))
      (by linarith) (by linarith)
    refine Rim.mem_of_between hc (e8 y (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by subst hY; linarith)) hs y4 hsx (by linarith)
      (z3.trans ?_)
    rw [Rim.lvl_comb]
    linarith [mul_le_mul_of_nonneg_left u2.1 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left w2.1 t0]
  · rw [add_zero] at hj ⊢
    have hj' := abs_le.1 (hj.trans (by linarith : _ ≤ (s : ℝ)))
    obtain ⟨k1, k2⟩ := row j (by exact_mod_cast hj'.1) (by exact_mod_cast hj'.2)
    exact ⟨_, H.c_mem _, H.c_frontier _, k1, (abs_le.1 k2).1⟩
  · rw [show -(τ₀ + u) - -τ₀ = -u by ring, abs_neg, ← u2]
    linarith [tiltDist_triangle (τ n) (S.β n - θ n) τ₀, hθ n, le_of_mul_le_mul_left ((hB n).trans e11) hR]
  · have k2 := (tiltDist_le_abs (H.α l) (S.β n)).trans (e7 l (S.i n) (by omega) (by omega) (S.lo n) (S.hi n))
    rw [le_div_iff₀ hR] at k2
    rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul hang (by linarith : _ ≤ 2 * Y) (by linarith) (add_nonneg (tiltDist_nonneg _ _) (tiltDist_nonneg _ _))).trans ?_
    subst hY
    linarith [mul_le_mul_of_nonneg_right k2 hρ.le]
  replace key := key.trans (add_le_add (Rim.exIn_mono' (V := disk R (S.o n) x ρ) H.del H.adm fun z _ hz => mem_ball_of_slab (k := 4 * (η * Y) + 1 + η * Y / 2)
    (FR (by linarith) (by linarith) (by linarith) hz) (by linarith) (by linarith) (by subst hY; linarith)) le_rfl)
  rw [eRim_neg, ← eRim_periodic.int_mul k, ← u1, show η * √η * Y ^ 2 / (η * Y) = √η * Y by field_simp] at key
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hR
  have q1 := mul_le_mul_of_nonneg_right hηs (by linarith : 0 ≤ Y)
  have q2 := mul_le_mul_of_nonneg_right e4 (by linarith : 0 ≤ (2 - 12 * η) * Y)
  have q3 := mul_le_mul_of_nonneg_right hW1 (by linarith : 0 ≤ η * Y)
  have q4 : C * (√η * ((2 - 12 * η) * Y) + √η * Y + η * Y + 1) ≤ C * (5 * (√η * Y)) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hs0.le (by linarith : 0 ≤ η * Y)]) hC
  change exIn H.tri _ < _ at e3
  subst hY
  linarith
end
end E99Hoop.Slim.S12
end

section -- E99Hoop.Box.Main
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Fin
theorem vert {κ b M Hb s : ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {a : ℕ → R2d} {ℓ H x : ℕ → ℝ} {μ : Measure R2d} [IsFiniteMeasure μ]
    (BL : BoxLim κ b M Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) (hp : PairFloor b)
    (hPL : ∀ z ∈ rect Hb, ∀ c : R2d, c ≠ 0 → Dens.FlatAt μ z c → Dens.FillsHalf (BL.K.E BL.L) z (-c) → Dens.FillsHalf (BL.K.E BL.P) z c → s * c 1 ≤ 1) :
    Vert κ b s Hb μ BL.K.E BL.P BL.L where
  κ_pos := hκ
  b_pos := hb
  s_pos := hs
  height := BL.Hb_ge
  part := BL.K.part
  iso := BL.K.iso
  ne := BL.ne
  areaP := BL.areaP
  areaL := BL.areaL
  massP := BL.massP
  massL := BL.massL
  priceAll := Eventually.of_forall fun z hz i j c hij hc h1 h2 h3 => hp BL.lim BL.K i j z c hz hij hc h1 h2 h3
  pricePL := Eventually.of_forall fun z hz c hc h1 h2 h3 => hPL z hz c hc h1 h2 h3
theorem cStar_le : cStar ≤ 0.3175 := by
  have h1 : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  have h2 : (1.73 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith
end Fin
theorem short_boxes (hz : ZigzagWall) (hw : ExistsWave 0.2044) {c₂ : ℝ}
    (hlim : ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
      ∀ (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set R2d)) → (∀ n, IsDelaunay (Y n) (tri n)) →
        (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
        (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure R2d), IsFiniteMeasure μ ∧
          Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ))
    {κ ε η η₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hε : 0 < ε) (hε1 : ε < 1 / 100) (hη : 0 < η) (hη₂ : 0 < η₂) (hη₂c : η₂ ≤ c₂) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (ℓ H x : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ 1 / 100 → ℓ * |x| ≤ η →
      GoodBox κ (κ * 0.2044 / 16) η₂ η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup := Fin.cStar_le
  by_contra hcon
  push Not at hcon
  choose Y 𝒯 a ℓ H x h1 h2 h3 h4 h5 h6 h7 using fun n : ℕ => hcon ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => by linarith [h3 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htop : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun n => by linarith [h3 n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ 0.2044 (cStar - ε) η η₂ hκ hκ1 (by norm_num) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x h1 h2 hℓ1 htop h4 h6 h7
  have hdL : Limit.Near (ℓ ∘ φ) (BL.K.dir BL.L) fun _ => π / 6 := by
    refine BL.dirL.trans (BL.lim.pos.mono fun n hn => hn.le) ⟨η, Eventually.of_forall fun n => ?_⟩
    have h8 : tiltDist (π / 6 + (x ∘ φ) n) (π / 6) ≤ |x (φ n)| := (tiltDist_le_abs _ _).trans (le_of_eq (by simp))
    exact (mul_le_mul_of_nonneg_left h8 (by linarith [hℓ1 (φ n)] : 0 ≤ ℓ (φ n))).trans (h5 (φ n))
  have hpair : PairFloor 0.2044 := pairFloor (by norm_num) hw
  have hV := Fin.vert (s := cStar) BL hκ (by norm_num) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    lemmaA_of hz hw sideFits hpair BL.lim BL.K BL.P BL.L z c hzr BL.ne hc BL.dirP hdL h8 h9 h10
  have h8 := vertFloor hV (by linarith)
  have h9 : μ.real (rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  linarith [BL.mass]
theorem box_zero (hz : ZigzagWall) (hw : ExistsWave 0.2044) : ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∃ N₀ : ℝ, ∃ xB > 0, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (ℓ H x : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * 0.2044 / 16) (c₁ * κ * η) η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup := Fin.cStar_le
  have hpair : PairFloor 0.2044 := pairFloor (by norm_num) hw
  obtain ⟨c₂, hc₂, hlim⟩ := boxLimits
  obtain ⟨c₃, hc₃, hhalf⟩ := halves collarFits latticeUnique
  refine ⟨min c₂ c₃, lt_min hc₂ hc₃, fun κ hκ hκ1 ε hε hε1 η hη hη1 => ?_⟩
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hη₂ : 0 < min c₂ c₃ * κ * η := by
    have := lt_min hc₂ hc₃
    positivity
  have hη₂c : min c₂ c₃ * κ * η ≤ c₂ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hκη.le).trans (mul_le_of_le_one_right hc₂.le (by nlinarith))
  have hη₂3 : min c₂ c₃ * κ * η ≤ c₃ * κ * η := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hκη.le
  generalize min c₂ c₃ * κ * η = η₂ at hη₂ hη₂c hη₂3 ⊢
  obtain ⟨N₀, hN₀, hshort⟩ := short_boxes hz hw hlim hκ hκ1 hε hε1 hη hη₂ hη₂c
  refine ⟨N₀, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (100 * ((n : ℝ) + 1)) := fun n => by positivity
  choose Y 𝒯 a₀ ℓ₀ H₀ x hsep hdel hℓ₀ hx hg₀ hb₀ using fun n : ℕ => hcon _ (hpos n)
  let Λ : ℕ → Set ℝ := fun n => {l | N₀ ≤ l ∧ ∃ (a : R2d) (H : ℝ), GoodBox κ (κ * 0.2044 / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H ∧
    exIn (𝒯 n) (boxPart a 0 l 0 H) ≤ (cStar - ε) * l}
  have hΛb : ∀ n, BddBelow (Λ n) := fun n => ⟨N₀, fun l hl => hl.1⟩
  have hΛn : ∀ n, (Λ n).Nonempty := fun n => ⟨ℓ₀ n, hℓ₀ n, a₀ n, H₀ n, hg₀ n, hb₀ n⟩
  have hΛ1 : ∀ n, 1 ≤ sInf (Λ n) := fun n => hN₀.trans (le_csInf (hΛn n) fun l hl => hl.1)
  choose ℓ hℓΛ hℓlt using fun n => exists_lt_of_csInf_lt (hΛn n) (show sInf (Λ n) < 1.01 * sInf (Λ n) by linarith [hΛ1 n])
  choose hℓN a H hgood hbad using hℓΛ
  have hmin : ∀ n l, N₀ ≤ l → l ≤ ℓ n / 2 → ∀ (a : R2d) (H : ℝ), GoodBox κ (κ * 0.2044 / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H →
      (cStar - ε) * l < exIn (𝒯 n) (boxPart a 0 l 0 H) := by
    intro n l h1 h2 a H h3
    by_contra h4
    have h5 := csInf_le (hΛb n) (show l ∈ Λ n from ⟨h1, a, H, h3, not_lt.1 h4⟩)
    linarith [hℓlt n, hΛ1 n]
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => hN₀.trans (hℓN n)
  have hx1 : ∀ n, |x n| ≤ 1 / 100 := fun n => (hx n).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have htop : Tendsto ℓ atTop atTop := by
    have h1 : ∀ n : ℕ, η * (100 * ((n : ℝ) + 1)) ≤ ℓ n := by
      intro n
      have h2 : η < ℓ n * |x n| := by
        by_contra h3
        exact absurd (hbad n) (not_le.2 (hshort _ _ _ _ _ _ (hsep n) (hdel n) (hℓN n) (hx1 n) (not_lt.1 h3) (hgood n)))
      have h3 : ℓ n * |x n| ≤ ℓ n * (1 / (100 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left (hx n) (by linarith [hℓ1 n])
      have h4 := h2.le.trans h3
      rwa [mul_one_div, le_div_iff₀ (by positivity)] at h4
    refine tendsto_atTop_mono h1 ?_
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 100) |>.const_mul_atTop hη
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ 0.2044 (cStar - ε) η η₂ hκ hκ1 (by norm_num) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x hsep hdel hℓ1 htop hx1 hgood hbad
  have hV := Fin.vert (s := cStar - ε) BL hκ (by norm_num) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    small_price sideFits hpair BL.lim BL.K BL.ne hzr hc BL.dirP BL.dirL h8 h9 h10 hκ hκ1 (ϑ := κ * 0.2044 / 16) (by positivity) hη₂ hη (by linarith) (by linarith)
      fun ρ hρ hρ1 => by
        filter_upwards [BL.lim.top.eventually_ge_atTop (N₀ / ρ), BL.lim.pos] with n h1 h2 a' h3
        rw [div_le_iff₀ hρ] at h1
        refine (hmin (φ n) _ h1 ?_ a' _ h3).le
        have : (ℓ ∘ φ) n * ρ ≤ (ℓ ∘ φ) n * (1 / 2) := mul_le_mul_of_nonneg_left hρ1 h2.le
        exact this.trans (le_of_eq (by simp [div_eq_mul_inv]))
  have h9 : μ.real (rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h10 := vertFloor hV (by linarith)
  have hmass := BL.mass
  obtain ⟨lo, hi, g1, g2, g3, g4, g5, g6⟩ := vertStrip hV (by linarith) (by linarith)
  have hout : μ (rect Hb)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl BL.lim.isOpen.measurableSet]
    linarith
  have hgap : hi - lo ≤ 2 := g4.trans (by rw [div_le_iff₀ (by norm_num)]; linarith)
  obtain ⟨n, ⟨u, w, hu, hwH, hhalves⟩, h11, h12⟩ := ((hhalf BL hκ hκ1 (by norm_num) hη (by linarith) hη₂ hη₂3 (fun n => hgood (φ n)) g1 g2 g3 hgap g5 g6 hout).and
    ((BL.lim.top.eventually_ge_atTop (2 * N₀)).and BL.lim.pos)).exists
  simp only [Function.comp_apply] at hhalves h11 h12 hwH
  have hN : N₀ ≤ ℓ (φ n) / 2 := by linarith
  have b1 := hmin (φ n) _ hN le_rfl _ _ (hhalves 0 (Or.inl rfl))
  have b2 := hmin (φ n) _ hN le_rfl _ _ (hhalves (ℓ (φ n) / 2) (Or.inr rfl))
  have hsum : exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) +
      exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) ≤ exIn (𝒯 (φ n)) (boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n))) := by
    classical
    simp only [exIn, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T hT => ?_
    have hpos : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) → 0 ≤ exF T := fun hc =>
      ((hgood (φ n)).clean.1 T hT ⟨_, Price.centroid_mem_hull ((hdel (φ n)).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩).exF_nonneg
    by_cases c1 : centroid T ∈ boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
    · have c2 : centroid T ∉ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u) := fun c2 => by
        have d1 := (Ha.mem_half.1 c1).2.1
        have d2 := (Ha.mem_half.1 c2).1
        linarith
      have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
        obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c1
        exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [if_pos c1, if_neg c2, if_pos c3, add_zero]
    · by_cases c2 : centroid T ∈ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
      · have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
          obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c2
          exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
        rw [if_neg c1, if_pos c2, if_pos c3, zero_add]
      · rw [if_neg c1, if_neg c2, add_zero]
        split_ifs with c3
        · exact hpos c3
        · exact le_rfl
  have hb := hbad (φ n)
  linarith
theorem boxPrice_of (hz : ZigzagWall) (hw : ExistsWave 0.2044) : BoxPrice 0.2044 := by
  obtain ⟨c₁, hc₁, h⟩ := box_zero hz hw
  refine ⟨c₁, hc₁, fun κ hκ hκ1 ε hε hε1 => ⟨1 / 100, by norm_num, fun η hη hη1 => ?_⟩⟩
  obtain ⟨N₀, xB, hxB, h1⟩ := h κ hκ hκ1 ε hε hε1 η hη hη1
  refine ⟨N₀, xB, hxB, fun Y 𝒯 a β ℓ H x hsep hdel _ hℓ hx hg => ?_⟩
  have h2 := h1 _ _ _ ℓ H x (Mo.sep_mv hsep) (Mo.isDelaunay_mv hdel) hℓ hx (Mo.goodBox_zero hdel hg)
  rwa [Mo.exIn_box_zero hdel] at h2
end
end E99Hoop.Box
end

section -- E99Hoop.Slim.S02.Waves198
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S02.Waves198
def Two : Prop := ExistsWave 0.198 ∧ S12.RowWave 0.2049894
theorem rowWave (hR : SortedCert W15b198.phiR) : S12.RowWave 0.2049894 := by
  obtain ⟨D, hD⟩ := wavesR_of _ W15b198.pR W15b198.tableP_R (W15b198.condC_R_of_sorted hR)
  refine ⟨D, fun θ o => ⟨_, _, hD θ o 0, ?_⟩⟩
  rw [real_inner_smul_left, inner_e_e, show θ + ((0 : ℤ) : ℝ) * (π / 3) + π / 2 - (θ + π / 2) = 0 by push_cast; ring, Real.cos_zero, mul_one]
  exact le_trans (by norm_num) W15b198.pR_ge
theorem two_of_sorted (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : Two := ⟨W15b198.existsWave_of_sortedCert hR hA, rowWave hR⟩
theorem two_of_data {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') : Two := two_of_sorted (sorted_R (cR.toK kR15N32)) (sorted_A cA.toK)
end E99Hoop.Slim.S02.Waves198
end

section -- E99Hoop.Rim.FlatRun
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace Fr
noncomputable section
theorem w_le_half (τ : ℝ) : w τ ≤ 1 / 2 := by
  have h2 := (wallBasics_holds.2 τ).2
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith
theorem final_sum {W N ℓ E Cs s h M X L : ℝ} (hW1 : W ≤ 1 / 2) (hCs : 0 ≤ Cs) (hs : 0 ≤ s) (hN : 0 ≤ N) (hhN : 110 ≤ h * N)
    (hℓ : ℓ ≤ N) (hNℓ : N - ℓ ≤ 8 * (s * N) + 18 * (h * N) + 86) (hM : M ≤ 2 * (s * N)) (hX : X ≤ 2 * (h * N)) (hL : L ≤ 2)
    (hE : W * ℓ ≤ E + Cs * (s * ℓ + M + X + L + 1)) : (W - (3 * Cs + 50) * (h + s)) * N ≤ E := by
  have h1 : s * ℓ ≤ s * N := mul_le_mul_of_nonneg_left hℓ hs
  have h2 : Cs * (s * ℓ + M + X + L + 1) ≤ Cs * (3 * (s * N) + 3 * (h * N)) := mul_le_mul_of_nonneg_left (by linarith) hCs
  have h3 : W * (N - ℓ) ≤ 1 / 2 * (8 * (s * N) + 18 * (h * N) + 86) := mul_le_mul hW1 hNℓ (by linarith) (by norm_num)
  have h4 : 0 ≤ s * N := mul_nonneg hs hN
  have h5 : (W - (3 * Cs + 50) * (h + s)) * N = W * ℓ + W * (N - ℓ) - Cs * (3 * (s * N) + 3 * (h * N)) - 50 * (h * N) - 50 * (s * N) := by ring
  rw [h5]
  linarith
theorem exists_frame_tilt {τ τ₀ r : ℝ} (hτ : GoodTilt τ) (h : tiltDist τ τ₀ ≤ r) :
    ∃ τ' : ℝ, GoodTilt τ' ∧ |τ' - -τ₀| ≤ r ∧ w τ' = w τ ∧ ∃ k : ℤ, τ' = -τ + k * (π / 3) := by
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ τ₀
  refine ⟨-τ + k * (π / 3), hτ.neg.add_int k, ?_, by rw [w_add_int, w_neg], k, rfl⟩
  rw [show -τ + k * (π / 3) - -τ₀ = -x by rw [h1]; ring, abs_neg, ← h2]
  exact h
theorem frame_dist {τ β θ τ' : ℝ} (m k : ℤ) (hk : τ' = -τ + k * (π / 3)) : tiltDist (θ - (β + m * (2 * π) - π)) τ' = tiltDist θ (β - τ) := by
  have h1 : θ - (β + m * (2 * π) - π) = (θ - β) + ((3 - 6 * m : ℤ) : ℝ) * (π / 3) := by
    push_cast
    ring
  rw [h1, tiltDist_add_int, hk, tiltDist_comm, tiltDist_add_int]
  rw [tiltDist, tiltDist, ← norm_neg, ← AddCircle.coe_neg]
  congr 2
  ring
variable {A : Finset R2d} {H : RimData A} {a : ℤ} {N : ℕ} {β d η : ℝ}
theorem cost_nonneg (H : RimData A) (h : ℝ) (a : ℤ) (N : ℕ) : 0 ≤ H.cost h a N := exIn_nonneg' H.adm _
theorem cost_of_slab (F : Flat H a N β d η) {h Cs τ' θ w₀ : ℝ} {p : R2d} (hCs : 0 ≤ Cs) (hh0 : 0 < h) (hh : h ≤ 1 / 100) (hhN : 110 ≤ h * N)
    (hw1 : w₀ ≤ 1 / 2)
    (hfit : Fits (unitLattice θ p) (A : Set R2d) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2))
    (hang : tiltDist (θ - (β - π)) τ' ≤ 10 * η / N)
    (hS : ∀ (ℓ ca cb m : ℝ) (n : ℕ), (N : ℝ) / 2 ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull A, |pos (mid H a β d) (β - π) z| ≤ ℓ / 2 + 10 → lvl (mid H a β d) (β - π) z ≤ η) →
      slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca (-η) ⊆ hull A →
      Fits (unitLattice θ p) (A : Set R2d) (slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca cb) η m →
      (n : ℝ) ≤ ℓ - 1 → ℓ < d → tiltDist (θ - (β - π)) τ' ≤ 10 * η / ℓ →
      w₀ * ℓ ≤ exIn H.tri (slab (mid H a β d) (β - π) (ℓ / 2) ca η) + Cs * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)) :
    (w₀ - (3 * Cs + 50) * (h + √η)) * N ≤ H.cost h a N := by
  have hη0 := F.η0
  have hη1 := F.η1
  obtain ⟨d1, d2⟩ := F.d_bounds
  have hN0 : (0 : ℝ) < N := by exact_mod_cast F.N1
  have hhN2 : h * N ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_right hh hN0.le
    linarith
  have hsq : η ≤ √η := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hs0 : 0 ≤ √η := Real.sqrt_nonneg _
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hηN : η * N ≤ √η * N := mul_le_mul_of_nonneg_right hsq hN0.le
  have hηN2 : η ^ 2 * N ≤ √η * N := mul_le_mul_of_nonneg_right (hη2.trans hsq) hN0.le
  have hηN3 : η ^ 2 * N ≤ 1 / 1000 * N := mul_le_mul_of_nonneg_right (hη2.trans hη1) hN0.le
  set G := 3 * (h * N) + 1 with hG
  have hG0 : 0 ≤ G := by linarith
  set ℓ := d - 6 * G - 80 with hℓ
  have hℓ1 : N - ℓ ≤ 8 * (√η * N) + 18 * (h * N) + 86 := by linarith
  have hℓ2 : (N : ℝ) / 2 ≤ ℓ := by linarith
  set ca := -(2 * (h * N) - 1) with hca
  set cb := -(h * N + 1) with hcb
  have hm : 0 ≤ η * h * (N : ℝ) ^ 2 := by positivity
  have hsub : slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca cb ⊆ H.band a N (h * N) (2 * h * N) ∩ H.ends a N := by
    intro z hz
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    have hz1 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30 := by linarith
    have hz2 : z ∈ hull A := F.mem_hull hG0 (by linarith) (by linarith) (by linarith)
    have hz3 := F.depth_le hz2 (by linarith)
    have hz4 := F.le_depth hG0 (by linarith) (by linarith)
    exact ⟨⟨hz2, F.sector hG0 (by linarith) (by linarith) hz1, by linarith, by linarith⟩, F.ends hG0 (by linarith) (by linarith) hz1⟩
  have hn1 : ((⌊ℓ - 1⌋₊ : ℕ) : ℝ) ≤ ℓ - 1 := Nat.floor_le (by linarith)
  have hn2 : ℓ - 1 < (⌊ℓ - 1⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have key := hS ℓ ca cb (η * h * (N : ℝ) ^ 2) ⌊ℓ - 1⌋₊ hℓ2 (by linarith) (by linarith) (by linarith) (by linarith) hm
    (fun z hz h1 => F.lvl_le hz (by linarith))
    (fun z hz => by
      obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
      exact F.mem_hull hG0 (by linarith) (by linarith) (by linarith))
    (hfit.mono hsub le_rfl le_rfl) hn1 (by linarith) (hang.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)))
  have hcost : exIn H.tri (slab (mid H a β d) (β - π) (ℓ / 2) ca η) ≤ H.cost h a N := by
    refine exIn_mono' H.del H.adm fun z hz hzs => ?_
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hzs
    have hz3 := F.depth_le hz (by linarith)
    exact ⟨hz, F.sector hG0 (by linarith) z3 (by linarith), depth_nonneg z, by linarith⟩
  refine final_sum (M := η * h * (N : ℝ) ^ 2 / (cb - ca)) (X := -ca) (L := |ℓ - (⌊ℓ - 1⌋₊ : ℕ)|) hw1 hCs hs0 hN0.le hhN (by linarith) hℓ1 ?_ (by linarith) ?_
    (key.trans (by linarith))
  · rw [div_le_iff₀ (by linarith)]
    have h1 : 0 ≤ η * N * (h * N - 4) := mul_nonneg (by positivity) (by linarith)
    have h2 : 2 * (η * N) * (cb - ca) ≤ 2 * (√η * N) * (cb - ca) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine le_trans ?_ h2
    rw [hca, hcb]
    nlinarith
  · rw [abs_le]
    constructor <;> linarith
end
end Fr
open Fr in
theorem flatRun : FlatRun := by
  classical
  obtain ⟨Cs, hCs, ηs, hηs, hS⟩ := flatSlab
  obtain ⟨D₀, -, hD₀⟩ := Exchange.RimBlock.exists_diam (κ := 1 / 100) (by norm_num)
  refine ⟨3 * Cs + 50, min ηs (1 / 1000), lt_min hηs (by norm_num), fun τ₀ hτ₀ η hη0 hη => ?_⟩
  obtain ⟨r, hr, Rs, hR⟩ := hS (-τ₀) hτ₀.neg η hη0 (hη.trans (min_le_left _ _))
  refine ⟨r / 2, by linarith, max (max 1 D₀) (2 * Rs), ?_⟩
  intro A H a N h β d τ θ p hN hND hh0 hh hhN hd hchord hlev hfit hτ hττ₀ hθ
  have hN1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : D₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 2 * Rs ≤ N := (le_max_right _ _).trans hN
  have hη1 : η ≤ 1 / 1000 := hη.trans (min_le_right _ _)
  have w1 := w_le_half τ
  rcases le_or_gt h (1 / 100) with hh1 | hh1
  · obtain ⟨m, F⟩ := exists_dir H hη0 hη1 hd (by exact_mod_cast hN1) hND hchord hlev (hD₀ _ (by linarith))
    obtain ⟨τ', t1, t2, t3, k, t4⟩ := exists_frame_tilt hτ (hττ₀.trans (by linarith : 2 * (r / 2) ≤ r))
    refine cost_of_slab F (τ' := τ') hCs hh0 hh1 hhN w1 hfit (by rw [frame_dist m k t4]; exact hθ) ?_
    intro ℓ ca cb M n l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
    rw [← t3]
    exact hR A H.tri _ _ ℓ ca cb M θ τ' p n H.hoop.sep H.del H.adm (by linarith) l2 l3 l4 l5 l6 l7 l8 l9 (F.count l11 l10) t1 t2 l12
  · refine le_trans ?_ (cost_nonneg H h a N)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have h1 : (3 * Cs + 50) * (1 / 100) ≤ (3 * Cs + 50) * (h + √η) := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg η]) (by linarith)
    linarith
end Rim
end E99Hoop
end

section -- E99Hoop.Zigzag.GeomZig
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Ge
noncomputable section
structure ZD where
  φ₁ : ℝ
  φ₂ : ℝ
  lam : ℝ
  lam' : ℝ
  M : ℝ
  D₀ : ℝ
namespace ZD
variable (Q : ZD)
def S : ℝ := Real.sin (Q.φ₂ - Q.φ₁)
def α : ℝ := Q.M * Q.lam * Q.S
def β : ℝ := Q.M * Q.lam' * Q.S
def o : R2d := !₂[0, -Q.D₀]
def H₁ (z : R2d) : ℝ := lvl Q.o Q.φ₁ z
def H₂ (z : R2d) : ℝ := lvl Q.o Q.φ₂ z
def ct (i : ℤ) : R2d := !₂[(i : ℝ) * Q.M, -Q.D₀]
def cf (i : ℤ) : R2d := Q.ct i + (Q.M * Q.lam) • e Q.φ₁
def f (i : ℤ) (z : R2d) : ℝ := min (Q.H₁ z - i * Q.β) (Q.H₂ z + (i + 1) * Q.α)
def g (z : R2d) : ℝ := ⨆ i : ℤ, Q.f i z
structure Ok : Prop where
  s : Q.lam * Real.sin Q.φ₁ + Q.lam' * Real.sin Q.φ₂ = 0
  c : Q.lam * Real.cos Q.φ₁ + Q.lam' * Real.cos Q.φ₂ = 1
  S0 : 0 < Q.S
  l0 : 0 < Q.lam
  l0' : 0 < Q.lam'
  M0 : 0 < Q.M
variable {Q}
theorem Ok.sin₁ (h : Q.Ok) : Real.sin Q.φ₁ = -(Q.lam' * Q.S) := by
  rw [S, Real.sin_sub]
  linear_combination -Real.sin Q.φ₁ * h.c + Real.cos Q.φ₁ * h.s
theorem Ok.sin₂ (h : Q.Ok) : Real.sin Q.φ₂ = Q.lam * Q.S := by
  rw [S, Real.sin_sub]
  linear_combination -Real.sin Q.φ₂ * h.c + Real.cos Q.φ₂ * h.s
theorem Ok.α0 (h : Q.Ok) : 0 < Q.α := mul_pos (mul_pos h.M0 h.l0) h.S0
theorem Ok.β0 (h : Q.Ok) : 0 < Q.β := mul_pos (mul_pos h.M0 h.l0') h.S0
theorem H₁_eq (z : R2d) : Q.H₁ z = -z 0 * Real.sin Q.φ₁ + (z 1 + Q.D₀) * Real.cos Q.φ₁ := by
  rw [H₁, Price.lvl_eq]
  change -(z 0 - 0) * _ + (z 1 - -Q.D₀) * _ = _
  ring
theorem H₂_eq (z : R2d) : Q.H₂ z = -z 0 * Real.sin Q.φ₂ + (z 1 + Q.D₀) * Real.cos Q.φ₂ := by
  rw [H₂, Price.lvl_eq]
  change -(z 0 - 0) * _ + (z 1 - -Q.D₀) * _ = _
  ring
theorem ct_zero (i : ℤ) : Q.ct i 0 = i * Q.M := rfl
theorem ct_one (i : ℤ) : Q.ct i 1 = -Q.D₀ := rfl
theorem cf_zero (i : ℤ) : Q.cf i 0 = i * Q.M + Q.M * Q.lam * Real.cos Q.φ₁ := by
  rw [cf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ct_zero, e_zero_coord]
theorem cf_one (i : ℤ) : Q.cf i 1 = -Q.D₀ + Q.M * Q.lam * Real.sin Q.φ₁ := by
  rw [cf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ct_one, e_one_coord]
theorem lvl_ct (h : Q.Ok) (i : ℤ) (z : R2d) : lvl (Q.ct i) Q.φ₁ z = Q.H₁ z - i * Q.β := by
  rw [H₁_eq, Price.lvl_eq, ct_zero, ct_one, β]
  linear_combination i * Q.M * h.sin₁
theorem lvl_cf (h : Q.Ok) (i : ℤ) (z : R2d) : lvl (Q.cf i) Q.φ₂ z = Q.H₂ z + (i + 1) * Q.α := by
  have hS : Q.S = Real.sin Q.φ₂ * Real.cos Q.φ₁ - Real.cos Q.φ₂ * Real.sin Q.φ₁ := by rw [S, Real.sin_sub]
  rw [H₂_eq, Price.lvl_eq, cf_zero, cf_one, α]
  linear_combination i * Q.M * h.sin₂ - Q.M * Q.lam * hS
theorem turn_ct (h : Q.Ok) (i : ℤ) (z : R2d) :
    Q.H₂ z + i * Q.α = -Q.S * pos (Q.ct i) Q.φ₁ z + Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.ct i) Q.φ₁ z := by
  have h1 := Real.sin_sq_add_cos_sq Q.φ₁
  have h2 : i * Q.α = i * Q.M * Real.sin Q.φ₂ := by rw [h.sin₂, α]; ring
  rw [h2, H₂_eq, Price.lvl_eq, Price.pos_eq, ct_zero, ct_one, S, Real.sin_sub, Real.cos_sub]
  linear_combination ((z 0 - i * Q.M) * Real.sin Q.φ₂ - (z 1 + Q.D₀) * Real.cos Q.φ₂) * h1
theorem turn_cf (h : Q.Ok) (i : ℤ) (z : R2d) :
    Q.H₁ z - i * Q.β = Q.S * pos (Q.cf i) Q.φ₂ z + Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.cf i) Q.φ₂ z := by
  have h1 := Real.sin_sq_add_cos_sq Q.φ₂
  have h2 : i * Q.β = -(i * Q.M * Real.sin Q.φ₁) := by rw [h.sin₁, β]; ring
  rw [h2, H₁_eq, Price.lvl_eq, Price.pos_eq, cf_zero, cf_one, S, Real.sin_sub, Real.cos_sub]
  linear_combination ((z 0 - i * Q.M) * Real.sin Q.φ₁ - (z 1 + Q.D₀) * Real.cos Q.φ₁) * h1
theorem height (h : Q.Ok) (z : R2d) : Q.lam * Q.H₁ z + Q.lam' * Q.H₂ z = z 1 + Q.D₀ := by
  rw [H₁_eq, H₂_eq]
  linear_combination -z 0 * h.s + (z 1 + Q.D₀) * h.c
theorem f_le (h : Q.Ok) (i : ℤ) (z : R2d) : Q.f i z ≤ max (Q.H₁ z) (Q.H₂ z) := by
  rcases le_or_gt 0 i with hi | hi
  · have h1 : (0 : ℝ) ≤ i := by exact_mod_cast hi
    exact (min_le_left _ _).trans ((sub_le_self _ (mul_nonneg h1 h.β0.le)).trans (le_max_left _ _))
  · have h1 : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast hi
    exact (min_le_right _ _).trans (le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h1 h.α0.le)) (le_max_right _ _))
theorem bdd (h : Q.Ok) (z : R2d) : BddAbove (Set.range fun i : ℤ => Q.f i z) := ⟨_, by rintro _ ⟨i, rfl⟩; exact f_le h i z⟩
theorem f_le_g (h : Q.Ok) (i : ℤ) (z : R2d) : Q.f i z ≤ Q.g z := le_ciSup (bdd h z) i
theorem g_le {z : R2d} {x : ℝ} (h : ∀ i, Q.f i z ≤ x) : Q.g z ≤ x := ciSup_le h
theorem g_lip (h : Q.Ok) (p q : R2d) : |Q.g p - Q.g q| ≤ dist p q := by
  have key : ∀ p q : R2d, Q.g p ≤ Q.g q + dist p q := fun p q => by
    refine g_le fun i => ?_
    have h1 := (abs_le.1 (Price.abs_lvl_sub_le Q.o Q.φ₁ p q)).2
    have h2 := (abs_le.1 (Price.abs_lvl_sub_le Q.o Q.φ₂ p q)).2
    have h3 : Q.f i p ≤ Q.f i q + dist p q := by
      rw [f, f, ← min_add_add_right]
      refine min_le_min ?_ ?_
      · change Q.H₁ p - Q.H₁ q ≤ _ at h1; linarith
      · change Q.H₂ p - Q.H₂ q ≤ _ at h2; linarith
    linarith [f_le_g h i q]
  rw [abs_le]
  have h1 := key p q
  have h2 := key q p
  rw [dist_comm] at h2
  constructor <;> linarith
theorem int_eq_of_near {b x L : ℝ} (hb : 2 * L < b) {i j : ℤ} (h1 : |x - i * b| ≤ L) (h2 : |x - j * b| ≤ L) : i = j := by
  rw [abs_le] at h1 h2
  have hL : 0 ≤ L := by linarith
  have b0 : 0 < b := by linarith
  have a1 : ((i : ℝ) - j) * b < 1 * b := by linarith
  have a2 : ((j : ℝ) - i) * b < 1 * b := by linarith
  have a3 := lt_of_mul_lt_mul_right a1 b0.le
  have a4 := lt_of_mul_lt_mul_right a2 b0.le
  have a5 : i - j < 1 := by exact_mod_cast a3
  have a6 : j - i < 1 := by exact_mod_cast a4
  omega
theorem on_ct (h : Q.Ok) {L m : ℝ} (hm : 3 * L ≤ Q.S * m) {i : ℤ} {z : R2d} (h1 : m ≤ pos (Q.ct i) Q.φ₁ z) (h2 : pos (Q.ct i) Q.φ₁ z ≤ Q.M * Q.lam - m)
    (h3 : |lvl (Q.ct i) Q.φ₁ z| ≤ L) : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α := by
  have t := turn_ct h i z
  have c1 : |Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.ct i) Q.φ₁ z| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3
  rw [abs_le] at c1
  have a1 := mul_le_mul_of_nonneg_left h1 h.S0.le
  have a2 := mul_le_mul_of_nonneg_left h2 h.S0.le
  have a3 : Q.S * (Q.M * Q.lam - m) = Q.α - Q.S * m := by rw [α]; ring
  rw [a3] at a2
  rw [lvl_ct h] at h3
  exact ⟨h3, by linarith, by linarith⟩
theorem on_cf (h : Q.Ok) {L m : ℝ} (hm : 3 * L ≤ Q.S * m) {i : ℤ} {z : R2d} (h1 : m ≤ pos (Q.cf i) Q.φ₂ z) (h2 : pos (Q.cf i) Q.φ₂ z ≤ Q.M * Q.lam' - m)
    (h3 : |lvl (Q.cf i) Q.φ₂ z| ≤ L) : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L) := by
  have t := turn_cf h i z
  have c1 : |Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.cf i) Q.φ₂ z| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3
  rw [abs_le] at c1
  have a1 := mul_le_mul_of_nonneg_left h1 h.S0.le
  have a2 := mul_le_mul_of_nonneg_left h2 h.S0.le
  have a3 : Q.S * (Q.M * Q.lam' - m) = Q.β - Q.S * m := by rw [β]; ring
  rw [a3] at a2
  rw [lvl_cf h] at h3
  exact ⟨h3, by linarith, by linarith⟩
theorem mono_mul {b : ℝ} (hb : 0 ≤ b) {i j : ℤ} (h : i ≤ j) : (i : ℝ) * b ≤ j * b := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb
theorem g_on_ct (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : R2d}
    (H : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α) : Q.g z = Q.H₁ z - i * Q.β := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  refine le_antisymm (g_le fun j => ?_) (le_trans (le_min le_rfl (by linarith)) (f_le_g h i z))
  rcases le_or_gt i j with hj | hj
  · exact (min_le_left _ _).trans (by linarith [mono_mul h.β0.le hj])
  · have h4 := mono_mul h.α0.le (show j + 1 ≤ i by omega)
    push_cast at h4
    exact (min_le_right _ _).trans (by linarith)
theorem g_on_cf (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : R2d}
    (H : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L)) : Q.g z = Q.H₂ z + (i + 1) * Q.α := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  refine le_antisymm (g_le fun j => ?_) (le_trans (le_min (by linarith) le_rfl) (f_le_g h i z))
  rcases le_or_gt j i with hj | hj
  · have h4 := mono_mul h.α0.le (show j + 1 ≤ i + 1 by omega)
    push_cast at h4
    exact (min_le_right _ _).trans (by linarith)
  · have h4 := mono_mul h.β0.le (show i + 1 ≤ j by omega)
    push_cast at h4
    exact (min_le_left _ _).trans (by linarith)
theorem g_top (h : Q.Ok) (hD : 2 + (Q.lam + Q.lam') / 2 ≤ Q.D₀) {z : R2d} (hz : -2 ≤ z 1) : 1 / 2 ≤ Q.g z := by
  have b0 := h.β0
  set i := ⌊(Q.H₁ z - 1 / 2) / Q.β⌋ with hi
  have h1 := (le_div_iff₀ b0).1 (Int.floor_le ((Q.H₁ z - 1 / 2) / Q.β))
  have h2 := (div_lt_iff₀ b0).1 (Int.lt_floor_add_one ((Q.H₁ z - 1 / 2) / Q.β))
  rw [← hi] at h1 h2
  refine le_trans (le_min (by linarith) ?_) (f_le_g h i z)
  have h3 := height h z
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have h5 := mul_lt_mul_of_pos_left h2 h.l0
  have h6 : Q.lam' * (1 / 2) ≤ Q.lam' * (Q.H₂ z + (i + 1) * Q.α) := by
    have e1 : Q.lam' * (Q.H₂ z + (i + 1) * Q.α) = Q.lam' * Q.H₂ z + (i + 1) * (Q.lam * Q.β) := by rw [← h4]; ring
    have e2 : Q.lam * ((i + 1) * Q.β) = (i + 1) * (Q.lam * Q.β) := by ring
    rw [e1]
    rw [e2] at h5
    linarith
  exact le_of_mul_le_mul_left h6 h.l0'
theorem g_bot (h : Q.Ok) {z : R2d} (hz : z 1 ≤ -(Q.D₀ + Q.lam * Q.β + (Q.lam + Q.lam') / 2)) : Q.g z ≤ -(1 / 2) := by
  refine g_le fun i => ?_
  by_contra hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hlt)
  have h3 := height h z
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have h5 := mul_lt_mul_of_pos_left h1 h.l0
  have h6 := mul_lt_mul_of_pos_left h2 h.l0'
  have e1 : Q.lam' * (Q.H₂ z + (i + 1) * Q.α) = Q.lam' * Q.H₂ z + (i + 1) * (Q.lam * Q.β) := by rw [← h4]; ring
  rw [e1] at h6
  linarith
theorem dep_ct (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : R2d}
    (H : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α) :
    -(Q.lam * L + Q.lam * Q.β) ≤ z 1 + Q.D₀ ∧ z 1 + Q.D₀ ≤ Q.lam * L := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have e1 : z 1 + Q.D₀ = Q.lam * (Q.H₁ z - i * Q.β) + Q.lam' * (Q.H₂ z + i * Q.α) := by rw [← height h z]; linear_combination -(i : ℝ) * h4
  have a1 := mul_le_mul_of_nonneg_left h1.1 h.l0.le
  have a2 := mul_le_mul_of_nonneg_left h1.2 h.l0.le
  have a3 : Q.lam' * (Q.H₂ z + i * Q.α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.l0'.le (by linarith)
  have a4 : Q.lam' * (-Q.α) ≤ Q.lam' * (Q.H₂ z + i * Q.α) := mul_le_mul_of_nonneg_left (by linarith) h.l0'.le
  rw [e1]
  constructor <;> linarith
theorem dep_cf (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : R2d}
    (H : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L)) :
    -(Q.lam' * L + Q.lam * Q.β) ≤ z 1 + Q.D₀ ∧ z 1 + Q.D₀ ≤ Q.lam' * L := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have e1 : z 1 + Q.D₀ = Q.lam * (Q.H₁ z - (i + 1) * Q.β) + Q.lam' * (Q.H₂ z + (i + 1) * Q.α) := by
    rw [← height h z]; linear_combination -((i : ℝ) + 1) * h4
  have a1 := mul_le_mul_of_nonneg_left h1.1 h.l0'.le
  have a2 := mul_le_mul_of_nonneg_left h1.2 h.l0'.le
  have a3 : Q.lam * (Q.H₁ z - (i + 1) * Q.β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.l0.le (by linarith)
  have a4 : Q.lam * (-Q.β) ≤ Q.lam * (Q.H₁ z - (i + 1) * Q.β) := mul_le_mul_of_nonneg_left (by linarith) h.l0.le
  rw [e1]
  constructor <;> linarith
theorem cover (h : Q.Ok) {m : ℝ} (hα : 4 ≤ Q.α) (hβ : 4 ≤ Q.β) (hm : 4 ≤ Q.S * m) {z : R2d} (hz : |Q.g z| ≤ 3 / 2) :
    ∃ i : ℤ, ((-m ≤ pos (Q.ct i) Q.φ₁ z ∧ pos (Q.ct i) Q.φ₁ z ≤ Q.M * Q.lam + m) ∧ |lvl (Q.ct i) Q.φ₁ z| ≤ 2) ∨
      ((-m ≤ pos (Q.cf i) Q.φ₂ z ∧ pos (Q.cf i) Q.φ₂ z ≤ Q.M * Q.lam' + m) ∧ |lvl (Q.cf i) Q.φ₂ z| ≤ 2) := by
  rw [abs_le] at hz
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show -2 < ⨆ i : ℤ, Q.f i z from lt_of_lt_of_le (by norm_num) hz.1)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hi
  have le2 : ∀ j, Q.f j z < 2 := fun j => ((f_le_g h j z).trans hz.2).trans_lt (by norm_num)
  have S0 := h.S0
  have cosb : ∀ t : ℝ, |t| ≤ 2 → |Real.cos (Q.φ₂ - Q.φ₁) * t| ≤ 2 := fun t ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ht
  refine ⟨i, ?_⟩
  rcases min_lt_iff.1 (le2 i) with h3 | h3
  · left
    have h4 : Q.H₂ z + i * Q.α < 2 := by
      rcases min_lt_iff.1 (le2 (i - 1)) with h5 | h5
      · push_cast at h5; linarith
      · push_cast at h5; linarith
    have l1 : |lvl (Q.ct i) Q.φ₁ z| ≤ 2 := by rw [lvl_ct h]; exact abs_le.2 ⟨h1.le, h3.le⟩
    have t := turn_ct h i z
    have c1 := abs_le.1 (cosb _ l1)
    refine ⟨⟨le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0, le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0⟩, l1⟩
    · linarith
    · have e1 : Q.S * (Q.M * Q.lam + m) = Q.α + Q.S * m := by rw [α]; ring
      rw [e1]
      linarith
  · right
    have h4 : Q.H₁ z - i * Q.β < Q.β + 2 := by
      rcases min_lt_iff.1 (le2 (i + 1)) with h5 | h5
      · push_cast at h5; linarith
      · push_cast at h5; linarith
    have l1 : |lvl (Q.cf i) Q.φ₂ z| ≤ 2 := by rw [lvl_cf h]; exact abs_le.2 ⟨h2.le, h3.le⟩
    have t := turn_cf h i z
    have c1 := abs_le.1 (cosb _ l1)
    refine ⟨⟨le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0, le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0⟩, l1⟩
    · linarith
    · have e1 : Q.S * (Q.M * Q.lam' + m) = Q.β + Q.S * m := by rw [β]; ring
      rw [e1]
      linarith
def len (Q : ZD) (b : Bool) : ℝ := bif b then Q.M * Q.lam else Q.M * Q.lam'
def cor (Q : ZD) (i : ℤ) (b : Bool) : R2d := bif b then Q.ct i else Q.cf i
theorem sides (h : Q.Ok) {K : Bool → Kind} (h1 : (K true).φ = Q.φ₁) (h2 : (K false).φ = Q.φ₂) {L m : ℝ} (hL2 : 2 ≤ L)
    (hL : ∀ b, 4 * (K b).k + (K b).R + 3 ≤ L) (hm : Q.S * m = 3 * L) (hα : 2 * L < Q.α) (hβ : 2 * L < Q.β) (hD : 5 + (Q.lam + Q.lam') * (L + 1) ≤ Q.D₀) :
    Sides Q.g K Q.len Q.cor m Q.M (Q.M * Q.lam) (Q.D₀ + Q.lam * Q.β + (Q.lam + Q.lam') * (L + 1) + 2) := by
  have L0 : 0 ≤ L := by linarith
  have S0 := h.S0
  have l0 := h.l0
  have l0' := h.l0'
  have M0 := h.M0
  have m0 : 0 ≤ m := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg S0 (not_le.1 hneg)
    linarith
  have p1 : 0 < Q.lam * L := mul_pos l0 (by linarith)
  have p2 : 0 < Q.lam' * L := mul_pos l0' (by linarith)
  have p3 : 0 < Q.lam * Q.β := mul_pos l0 h.β0
  have ex : (Q.lam + Q.lam') * (L + 1) = Q.lam * L + Q.lam' * L + (Q.lam + Q.lam') := by ring
  rw [ex] at hD ⊢
  have rt : ∀ {i z}, z ∈ reg K Q.len Q.cor m i true → |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α := by
    rintro i z ⟨⟨a1, a2⟩, a3⟩
    rw [h1] at a1 a2 a3
    exact on_ct h hm.ge a1 a2 (a3.trans (hL true))
  have rf : ∀ {i z}, z ∈ reg K Q.len Q.cor m i false → |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L) := by
    rintro i z ⟨⟨a1, a2⟩, a3⟩
    rw [h2] at a1 a2 a3
    exact on_cf h hm.ge a1 a2 (a3.trans (hL false))
  have cross_ne : ∀ {i i' z}, z ∈ reg K Q.len Q.cor m i true → z ∈ reg K Q.len Q.cor m i' false → False := by
    intro i i' z hz hz'
    obtain ⟨-, b2, b3⟩ := rt hz
    obtain ⟨c1, -, -⟩ := rf hz'
    rw [abs_le] at c1
    have d1 : (i : ℝ) * Q.α < (i' + 1) * Q.α := by linarith
    have d2 : ((i' : ℝ) + 1) * Q.α < (i + 1) * Q.α := by linarith
    have d3 := lt_of_mul_lt_mul_right d1 h.α0.le
    have d4 := lt_of_mul_lt_mul_right d2 h.α0.le
    have d5 : i < i' + 1 := by exact_mod_cast d3
    have d6 : i' + 1 < i + 1 := by exact_mod_cast d4
    omega
  refine ⟨g_lip h, fun p hp => g_top h (by linarith) hp, fun p hp => g_bot h (by linarith), by linarith, m0, ?_, M0, (mul_pos M0 l0).le, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact (mul_pos M0 l0').le
    · exact (mul_pos M0 l0).le
  · rintro i (_ | _) z hz
    · rw [h2]
      exact (g_on_cf h L0 (rf hz)).trans (lvl_cf h i z).symm
    · rw [h1]
      exact (g_on_ct h L0 (rt hz)).trans (lvl_ct h i z).symm
  · rintro i (_ | _) i' (_ | _) z hz hz'
    · refine ⟨?_, rfl⟩
      have a1 := (rf hz).1
      have a2 := (rf hz').1
      have := int_eq_of_near (b := Q.α) (x := -Q.H₂ z) (L := L) hα (i := i + 1) (j := i' + 1)
        (by rw [← abs_neg]; push_cast; convert a1 using 2; ring) (by rw [← abs_neg]; push_cast; convert a2 using 2; ring)
      omega
    · exact (cross_ne hz' hz).elim
    · exact (cross_ne hz hz').elim
    · exact ⟨int_eq_of_near hβ (rt hz).1 (rt hz').1, rfl⟩
  · rintro i (_ | _) z hz
    · obtain ⟨a1, a2⟩ := dep_cf h L0 (rf hz)
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := dep_ct h L0 (rt hz)
      constructor <;> linarith
  · intro z hz
    obtain ⟨i, hi | hi⟩ := cover h (m := m) (by linarith) (by linarith) (by linarith) hz
    · exact ⟨i, true, by rw [h1]; exact hi⟩
    · exact ⟨i, false, by rw [h2]; exact hi⟩
  · rintro i (_ | _)
    · change |Q.cf i 0 - _| ≤ _
      rw [cf_zero, add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos M0 l0)]
      exact mul_le_of_le_one_right (mul_pos M0 l0).le (Real.abs_cos_le_one _)
    · change |Q.ct i 0 - _| ≤ _
      rw [ct_zero, sub_self, abs_zero]
      exact (mul_pos M0 l0).le
end ZD
end
end Ge
end Zigzag
end E99Hoop
end

section -- E99Hoop.Block.RimOwnLat
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Rw
open Box Price
theorem lattice_below (hcol : CollarFits) (D5 : LatticeUnique) {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)}
    {μ : Measure R2d} [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (j : K.ι) {x : R2d} {φ l a c σ ε η : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hac : 2 * a < c) (hσ : 0 < σ) (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ G ∧
      μ.real (slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (-c * ρ) (-a * ρ) \ K.E j) ≤ l * (-a - -c) * ρ ^ 2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir j n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l (-c) (-a) ρ := by
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := Co.step D5 hl ha hac
  obtain ⟨σ₁, hσ₁, hs1, hs2, hs3⟩ : ∃ σ₁ > 0, σ₁ ≤ σ ∧ σ₁ ≤ σa ∧ C * σ₁ ≤ η / 2 := by
    refine ⟨min (min σ σa) (η / (2 * (C + 1))), lt_min (lt_min hσ hσa) (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min σ σa) (η / (2 * (C + 1))) ≤ η / (2 * (C + 1)) := min_le_right _ _
    calc C * min (min σ σa) (η / (2 * (C + 1))) ≤ (C + 1) * (η / (2 * (C + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  have hε₂ : 0 < min ε ε₁ := lt_min hε hε₁
  obtain ⟨ϑ, hϑ, hfit⟩ := hcol l (-c) (-a) (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) hε₂
  obtain ⟨ρ₀, hρ₀, hsm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hsmall ϑ hϑ)
  have hρ₀ : 0 < ρ₀ := hρ₀
  let Q : ℝ → (ℕ → ℝ) → Prop := fun ρ d => FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ
  have flip : ∀ {ρ : ℝ} {d : ℕ → ℝ}, 0 ≤ ρ → Q ρ d → FitsSlab R Y o σ₁ ε₁ d x (φ + π) l a c ρ := by
    intro ρ d hρ hq
    refine fitsSlab_flip.1 ?_
    rw [show φ + π + π = φ + 2 * π by ring]
    have h2 : ∀ n, slab (o n + R n • x) (φ + 2 * π) (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) =
        slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) := fun n => by
      ext z
      rw [mem_slab, mem_slab, pos, pos, lvl, lvl, show φ + 2 * π + π / 2 = φ + π / 2 + 2 * π by ring, e_add_two_pi, e_add_two_pi]
    have h3 := FitsSlab.weaken h.top hq hρ le_rfl (min_le_right _ _) le_rfl
    unfold FitsSlab at h3 ⊢
    simpa only [h2] using h3
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d ∧ Limit.Near R d (K.dir j) := by
    intro ρ hρ h1
    obtain ⟨g1, g2, g3⟩ := hsm ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, hn j g3⟩
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  have hhalf := fun {ρ : ℝ} => Co.halving (ρ := ρ) h.top (Q := Q) (D := K.dir j) (ρ₀ := ρ₀) (B := C * σ₁) (K₀ := K₀) (by positivity)
    (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le hs2 g1 g3 g4 (flip g1.le q1) (flip (by linarith) q2)) h0 hK₀
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < η / (2 * (|K₀| + 1)) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hρ₀, e1] with ρ hρ h2
  obtain ⟨d, hd, hd'⟩ := hhalf hρ.1 hρ.2
  have hρ0 : 0 < ρ := hρ.1
  refine ⟨d, hd'.mono fun n hn => ?_, FitsSlab.weaken h.top hd hρ0.le hs1 (min_le_left _ _) le_rfl⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ0.le
  have h4 : ρ * (K₀ + C * σ₁ / ρ) = ρ * K₀ + C * σ₁ := by field_simp
  rw [lt_div_iff₀ (by positivity)] at h2
  have h5 : ρ * K₀ ≤ ρ * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le
  rw [h4] at h3
  calc R n * ρ * tiltDist (d n) (K.dir j n) = ρ * (R n * tiltDist (d n) (K.dir j n)) := by ring
    _ ≤ η := by linarith
theorem norm_e_quarter (a b : ℝ) : ‖e (a + π / 2) - e (b + π / 2)‖ = ‖e a - e b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, inner_e_e, inner_e_e, norm_e, norm_e, norm_e, norm_e, add_sub_add_right_eq_sub]
theorem inner_near' {u v p q : R2d} {A B C : ℝ} (h1 : ‖v - u‖ ≤ A) (h2 : ‖p - q‖ ≤ B) (h3 : ‖u‖ ≤ C) (hq : ‖q‖ = 1) :
    |(inner ℝ u p : ℝ) - inner ℝ v q| ≤ A + B * C := by
  have h4 : (inner ℝ u p : ℝ) - inner ℝ v q = inner ℝ u (p - q) - inner ℝ (v - u) q := by
    rw [inner_sub_right, inner_sub_left]
    ring
  have h5 := abs_real_inner_le_norm u (p - q)
  have h6 := abs_real_inner_le_norm (v - u) q
  rw [hq, mul_one] at h6
  have h7 : ‖u‖ * ‖p - q‖ ≤ C * B := mul_le_mul h3 h2 (norm_nonneg _) ((norm_nonneg _).trans h3)
  rw [h4]
  refine (abs_sub _ _).trans ?_
  linarith
theorem frame_near {z₀ z₁ z : R2d} {φ φ' A B C : ℝ} (h1 : dist z₀ z₁ ≤ A) (h2 : dist (e φ') (e φ) ≤ B) (h3 : dist z z₀ ≤ C) :
    |pos z₀ φ' z - pos z₁ φ z| ≤ A + B * C ∧ |lvl z₀ φ' z - lvl z₁ φ z| ≤ A + B * C := by
  rw [dist_eq_norm] at h1 h2 h3
  have h4 : ‖(z - z₁) - (z - z₀)‖ ≤ A := by rwa [sub_sub_sub_cancel_left]
  exact ⟨inner_near' h4 h2 h3 (norm_e _), inner_near' h4 (by rwa [norm_e_quarter]) h3 (norm_e _)⟩
theorem slab_sub {z₀ z₁ : R2d} {φ φ' ℓ η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hℓ : 1000 ≤ ℓ) (hδ : δ ≤ η / 100) (h1 : dist z₀ z₁ ≤ δ * ℓ)
    (h2 : dist (e φ') (e φ) ≤ δ) :
    slab z₀ φ' (ℓ / 2 + 10) (-(3 * η * ℓ)) (-(η * ℓ)) ⊆ slab z₁ φ (3 / 5 * ℓ) (-(4 * η) * ℓ) (-(η / 2) * ℓ) := by
  intro z hz
  have hℓ0 : 0 < ℓ := by linarith
  have hηℓ : 0 < η * ℓ := by positivity
  have hηℓ1 : η * ℓ ≤ ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hη1 hℓ0.le
    linarith
  have hδℓ : δ * ℓ ≤ η * ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hδ hℓ0.le
    linarith
  have h3 : dist z z₀ ≤ ℓ := mem_ball_of_slab hz (k := 3 * η * ℓ) le_rfl (by linarith) (by linarith)
  obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
  obtain ⟨p, q⟩ := frame_near h1 h2 h3
  have p := abs_le.1 p
  have q := abs_le.1 q
  have z1 := abs_le.1 z1
  exact mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem slab_disk {z₀ z₁ : R2d} {φ' ℓ η δ : ℝ} (hη : 0 < η) (hℓ : 1000 ≤ ℓ) (hδ : δ ≤ η / 100) (h1 : dist z₀ z₁ ≤ δ * ℓ) :
    slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η ⊆ Metric.closedBall z₁ ((1 / 2 + 4 * η) * ℓ) := by
  intro z hz
  have hℓ0 : 0 < ℓ := by linarith
  have hηℓ : η * 1000 ≤ η * ℓ := mul_le_mul_of_nonneg_left hℓ hη.le
  have hδℓ : δ * ℓ ≤ η * ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hδ hℓ0.le
    linarith
  have h3 : dist z z₀ ≤ ℓ / 2 + 3 * η * ℓ := mem_ball_of_slab hz (k := 3 * η * ℓ) le_rfl (by linarith) le_rfl
  rw [Metric.mem_closedBall]
  have := dist_triangle z z₀ z₁
  linarith
theorem tilt_frame (d θ β φ' τ : ℝ) : tiltDist d (φ' + π - τ) ≤ tiltDist d θ + (tiltDist φ' β + tiltDist τ (β - θ)) := by
  refine (tiltDist_triangle d θ _).trans (add_le_add_right ?_ _)
  rw [← tiltDist_add_int θ _ 3, tiltDist, tiltDist, tiltDist, show θ + ((3 : ℤ) : ℝ) * (π / 3) - (φ' + π - τ) = (τ - (β - θ)) - (φ' - β) by push_cast; ring,
    AddCircle.coe_sub, add_comm]
  exact norm_sub_le _ _
theorem eq_smul_of_lvl {φ : ℝ} {x : R2d} (h : lvl 0 φ x = 0) : x = pos 0 φ x • e φ := by
  have h1 := dist_sq_pos_lvl 0 φ x (pt 0 φ (pos 0 φ x) 0)
  rw [pos_pt, lvl_pt, h, sub_self, sub_self] at h1
  have h2 : dist x (pt 0 φ (pos 0 φ x) 0) = 0 := by
    have : dist x (pt 0 φ (pos 0 φ x) 0) ^ 2 = 0 := by rw [h1]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h3 := dist_eq_zero.1 h2
  conv_lhs => rw [h3]
  rw [pt, zero_smul, add_zero, zero_add]
end Rw
end
end E99Hoop.Block
end

section -- E99Hoop.Rim.ShortRun
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Rim
namespace Fr
noncomputable section
variable {A : Finset R2d}
theorem exists_chord (H : RimData A) {a : ℤ} {N : ℕ} (hN1 : 1 ≤ N) {δ T : ℝ} (hδ : 0 < δ) (hT : H.turn a N + δ ≤ T) (hT1 : T ≤ 1) :
    ∃ β d : ℝ, 0 < d ∧ H.c (a + N) - H.c a = d • e β ∧ (∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ T) ∧
      ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ N * T := by
  have hpi := Real.pi_gt_three
  have hrun : ∀ i, a ≤ i → i < a + N → H.α a ≤ H.α i ∧ H.α i ≤ H.α (a + N - 1) := fun i h1 h2 =>
    ⟨H.α_mono.monotone h1, H.α_mono.monotone (by omega)⟩
  have hturn : H.turn a N = H.α (a + N - 1) - H.α a := rfl
  rw [hturn] at hT
  have hle := (hrun a le_rfl (by omega)).2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have k1 := H.angles.le_inner_chord (e (H.α a - δ + π / 2)) (Real.sin δ) a N fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [inner_normal, cross_e_e]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have k2 := H.angles.le_inner_chord (-e (H.α (a + N - 1) + π / 2)) 0 a N fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [inner_neg_right, inner_normal, cross_e_e, ← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  change _ ≤ inner ℝ (H.c (a + N) - H.c a) _ at k1 k2
  rw [inner_normal] at k1
  rw [mul_zero, inner_neg_right, inner_normal, ← cross_swap] at k2
  obtain ⟨d, hd, β, b1, b2, hβ⟩ := exists_angle (by linarith) (by linarith) (lt_of_lt_of_le (mul_pos hN0 hsinδ) k1) k2
  have hang : ∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ T := fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨β, d, hd, hβ, hang, fun i i1 i2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a + n := ⟨(i - a).toNat, by omega⟩
  have hn : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
  have hT0 : 0 ≤ T := by linarith
  have hnT : (n : ℝ) * T ≤ N * T := mul_le_mul_of_nonneg_right hn hT0
  have hsin : ∀ j, a ≤ j → j < a + n → |Real.sin (H.α j - β)| ≤ T := fun j j1 j2 => (Real.abs_sin_le_abs).trans (hang j j1 (by omega))
  have m1 := H.angles.le_inner_chord (e (β + π / 2)) (-T) a n fun j j1 j2 => by
    rw [inner_normal, cross_e_e]
    exact (abs_le.1 (hsin j j1 j2)).1
  have m2 := H.angles.le_inner_chord (-e (β + π / 2)) (-T) a n fun j j1 j2 => by
    rw [inner_neg_right, inner_normal, cross_e_e]
    linarith [(abs_le.1 (hsin j j1 j2)).2]
  change _ ≤ inner ℝ (H.c (a + n) - H.c a) _ at m1 m2
  rw [inner_normal] at m1
  rw [inner_neg_right, inner_normal] at m2
  rw [abs_le]
  constructor <;> linarith
theorem tilt_chord {θ β τ α x y : ℝ} (h1 : tiltDist τ (α - θ) ≤ x) (h2 : |α - β| ≤ y) : tiltDist θ (β - τ) ≤ x + y := by
  have h3 : tiltDist θ (β - τ) = tiltDist τ (β - θ) := by
    unfold tiltDist
    congr 2
    ring
  rw [h3]
  refine (tiltDist_triangle τ (α - θ) (β - θ)).trans (add_le_add h1 ((tiltDist_le_abs _ _).trans ?_))
  rwa [show α - θ - (β - θ) = α - β by ring]
theorem exists_short {η : ℝ} (hη : 0 < η) (K : ℝ) : ∃ s₀ > 0, s₀ ≤ 1 ∧ ∀ D N : ℝ, 400 ≤ D → 1 ≤ N → N ≤ s₀ * √D → N ≤ D / 4 ∧ K * N / D ≤ η / (2 * N) := by
  have hK : 0 < 2 * (|K| + 1) := by positivity
  refine ⟨min 1 √(η / (2 * (|K| + 1))), lt_min one_pos (Real.sqrt_pos.2 (by positivity)), min_le_left _ _, fun D N hD hN h => ?_⟩
  set s₀ := min 1 √(η / (2 * (|K| + 1))) with hs
  have hs0 : 0 ≤ s₀ := le_min zero_le_one (Real.sqrt_nonneg _)
  have hs1 : s₀ ≤ 1 := min_le_left _ _
  have hs2 : s₀ ^ 2 * (2 * (|K| + 1)) ≤ η := by
    have h1 : s₀ ^ 2 ≤ η / (2 * (|K| + 1)) := by
      have := pow_le_pow_left₀ hs0 (min_le_right 1 √(η / (2 * (|K| + 1)))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rwa [le_div_iff₀ hK] at h1
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hD0 : 0 < D := by linarith
  constructor
  · have h1 : s₀ * √D ≤ 1 * √D := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
    nlinarith
  · have h2 : N ^ 2 ≤ s₀ ^ 2 * D := by
      have := pow_le_pow_left₀ (by linarith) h 2
      rwa [mul_pow, q2] at this
    rw [div_le_div_iff₀ hD0 (by linarith)]
    have h3 : K * N ^ 2 ≤ (|K| + 1) * N ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)
    have h4 : (|K| + 1) * N ^ 2 ≤ (|K| + 1) * (s₀ ^ 2 * D) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : s₀ ^ 2 * (2 * (|K| + 1)) * D ≤ η * D := mul_le_mul_of_nonneg_right hs2 hD0.le
    linarith
end
end Fr
open Fr in
theorem shortRun : ShortRun := by
  obtain ⟨C, ηf, hηf, hF⟩ := flatRun
  refine ⟨C, min ηf (1 / 10), lt_min hηf (by norm_num), fun ι hι0 hι η hη0 hη τ₀ hτ₀ => ?_⟩
  obtain ⟨r, hr, R₁, hR⟩ := hF τ₀ hτ₀ η hη0 (hη.trans (min_le_left _ _))
  refine ⟨r, hr, max (max 1 R₁) (max (110 / ι) (5 * η / r)), fun K => ?_⟩
  obtain ⟨s₀, hs0, -, hs⟩ := exists_short hη0 K
  refine ⟨s₀, hs0, ?_⟩
  intro A H a N i θ τ p hN hNs hturn hfit i1 i2 hi hτ hτi
  have hN1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : R₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 110 / ι ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 5 * η / r ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hη1 : η ≤ 1 / 10 := hη.trans (min_le_right _ _)
  obtain ⟨g1, g2⟩ := hs H.D N H.D_ge hN1 hNs
  have hηN : η / N ≤ 1 / 10 := (div_le_self hη0.le hN1).trans hη1
  have hhalf : η / (2 * N) + η / (2 * N) = η / N := by
    field_simp
    norm_num
  have hhalf0 : 0 < η / (2 * N) := by positivity
  obtain ⟨β, d, hd, hc, hang, hlev⟩ := exists_chord H (a := a) (N := N) (by exact_mod_cast hN1) (δ := η / (2 * N)) (T := η / N) hhalf0
    (by linarith) (by linarith)
  have hNT : N * (η / N) = η := mul_div_cancel₀ _ hN0.ne'
  rw [hNT] at hlev
  have hrN : 5 * η / N ≤ r := by
    rw [div_le_iff₀ hr] at hN4
    rw [div_le_iff₀ hN0]
    linarith
  have hfit' : Fits (unitLattice θ p) (A : Set R2d) (H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N) η (η * ι * (N : ℝ) ^ 2) := by
    refine Fits.mono hfit subset_rfl (by nlinarith) ?_
    have h1 : ι * η * ι ^ 2 ≤ η * ι := by
      have : ι ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_pos hη0 hι0]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine hR A H a N ι β d τ θ p hN2 g1 hι0 (by linarith) ?_ hd hc hlev hfit' hτ ?_ ?_
  · rwa [div_le_iff₀ hι0, mul_comm] at hN3
  · linarith [tiltDist_triangle τ (H.α i - θ) τ₀]
  · refine (tilt_chord hτi (hang i i1 i2)).trans ?_
    have : 5 * η / N + η / N = 6 * (η / N) := by ring
    have h2 : 10 * η / N = 10 * (η / N) := by ring
    have h3 : 0 ≤ η / N := by positivity
    linarith
end Rim
end E99Hoop
end
