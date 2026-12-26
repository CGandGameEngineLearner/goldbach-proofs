import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083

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

section -- E99Hoop.Wall.FamilyBound
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Fam
noncomputable section
def pt (K : ℤ) (p : ℤ × ℤ) : R2d := !₂[(p.1 : ℝ) / (2 * K), (p.2 : ℝ) * (√3 / 2) / K]
theorem pt_zero (K : ℤ) (p : ℤ × ℤ) : pt K p 0 = (p.1 : ℝ) / (2 * K) := rfl
theorem pt_one (K : ℤ) (p : ℤ × ℤ) : pt K p 1 = (p.2 : ℝ) * (√3 / 2) / K := rfl
theorem sq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
theorem one_le_dist_pt {K : ℤ} (hK : 0 < K) {p q : ℤ × ℤ} (h : Far K p q) : 1 ≤ dist (pt K p) (pt K q) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (4 * (K * K) : ℝ) ≤ (q.1 - p.1) * (q.1 - p.1) + 3 * ((q.2 - p.2) * (q.2 - p.2)) := by exact_mod_cast h
  have h2 : dist (pt K p) (pt K q) ^ 2 = ((q.1 - p.1) * (q.1 - p.1) + 3 * ((q.2 - p.2) * (q.2 - p.2)) : ℝ) / (4 * (K * K)) := by
    rw [dist_sq_eq, pt_zero, pt_zero, pt_one, pt_one]
    field_simp
    linear_combination (4 * (p.2 - q.2) ^ 2 : ℝ) * sq3
  have h3 : 1 ≤ dist (pt K p) (pt K q) ^ 2 := by
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [dist_nonneg (x := pt K p) (y := pt K q)]
theorem near_int {K : ℤ} (hK : 0 < K) {p c : ℤ × ℤ} (h : dist (pt K p) (site0 c) < 1) :
    (p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) < 4 * (K * K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : dist (pt K p) (site0 c) ^ 2 =
      ((p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) : ℝ) / (4 * (K * K)) := by
    rw [dist_sq_eq, pt_zero, pt_one, site0_zero, site0_one]
    field_simp
    linear_combination (4 * (p.2 - c.2 * K) ^ 2 : ℝ) * sq3
  have h3 : dist (pt K p) (site0 c) ^ 2 < 1 := by nlinarith [dist_nonneg (x := pt K p) (y := site0 c)]
  rw [h2, div_lt_one (by positivity)] at h3
  exact_mod_cast h3
variable {a b K : ℤ} {φ : ℝ}
theorem Dir.Lc_pt (h : Dir a b φ) (hK : 0 < K) (p : ℤ × ℤ) : Lc φ (pt K p) = √3 / 2 / √(nrm a b : ℝ) * ((lev2 a b p : ℝ) / (2 * K)) := by
  have hl := h.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply mul_left_cancel₀ hl.ne'
  have e1 : √(nrm a b : ℝ) * Lc φ (pt K p) =
      pt K p 0 * (√(nrm a b : ℝ) * Real.sin φ) + pt K p 1 * (√(nrm a b : ℝ) * Real.cos φ) := by
    rw [Lc]
    ring
  rw [e1, h.sin, h.cos, pt_zero, pt_one, lev2]
  push_cast
  field_simp
  ring
theorem Dir.Mc_pt (h : Dir a b φ) (hK : 0 < K) (p : ℤ × ℤ) : Mc φ (pt K p) = (pl4 a b p : ℝ) / (4 * K * √(nrm a b : ℝ)) := by
  have hl := h.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply mul_left_cancel₀ hl.ne'
  have e1 : √(nrm a b : ℝ) * Mc φ (pt K p) =
      pt K p 0 * (√(nrm a b : ℝ) * Real.cos φ) - pt K p 1 * (√(nrm a b : ℝ) * Real.sin φ) := by
    rw [Mc]
    ring
  rw [e1, h.sin, h.cos, pt_zero, pt_one, pl4]
  push_cast
  field_simp
  linear_combination (4 * p.2 * b : ℝ) * sq3
theorem nm_eq (a b : ℤ) : nm a b = nrm a b := by
  simp only [nm, nrm]
  ring
def FWin.G (w : FWin) : ℝ := (w.A.length : ℝ) - w.ZA.length
def FWin.e0 (w : FWin) : ℝ := (w.E.length : ℝ) + w.F.length - w.ZE.length - w.ZF.length
def FWin.off (K : ℤ) (w : FWin) : ℝ := w.G / w.k * (((w.mu : ℝ) - w.lam) / K)
def FWin.loss (K : ℤ) (l : ℝ) (w : FWin) : ℝ := w.G / w.k * (((w.hi : ℝ) - w.lo) / (4 * K) / l + l + 1) + (w.G - w.e0) * l
theorem exists_length {l s t D G e : ℝ} {k : ℕ} (hl : 0 < l) (hs : 0 < s) (hk : 1 ≤ k) (hG : 0 ≤ G) (h : (D + l ^ 2 + l) * s ≤ t) :
    ∃ q : ℕ, (D + k * l ^ 2 * q + l ^ 2 + l) * s ≤ t ∧
      G / k * (t / l) - s * (G / k * (D / l + l + 1) + (G - e) * l) ≤ (q * G + e) * (l * s) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < k * l ^ 2 * s := by positivity
  set y := (t - (D + l ^ 2 + l) * s) / (k * l ^ 2 * s) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hc.le
  have hy1 : y * (k * l ^ 2 * s) = t - (D + l ^ 2 + l) * s := div_mul_cancel₀ _ hc.ne'
  refine ⟨⌊y⌋₊, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hc.le
    linarith
  · have h1 := (Nat.lt_floor_add_one y).le
    have h2 : 0 ≤ (⌊y⌋₊ + 1 - y) * G * (l * s) := by
      have : 0 ≤ (⌊y⌋₊ : ℝ) + 1 - y := by linarith
      positivity
    have h3 : G / k * (t / l) - s * (G / k * (D / l + l + 1) + (G - e) * l) = ((y - 1) * G + e) * (l * s) := by
      have ht : t = y * (k * l ^ 2 * s) + (D + l ^ 2 + l) * s := by linarith
      rw [ht]
      field_simp
      ring
    rw [h3]
    linarith
structure NumOK (K : ℤ) (l X : ℝ) (w : FWin) : Prop where
  k : 1 ≤ w.k
  G : 0 ≤ w.G
  lam : (0 : ℝ) ≤ w.lam
  ml : (w.lam : ℝ) ≤ w.mu
  lo : (w.lo : ℝ) * X ≤ 3 * w.lam
  hi : -(w.hi : ℝ) * X ≤ 3 * w.lam
  room : (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) * X ≤ √3 / 2 * ((w.mu - w.lam) / K)
  mu : (w.mu : ℝ) / K ≤ 1 - X ^ 2 / 2
theorem numWin_sound (hK : 0 < K) (hN : 0 < nm a b) {L Xn Xd : ℤ} (hL : 0 ≤ L) (hL2 : 1000000 * nm a b ≤ L * L) (hXn : 0 < Xn) (hXd : 0 < Xd)
    {w : FWin} (h : numWin a b K L Xn Xd w = true) : NumOK K (√(nrm a b : ℝ)) ((Xn : ℝ) / Xd) w := by
  simp only [numWin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hml⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hXn' : (0 : ℝ) < Xn := by exact_mod_cast hXn
  have hXd' : (0 : ℝ) < Xd := by exact_mod_cast hXd
  have hNr : (0 : ℝ) < nrm a b := by
    rw [← nm_eq]
    exact_mod_cast hN
  have hsq : √(nrm a b : ℝ) ^ 2 = nrm a b := Real.sq_sqrt hNr.le
  have hl : √(nrm a b : ℝ) ≤ L / 1000 := by
    apply Real.sqrt_le_iff.2 ⟨by have : (0 : ℝ) ≤ L := by exact_mod_cast hL
                                 positivity, ?_⟩
    have : (1000000 * (nrm a b : ℝ)) ≤ L * L := by
      rw [← nm_eq]
      exact_mod_cast hL2
    linarith
  have h866 : (866 / 1000 : ℝ) ≤ √3 / 2 := by
    have : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h4' : (w.lo : ℝ) * Xn ≤ 3 * w.lam * Xd := by exact_mod_cast h4
  have h5' : -(w.hi : ℝ) * Xn ≤ 3 * w.lam * Xd := by exact_mod_cast h5
  have h6' : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn ≤ 3464 * (w.mu - w.lam) * Xd := by
    rw [← nm_eq]
    exact_mod_cast h6
  have h7' : 2 * (w.mu : ℝ) * (Xd * Xd) ≤ K * (2 * (Xd * Xd) - Xn * Xn) := by exact_mod_cast h7
  refine ⟨h1, ?_, by exact_mod_cast h3, by exact_mod_cast hml, ?_, ?_, ?_, ?_⟩
  · have : (w.ZA.length : ℝ) ≤ w.A.length := by exact_mod_cast h2
    simp only [FWin.G]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hXd']
    exact h4'
  · rw [← mul_div_assoc, div_le_iff₀ hXd']
    exact h5'
  · have e1 : (((w.hi : ℝ) - w.lo) / (4 * K) + √(nrm a b : ℝ) ^ 2 + √(nrm a b : ℝ)) * (Xn / Xd) ≤
        (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) := by
      have e2 : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) =
          (((w.hi : ℝ) - w.lo) / (4 * K) + nrm a b + L / 1000) * (Xn / Xd) := by
        field_simp
        ring
      rw [e2, hsq]
      gcongr
    have hml1 : (w.lam : ℝ) ≤ w.mu := by exact_mod_cast hml
    have hml2 : (0 : ℝ) ≤ w.mu - w.lam := by linarith
    have hml' : (0 : ℝ) ≤ (w.mu - w.lam) / K := div_nonneg hml2 hK'.le
    have e3 : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) ≤ 866 / 1000 * ((w.mu - w.lam) / K) := by
      rw [div_le_iff₀ (by positivity)]
      have : 866 / 1000 * (((w.mu : ℝ) - w.lam) / K) * (4000 * K * Xd) = 3464 * (w.mu - w.lam) * Xd := by
        field_simp
        ring
      rw [this]
      exact h6'
    exact e1.trans (e3.trans (mul_le_mul_of_nonneg_right h866 hml'))
  · rw [div_pow, div_le_iff₀ hK']
    have : (1 - (Xn : ℝ) ^ 2 / Xd ^ 2 / 2) * K = K * (2 * (Xd * Xd) - Xn * Xn) / (2 * (Xd * Xd)) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
theorem exists_run (hD : Dir a b φ) (hK : 0 < K) {w : FWin} {X s ε : ℝ} (hw : WinOK a b K w) (hn : NumOK K (√(nrm a b : ℝ)) X w)
    (hε : ε = 1 ∨ ε = -1) (hs : 0 < s) (hsX : s ≤ X) :
    ∃ (A : Finset R2d) (Z : Finset (ℤ × ℤ)) (m0 m1 : ℝ), Sep (A : Set R2d) ∧ (∀ p ∈ A, Lc φ p ≤ √3 / 2 / √(nrm a b : ℝ) * (w.lam / K)) ∧
      (∀ p ∈ A, m0 ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1) ∧
      (∀ p ∈ A, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z) ∧
      0 ≤ √3 / 2 / √(nrm a b : ℝ) * (w.lam / K) + m1 * s ∧
      √3 / 2 / √(nrm a b : ℝ) * (w.lam / K) + (m1 - m0 + √(nrm a b : ℝ) + 1) * s ≤ √3 / 2 / √(nrm a b : ℝ) * (w.mu / K) ∧
      √3 / 2 / √(nrm a b : ℝ) * w.off K - s * w.loss K (√(nrm a b : ℝ)) ≤ ((A.card : ℝ) - Z.card) * (√(nrm a b : ℝ) * s) := by
  classical
  have hl := hD.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hNl : √(nrm a b : ℝ) ^ 2 = nrm a b := Real.sq_sqrt (by exact_mod_cast hD.pos.le)
  set l := √(nrm a b : ℝ) with hldef
  have h3 : (3 : ℝ) ≤ 4 * (√3 / 2) := by
    have : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hroom : (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) * s ≤ √3 / 2 * ((w.mu - w.lam) / K) := by
    rcases le_or_gt 0 (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) with h | h
    · exact (mul_le_mul_of_nonneg_left hsX h).trans hn.room
    ·
      have h5 : 0 ≤ (w.mu : ℝ) - w.lam := by linarith [hn.ml]
      have h6 : 0 ≤ √3 / 2 * (((w.mu : ℝ) - w.lam) / K) := by positivity
      exact (mul_neg_of_neg_of_pos h hs).le.trans h6
  obtain ⟨q, hq1, hq2⟩ := exists_length (e := w.e0) hl hs hn.k hn.G hroom
  have hinj : ((runL a b K w q).map (pt K)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (hw.sep q).imp fun {p p'} h he => ?_
    have := one_le_dist_pt hK h
    rw [he, dist_self] at this
    linarith
  set A : Finset R2d := ((runL a b K w q).map (pt K)).toFinset with hA
  set Z : Finset (ℤ × ℤ) := (runZ a b w q).toFinset with hZ
  have hcA : (A.card : ℝ) = w.E.length + q * w.A.length + w.F.length := by
    rw [hA, List.toFinset_card_of_nodup hinj, List.length_map, length_runL]
    push_cast
    ring
  have hcZ : (Z.card : ℝ) ≤ w.ZE.length + q * w.ZA.length + w.ZF.length := by
    have : Z.card ≤ w.ZE.length + q * w.ZA.length + w.ZF.length := (List.toFinset_card_le _).trans (length_runZ a b w q).le
    exact_mod_cast this
  have hmem : ∀ p ∈ A, ∃ z ∈ runL a b K w q, pt K z = p := fun p hp => List.mem_map.1 (List.mem_toFinset.1 hp)
  have hsepA : Sep (A : Set R2d) := by
    intro p hp p' hp' hne
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    obtain ⟨z', hz', rfl⟩ := hmem p' hp'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz'
    have hpw := List.pairwise_iff_getElem.1 (hw.sep q)
    rcases lt_trichotomy i j with h | h | h
    · exact one_le_dist_pt hK (hpw i j hi hj h)
    · subst h
      exact absurd rfl hne
    · rw [dist_comm]
      exact one_le_dist_pt hK (hpw j i hj hi h)
  have hlow : ∀ p ∈ A, Lc φ p ≤ √3 / 2 / l * (w.lam / K) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    rw [hD.Lc_pt hK]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hK']
    have : (lev2 a b z : ℝ) ≤ 2 * w.lam := by exact_mod_cast hw.lev q z hz
    nlinarith
  set u0 : ℝ := w.lo / (4 * K * l) with hu0
  set u1 : ℝ := (w.hi + 4 * w.k * l ^ 2 * K * q) / (4 * K * l) with hu1
  have hpl : ∀ p ∈ A, u0 ≤ Mc φ p ∧ Mc φ p ≤ u1 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    rw [hD.Mc_pt hK]
    have h := hw.pl q z hz
    have h1 : (w.lo : ℝ) ≤ pl4 a b z := by exact_mod_cast h.1
    have h2 : (pl4 a b z : ℝ) ≤ w.hi + 4 * w.k * l ^ 2 * K * q := by
      rw [hNl, ← nm_eq]
      exact_mod_cast h.2
    constructor
    · exact div_le_div_of_nonneg_right h1 (by positivity)
    · exact div_le_div_of_nonneg_right h2 (by positivity)
  have hnear : ∀ p ∈ A, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z := by
    intro p hp c hc hc'
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    exact List.mem_toFinset.2 (hw.near q z hz c (near_int hK hc) hc')
  have hdiff : u1 - u0 = (((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q) / l := by
    rw [hu1, hu0]
    field_simp
    ring
  have hroom' : √3 / 2 / l * (w.lam / K) + (u1 - u0 + l + 1) * s ≤ √3 / 2 / l * (w.mu / K) := by
    rw [hdiff]
    have e1 : √3 / 2 / l * (w.mu / K) - √3 / 2 / l * (w.lam / K) = √3 / 2 * ((w.mu - w.lam) / K) / l := by ring
    have e2 : ((((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q) / l + l + 1) * s =
        ((((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q + l ^ 2 + l) * s) / l := by
      field_simp
    have e3 := div_le_div_of_nonneg_right hq1 hl.le
    rw [e2]
    linarith
  have hgain : √3 / 2 / l * w.off K - s * w.loss K l ≤ ((A.card : ℝ) - Z.card) * (l * s) := by
    have h1 : ((q : ℝ) * w.G + w.e0) * (l * s) ≤ ((A.card : ℝ) - Z.card) * (l * s) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hcA]
      simp only [FWin.G, FWin.e0]
      linarith
    refine le_trans (le_of_eq ?_) (hq2.trans h1)
    simp only [FWin.off, FWin.loss]
    ring
  have hX3 : ∀ t : ℝ, t * X ≤ 3 * w.lam → t * s ≤ 4 * (√3 / 2) * w.lam := by
    intro t ht
    have h4 : 3 * (w.lam : ℝ) ≤ 4 * (√3 / 2) * w.lam := mul_le_mul_of_nonneg_right h3 hn.lam
    rcases le_or_gt 0 t with h | h
    · exact (mul_le_mul_of_nonneg_left hsX h).trans (ht.trans h4)
    · have h5 : t * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hs.le
      have h6 := hn.lam
      have : 0 ≤ 4 * (√3 / 2) * (w.lam : ℝ) := by positivity
      linarith
  have base : √3 / 2 / l * (w.lam / K) = 4 * (√3 / 2) * w.lam / (4 * K * l) := by
    field_simp
  rcases hε with rfl | rfl
  · refine ⟨A, Z, u0, u1, hsepA, hlow, fun p hp => by simpa using hpl p hp, hnear, ?_, hroom', hgain⟩
    have h1 := hX3 _ hn.hi
    have h2 : 0 ≤ 4 * (w.k : ℝ) * l ^ 2 * K * q * s := by positivity
    rw [base, hu1, div_mul_eq_mul_div, ← add_div]
    exact div_nonneg (by linarith) (by positivity)
  · refine ⟨A, Z, -u1, -u0, hsepA, hlow, fun p hp => ?_, hnear, ?_, ?_, hgain⟩
    · have := hpl p hp
      constructor <;> linarith
    · have h1 := hX3 _ hn.lo
      rw [base, hu0, neg_mul, div_mul_eq_mul_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg (by linarith) (by positivity)
    · have : -u0 - -u1 = u1 - u0 := by ring
      rw [this]
      exact hroom'
theorem family_bound_sin (hB : ListBound) (hD : Dir a b φ) {L Xn Xd : ℤ} {W : List FWin} (hW : checkFam a b K L Xn Xd W = true) {τ : ℝ} (hG : GoodTilt τ)
    (hne : τ ≠ φ) (hX : |τ - φ| ≤ (Xn : ℝ) / Xd) :
    ∃ c ∈ wallCosts τ, c ≤ √3 / 4 - √3 / 2 / √(nrm a b : ℝ) * (W.map (FWin.off K)).sum +
      |Real.sin (τ - φ)| * (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum := by
  simp only [checkFam, Bool.and_eq_true, decide_eq_true_eq, pw_iff, List.all_eq_true] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hN⟩, hL⟩, hL2⟩, hXn⟩, hXd⟩, hord⟩, hall⟩ := hW
  have hXd0 : 0 < Xd := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hXd' : (0 : ℝ) < Xd := by exact_mod_cast hXd0
  have hl := hD.len_pos
  set x := τ - φ with hx
  have hτ : τ = φ + x := by rw [hx]; ring
  have hx0 : x ≠ 0 := sub_ne_zero.2 hne
  have hX2 : (Xn : ℝ) / Xd ≤ 1 / 2 := by
    rw [div_le_iff₀ hXd']
    have : (2 * Xn : ℝ) ≤ Xd := by exact_mod_cast hXd
    linarith
  have hxabs := abs_le.1 (hX.trans hX2)
  have hpi := Real.pi_gt_three
  have hsin0 : Real.sin x ≠ 0 := by
    intro h
    exact hx0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h)
  have hs : 0 < |Real.sin x| := abs_pos.2 hsin0
  have hsX : |Real.sin x| ≤ (Xn : ℝ) / Xd := Real.abs_sin_le_abs.trans hX
  have hcos : 1 - ((Xn : ℝ) / Xd) ^ 2 / 2 ≤ Real.cos x := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 ≤ ((Xn : ℝ) / Xd) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hX 2
    linarith
  have hcos0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hsin⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin x = ε * |Real.sin x| := by
    rcases le_total 0 (Real.sin x) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hnum : ∀ i : Fin W.length, NumOK K (√(nrm a b : ℝ)) ((Xn : ℝ) / Xd) W[i] :=
    fun i => numWin_sound hK hN hL hL2 hXn hXd0 (hall _ (List.getElem_mem _)).1
  have hrun := fun i : Fin W.length => exists_run hD hK (checkWin_sound hK hN (hall W[i] (List.getElem_mem _)).2) (hnum i) hε hs hsX
  choose A Z m0 m1 h1 h2 h3 h4 h5 h6 h7 using hrun
  have hσ : 0 ≤ √3 / 2 / √(nrm a b : ℝ) := by positivity
  have hG' : GoodTilt (φ + x) := by rwa [← hτ]
  have hmain := runs_cost hB hD hG' hcos0 hs.le hε hsin A Z (fun i => √3 / 2 / √(nrm a b : ℝ) * (W[i].lam / K))
    (fun i => √3 / 2 / √(nrm a b : ℝ) * (W[i].mu / K)) m0 m1 h1 h2 h3 h4 ?_ h5 h6 ?_ ?_
  rw [← hτ] at hmain
  refine ⟨_, hmain, ?_⟩
  · have e1 : (W.map (FWin.off K)).sum = ∑ i : Fin W.length, FWin.off K W[i] := (Fin.sum_univ_fun_getElem W _).symm
    have e2 : (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum = ∑ i : Fin W.length, FWin.loss K (√(nrm a b : ℝ)) W[i] := (Fin.sum_univ_fun_getElem W _).symm
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h8
    rw [e1, e2]
    linarith
  · intro i
    exact mul_nonneg hσ (div_nonneg (hnum i).lam hK'.le)
  · intro i j hij
    have h := List.pairwise_iff_getElem.1 hord i j i.2 j.2 hij
    have h' : (W[i].mu : ℝ) ≤ W[j].lam := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' hK'.le) hσ
  · intro i
    exact mul_le_mul_of_nonneg_left ((hnum i).mu.trans hcos) hσ
theorem family_bound (hB : ListBound) (hD : Dir a b φ) {L Xn Xd : ℤ} {W : List FWin} (hW : checkFam a b K L Xn Xd W = true) {F₀ C₀ : ℝ}
    (hF : √3 / 4 - √3 / 2 / √(nrm a b : ℝ) * (W.map (FWin.off K)).sum ≤ F₀) (hC : (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum ≤ C₀) (hC0 : 0 ≤ C₀)
    {τ : ℝ} (hG : GoodTilt τ) (hne : τ ≠ φ) (hX : |τ - φ| ≤ (Xn : ℝ) / Xd) : ∃ c ∈ wallCosts τ, c ≤ F₀ + C₀ * |τ - φ| := by
  obtain ⟨c, hc, h⟩ := family_bound_sin hB hD hW hG hne hX
  refine ⟨c, hc, h.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hC (abs_nonneg (Real.sin (τ - φ)))
  have h2 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs (x := τ - φ)) hC0
  linarith
end
end Fam
end E99Hoop
end

section -- E99Hoop.Wall.Ramp
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem abs_ramp_sub_le {T K : ℝ} (hK : 0 < K) (d d' : ℝ) : |ramp T K d - ramp T K d'| ≤ 1 / K * |d - d'| := by
  have h1 : (T + K - d) / K - (T + K - d') / K = -(1 / K * (d - d')) := by
    field_simp
    ring
  have h2 : |(T + K - d) / K - (T + K - d') / K| = 1 / K * |d - d'| := by
    rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / K)]
  rw [← h2]
  unfold ramp
  generalize (T + K - d) / K = x
  generalize (T + K - d') / K = y
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp
theorem ramp_mid {T K d : ℝ} (hK : 0 < K) (h1 : T ≤ d) (h2 : d ≤ T + K) : ramp T K d = (T + K - d) / K := by
  rw [ramp, min_eq_right (by rw [div_le_one hK]; linarith), max_eq_right (div_nonneg (by linarith) hK.le)]
theorem ramp_affine {T K y : ℝ} (hK : 0 < K) (h1 : 2 < |y - T|) (h2 : 2 < |y - (T + K)|) :
    ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → ramp T K z = a * z + b := by
  rcases lt_abs.1 h1 with h1 | h1
  · rcases lt_abs.1 h2 with h2 | h2
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [ramp_eq_zero hK (by linarith [(abs_le.1 hz).1])]
      ring
    · refine ⟨-1 / K, (T + K) / K, fun z hz => ?_⟩
      rw [ramp_mid hK (by linarith [(abs_le.1 hz).1]) (by linarith [(abs_le.1 hz).2])]
      ring
  · refine ⟨0, 1, fun z hz => ?_⟩
    rw [ramp_eq_one hK (by linarith [(abs_le.1 hz).2])]
    ring
theorem continuous_ramp (T K : ℝ) : Continuous (ramp T K) := by
  unfold ramp
  fun_prop
theorem integral_ramp {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : T + K ≤ D) : ∫ d in (0 : ℝ)..D, ramp T K d = T + K / 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (ramp T K) volume a b := fun a b => (continuous_ramp T K).intervalIntegrable a b
  have h1 : ∫ d in (0 : ℝ)..T, ramp T K d = T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro d hd
      rw [Set.uIcc_of_le hT] at hd
      exact ramp_eq_one hK hd.2
  have h2 : ∫ d in T..(T + K), ramp T K d = K / 2 := by
    rw [intervalIntegral.integral_congr (g := fun d => (T + K - d) / K)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun d => -((T + K - d) ^ 2 / (2 * K)))]
      · field_simp
        ring
      · intro y _
        have h5 : HasDerivAt (fun d : ℝ => T + K - d) (-1) y := by simpa using (hasDerivAt_id y).const_sub (T + K)
        refine ((h5.pow 2).div_const (2 * K)).neg.congr_deriv ?_
        field_simp
        norm_num
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro d hd
      rw [Set.uIcc_of_le (by linarith)] at hd
      exact ramp_mid hK hd.1 hd.2
  have h3 : ∫ d in (T + K)..D, ramp T K d = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro d hd
      rw [Set.uIcc_of_le hD] at hd
      exact ramp_eq_zero hK hd.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T + K)) (hi _ D), ← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi _ (T + K)),
    h1, h2, h3, add_zero]
theorem rampSum_eq (X : Set R2d) {T K D : ℝ} (hK : 0 < K) (hD : T + K ≤ D) (s N : ℝ) :
    ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) = ∑ᶠ p ∈ strip X s N D, ramp T K (-p 1) := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext p
  simp only [Set.mem_inter_iff, Function.mem_support]
  refine and_congr_left fun hp => ?_
  have h : -p 1 < T + K := by
    by_contra hc
    exact hp (ramp_eq_zero hK (not_lt.1 hc))
  exact ⟨fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩, fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩⟩
theorem stretchChange_explicit {τ : ℝ} {o : R2d} {X : Set R2d} {T₀ T K T' K' : ℝ} (s : ℝ) {N : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀)
    (hT : T₀ ≤ T) (hT' : T₀ ≤ T') (hK : 1 ≤ K) (hK' : 1 ≤ K') (hN : 0 ≤ N) :
    |stretchCost X T K s N - stretchCost X T' K' s N| ≤ 54 * (N * (1 / K + 1 / K') + (T + K + T' + K' + 1)) := by
  classical
  have k0 : 0 < K := by linarith
  have k0' : 0 < K' := by linarith
  set D := T + K + T' + K' with hD
  set L := 1 / K + 1 / K' with hL
  have hL0 : 0 ≤ L := by positivity
  have hL2 : L ≤ 2 := by
    have h1 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    have h2 : 1 / K' ≤ 1 := (div_le_one k0').2 hK'
    linarith
  set φ : ℝ → ℝ := fun y => ramp T K (-y) - ramp T' K' (-y) with hφ
  have hdeep : ∀ y, φ y ≠ 0 → y < -T₀ ∧ -D < y := by
    intro y hy
    constructor
    · by_contra hc
      refine hy ?_
      change ramp T K (-y) - ramp T' K' (-y) = 0
      rw [ramp_eq_one k0 (by linarith), ramp_eq_one k0' (by linarith), sub_self]
    · by_contra hc
      refine hy ?_
      change ramp T K (-y) - ramp T' K' (-y) = 0
      rw [ramp_eq_zero k0 (by linarith), ramp_eq_zero k0' (by linarith), sub_self]
  have hfin := strip_finite hX.1 hX.2.1 s N D
  have hsum : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) - ∑ᶠ p ∈ strip X s N (T' + K'), ramp T' K' (-p 1) =
      ∑ᶠ p ∈ latStretch τ o s N, φ (p 1) := by
    rw [rampSum_eq X k0 (show T + K ≤ D by linarith) s N, rampSum_eq X k0' (show T' + K' ≤ D by linarith) s N, ← finsum_mem_sub_distrib _ _ hfin]
    refine finsum_mem_inter_support_eq _ _ _ ?_
    ext p
    simp only [Set.mem_inter_iff, Function.mem_support]
    refine and_congr_left fun hp => ?_
    obtain ⟨h1, h2⟩ := hdeep (p 1) hp
    exact ⟨fun h => ⟨(hX.2.2 p h1).1 h.1, h.2.1, h.2.2.1⟩, fun h => ⟨(hX.2.2 p h1).2 h.1, h.2.1, h.2.2, h2.le⟩⟩
  have hint : ∫ y, φ y = T + K / 2 - (T' + K' / 2) := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -D) (b := 0) (fun y hy => ⟨(hdeep y hy).2, by linarith [(hdeep y hy).1]⟩)]
    have h1 := intervalIntegral.integral_comp_neg (a := -D) (b := 0) (fun d => ramp T K d - ramp T' K' d)
    rw [neg_neg, neg_zero] at h1
    refine h1.trans ?_
    rw [intervalIntegral.integral_sub ((continuous_ramp T K).intervalIntegrable _ _) ((continuous_ramp T' K').intervalIntegrable _ _),
      integral_ramp (by linarith) k0 (by linarith), integral_ramp (by linarith) k0' (by linarith)]
  set kinks : Finset ℝ := {-T, -(T + K), -T', -(T' + K')} with hkinks
  have hcard : (kinks.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have main := latSum_explicit τ o φ L (-D) 0 kinks s N hL0 (by linarith) hN
    (fun y z => by
      have h1 := abs_ramp_sub_le (T := T) k0 (-y) (-z)
      have h2 := abs_ramp_sub_le (T := T') k0' (-y) (-z)
      have h3 : |(-y) - (-z)| = |y - z| := by rw [← abs_neg]; congr 1; ring
      rw [h3] at h1 h2
      have h4 : φ y - φ z = (ramp T K (-y) - ramp T K (-z)) - (ramp T' K' (-y) - ramp T' K' (-z)) := by rw [hφ]; ring
      rw [h4, hL, add_mul]
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (fun y => abs_le.2 ⟨by
      change -1 ≤ ramp T K (-y) - ramp T' K' (-y)
      linarith [ramp_nonneg T K (-y), ramp_le_one T' K' (-y)], by
      change ramp T K (-y) - ramp T' K' (-y) ≤ 1
      linarith [ramp_nonneg T' K' (-y), ramp_le_one T K (-y)]⟩)
    (fun y hy => by
      by_contra hc
      obtain ⟨h1, h2⟩ := hdeep y hc
      exact hy ⟨h2.le, by linarith⟩)
    (fun y hy => by
      have q : ∀ t : ℝ, 2 < |y - -t| → 2 < |-y - t| := fun t ht => by
        rw [← abs_neg]
        convert ht using 2
        ring
      obtain ⟨a, b, hab⟩ := ramp_affine k0 (q _ (hy (-T) (by simp [hkinks]))) (q _ (hy (-(T + K)) (by simp [hkinks])))
      obtain ⟨a', b', hab'⟩ := ramp_affine k0' (q _ (hy (-T') (by simp [hkinks]))) (q _ (hy (-(T' + K')) (by simp [hkinks])))
      refine ⟨-a + a', b - b', fun z hz => ?_⟩
      have hz' : |-z - -y| ≤ 2 := by
        rw [← abs_neg]
        convert hz using 2
        ring
      change ramp T K (-z) - ramp T' K' (-z) = _
      rw [hab _ hz', hab' _ hz']
      ring)
  have hdiff : stretchCost X T K s N - stretchCost X T' K' s N = -(√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y) := by
    rw [hint, ← hsum]
    unfold stretchCost
    ring
  rw [hdiff, abs_neg]
  refine main.trans ?_
  have h5 : L * kinks.card * (N + 1) ≤ L * 4 * (N + 1) := by gcongr
  have h6 : 0 ≤ N * L := by positivity
  have h7 : 0 ≤ D := by linarith
  linarith
theorem stretchChange : StretchChange :=
  ⟨54, by norm_num, fun _ _ _ _ _ _ _ _ s _ hX h0 hT hT' hK hK' hN => stretchChange_explicit s hX h0 hT hT' hK hK' hN⟩
theorem costLE_of_stretches {τ : ℝ} {o : R2d} {X : Set R2d} {T₀ T₁ K₁ c : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀) (hT : T₀ ≤ T₁) (hK : 1 ≤ K₁)
    (h : ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K₁ s N ≤ c * N) : CostLE (unitLattice τ o) X (c + 54 / K₁) := by
  intro δ hδ M
  set K := max (max M 1) (216 / δ) with hKdef
  have hKM : M ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKδ : 216 / δ ≤ K := le_max_right _ _
  have k0 : 0 < K := by linarith
  have k1 : 0 < K₁ := by linarith
  set E := 54 * (T₁ + K + T₁ + K₁ + 1) with hE
  obtain ⟨s, N, hN, hcost⟩ := h (max 1 (max (M * (T₁ + K + 1)) (4 * E / δ)))
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNM : M * (T₁ + K + 1) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNE : 4 * E / δ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨T₁, K, s, N, h0.trans hT, k0, by linarith, hKM, hNM, hX.mono hT, ?_⟩
  have h1 := (abs_le.1 (stretchChange_explicit (T := T₁) (K := K) (T' := T₁) (K' := K₁) s hX h0 hT hT hK1 hK (by linarith : 0 ≤ N))).2
  have h2 : 54 * (1 / K) ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at hKδ
    rw [mul_one_div, div_le_iff₀ k0]
    linarith
  have h3 : E ≤ δ / 4 * N := by
    rw [div_le_iff₀ hδ] at hNE
    linarith
  have h4 : 54 * (N * (1 / K + 1 / K₁) + (T₁ + K + T₁ + K₁ + 1)) = 54 * (1 / K) * N + 54 / K₁ * N + E := by
    rw [hE]
    ring
  have h5 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ N)
  have h6 : 0 ≤ δ * N := by positivity
  rw [h4] at h1
  linarith
theorem costLE_of_forall {τ : ℝ} {o : R2d} {X : Set R2d} {T₀ c : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀)
    (h : ∀ ε > 0, ∃ T₁ K₁ : ℝ, T₀ ≤ T₁ ∧ 1 ≤ K₁ ∧ 1 / ε ≤ K₁ ∧ ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K₁ s N ≤ (c + ε) * N) :
    CostLE (unitLattice τ o) X c := by
  intro δ hδ M
  obtain ⟨T₁, K₁, hT, hK, hKε, h1⟩ := h (δ / 110) (by positivity)
  obtain ⟨T, K, s, N, a1, a2, a3, a4, a5, a6, a7⟩ := costLE_of_stretches hX h0 hT hK h1 (δ / 2) (by positivity) M
  refine ⟨T, K, s, N, a1, a2, a3, a4, a5, a6, a7.trans (mul_le_mul_of_nonneg_right ?_ a3.le)⟩
  have h2 : 54 / K₁ ≤ 54 * (δ / 110) := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hKε
    linarith
  linarith
end
end E99Hoop
end

section -- E99Hoop.Wall.ListBound
open scoped EuclideanGeometry
open Real
namespace E99Hoop.ListWall
noncomputable section
def bare (τ : ℝ) : Set R2d := {p ∈ unitLattice τ 0 | p 1 ≤ 0}
theorem strip_bare_finite (τ s N D : ℝ) : (strip (bare τ) s N D).Finite :=
  strip_finite ((sep_unitLattice τ 0).mono (show bare τ ⊆ unitLattice τ 0 from fun _ hp => hp.1)) (fun _ (hp : _ ∈ bare τ) => hp.2) s N D
theorem depthSites_finite (τ s N hi : ℝ) {lo : ℝ} (hlo : 0 ≤ lo) : (depthSites τ 0 s N lo hi).Finite := by
  refine (strip_bare_finite τ s N hi).subset ?_
  rintro p ⟨⟨hp, h1, h2⟩, h3, h4⟩
  exact ⟨⟨hp, by linarith⟩, h1, h2, by linarith⟩
theorem mem_anchors_of_depthSites {τ s N : ℝ} {t : Tmpl} {p : R2d} (hp : p ∈ depthSites τ 0 s N t.lo t.hi) : p ∈ anchors τ t := ⟨hp.1.1, hp.2.1, hp.2.2⟩
theorem radius_le {ι : Type} [Fintype ι] {τ : ℝ} {W : ι → Tmpl} (h : ListValid τ W) {i : ι} {v : R2d} (hv : (W i).hi + ‖v‖ ≤ skin W) :
    |(rot τ v) 0| ≤ skin W := by
  have h1 := abs_coord_le (rot τ v) 0
  rw [norm_rot] at h1
  linarith [h.lo_nonneg i, h.lo_le i]
theorem count {ι : Type} [Fintype ι] {τ : ℝ} {W : ι → Tmpl} (hτ : GoodTilt τ) (h : ListValid τ W) {T K : ℝ} (hT : skin W ≤ T) (hK : 0 < K) (s N : ℝ) :
    ∑ᶠ p ∈ strip (bare τ) s N (T + K), ramp T K (-p 1) +
        ∑ i, ((depthSites τ 0 (s + skin W) (N - 2 * skin W) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card -
        ∑ i, ((depthSites τ 0 (s - skin W) (N + 2 * skin W) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card - 1 ≤
      ∑ᶠ p ∈ strip (listWall τ W) s N (T + K), ramp T K (-p 1) := by
  classical
  set R := skin W with hR
  have hR0 : 0 ≤ R := skin_nonneg W
  have hw := listWall_isWall h
  have hB := strip_bare_finite τ s N (T + K)
  have hX := strip_finite hw.1 hw.2.1 s N (T + K)
  have hin : ∀ i, (depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).Finite := fun i => depthSites_finite _ _ _ _ (h.lo_nonneg i)
  have hout : ∀ i, (depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).Finite := fun i => depthSites_finite _ _ _ _ (h.lo_nonneg i)
  rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hX]
  set f : R2d → ℝ := fun p => ramp T K (-p 1) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => ramp_nonneg _ _ _
  have hf1 : ∀ p, f p ≤ 1 := fun p => ramp_le_one _ _ _
  let PA : Finset (Σ _ : ι, R2d × R2d) := Finset.univ.sigma fun i => (hin i).toFinset ×ˢ (W i).A
  let PZ : Finset (Σ _ : ι, R2d × (ℤ × ℤ)) := Finset.univ.sigma fun i => (hout i).toFinset ×ˢ (W i).Z
  let gA : (Σ _ : ι, R2d × R2d) → R2d := fun x => x.2.1 + rot τ x.2.2
  let gZ : (Σ _ : ι, R2d × (ℤ × ℤ)) → R2d := fun x => x.2.1 + rot τ (site0 x.2.2)
  have memA : ∀ x ∈ PA, x.2.1 ∈ depthSites τ 0 (s + R) (N - 2 * R) (W x.1).lo (W x.1).hi ∧ x.2.2 ∈ (W x.1).A := by
    intro x hx
    have := (Finset.mem_sigma.1 hx).2
    rwa [Finset.mem_product, Set.Finite.mem_toFinset] at this
  have cardA : ((PA.image gA).card : ℝ) = ∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma]
    · push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (hin i)]
      push_cast
      rfl
    · rintro ⟨i, p, a⟩ hx ⟨j, q, b⟩ hy hxy
      obtain ⟨hp, ha⟩ := memA _ hx
      obtain ⟨hq, hb⟩ := memA _ hy
      have hd : dist (p + rot τ a) (q + rot τ b) < 1 := by
        rw [show p + rot τ a = q + rot τ b from hxy, dist_self]
        exact one_pos
      obtain ⟨rfl, rfl, rfl⟩ := new_far_new h (mem_anchors_of_depthSites hp) ha (mem_anchors_of_depthSites hq) hb hd
      rfl
  have cardZ : ((PZ.image gZ).card : ℝ) ≤ ∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans (le_of_eq ?_)
    rw [Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (hout i)]
    push_cast
    rfl
  have c0 : ∀ p v : R2d, (p + rot τ v) 0 = p 0 + (rot τ v) 0 := fun p v => by rw [PiLp.add_apply]
  have subA : PA.image gA ⊆ hX.toFinset := by
    intro x hx
    obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hp, ha⟩ := memA _ hy
    have hp' := mem_anchors_of_depthSites hp
    obtain ⟨⟨-, h1, h2⟩, -, -⟩ := hp
    have h3 := abs_le.1 (radius_le h (hi_add_norm_le W ha))
    rw [Set.Finite.mem_toFinset]
    refine ⟨Or.inr ⟨i, p, hp', a, ha, rfl⟩, ?_, ?_, ?_⟩
    · change s ≤ (p + rot τ a) 0
      rw [c0]
      linarith [h3.1]
    · change (p + rot τ a) 0 < s + N
      rw [c0]
      linarith [h3.2]
    · change -(T + K) ≤ (p + rot τ a) 1
      linarith [depth_le hp' a, hi_add_norm_le W ha]
  have sumA : ∑ p ∈ PA.image gA, f p = (PA.image gA).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hp, ha⟩ := memA _ hy
    rw [Nat.cast_one]
    exact ramp_eq_one hK (by linarith [depth_le (mem_anchors_of_depthSites hp) a, hi_add_norm_le W ha])
  have subB : hB.toFinset ⊆ (hX.toFinset \ PA.image gA) ∪ (PZ.image gZ ∪ {0}) := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    obtain ⟨⟨hqL, hq0⟩, h1, h2, h3⟩ := hq
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
    by_cases hz : q = 0
    · exact Or.inr (Or.inr hz)
    have hq1 : q 1 < 0 := lt_of_le_of_ne hq0 fun h0 => hz (hτ q (by simpa using mem_unitLattice_iff_sub.1 hqL) h0)
    by_cases ho : q ∈ outPts τ W
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i, p, hp, z, hzZ, rfl⟩ := ho
      have h4 := abs_le.1 (radius_le h (hi_add_norm_site_le W hzZ))
      rw [c0] at h1 h2
      refine Finset.mem_image.2 ⟨⟨i, p, z⟩, ?_, rfl⟩
      refine Finset.mem_sigma.2 ⟨Finset.mem_univ i, Finset.mem_product.2 ⟨?_, hzZ⟩⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨hp.1, by linarith [h4.2], by linarith [h4.1]⟩, hp.2.1, hp.2.2⟩
    · refine Or.inl (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
      · rw [Set.Finite.mem_toFinset]
        exact ⟨Or.inl ⟨hqL, hq1, ho⟩, h1, h2, h3⟩
      · intro hx
        obtain ⟨⟨i, p, a⟩, hy, hxy⟩ := Finset.mem_image.1 hx
        obtain ⟨hp, ha⟩ := memA _ hy
        have h4 := new_far_kept h (mem_anchors_of_depthSites hp) ha hqL hq1 ho
        rw [show p + rot τ a = q from hxy, dist_self] at h4
        linarith
  have e1 : ∑ p ∈ hB.toFinset, f p ≤ ∑ p ∈ hX.toFinset \ PA.image gA, f p + ((PZ.image gZ).card + 1) := by
    calc ∑ p ∈ hB.toFinset, f p ≤ ∑ p ∈ (hX.toFinset \ PA.image gA) ∪ (PZ.image gZ ∪ {0}), f p :=
          Finset.sum_le_sum_of_subset_of_nonneg subB fun p _ _ => hf0 p
      _ ≤ ∑ p ∈ hX.toFinset \ PA.image gA, f p + ∑ p ∈ PZ.image gZ ∪ {0}, f p := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hf0 p)
      _ ≤ _ := by
          gcongr
          calc ∑ p ∈ PZ.image gZ ∪ {0}, f p ≤ ∑ p ∈ PZ.image gZ ∪ {0}, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf1 p
            _ = ((PZ.image gZ ∪ {0}).card : ℝ) := by simp
            _ ≤ ((PZ.image gZ).card + 1 : ℝ) := by exact_mod_cast (Finset.card_union_le _ _).trans (by simp)
  have e2 := Finset.sum_sdiff (f := f) subA
  rw [sumA] at e2
  linarith
def BareStretch : Prop :=
  ∀ τ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T K N : ℝ, 0 ≤ T → 1 ≤ K → 1 ≤ N →
    ∃ s : ℝ, stretchCost {p ∈ unitLattice τ 0 | p 1 ≤ 0} T K s N ≤ √3 / 4 * N + C * (N / K + T + K + 1)
theorem windows_sum {ι : Type} [Fintype ι] {W : ι → Tmpl} {τ R ε N s h : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (hd : ∀ i, (W i).lo ≤ (W i).hi)
    (H1 : ∀ i, |h * ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) - ((W i).hi - (W i).lo) * (N - 2 * R)| ≤ ε * (N - 2 * R))
    (H2 : ∀ i, |h * ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) - ((W i).hi - (W i).lo) * (N + 2 * R)| ≤ ε * (N + 2 * R)) :
    (∑ i, (W i).gain * ((W i).hi - (W i).lo)) * N - ε * N * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card)) -
        2 * R * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card) * ((W i).hi - (W i).lo)) - 2 * R * ε * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card)) ≤
      h * (∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card) -
        h * (∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 := (abs_le.1 (H1 i)).1
  have a2 := (abs_le.1 (H2 i)).2
  have hA : (0 : ℝ) ≤ (W i).A.card := Nat.cast_nonneg _
  have hZ : (0 : ℝ) ≤ (W i).Z.card := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left a1 hA
  have b2 := mul_le_mul_of_nonneg_left a2 hZ
  have b3 : 0 ≤ R * ε * (W i).A.card := mul_nonneg (mul_nonneg hR hε) hA
  have b4 : 0 ≤ R * ((W i).hi - (W i).lo) * ((W i).A.card + (W i).Z.card) :=
    mul_nonneg (mul_nonneg hR (sub_nonneg.2 (hd i))) (add_nonneg hA hZ)
  unfold Tmpl.gain
  linarith
end
end E99Hoop.ListWall
noncomputable section
theorem E99Hoop.listBound (hE : Equidist) (hB : E99Hoop.ListWall.BareStretch) : ListBound := by
  intro n τ W hτ h
  obtain ⟨C, hC, hB⟩ := hB τ
  refine ⟨0, E99Hoop.ListWall.listWall τ W, ?_⟩
  intro δ hδ M
  obtain ⟨R, hR⟩ : ∃ R, R = E99Hoop.ListWall.skin W := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ E99Hoop.ListWall.skin_nonneg W
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, (((W i).A.card : ℝ) + (W i).Z.card) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun i _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ∑ i, (((W i).A.card : ℝ) + (W i).Z.card) * ((W i).hi - (W i).lo) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, (W i).gain * ((W i).hi - (W i).lo) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, hεQ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * Q ≤ δ / 4 := by
    refine ⟨δ / (4 * (Q + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  choose N₀ hN₀ using fun i => hE τ hτ (W i).lo (W i).hi (h.lo_le i) ε hε0
  obtain ⟨N₁, hN₁⟩ := Finset.exists_le (Finset.univ.image N₀)
  obtain ⟨K, hKM, hK1, hKC⟩ : ∃ K : ℝ, M ≤ K ∧ 1 ≤ K ∧ 4 * C ≤ δ * K := by
    refine ⟨max (max M 1) (4 * C / δ), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    have := (div_le_iff₀ hδ).1 (le_max_right (max M 1) (4 * C / δ))
    linarith
  obtain ⟨E, hEdef⟩ : ∃ E, E = C * (R + K + 1) + 2 * R * Q' + 2 * R * ε * Q + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN1, hNM, hNN, hNE⟩ : ∃ N : ℝ, 1 ≤ N ∧ M * (R + K + 1) ≤ N ∧ N₁ + 2 * R ≤ N ∧ 4 * E ≤ δ * N := by
    refine ⟨max (max 1 (M * (R + K + 1))) (max (N₁ + 2 * R) (4 * E / δ)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    have := (div_le_iff₀ hδ).1 ((le_max_right (N₁ + 2 * R) (4 * E / δ)).trans (le_max_right (max 1 (M * (R + K + 1))) _))
    linarith
  have hi : ∀ i, N₀ i ≤ N₁ := fun i => hN₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨s, hs⟩ := hB R K N hR0 hK1 hN1
  refine ⟨R, K, s, N, hR0, by linarith, by linarith, hKM, hNM, hR ▸ E99Hoop.ListWall.listWall_isWall h, ?_⟩
  have hc := E99Hoop.ListWall.count hτ h (T := R) (K := K) hR.ge (by linarith) s N
  have hcost : stretchCost (E99Hoop.ListWall.bare τ) R K s N ≤ √3 / 4 * N + C * (N / K + R + K + 1) := hs
  have key := E99Hoop.ListWall.windows_sum (W := W) (τ := τ) (N := N) (s := s) hR0 hε0.le h.lo_le (fun i => hN₀ i (N - 2 * R) (by linarith [hi i]) 0 (s + R))
    (fun i => hN₀ i (N + 2 * R) (by linarith [hi i]) 0 (s - R))
  rw [← hR] at hc
  rw [← hQ, ← hQ', ← hG] at key
  rw [← hG]
  unfold stretchCost at hcost ⊢
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ √3 / 2 by positivity)
  have hNK : C * (N / K) ≤ δ / 4 * N := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hεN : ε * Q * N ≤ δ / 4 * N := mul_le_mul_of_nonneg_right hεQ (by linarith)
  have hδN : 0 ≤ δ * N := mul_nonneg hδ.le (by linarith)
  generalize ∑ᶠ p ∈ strip (E99Hoop.ListWall.bare τ) s N (R + K), ramp R K (-p 1) = SB at hcost hc2
  generalize ∑ᶠ p ∈ strip (E99Hoop.ListWall.listWall τ W) s N (R + K), ramp R K (-p 1) = SX at hc2 ⊢
  generalize ∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card = SA at key hc2
  generalize ∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card = SZ at key hc2
  linarith
end
namespace E99Hoop.ListWall
noncomputable section
end
end E99Hoop.ListWall
end

section -- E99Hoop.Wall.Measurable
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem Rep.shift_facts {τ : ℝ} {o : R2d} {X : Set R2d} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (s : ℝ) :
    IsWallBelow (unitLattice τ (o - s • e 0)) {p | p + s • e 0 ∈ X} T := by
  have c1 : ∀ p : R2d, (p + s • e 0) 1 = p 1 := fun p => by simp
  refine ⟨fun p hp q hq hne => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := h.1 _ hp _ hq fun h => hne (add_right_cancel h)
    rwa [dist_add_right] at this
  · rw [← c1]
    exact h.2.1 _ hp
  · rw [Set.mem_ofPred_eq, h.2.2 _ (by rw [c1]; exact hp), mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, sub_sub_eq_add_sub]
theorem eventually_w_lt (hR : RepeatWall) (hb : WallPacking) {τ₀ c : ℝ} (hτ : GoodTilt τ₀) (hc : w τ₀ < c) :
    ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → w τ < c := by
  obtain ⟨c₁, hc₁, hlt⟩ := exists_lt_of_csInf_lt (wallCosts_nonempty τ₀) hc
  obtain ⟨o, X, hX⟩ := hc₁
  set η := (c - c₁) / 5 with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨C, hC⟩ := hR τ₀ hτ
  obtain ⟨S, hS0, hS⟩ := hC η hη0
  set M := max 10 (max (C / η) (S / η)) with hM
  have hM1 : 10 ≤ M := le_max_left _ _
  have hM2 : C / η ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : S / η ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX η hη0 M
  have hP : 1 ≤ T + K + 1 := by linarith
  have hN1 : 1 ≤ N := by nlinarith
  have hw' := Rep.shift_facts hw s
  obtain ⟨r, hr, h⟩ := hS T K N (c₁ + η) (o - s • e 0) {p | p + s • e 0 ∈ X} hT (hM1.trans hMK) hN1 hw'.1 hw'.2.1
    (fun p _ _ _ hp => hw'.2.2 p hp) (by rw [stretchCost_shift]; exact hcost)
  refine ⟨r, hr, fun τ h1 => ?_⟩
  obtain ⟨c', hc', hle⟩ := h τ h1
  have h2 : C / K ≤ η := by
    rw [div_le_iff₀ hK]
    rw [div_le_iff₀ hη0] at hM2
    nlinarith
  have h3 : S * (T + K + 1) / N ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hη0] at hM3
    calc S * (T + K + 1) ≤ M * η * (T + K + 1) := mul_le_mul_of_nonneg_right hM3 (by linarith)
      _ = η * (M * (T + K + 1)) := by ring
      _ ≤ η * N := mul_le_mul_of_nonneg_left hMN hη0.le
  have h4 := w_le_of_mem hb hc'
  linarith
def Rep.flatTilts (a b : ℤ) : Set ℝ := {τ : ℝ | ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) 1 = 0}
theorem Rep.exists_polar (a b : ℤ) (hab : ¬(a = 0 ∧ b = 0)) :
    ∃ R φ : ℝ, 0 < R ∧ ∀ τ : ℝ, (a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3) = R • e (φ + τ) := by
  obtain ⟨v, hv⟩ : ∃ v : R2d, v = (a : ℝ) • e 0 + (b : ℝ) • e (0 + π / 3) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := lat_coord_unique (θ := 0) (a := a) (b := b) (c := 0) (d := 0) (by rw [← hv, h, zero_smul, zero_smul, add_zero])
    exact hab ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨φ, -, hφ⟩ := exists_e_eq h1
  have h3 : v = ‖v‖ • e φ := by rw [← hφ, smul_inv_smul₀ hn.ne']
  refine ⟨‖v‖, φ, hn, fun τ => ?_⟩
  have h2 : rot τ v = (a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3) := by
    rw [hv, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3) τ]
  have h4 : rot τ v = ‖v‖ • e (φ + τ) := (congrArg (rot τ) h3).trans (by rw [rot_smul, rot_e])
  rw [← h2, h4]
theorem Rep.countable_flatTilts (a b : ℤ) (hab : ¬(a = 0 ∧ b = 0)) : (Rep.flatTilts a b).Countable := by
  obtain ⟨R, φ, hR, h⟩ := Rep.exists_polar a b hab
  refine (Set.countable_range fun k : ℤ => (k : ℝ) * π - φ).mono fun τ hτ => ?_
  have h1 : ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) 1 = 0 := hτ
  rw [h, PiLp.smul_apply, smul_eq_mul, e_one_coord, mul_eq_zero] at h1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (h1.resolve_left hR.ne')
  exact ⟨k, by change (k : ℝ) * π - φ = τ; rw [hk]; ring⟩
theorem countable_not_goodTilt : {τ : ℝ | ¬ GoodTilt τ}.Countable := by
  have h1 : (⋃ c : {c : ℤ × ℤ // ¬(c.1 = 0 ∧ c.2 = 0)}, Rep.flatTilts c.1.1 c.1.2).Countable :=
    Set.countable_iUnion fun c => Rep.countable_flatTilts c.1.1 c.1.2 c.2
  refine h1.mono fun τ hτ => ?_
  by_contra hno
  refine hτ fun v hv hv1 => ?_
  obtain ⟨a, b, rfl⟩ := hv
  by_cases hab : a = 0 ∧ b = 0
  · rw [hab.1, hab.2, Int.cast_zero, zero_smul, zero_smul, add_zero]
  · exact absurd (Set.mem_iUnion.2 ⟨⟨(a, b), hab⟩, hv1⟩) hno
theorem measurable_w (hR : RepeatWall) (hb : WallPacking) : Measurable w := by
  refine measurable_of_Iio fun c => ?_
  have h1 : w ⁻¹' Set.Iio c = interior (w ⁻¹' Set.Iio c) ∪ (w ⁻¹' Set.Iio c \ interior (w ⁻¹' Set.Iio c)) :=
    (Set.union_sdiff_cancel interior_subset).symm
  rw [h1]
  refine isOpen_interior.measurableSet.union (Set.Countable.measurableSet (countable_not_goodTilt.mono ?_))
  rintro τ ⟨h2, h3⟩ hg
  obtain ⟨r, hr, h4⟩ := eventually_w_lt hR hb hg h2
  refine h3 (mem_interior.2 ⟨Metric.ball τ r, fun σ hσ => h4 σ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hσ
  exact hσ.le
theorem wallFinite_of (hR : RepeatWall) (hb : WallPacking) : WallFinite := by
  intro τ hτ δ hδ
  obtain ⟨C, hC⟩ := hR τ hτ
  obtain ⟨S, hS0, hS⟩ := hC (δ / 2) (by positivity)
  refine ⟨max 10 (2 * C / δ), S + |w τ| + 8, fun N K T o X hN hK hK0 hT hs hy hl => ?_⟩
  have hK10 : 10 ≤ K := (le_max_left _ _).trans hK0
  have hP : 1 ≤ T + K + 1 := by linarith
  have hw := le_abs_self (w τ)
  rcases le_or_gt 1 N with hN1 | hN1
  · obtain ⟨r, hr, h⟩ := hS T K N (stretchCost X T K 0 N / N) o X hT hK10 hN1 hs hy hl (div_mul_cancel₀ _ hN.ne').ge
    obtain ⟨c', hc', hle⟩ := h τ (by rw [sub_self, abs_zero]; exact hr.le)
    have h1 := w_le_of_mem hb hc'
    have h2 : C / K ≤ δ / 2 := by
      have h3 := (le_max_right 10 (2 * C / δ)).trans hK0
      rw [div_le_iff₀ hδ] at h3
      rw [div_le_iff₀ hK]
      linarith
    have h3 : w τ - δ ≤ (stretchCost X T K 0 N + S * (T + K + 1)) / N := by
      rw [add_div]
      linarith
    rw [le_div_iff₀ hN] at h3
    have h4 : 0 ≤ (|w τ| + 8) * (T + K + 1) := by positivity
    linarith
  · have h1 := Rep.le_stretchCost (s := 0) hs hy hN.le hT hK.le
    have h2 : (w τ - δ) * N ≤ |w τ| * (T + K + 1) := by
      have h3 : w τ * N ≤ |w τ| * N := mul_le_mul_of_nonneg_right hw hN.le
      have h4 : |w τ| * N ≤ |w τ| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [mul_pos hδ hN]
    have h3 : 4 * (N + 1) * (T + K + 1) ≤ 8 * (T + K + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 0 ≤ S * (T + K + 1) := by positivity
    linarith
end
end E99Hoop
end

section -- E99Hoop.Wall.RepeatCore
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Rep
theorem one_le_dist_zero {p q : R2d} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  nlinarith [sq_abs (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (|p 0 - q 0| - 1)]
theorem one_le_dist_one {p q : R2d} (h : 1 ≤ |p 1 - q 1|) : 1 ≤ dist p q := by
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  nlinarith [sq_abs (p 1 - q 1), sq_nonneg (p 0 - q 0), sq_nonneg (|p 1 - q 1| - 1)]
theorem abs_coord_zero_le (v : R2d) : |v 0| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  rw [norm_sq_eq]
  nlinarith [sq_nonneg (v 1)]
theorem abs_coord_one_le (v : R2d) : |v 1| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  rw [norm_sq_eq]
  nlinarith [sq_nonneg (v 0)]
structure Slid (Λ L : Set R2d) (D N P δ ε : ℝ) (t : ℕ → ℝ) (φ : ℕ → R2d → R2d) : Prop where
  iso : ∀ j p q, dist (φ j p) (φ j q) = dist p q
  maps : ∀ j, ∀ p ∈ Λ, φ j p ∈ L
  near : ∀ j, ∀ p : R2d, 0 ≤ p 0 → p 0 ≤ N → -D ≤ p 1 → p 1 ≤ 0 → ‖φ j p - p - !₂[t j, -δ]‖ ≤ ε
  lo : ∀ j : ℕ, j * P + 2 ≤ t j
  hi : ∀ j : ℕ, t j + N ≤ (j + 1) * P - 2
def Keep (T : ℝ) (φ : ℕ → R2d → R2d) (j : ℕ) (x : R2d) : Prop := -T ≤ x 1 ∨ (-(T + 5) ≤ x 1 ∧ -(T + 3) ≤ (φ j x) 1)
def slidU (X : Set R2d) (T N : ℝ) (t : ℕ → ℝ) (φ : ℕ → R2d → R2d) (j : ℕ) : Set R2d :=
  {p | ∃ x ∈ X, 1 ≤ x 0 ∧ x 0 < N - 1 ∧ Keep T φ j x ∧ p = x + !₂[t j, 0]}
def slidY (X L : Set R2d) (T N : ℝ) (t : ℕ → ℝ) (φ : ℕ → R2d → R2d) : Set R2d :=
  {p | (p ∈ L ∧ p 1 < -(T + 3)) ∨ ∃ j, p ∈ slidU X T N t φ j}
section Blocks
variable {X Λ L : Set R2d} {T D N P δ ε : ℝ} {t : ℕ → ℝ} {φ : ℕ → R2d → R2d}
theorem Slid.coords (h : Slid Λ L D N P δ ε t φ) {j : ℕ} {p : R2d} (h0 : 0 ≤ p 0) (h1 : p 0 ≤ N) (h2 : -D ≤ p 1) (h3 : p 1 ≤ 0) :
    |φ j p 0 - p 0 - t j| ≤ ε ∧ |φ j p 1 - p 1 + δ| ≤ ε := by
  have h4 := h.near j p h0 h1 h2 h3
  have h5 := (abs_coord_zero_le _).trans h4
  have h6 := (abs_coord_one_le _).trans h4
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add] at h5 h6
  exact ⟨h5, h6⟩
theorem Slid.far (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) {j : ℕ} {x q : R2d} (hx : x ∈ X) (h1 : 0 ≤ x 0) (h2 : x 0 ≤ N) (hk : Keep T φ j x)
    (hq : q ∈ L) (hq1 : q 1 < -(T + 3)) : 1 ≤ dist (x + !₂[t j, 0]) q := by
  by_cases hT : -T ≤ x 1
  · refine one_le_dist_one ?_
    have h3 : (x + !₂[t j, 0]) 1 = x 1 := by simp
    rw [h3]
    exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨k1, k2⟩ := hk.resolve_left hT
    have hxL := h.maps j x ((hX.2.2 x (not_le.1 hT)).1 hx)
    have hnear := h.near j x h1 h2 (by linarith) (hX.2.1 x hx)
    set d := φ j x - q with hd
    have hd1 : 0 < d 1 := by
      rw [hd, PiLp.sub_apply]
      linarith
    have hne : φ j x ≠ q := by
      intro h3
      rw [hd, h3, sub_self] at hd1
      simp at hd1
    have hd2 : 1 ≤ ‖d‖ := by
      rw [hd, ← dist_eq_norm]
      exact hL _ hxL _ hq hne
    have h4 : 1 + ε ≤ ‖d + !₂[0, δ]‖ := by
      refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 (hδε.trans ?_)
      have h5 : ‖d + !₂[0, δ]‖ ^ 2 = ‖d‖ ^ 2 + 2 * δ * d 1 + δ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h5]
      have h6 : 0 ≤ δ * d 1 := mul_nonneg hδ hd1.le
      nlinarith
    have h7 : x + !₂[t j, 0] - q = (d + !₂[0, δ]) - (φ j x - x - !₂[t j, -δ]) := by
      rw [hd]
      apply ext2
      · simp
        ring
      · simp
    rw [dist_eq_norm, h7]
    have h8 := norm_sub_norm_le (d + !₂[0, δ]) (φ j x - x - !₂[t j, -δ])
    linarith
theorem Slid.block_le (h : Slid Λ L D N P δ ε t φ) (hP : 0 ≤ P) {j k : ℕ} (hjk : j < k) : t j + N + 4 ≤ t k := by
  have h1 := h.hi j
  have h2 := h.lo k
  have h3 : ((j : ℝ) + 1) * P ≤ k * P := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hP
  linarith
theorem Slid.isWall (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 ≤ P) : IsWallBelow L (slidY X L T N t φ) (T + 5) := by
  have UU : ∀ j k : ℕ, j < k → ∀ x y : R2d, x 0 < N - 1 → 1 ≤ y 0 → 1 ≤ dist (x + !₂[t j, 0]) (y + !₂[t k, 0]) := by
    intro j k hjk x y hx hy
    have h1 := h.block_le hP hjk
    refine one_le_dist_zero ?_
    have e1 : (x + !₂[t j, 0]) 0 = x 0 + t j := by simp
    have e2 : (y + !₂[t k, 0]) 0 = y 0 + t k := by simp
    rw [e1, e2, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨?_, ?_, ?_⟩
  · rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩) q (⟨hq, hq1⟩ | ⟨k, y, hy, y1, y2, yk, rfl⟩) hne
    · exact hL p hp q hq hne
    · rw [dist_comm]
      exact h.far hX hL hD hδ hε hδε hy (by linarith) (by linarith) yk hp hp1
    · exact h.far hX hL hD hδ hε hδε hx (by linarith) (by linarith) xk hq hq1
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact UU j k hjk x y x2 y1
      · rw [dist_add_right]
        exact hX.1 x hx y hy fun h => hne (by rw [h])
      · rw [dist_comm]
        exact UU k j hjk y x y2 x1
  · rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩)
    · linarith
    · simpa using hX.2.1 x hx
  · intro p hp
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩)
      · exact h1
      · have h3 : (x + !₂[t j, 0]) 1 = x 1 := by simp
        rw [h3] at hp
        rcases xk with h4 | ⟨h4, -⟩ <;> linarith
    · exact fun h1 => Or.inl ⟨h1, by linarith⟩
theorem Slid.isWall_row (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 ≤ P) (ht : ∀ j, ∃ m : ℤ, t j = m)
    (hrow : ∀ x ∈ X, 1 ≤ x 0 → x 0 < N - 1 → -(T + 5) ≤ x 1 → ∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → x ≠ !₂[(m : ℝ), 0] → 1 ≤ dist x !₂[(m : ℝ), 0]) :
    IsWallBelow L (slidY X L T N t φ ∪ {p | ∃ m : ℤ, p = !₂[(m : ℝ), 0]}) (T + 5) := by
  have hY := h.isWall hX hL hD hδ hε hδε hT hP
  have key : ∀ p ∈ slidY X L T N t φ, ∀ m : ℤ, p ≠ !₂[(m : ℝ), 0] → 1 ≤ dist p !₂[(m : ℝ), 0] := by
    rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩) m hne
    · refine one_le_dist_one ?_
      rw [show (!₂[(m : ℝ), 0] : R2d) 1 = 0 by simp, sub_zero, abs_of_neg (by linarith)]
      linarith
    · obtain ⟨n, hn⟩ := ht j
      have e1 : (!₂[(m : ℝ), 0] : R2d) = !₂[((m - n : ℤ) : ℝ), 0] + !₂[t j, 0] := by
        apply ext2 <;> simp [hn]
      rw [e1] at hne ⊢
      rw [dist_add_right]
      have hne' : x ≠ !₂[((m - n : ℤ) : ℝ), 0] := fun h => hne (by rw [← h])
      by_cases h1 : 0 ≤ ((m - n : ℤ) : ℝ) ∧ ((m - n : ℤ) : ℝ) < N
      · exact hrow x hx x1 x2 (by rcases xk with h4 | ⟨h4, -⟩ <;> linarith) (m - n) h1.1 h1.2 hne'
      · refine one_le_dist_zero ?_
        rw [show (!₂[((m - n : ℤ) : ℝ), 0] : R2d) 0 = ((m - n : ℤ) : ℝ) by simp]
        rcases not_and_or.1 h1 with h2 | h2
        · exact le_trans (by linarith) (le_abs_self _)
        · rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | ⟨m, rfl⟩) q (hq | ⟨n, rfl⟩) hne
    · exact hY.1 p hp q hq hne
    · exact key p hp n hne
    · rw [dist_comm]
      exact key q hq m hne.symm
    · refine one_le_dist_zero ?_
      have hmn : m ≠ n := fun h => hne (by rw [h])
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.2 hmn)
      have h2 : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast h1
      simpa using h2
  · rintro p (hp | ⟨m, rfl⟩)
    · exact hY.2.1 p hp
    · simp
  · intro p hp
    rw [← hY.2.2 p hp]
    refine ⟨?_, Or.inl⟩
    rintro (h1 | ⟨m, rfl⟩)
    · exact h1
    · simp at hp
      linarith
open Classical in
def move (T : ℝ) (t : ℕ → ℝ) (φ : ℕ → R2d → R2d) (j : ℕ) (x : R2d) : R2d := if Keep T φ j x then x + !₂[t j, 0] else φ j x
theorem Slid.not_keep (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    {j : ℕ} {x : R2d} (hx : x ∈ X) (h1 : 0 ≤ x 0) (h2 : x 0 ≤ N) (h3 : -D ≤ x 1) (hk : ¬Keep T φ j x) : x 1 < -T ∧ φ j x 1 < -(T + 3) := by
  obtain ⟨-, c1⟩ := h.coords (j := j) (p := x) h1 h2 h3 (hX.2.1 x hx)
  rw [abs_le] at c1
  constructor
  · by_contra h4
    exact hk (Or.inl (not_lt.1 h4))
  · by_contra h4
    exact hk (Or.inr ⟨by linarith, not_lt.1 h4⟩)
theorem Slid.move_facts (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {K : ℝ} (hK : 0 < K)
    {j : ℕ} {x : R2d} (hx : x ∈ X) (h1 : 1 ≤ x 0) (h2 : x 0 < N - 1) (h3 : -D ≤ x 1) :
    move T t φ j x ∈ slidY X L T N t φ ∧ (j * P ≤ move T t φ j x 0 ∧ move T t φ j x 0 < (j + 1) * P) ∧
      ramp (T + 5) K (-x 1) - (if x 1 < -T then (δ + ε) / K else 0) ≤ ramp (T + 5) K (-move T t φ j x 1) := by
  obtain ⟨c0, c1⟩ := h.coords (j := j) (p := x) (by linarith) (by linarith) h3 (hX.2.1 x hx)
  rw [abs_le] at c0 c1
  have hlo := h.lo j
  have hhi := h.hi j
  have hs : 0 ≤ (δ + ε) / K := by positivity
  by_cases hk : Keep T φ j x
  · rw [move, if_pos hk]
    have e0 : (x + !₂[t j, 0]) 0 = x 0 + t j := by simp
    have e1 : (x + !₂[t j, 0]) 1 = x 1 := by simp
    rw [e0, e1]
    refine ⟨Or.inr ⟨j, x, hx, h1, h2, hk, rfl⟩, ⟨by linarith, by linarith⟩, ?_⟩
    split_ifs <;> linarith
  · obtain ⟨hT, hd⟩ := h.not_keep hX hε1 hδ hx (by linarith) (by linarith) h3 hk
    rw [move, if_neg hk]
    refine ⟨Or.inl ⟨h.maps j x ((hX.2.2 x hT).1 hx), hd⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [if_pos hT]
    exact ramp_ge_sub hK (by linarith) (by linarith)
theorem Slid.move_inj (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) {j : ℕ} {x y : R2d} (hx : x ∈ X) (hy : y ∈ X) (x1 : 0 ≤ x 0) (x2 : x 0 ≤ N) (x3 : -D ≤ x 1)
    (y1 : 0 ≤ y 0) (y2 : y 0 ≤ N) (y3 : -D ≤ y 1) (hxy : move T t φ j x = move T t φ j y) : x = y := by
  have mixed : ∀ x y : R2d, x ∈ X → y ∈ X → 0 ≤ x 0 → x 0 ≤ N → 0 ≤ y 0 → y 0 ≤ N → -D ≤ y 1 → Keep T φ j x → ¬Keep T φ j y →
      x + !₂[t j, 0] ≠ φ j y := by
    intro x y hx hy x1 x2 y1 y2 y3 xk yk heq
    obtain ⟨hT, hd⟩ := h.not_keep hX hε1 hδ hy y1 y2 y3 yk
    have h5 := h.far hX hL hD hδ hε hδε hx x1 x2 xk (h.maps j y ((hX.2.2 y hT).1 hy)) hd
    rw [heq, dist_self] at h5
    linarith
  by_cases xk : Keep T φ j x <;> by_cases yk : Keep T φ j y
  · rw [move, move, if_pos xk, if_pos yk] at hxy
    exact add_right_cancel hxy
  · rw [move, move, if_pos xk, if_neg yk] at hxy
    exact absurd hxy (mixed x y hx hy x1 x2 y1 y2 y3 xk yk)
  · rw [move, move, if_neg xk, if_pos yk] at hxy
    exact absurd hxy.symm (mixed y x hy hx y1 y2 x1 x2 x3 yk xk)
  · rw [move, move, if_neg xk, if_neg yk] at hxy
    have h1 := h.iso j x y
    rw [hxy, dist_self] at h1
    exact dist_eq_zero.1 h1.symm
theorem Slid.blocks_le (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 < P) (hN : 0 ≤ N) {K : ℝ} (hK : 0 < K) (hD : T + 5 + K ≤ D) (M : ℕ) :
    M * (rampSum X (T + 5) K 1 (N - 2) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K)) ≤ rampSum (slidY X L T N t φ) (T + 5) K 0 (M * P) := by
  classical
  have hD5 : T + 5 ≤ D := by linarith
  have hs : 0 ≤ (δ + ε) / K := by positivity
  have hY := h.isWall hX hL hD5 hδ hε hδε hT hP.le
  rw [rampSum_eq hX.1 hX.2.1, rampSum_eq hY.1 hY.2.1]
  set F := pts X 1 (N - 2) (T + 5 + K) with hF
  have memF : ∀ x ∈ F, x ∈ X ∧ 1 ≤ x 0 ∧ x 0 < N - 1 ∧ -D ≤ x 1 ∧ -(T + 5 + K) ≤ x 1 := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hX.1 hX.2.1).1 hx
    exact ⟨h1, h2, by linarith, by linarith, h4⟩
  have loss : ∑ x ∈ F, (if x 1 < -T then (δ + ε) / K else 0) ≤ 4 * (N + 1) * (K + 6) * ((δ + ε) / K) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs
    have h1 := card_le (F := F.filter fun x => x 1 < -T) (a := 0) (b := -(T + 5 + K)) (A := N) (B := K + 5)
      (hX.1.mono fun p hp => (memF p (Finset.mem_filter.1 hp).1).1) hN (by linarith) (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        obtain ⟨-, h4, h5, -, h6⟩ := memF p h1
        exact ⟨by linarith, by linarith, h6, by linarith⟩)
    linarith
  have one : ∀ j : ℕ, ∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K) ≤ ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := by
    intro j
    have h1 : ∑ x ∈ F, (ramp (T + 5) K (-x 1) - (if x 1 < -T then (δ + ε) / K else 0)) ≤ ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨h1, h2, h3, h4, -⟩ := memF x hx
      exact (h.move_facts (L := L) hX hδ hε hε1 hK h1 h2 h3 h4).2.2
    rw [Finset.sum_sub_distrib] at h1
    linarith
  set f : ℕ × R2d → R2d := fun c => move T t φ c.1 c.2 with hf
  have hinj : Set.InjOn f (Finset.range M ×ˢ F : Finset (ℕ × R2d)) := by
    rintro ⟨j, x⟩ hc ⟨k, y⟩ hc' hxy
    obtain ⟨-, hx⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc)
    obtain ⟨-, hy⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc')
    obtain ⟨x0, x1, x2, x3, -⟩ := memF x hx
    obtain ⟨y0, y1, y2, y3, -⟩ := memF y hy
    have hxy' : move T t φ j x = move T t φ k y := hxy
    obtain ⟨a1, a2⟩ := (h.move_facts (L := L) (j := j) hX hδ hε hε1 hK x0 x1 x2 x3).2.1
    obtain ⟨b1, b2⟩ := (h.move_facts (L := L) (j := k) hX hδ hε hε1 hK y0 y1 y2 y3).2.1
    rw [hxy'] at a1 a2
    have h1 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (a1.trans_lt b2) hP.le
    have h2 : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_right (b1.trans_lt a2) hP.le
    have h1' : j < k + 1 := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    have hjk : j = k := by omega
    subst hjk
    rw [h.move_inj hX hL hD5 hδ hε hε1 hδε x0 y0 (by linarith) (by linarith) x3 (by linarith) (by linarith) y3 hxy']
  calc (M : ℝ) * (∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K))
      = ∑ _j ∈ Finset.range M, (∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range M, ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := Finset.sum_le_sum fun j _ => one j
    _ = ∑ c ∈ Finset.range M ×ˢ F, ramp (T + 5) K (-f c 1) := by rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.range M ×ˢ F).image f, ramp (T + 5) K (-p 1) :=
        (Finset.sum_image (f := fun p : R2d => ramp (T + 5) K (-p 1)) hinj).symm
    _ = ∑ p ∈ (Finset.range M ×ˢ F).image f with ramp (T + 5) K (-p 1) ≠ 0, ramp (T + 5) K (-p 1) := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ p ∈ pts (slidY X L T N t φ) 0 (M * P) (T + 5 + K), ramp (T + 5) K (-p 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨⟨j, x⟩, hc, rfl⟩ := Finset.mem_image.1 hp1
        obtain ⟨hj, hx⟩ := Finset.mem_product.1 hc
        obtain ⟨x0, x1, x2, x3, -⟩ := memF x hx
        obtain ⟨g1, ⟨g2, g3⟩, -⟩ := h.move_facts (L := L) (j := j) hX hδ hε hε1 hK x0 x1 x2 x3
        refine (mem_pts hY.1 hY.2.1).2 ⟨g1, le_trans (by positivity) g2, ?_, ?_⟩
        · rw [zero_add]
          have hj' : j + 1 ≤ M := Finset.mem_range.1 hj
          have hj2 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj'
          exact g3.trans_le (mul_le_mul_of_nonneg_right hj2 hP.le)
        · by_contra h1
          exact hp2 (ramp_eq_zero hK (by linarith))
end Blocks
end Rep
end
end E99Hoop
end

section -- E99Hoop.Wall.Equi
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
namespace E99Hoop
noncomputable section
namespace Equi
open Slides
def box (a b c d : ℝ) : Set R2d := {z | (a ≤ z 0 ∧ z 0 < b) ∧ (c ≤ z 1 ∧ z 1 < d)}
theorem box_eq (a b c d : ℝ) : box a b c d = (fun p : R2d => (p 0, p 1)) ⁻¹' (Set.Ico a b ×ˢ Set.Ico c d) := rfl
theorem measurableSet_box (a b c d : ℝ) : MeasurableSet (box a b c d) := by
  rw [box_eq]
  exact Erdos99Lean.measurePreserving_coord.measurable (measurableSet_Ico.prod measurableSet_Ico)
theorem volume_box (a b c d : ℝ) : volume (box a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [box_eq, Erdos99Lean.measurePreserving_coord.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
def para (τ : ℝ) (p : R2d) : Set R2d := (fun z => -p + z) ⁻¹' (Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' box 0 1 0 1)
theorem fan_inj (τ : ℝ) : Function.Injective (Erdos99Lean.fanLin (e τ) (e (τ + π / 3))) := by
  intro v w h
  rw [Erdos99Lean.fanLin_apply, Erdos99Lean.fanLin_apply] at h
  obtain ⟨h0, h1⟩ := lat_coord_unique h
  exact ext2 h0 h1
theorem measurableSet_para (τ : ℝ) (p : R2d) : MeasurableSet (para τ p) := by
  have h : MeasurableSet (Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' box 0 1 0 1) :=
    (measurableSet_box 0 1 0 1).image_of_continuousOn_injOn
      (LinearMap.continuous_of_finiteDimensional _).continuousOn (fan_inj τ).injOn
  exact (measurable_const_add (-p)) h
theorem volume_para (τ : ℝ) (p : R2d) : volume (para τ p) = ENNReal.ofReal (√3 / 2) := by
  have h1 := cross_basis τ
  unfold cross at h1
  rw [para, measure_preimage_add, Measure.addHaar_image_linearMap, volume_box, Erdos99Lean.det_fanLin, h1, abs_of_nonneg (by positivity)]
  norm_num
theorem mem_para {τ : ℝ} {p z : R2d} (hz : z ∈ para τ p) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ z = p + (α • e τ + β • e (τ + π / 3)) := by
  obtain ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, hw⟩ := hz
  refine ⟨w 0, w 1, h1, h2, h3, h4, ?_⟩
  rw [Erdos99Lean.fanLin_apply] at hw
  change _ = -p + z at hw
  rw [hw, add_neg_cancel_left]
theorem norm_of_mem_para {τ : ℝ} {p z : R2d} (hz : z ∈ para τ p) : ‖z - p‖ ≤ 2 := by
  obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := mem_para hz
  rw [add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
  linarith
theorem disjoint_para {τ : ℝ} {o p q : R2d} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) (hne : p ≠ q) :
    Disjoint (para τ p) (para τ q) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨α, β, h1, h2, h3, h4, e1⟩ := mem_para hz
  obtain ⟨α', β', h1', h2', h3', h4', e2⟩ := mem_para hz'
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨a', b', rfl⟩ := hq
  have h : ((a : ℝ) + α) • e τ + ((b : ℝ) + β) • e (τ + π / 3) = ((a' : ℝ) + α') • e τ + ((b' : ℝ) + β') • e (τ + π / 3) := by
    have h5 := e1.symm.trans e2
    rw [add_assoc o, add_assoc o] at h5
    have h6 := add_left_cancel h5
    rw [add_smul, add_smul, add_smul, add_smul, add_add_add_comm, h6, add_add_add_comm]
  obtain ⟨ha, hb⟩ := lat_coord_unique h
  have key : ∀ (m n : ℤ) (x y : ℝ), 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → (m : ℝ) + x = n + y → m = n := by
    intro m n x y hx hx' hy hy' hxy
    have k1 : (m : ℝ) < n + 1 := by linarith
    have k2 : (n : ℝ) < m + 1 := by linarith
    have k3 : m < n + 1 := by exact_mod_cast k1
    have k4 : n < m + 1 := by exact_mod_cast k2
    omega
  exact hne (by rw [key a a' α α' h1 h2 h1' h2' ha, key b b' β β' h3 h4 h3' h4' hb])
theorem depthSites_finite (τ : ℝ) (o : R2d) (s N lo hi : ℝ) : (depthSites τ o s N lo hi).Finite := by
  have hb : Bornology.IsBounded {p : R2d | (s ≤ p 0 ∧ p 0 < s + N) ∧ lo < -p 1 ∧ -p 1 ≤ hi} := by
    refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := (|s| + |N|) + (|lo| + |hi|))).subset ?_
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h5 : |p 0| ≤ |s| + |N| := abs_le.2 ⟨by linarith [neg_abs_le s, abs_nonneg N], by linarith [le_abs_self s, le_abs_self N]⟩
    have h6 : |p 1| ≤ |lo| + |hi| :=
      abs_le.2 ⟨by linarith [le_abs_self hi, abs_nonneg lo], by linarith [neg_abs_le lo, abs_nonneg hi]⟩
    have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
    linarith [h8.2]
  refine ((sep_unitLattice τ o).finite_inter hb).subset ?_
  rintro p ⟨⟨hp, h1⟩, h2⟩
  exact ⟨hp, h1, h2⟩
def cnt (τ : ℝ) (o : R2d) (s N lo hi : ℝ) : ℝ := ((depthSites τ o s N lo hi).ncard : ℝ)
theorem cnt_nonneg (τ : ℝ) (o : R2d) (s N lo hi : ℝ) : 0 ≤ cnt τ o s N lo hi := Nat.cast_nonneg _
theorem cnt_mono {τ : ℝ} {o : R2d} {s N lo hi hi' : ℝ} (h : hi ≤ hi') : cnt τ o s N lo hi ≤ cnt τ o s N lo hi' := by
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (depthSites_finite _ _ _ _ _ _))
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3.trans h⟩
theorem cnt_add_depth {τ : ℝ} {o : R2d} {s N lo mid hi : ℝ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    cnt τ o s N lo hi = cnt τ o s N lo mid + cnt τ o s N mid hi := by
  have h : depthSites τ o s N lo hi = depthSites τ o s N lo mid ∪ depthSites τ o s N mid hi := by
    ext p
    constructor
    · rintro ⟨h3, h4, h5⟩
      rcases le_or_gt (-p 1) mid with h | h
      · exact Or.inl ⟨h3, h4, h⟩
      · exact Or.inr ⟨h3, h, h5⟩
    · rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
      · exact ⟨h3, h4, h5.trans h2⟩
      · exact ⟨h3, h1.trans_lt h4, h5⟩
  have hd : Disjoint (depthSites τ o s N lo mid) (depthSites τ o s N mid hi) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h5⟩ ⟨-, h4, -⟩
    linarith
  rw [cnt, h, Set.ncard_union_eq hd (depthSites_finite _ _ _ _ _ _) (depthSites_finite _ _ _ _ _ _), Nat.cast_add]
  rfl
theorem cnt_add_length {τ : ℝ} {o : R2d} {s N N' lo hi : ℝ} (h1 : 0 ≤ N) (h2 : 0 ≤ N') :
    cnt τ o s (N + N') lo hi = cnt τ o s N lo hi + cnt τ o (s + N) N' lo hi := by
  have h : depthSites τ o s (N + N') lo hi = depthSites τ o s N lo hi ∪ depthSites τ o (s + N) N' lo hi := by
    ext p
    constructor
    · rintro ⟨⟨h0, h3, h4⟩, h5⟩
      rcases lt_or_ge (p 0) (s + N) with h | h
      · exact Or.inl ⟨⟨h0, h3, h⟩, h5⟩
      · exact Or.inr ⟨⟨h0, h, by linarith⟩, h5⟩
    · rintro (⟨⟨h0, h3, h4⟩, h5⟩ | ⟨⟨h0, h3, h4⟩, h5⟩)
      · exact ⟨⟨h0, h3, by linarith⟩, h5⟩
      · exact ⟨⟨h0, by linarith, by linarith⟩, h5⟩
  have hd : Disjoint (depthSites τ o s N lo hi) (depthSites τ o (s + N) N' lo hi) := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, -, h4⟩, -⟩ ⟨⟨-, h3, -⟩, -⟩
    linarith
  rw [cnt, h, Set.ncard_union_eq hd (depthSites_finite _ _ _ _ _ _) (depthSites_finite _ _ _ _ _ _), Nat.cast_add]
  rfl
theorem cnt_shift {τ : ℝ} {o l : R2d} (hl : l ∈ latVec τ) (s N lo hi : ℝ) :
    cnt τ o (s + l 0) N (lo - l 1) (hi - l 1) = cnt τ o s N lo hi := by
  have h : depthSites τ o (s + l 0) N (lo - l 1) (hi - l 1) = (fun p => p + l) '' depthSites τ o s N lo hi := by
    ext q
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
      refine ⟨q - l, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, sub_add_cancel _ _⟩
      · rw [sub_eq_add_neg]
        exact add_mem_unitLattice h0 (neg_mem hl)
      all_goals
        rw [PiLp.sub_apply]
        linarith
    · rintro ⟨p, ⟨⟨h0, h1, h2⟩, h3, h4⟩, rfl⟩
      refine ⟨⟨add_mem_unitLattice h0 hl, ?_, ?_⟩, ?_, ?_⟩
      all_goals
        change _ at *
        simp only [PiLp.add_apply]
        linarith
  rw [cnt, h, Set.ncard_image_of_injective _ (add_left_injective l)]
  rfl
end Equi
open Slides Equi
theorem rect_count (τ : ℝ) (o : R2d) (s : ℝ) {N lo hi : ℝ} (hN : 0 ≤ N) (hlo : lo ≤ hi) :
    |√3 / 2 * ((depthSites τ o s N lo hi).ncard : ℝ) - (hi - lo) * N| ≤ 4 * (N + (hi - lo)) + 16 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have hfin := depthSites_finite τ o s N lo hi
  set F := hfin.toFinset with hF
  have hcard : (depthSites τ o s N lo hi).ncard = F.card := Set.ncard_eq_toFinset_card _ hfin
  have hmem : ∀ p, p ∈ F ↔ p ∈ depthSites τ o s N lo hi := fun p => Set.Finite.mem_toFinset hfin
  rw [hcard]
  have hc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have sum_eq : ∑ _p ∈ F, ENNReal.ofReal (√3 / 2) = ENNReal.ofReal (√3 / 2 * F.card) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (√3 / 2), ENNReal.ofReal_mul hc0, ENNReal.ofReal_natCast]
  have up : √3 / 2 * F.card ≤ (N + 4) * (hi - lo + 4) := by
    have hsub : ⋃ p ∈ F, para τ p ⊆ box (s - 2) (s + N + 2) (-hi - 2) (-lo + 2) := by
      refine Set.iUnion₂_subset fun p hp z hz => ?_
      obtain ⟨⟨-, h1, h2⟩, h4, h5⟩ := (hmem p).1 hp
      have d := norm_of_mem_para hz
      have d0 := abs_le.1 ((abs_coord_le (z - p) 0).trans d)
      have d1 := abs_le.1 ((abs_coord_le (z - p) 1).trans d)
      rw [PiLp.sub_apply] at d0 d1
      exact ⟨⟨by linarith [d0.1], by linarith [d0.2]⟩, by linarith [d1.1], by linarith [d1.2]⟩
    have h := measure_mono (μ := volume) hsub
    rw [measure_biUnion_finset (fun p hp q hq hne => disjoint_para ((hmem p).1 hp).1.1 ((hmem q).1 hq).1.1 hne)
      (fun p _ => measurableSet_para τ p), Finset.sum_congr rfl fun p _ => volume_para τ p, sum_eq, volume_box,
      ← ENNReal.ofReal_mul (by linarith)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by linarith))).1 h
    linarith
  have low : 4 ≤ N → 4 ≤ hi - lo → (N - 4) * (hi - lo - 4) ≤ √3 / 2 * F.card := by
    intro hN4 hH4
    have hsub : box (s + 2) (s + N - 2) (-hi + 2) (-lo - 2) ⊆ ⋃ p ∈ F, cell τ p := by
      rintro z ⟨⟨h1, h2⟩, h4, h5⟩
      obtain ⟨p, hp, hz⟩ := exists_cell τ o z
      have d := dist_of_mem_cell hz
      rw [dist_eq_norm] at d
      have d0 := abs_le.1 ((abs_coord_le (z - p) 0).trans d)
      have d1 := abs_le.1 ((abs_coord_le (z - p) 1).trans d)
      rw [PiLp.sub_apply] at d0 d1
      refine Set.mem_iUnion₂.2 ⟨p, (hmem p).2 ⟨⟨hp, ?_, ?_⟩, ?_, ?_⟩, hz⟩
      · linarith [d0.2]
      · linarith [d0.1]
      · linarith [d1.1]
      · linarith [d1.2]
    have h := (measure_mono (μ := volume) hsub).trans
      ((measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun p _ => volume_cell τ p))
    rw [sum_eq, volume_box, ← ENNReal.ofReal_mul (by linarith)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 hc0)).1 h
    linarith
  have hpos : 0 ≤ √3 / 2 * (F.card : ℝ) := mul_nonneg h3 hc0
  have hH : 0 ≤ hi - lo := by linarith
  refine abs_le.2 ⟨?_, by linarith⟩
  rcases lt_or_ge N 4 with h | h
  · nlinarith
  rcases lt_or_ge (hi - lo) 4 with h' | h'
  · nlinarith
  · linarith [low h h']
namespace Equi
theorem cnt_move (τ : ℝ) (o : R2d) {s s' N lo hi R : ℝ} (hN : 0 ≤ N) (hlo : lo ≤ hi) (hs : |s' - s| ≤ R) :
    |√3 / 2 * cnt τ o s' N lo hi - √3 / 2 * cnt τ o s N lo hi| ≤ (hi - lo) * R + 4 * (R + (hi - lo)) + 16 := by
  have key : ∀ a b : ℝ, a ≤ b → b - a ≤ R →
      |√3 / 2 * cnt τ o b N lo hi - √3 / 2 * cnt τ o a N lo hi| ≤ (hi - lo) * R + 4 * (R + (hi - lo)) + 16 := by
    intro a b hab hR
    have h0 : 0 ≤ b - a := by linarith
    have h1 := cnt_add_length (τ := τ) (o := o) (s := a) (lo := lo) (hi := hi) hN h0
    have h2 := cnt_add_length (τ := τ) (o := o) (s := a) (lo := lo) (hi := hi) h0 hN
    rw [add_comm (b - a) N, h1, show a + (b - a) = b by ring] at h2
    have b1 := (abs_le.1 (rect_count τ o a h0 hlo)).2
    have b2 := (abs_le.1 (rect_count τ o (a + N) h0 hlo)).2
    change √3 / 2 * cnt τ o a (b - a) lo hi - _ ≤ _ at b1
    change √3 / 2 * cnt τ o (a + N) (b - a) lo hi - _ ≤ _ at b2
    have h3 : 0 ≤ √3 / 2 := by positivity
    have c1 := mul_nonneg h3 (cnt_nonneg τ o a (b - a) lo hi)
    have c2 := mul_nonneg h3 (cnt_nonneg τ o (a + N) (b - a) lo hi)
    have hH : 0 ≤ hi - lo := by linarith
    have c3 : (hi - lo) * (b - a) ≤ (hi - lo) * R := mul_le_mul_of_nonneg_left hR hH
    have h4 : √3 / 2 * cnt τ o b N lo hi - √3 / 2 * cnt τ o a N lo hi =
        √3 / 2 * cnt τ o (a + N) (b - a) lo hi - √3 / 2 * cnt τ o a (b - a) lo hi := by
      linear_combination (-(√3 / 2)) * h2
    rw [h4]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total s s' with h | h
  · exact key s s' h (by rwa [abs_of_nonneg (by linarith)] at hs)
  · rw [abs_sub_comm]
    exact key s' s h (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hs; exact hs)
theorem cnt_strips (τ : ℝ) (o : R2d) (s N a : ℝ) {η : ℝ} (hη : 0 ≤ η) (M : ℕ) :
    cnt τ o s N a (a + M * η) = ∑ j ∈ Finset.range M, cnt τ o s N (a + j * η) (a + j * η + η) := by
  induction M with
  | zero =>
    have h : depthSites τ o s N a (a + (0 : ℕ) * η) = ∅ := by
      ext p
      simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    rw [cnt, h]
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, show a + ((M + 1 : ℕ) : ℝ) * η = a + M * η + η by push_cast; ring]
    exact cnt_add_depth (le_add_of_nonneg_right (by positivity)) (by linarith)
theorem strips_bound {τ : ℝ} {o : R2d} {s N a η c b : ℝ} (hη : 0 ≤ η) (M : ℕ)
    (h : ∀ j < M, |√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c| ≤ b) :
    |√3 / 2 * cnt τ o s N a (a + M * η) - M * c| ≤ M * b := by
  have h1 : √3 / 2 * cnt τ o s N a (a + M * η) - M * c =
      ∑ j ∈ Finset.range M, (√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c) := by
    rw [cnt_strips τ o s N a hη, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem strip_equidist {τ : ℝ} {l : R2d} (hl : l ∈ latVec τ) (h0 : 0 < l 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ (o : R2d) (s a : ℝ), |√3 / 2 * cnt τ o s N a (a + l 1) - l 1 * N| ≤ ε * N := by
  set η := l 1 with hη
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMε : 8 < M * ε := (div_lt_iff₀ hε).1 hM
  set R : ℝ := M * |l 0| with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := η * R + 4 * (R + η) + 16 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(M * B + 4 * (M * η) + 16) / 4, by positivity, fun N hN o s a => ?_⟩
  have hN1 : M * B + 4 * (M * η) + 16 ≤ 4 * N := by
    have := (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).1 hN
    linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  set c := √3 / 2 * cnt τ o s N a (a + η) with hc
  have h1 : ∀ j < M, |√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c| ≤ B := by
    intro j hj
    have h2 := cnt_shift (o := o) (nsmul_mem hl j) s N (a + j * η) (a + j * η + η)
    have e0 : ∀ i, (j • l) i = j * l i := fun i => by
      rw [← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply, smul_eq_mul]
    rw [e0, e0, ← hη, add_sub_cancel_right, show a + j * η + η - j * η = a + η by ring] at h2
    rw [← h2]
    have h3 := cnt_move τ o (s := s) (s' := s + j * l 0) (N := N) (lo := a) (hi := a + η) (R := R) hN0 (by linarith) (by
      rw [add_sub_cancel_left, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) (abs_nonneg _))
    rwa [add_sub_cancel_left] at h3
  have h4 := abs_le.1 (strips_bound (a := a) h0.le M h1)
  have hMη : a ≤ a + M * η := le_add_of_nonneg_right (by positivity)
  have h5 := abs_le.1 (rect_count τ o s hN0 hMη)
  change _ ≤ √3 / 2 * cnt τ o s N a (a + M * η) - _ ∧ √3 / 2 * cnt τ o s N a (a + M * η) - _ ≤ _ at h5
  rw [add_sub_cancel_left] at h5
  have h6 : M * |c - η * N| ≤ M * (ε * N) := by
    rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]
    have h7 : 8 * N ≤ M * ε * N := mul_le_mul_of_nonneg_right hMε.le hN0
    refine abs_le.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2], by linarith [h4.1, h4.2, h5.1, h5.2]⟩
  exact le_of_mul_le_mul_left h6 hM0
end Equi
theorem equidist : Equidist := by
  intro τ hτ lo hi hlo ε hε
  obtain ⟨l, hl, h0, h1⟩ := exists_latVec_height_small hτ (half_pos hε)
  set η := l 1 with hη
  set k : ℕ := ⌊(hi - lo) / η⌋₊ with hk
  have k1 : k * η ≤ hi - lo := (le_div_iff₀ h0).1 (Nat.floor_le (div_nonneg (by linarith) h0.le))
  have k2 : hi - lo < (k + 1) * η := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  obtain ⟨N₀, hN₀, h2⟩ := strip_equidist hl h0 (show 0 < ε / (2 * (k + 1)) by positivity)
  refine ⟨N₀, fun N hN o s => ?_⟩
  have hNn : 0 ≤ N := hN₀.trans hN
  have key : ∀ m : ℕ, |√3 / 2 * cnt τ o s N lo (lo + m * η) - m * (η * N)| ≤ m * (ε / (2 * (k + 1)) * N) := fun m =>
    strips_bound h0.le m fun j _ => h2 N hN o s _
  have hε' : ((k : ℝ) + 1) * (ε / (2 * (k + 1)) * N) = ε / 2 * N := by field_simp
  have hε0 : 0 ≤ ε / (2 * ((k : ℝ) + 1)) * N := by positivity
  have b1 := (abs_le.1 (key k)).1
  have b2 := (abs_le.1 (key (k + 1))).2
  push_cast at b2
  have h3 : 0 ≤ √3 / 2 := by positivity
  have c1 : √3 / 2 * cnt τ o s N lo (lo + k * η) ≤ √3 / 2 * cnt τ o s N lo hi := mul_le_mul_of_nonneg_left (cnt_mono (by linarith)) h3
  have c2 : √3 / 2 * cnt τ o s N lo hi ≤ √3 / 2 * cnt τ o s N lo (lo + (k + 1) * η) := mul_le_mul_of_nonneg_left (cnt_mono (by linarith)) h3
  have d1 : (hi - lo) * N ≤ (k + 1) * η * N := mul_le_mul_of_nonneg_right k2.le hNn
  have d2 : k * η * N ≤ (hi - lo) * N := mul_le_mul_of_nonneg_right k1 hNn
  have d3 : η * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right h1.le hNn
  change |√3 / 2 * cnt τ o s N lo hi - (hi - lo) * N| ≤ ε * N
  exact abs_le.2 ⟨by linarith, by linarith⟩
end
end E99Hoop
end

section -- E99Hoop.Zigzag.Moves
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Mv
theorem exists_coord (α : ℝ) (w : R2d) : ∃ x y : ℝ, w = x • e α + y • e (α + π / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs := Real.sin_sq_add_cos_sq α
  refine ⟨w 0 * (Real.cos α + Real.sin α * (√3 / 3)) + w 1 * (Real.sin α - Real.cos α * (√3 / 3)),
    (2 * √3 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α), ?_⟩
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(w 0)) * hs + (1 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α) * Real.sin α * h3
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul]
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(w 1)) * hs - (1 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α) * Real.cos α * h3
theorem near (α : ℝ) {s : ℝ} (hs : 0 < s) (w : R2d) :
    ∃ a b : ℤ, ‖w - s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))‖ ≤ 7 / 8 * s := by
  obtain ⟨x, y, hw⟩ := exists_coord α (s⁻¹ • w)
  refine ⟨round x, round y, ?_⟩
  have h1 : w - s • ((round x : ℝ) • e α + (round y : ℝ) • e (α + π / 3)) =
      s • ((x - round x) • e α + (y - round y) • e (α + π / 3)) := by
    have h2 : w = s • (x • e α + y • e (α + π / 3)) := by rw [← hw, smul_inv_smul₀ hs.ne']
    rw [h2]
    module
  rw [h1, norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [norm_sq_lat]
  have hx := abs_le.1 (abs_sub_round x)
  have hy := abs_le.1 (abs_sub_round y)
  nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1), mul_nonneg (sub_nonneg.2 hy.2) (sub_nonneg.2 hy.1),
    sq_nonneg ((x - round x) - (y - round y))]
theorem exists_polar {u : R2d} (hu : u ≠ 0) : ∃ α : ℝ, u = ‖u‖ • e α := by
  have h0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  obtain ⟨α, -, h⟩ := exists_e_eq (v := ‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  exact ⟨α, by rw [← h, smul_inv_smul₀ h0]⟩
theorem rot_mem {θ : ℝ} {v : R2d} (hv : v ∈ latVec θ) : rot (π / 3) v ∈ latVec θ := by
  obtain ⟨a, b, rfl⟩ := hv
  rw [← latVec_add_pi_div_three θ]
  exact ⟨a, b, by rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]⟩
theorem rot_mem_latVec {τ₀ : ℝ} (τ : ℝ) {v : R2d} (hv : v ∈ latVec τ₀) : rot (τ - τ₀) v ∈ latVec τ := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]
  congr 3 <;> ring
theorem comb_split {s α : ℝ} {p q : R2d} (h : p + q = s • e α) (a b : ℤ) :
    s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (a • p + b • rot (π / 3) p) + (a • q + b • rot (π / 3) q) := by
  have h1 : rot (π / 3) p + rot (π / 3) q = s • e (α + π / 3) := by rw [← rot_add, h, rot_smul, rot_e]
  have h2 : s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (a : ℝ) • (p + q) + (b : ℝ) • (rot (π / 3) p + rot (π / 3) q) := by
    rw [h, h1]
    module
  rw [h2, ← Int.cast_smul_eq_zsmul ℝ a p, ← Int.cast_smul_eq_zsmul ℝ a q, ← Int.cast_smul_eq_zsmul ℝ b, ← Int.cast_smul_eq_zsmul ℝ b]
  module
theorem comb_mem {θ : ℝ} {p : R2d} (hp : p ∈ latVec θ) (a b : ℤ) : a • p + b • rot (π / 3) p ∈ latVec θ := add_mem (zsmul_mem hp a) (zsmul_mem (rot_mem hp) b)
theorem small {τ₀ : ℝ} (hτ : NoCoincidence τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, p + q ≠ 0 ∧ ‖p + q‖ < ε := by
  by_contra hcon
  push Not at hcon
  set N : Set ℝ := {r | ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, p + q ≠ 0 ∧ ‖p + q‖ = r} with hN
  have hne : N.Nonempty := ⟨_, e 0, Slides.e_mem 0, 0, zero_mem _, by rw [add_zero]; exact Slides.e_ne_zero 0, rfl⟩
  have hbd : BddBelow N := ⟨ε, by
    rintro _ ⟨p, hp, q, hq, h0, rfl⟩
    exact hcon p hp q hq h0⟩
  have hm : ε ≤ sInf N := le_csInf hne (by
    rintro _ ⟨p, hp, q, hq, h0, rfl⟩
    exact hcon p hp q hq h0)
  obtain ⟨_, ⟨p, hp, q, hq, h0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf N < 8 / 7 * sInf N by linarith)
  have hs : 0 < ‖p + q‖ := norm_pos_iff.2 h0
  obtain ⟨α, hα⟩ := exists_polar h0
  set s := ‖p + q‖ with hsdef
  have key : ∀ p' ∈ latVec 0, ∀ q' ∈ latVec τ₀, ∃ a b : ℤ, p' + q' = s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) := by
    intro p' hp' q' hq'
    obtain ⟨a, b, hab⟩ := near α hs (p' + q')
    refine ⟨a, b, ?_⟩
    by_contra hne'
    have h1 : (p' + q') - s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) =
        (p' - (a • p + b • rot (π / 3) p)) + (q' - (a • q + b • rot (π / 3) q)) := by
      rw [comb_split hα]
      abel
    have h2 := sub_ne_zero.2 hne'
    rw [h1] at hab h2
    have h3 := csInf_le hbd ⟨_, sub_mem hp' (comb_mem hp a b), _, sub_mem hq' (comb_mem hq a b), h2, rfl⟩
    linarith
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  set k : R2d := (s⁻¹ * (2 * √3 / 3)) • J (e α) with hk
  have k0 : inner ℝ k (e α) = 0 := by rw [hk, real_inner_smul_left, inner_J_left, cross_self, mul_zero]
  have k1 : inner ℝ k (s • e (α + π / 3)) = 1 := by
    rw [hk, real_inner_smul_left, real_inner_smul_right, inner_J_left, cross_basis]
    field_simp
    linarith
  have kint : ∀ a b : ℤ, inner ℝ k (s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))) = b := by
    intro a b
    have h5 : s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (s * a) • e α + (b : ℝ) • (s • e (α + π / 3)) := by module
    rw [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right, k0, k1, mul_zero, zero_add, mul_one]
  have hk0 : k = 0 := by
    refine hτ k (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨a, b, hab⟩ := key v hv 0 (zero_mem _)
      exact ⟨b, by rw [← kint a b, ← hab, add_zero]⟩
    · obtain ⟨a, b, hab⟩ := key 0 (zero_mem _) v hv
      exact ⟨b, by rw [← kint a b, ← hab, zero_add]⟩
  rw [hk0, inner_zero_left] at k1
  exact zero_ne_one k1
theorem abs_coord_le {α x y K : ℝ} (hK : 0 ≤ K) (h : ‖x • e α + y • e (α + π / 3)‖ ≤ K) : |x| ≤ 2 * K ∧ |y| ≤ 2 * K := by
  have h1 : x ^ 2 + x * y + y ^ 2 ≤ K ^ 2 := by
    rw [← norm_sq_lat α]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (x + 2 * y), sq_nonneg K]
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (2 * x + y), sq_nonneg K]
theorem norm_comb_le {a b : ℤ} {K : ℝ} (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (p : R2d) :
    ‖a • p + b • rot (π / 3) p‖ ≤ 2 * K * ‖p‖ := by
  rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_rot, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg p), mul_le_mul_of_nonneg_right hb (norm_nonneg p)]
theorem reach {τ₀ : ℝ} (hτ : NoCoincidence τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ w : R2d, ‖w‖ ≤ 4 → ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, ‖p‖ ≤ Q ∧ ‖q‖ ≤ Q ∧ ‖w - (p + q)‖ ≤ ε := by
  obtain ⟨p₀, hp₀, q₀, hq₀, h0, hlt⟩ := small hτ hε
  have hs : 0 < ‖p₀ + q₀‖ := norm_pos_iff.2 h0
  obtain ⟨α, hα⟩ := exists_polar h0
  set s := ‖p₀ + q₀‖ with hsdef
  set K : ℝ := (4 + s) / s with hK
  have hK0 : 0 ≤ K := by positivity
  have hm : 0 ≤ 2 * (2 * K) := by positivity
  refine ⟨2 * (2 * K) * (‖p₀‖ + ‖q₀‖), by positivity, fun w hw => ?_⟩
  obtain ⟨a, b, hab⟩ := near α hs w
  have h1 : ‖(a : ℝ) • e α + (b : ℝ) • e (α + π / 3)‖ ≤ K := by
    rw [hK, le_div_iff₀ hs]
    have h2 : ‖s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))‖ ≤ 4 + s := by
      have h3 := norm_sub_norm_le (s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))) w
      rw [norm_sub_rev] at h3
      linarith
    rwa [norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at h2
  obtain ⟨ha, hb⟩ := abs_coord_le hK0 h1
  refine ⟨_, comb_mem hp₀ a b, _, comb_mem hq₀ a b, (norm_comb_le ha hb p₀).trans ?_, (norm_comb_le ha hb q₀).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg q₀]) hm
  · exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p₀]) hm
  · rw [← comb_split hα]
    linarith
end Mv
theorem moves : Moves := by
  intro τ₀ hτ ε hε
  obtain ⟨Q, hQ, h⟩ := Mv.reach hτ (half_pos hε)
  refine ⟨2 + Q, by linarith, ε / 2 / (Q + 1), by positivity, fun τ hr x y => ?_⟩
  obtain ⟨l, hl, hx⟩ := Slides.exists_near 0 x
  obtain ⟨l', hl', hy⟩ := Slides.exists_near τ y
  obtain ⟨p, hp, q, hq, hpQ, hqQ, hw⟩ := h ((y + l') - (x + l)) ((norm_sub_le _ _).trans (by linarith))
  refine ⟨x + l + p, (norm_add_le _ _).trans (by linarith), ⟨l + p, add_mem hl hp, ?_⟩,
    l' - rot (τ - τ₀) q, sub_mem hl' (Mv.rot_mem_latVec τ hq), ?_⟩
  · rw [show x + l + p - x - (l + p) = 0 by abel, norm_zero]
    exact hε.le
  · have h1 : x + l + p - y - (l' - rot (τ - τ₀) q) = (rot (τ - τ₀) q - q) - ((y + l') - (x + l) - (p + q)) := by abel
    have h2 : ‖rot (τ - τ₀) q - q‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      calc |τ - τ₀| * ‖q‖ ≤ ε / 2 / (Q + 1) * (Q + 1) := mul_le_mul hr (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    linarith
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Slim.S08.Freq
open scoped EuclideanGeometry
open Real Filter Finset
namespace E99Hoop.Slim.S08
noncomputable section
theorem depthSites_finite' (τ : ℝ) (o : R2d) (s N lo hi : ℝ) : (depthSites τ o s N lo hi).Finite := by
  refine ((sep_unitLattice τ o).finite_inter ((PiLp.antilipschitzWith_ofLp 2 _).isBounded_preimage (Metric.isBounded_Icc ![s, -hi] ![s + N, -lo]))).subset ?_
  rintro p ⟨⟨hp, h1, h2⟩, h3, h4⟩
  exact ⟨hp, Fin.forall_fin_two.2 ⟨h1, neg_le.1 h4⟩, Fin.forall_fin_two.2 ⟨h2.le, (lt_neg.1 h3).le⟩⟩
theorem cI (a : ℝ) {l : ℝ} (h : 0 ≤ l) : l - 1 ≤ ((Ico ⌈a⌉ ⌈a + l⌉).card : ℝ) ∧ ((Ico ⌈a⌉ ⌈a + l⌉).card : ℝ) ≤ l + 1 := by
  have h1 : ((⌈a + l⌉ - ⌈a⌉).toNat : ℝ) = ⌈a + l⌉ - ⌈a⌉ := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 (Int.ceil_mono (le_add_of_nonneg_right h)))
  rw [Int.card_Ico, h1]
  constructor <;> linarith [Int.le_ceil a, Int.ceil_lt_add_one a, Int.le_ceil (a + l), Int.ceil_lt_add_one (a + l)]
theorem freq' {τ lo hi : ℝ} (hτ : GoodTilt τ) (hl : lo ≤ hi) (s : ℝ → ℝ) (r : ℝ) :
    Tendsto (fun N => √3 / 2 * ((depthSites τ 0 (s N) (N + r) lo hi).ncard : ℝ) / N) atTop (nhds (hi - lo)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, j, rfl⟩, h0, h1⟩ := Slides.exists_latVec_height_small hτ (half_pos hε)
  have hg : 0 < i.gcd j := Nat.pos_of_ne_zero fun h => by simp [Int.gcd_eq_zero_iff.1 h] at h0
  obtain ⟨x, y, hc, hi', hj⟩ := Int.exists_gcd_one hg
  obtain ⟨w, z, hb⟩ := Int.isCoprime_iff_gcd_eq_one.2 hc
  have hD := cross_basis τ
  have hD0 : 0 < √3 / 2 := by positivity
  simp only [cross, e_zero_coord, e_one_coord] at hD
  generalize √3 / 2 = D at hD hD0 ⊢
  obtain ⟨η, hη⟩ : ∃ η, η = x * sin τ + y * sin (τ + π / 3) := ⟨_, rfl⟩
  have h2 : ((i : ℝ) • e τ + (j : ℝ) • e (τ + π / 3)) 1 = i.gcd j * η := by
    have h3 : (i : ℝ) = x * i.gcd j := by exact_mod_cast hi'
    have h4 : (j : ℝ) = y * i.gcd j := by exact_mod_cast hj
    simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul]
    linear_combination sin τ * h3 + sin (τ + π / 3) * h4 - (i.gcd j : ℝ) * hη
  rw [h2] at h0 h1
  have hη0 := pos_of_mul_pos_right h0 (Nat.cast_nonneg _)
  replace h1 := (le_mul_of_one_le_left hη0.le (Nat.one_le_cast.2 hg)).trans_lt h1
  let h := z * sin τ - w * sin (τ + π / 3)
  let a := x * cos τ + y * cos (τ + π / 3)
  let f (c : Σ _ : ℤ, ℤ) : R2d := 0 + (((c.1 * z + c.2 * x : ℤ) : ℝ) • e τ + ((c.2 * y - c.1 * w : ℤ) : ℝ) • e (τ + π / 3))
  have hb' : (w : ℝ) * x + z * y = 1 := by exact_mod_cast hb
  have f1 (c) : (f c) 1 = c.1 * h + c.2 * η := by
    simp [f, h, hη]
    ring
  have f0 (c) : η * (f c) 0 = c.1 * D + (f c) 1 * a := by
    rw [f1]
    simp [f, h, hη, a, ← hD]
    linear_combination (c.1 : ℝ) * (cos τ * sin (τ + π / 3) - sin τ * cos (τ + π / 3)) * hb'
  have fi : Function.Injective f := fun c d hcd => by
    have e0 := f0 c
    have e1 := f1 c
    rw [hcd] at e0 e1
    have h2 : (c.1 : ℝ) = d.1 := mul_right_cancel₀ hD0.ne' (by linarith [f0 d])
    rw [h2] at e1
    have h3 : (c.2 : ℝ) = d.2 := mul_right_cancel₀ hη0.ne' (by linarith [f1 d])
    exact Sigma.ext (by exact_mod_cast h2) (heq_of_eq (by exact_mod_cast h3))
  let C := (|lo| + |hi|) * |a|
  have hC : 0 ≤ C := by positivity
  let L := (hi - lo) / η
  have hH := sub_nonneg.2 hl
  have hL : 0 ≤ L := div_nonneg hH hη0.le
  have hL' : L * η = hi - lo := div_mul_cancel₀ _ hη0.ne'
  have bd {t : ℝ} (h1 : lo < -t) (h2 : -t ≤ hi) : -C ≤ t * a ∧ t * a ≤ C := abs_le.1 (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 (by constructor <;> linarith [neg_abs_le lo, le_abs_self hi, abs_nonneg lo, abs_nonneg hi])) (abs_nonneg a))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * C / η - r),
    eventually_gt_atTop ((|r| * (hi - lo + η) + (2 * C + D) * (L + 1)) / (ε / 2))] with N n0 n1 n2
  rw [sub_le_iff_le_add, div_le_iff₀ hη0] at n1
  rw [div_lt_iff₀ (half_pos hε)] at n2
  generalize s N = s
  generalize hM : N + r = M at n1 ⊢
  let R (σ : ℝ) := Ico ⌈(s * η - σ) / D⌉ ⌈(s * η - σ) / D + (M * η + 2 * σ) / D⌉
  let T (σ : ℝ) := (R σ).sigma fun n : ℤ => Ico ⌈(-hi - n * h) / η⌉ ⌈(-hi - n * h) / η + L⌉
  have mT (σ c) : c ∈ T σ ↔ (s * η - σ ≤ c.1 * D ∧ c.1 * D < s * η - σ + (M * η + 2 * σ)) ∧ -hi - c.1 * h ≤ c.2 * η ∧ c.2 * η < -hi - c.1 * h + (hi - lo) := by
    simp only [T, R, L, mem_sigma, mem_Ico, Int.ceil_le, Int.lt_ceil, ← add_div, div_le_iff₀, lt_div_iff₀, hD0, hη0]
  have cT (σ : ℝ) (hσ : 0 ≤ M * η + 2 * σ) : D * (T σ).card ≤ (M * η + 2 * σ + D) * (L + 1) ∧
      (M * η + 2 * σ - D) * L - (M * η + 2 * σ + D) ≤ D * (T σ).card := by
    obtain ⟨q1, q2⟩ : _ ≤ ((R σ).card : ℝ) ∧ ((R σ).card : ℝ) ≤ _ := cI _ (div_nonneg hσ hD0.le)
    have k1 := card_nsmul_le_sum (R σ) _ _ fun n _ => (cI ((-hi - n * h) / η) hL).1
    have k2 := sum_le_card_nsmul (R σ) _ _ fun n _ => (cI ((-hi - n * h) / η) hL).2
    rw [nsmul_eq_mul, ← Nat.cast_sum, ← card_sigma] at k1 k2
    rw [sub_le_iff_le_add, div_le_iff₀ hD0] at q1
    rw [← sub_le_iff_le_add, le_div_iff₀ hD0] at q2
    constructor <;> nlinarith
  have up : (depthSites τ 0 s M lo hi).ncard ≤ (T C).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ fi]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨⟨⟨i, j, rfl⟩, h1, h2⟩, h3, h4⟩
    obtain ⟨c, e⟩ : ∃ c, 0 + ((i : ℝ) • e τ + (j : ℝ) • e (τ + π / 3)) = f c := ⟨⟨i * y - j * x, z * j + w * i⟩, by
      simp only [f]
      congr 4
      · linear_combination -i * hb
      · linear_combination -j * hb⟩
    rw [e] at h1 h2 h3 h4 ⊢
    refine ⟨c, (mT _ _).2 ?_, rfl⟩
    constructor <;> constructor <;>
      linarith [bd h3 h4 |>.1, bd h3 h4 |>.2, f0 c, f1 c, mul_le_mul_of_nonneg_left h1 hη0.le, mul_lt_mul_of_pos_left h2 hη0]
  have low : (T (-C)).card ≤ (depthSites τ 0 s M lo hi).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ fi]
    refine Set.ncard_le_ncard ?_ (depthSites_finite' _ _ _ _ _ _)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mT _ _).1 hc
    have e1 := f1 c
    have e2 := bd (t := (f c) 1) (by linarith) (by linarith)
    have e0 := f0 c
    exact ⟨⟨⟨_, _, rfl⟩, le_of_mul_le_mul_left (by linarith) hη0, lt_of_mul_lt_mul_left (by linarith) hη0.le⟩, by linarith, by linarith⟩
  have u1 := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 up) hD0.le).trans (cT C (by linarith)).1
  have u2 := (cT (-C) (by linarith)).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 low) hD0.le)
  have u3 : M * η * L = M * (hi - lo) := by rw [← hL']; ring
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ n0, div_lt_iff₀ n0]
  subst hM
  constructor <;> linarith [mul_le_mul_of_nonneg_right (neg_abs_le r) hH, mul_le_mul_of_nonneg_right (le_abs_self r) hH,
    mul_le_mul_of_nonneg_right (le_abs_self r) hη0.le, mul_lt_mul_of_pos_left h1 n0]
end
end E99Hoop.Slim.S08
end

section -- E99Hoop.Limit.Local
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Limit
noncomputable section
structure LimData (A : ℕ → Finset R2d) (o : ℕ → R2d) (tri : ℕ → Finset (Finset R2d)) (μ : Measure R2d) : Prop where
  sep : ∀ n, Sep (A n : Set R2d)
  del : ∀ n, IsDelaunay (A n) (tri n)
  adm : ∀ n, ∀ T ∈ tri n, AdmissibleF T
  round : ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set R2d) ∧
    convexHull ℝ (A n : Set R2d) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n))
  top : Tendsto (fun n => radius (A n)) atTop atTop
  weak : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))
end
end E99Hoop.Limit
noncomputable section
theorem E99Hoop.HoopSeq.radius_top {A : ℕ → Finset R2d} (hA : HoopSeq A) : Tendsto (fun n => radius (A n)) atTop atTop :=
  hA.diam.atTop_div_const two_pos
end
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
noncomputable section
theorem E99Hoop.HoopSeq.limData {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) : E99Hoop.Limit.LimData A L.o L.tri L.μ where
  sep := fun n => (hA.bare n).1
  del := L.del
  adm := fun n => by
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    exact (h.admissible (hA.opt n) (L.del n)).1
  round := L.round
  top := hA.radius_top
  weak := L.weak
end
namespace E99Hoop.Limit
noncomputable section
def bigDisk (A : ℕ → Finset R2d) (o : ℕ → R2d) (n : ℕ) (y : R2d) (s : ℝ) : Set R2d :=
  Metric.closedBall (o n + radius (A n) • y) (radius (A n) * s)
theorem mem_bigDisk {A : ℕ → Finset R2d} {o : ℕ → R2d} {n : ℕ} (hR : 0 < radius (A n)) {y z : R2d} {s : ℝ} :
    z ∈ bigDisk A o n y s ↔ (radius (A n))⁻¹ • (z - o n) ∈ Metric.closedBall y s := by
  have h1 : z - (o n + radius (A n) • y) = radius (A n) • ((radius (A n))⁻¹ • (z - o n) - y) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [bigDisk, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR
theorem bigDisk_mono {A : ℕ → Finset R2d} {o : ℕ → R2d} {n : ℕ} (hR : 0 < radius (A n)) {y y' : R2d} {s s' : ℝ}
    (h : Metric.closedBall y s ⊆ Metric.closedBall y' s') : bigDisk A o n y s ⊆ bigDisk A o n y' s' := fun _ hz =>
  (mem_bigDisk hR).2 (h ((mem_bigDisk hR).1 hz))
theorem norm_add_lt_one {y : R2d} {s : ℝ} (hs : 0 ≤ s) (h : Metric.closedBall y s ⊆ Metric.ball 0 1) : ‖y‖ + s < 1 := by
  obtain ⟨u, hu, hy⟩ : ∃ u : R2d, ‖u‖ = 1 ∧ y = ‖y‖ • u := by
    by_cases h0 : y = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : y + s • u ∈ Metric.closedBall y s := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hs]
  have h2 := h h1
  have h3 : y + s • u = (‖y‖ + s) • u := by
    rw [add_smul, ← hy]
  rwa [Metric.mem_ball, dist_zero_right, h3, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h2
theorem centroid_mem {T : Finset R2d} (h : T.card = 3) : centroid T ∈ convexHull ℝ (T : Set R2d) := by
  rw [centroid, Finset.smul_sum]
  refine (convex_convexHull ℝ (T : Set R2d)).sum_mem (fun _ _ => by norm_num) ?_ fun t ht => subset_convexHull ℝ _ ht
  rw [Finset.sum_const, h]
  norm_num
def FitsAt (A : ℕ → Finset R2d) (o : ℕ → R2d) (σ ε : ℝ) (d : ℕ → ℝ) (y : R2d) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (A n : Set R2d) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2)
theorem FitsAt.weaken {A : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {y : R2d} {s : ℝ} (h : FitsAt A o σ ε d y s) (hσ : σ ≤ σ')
    (hε : ε ≤ ε') : FitsAt A o σ' ε' d y s :=
  h.mono fun _ ⟨oL, hn⟩ => ⟨oL, hn.mono subset_rfl hσ (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩
namespace LimData
variable {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d}
theorem cleanOn (h : LimData A o tri μ) {y : R2d} {s : ℝ} (hs : 0 ≤ s) (hG : Metric.closedBall y s ⊆ Metric.ball 0 1) :
    ∀ᶠ n in atTop, CleanOn (tri n) (bigDisk A o n y s) := by
  have h1 := norm_add_lt_one hs hG
  filter_upwards [h.round (1 - (‖y‖ + s)) (by linarith), h.top.eventually_gt_atTop 0] with n hn hR
  refine ⟨fun T hT _ => h.adm n T hT, ?_⟩
  rw [(h.del n).cover]
  refine Set.Subset.trans ?_ hn.1
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
  linarith
theorem exMeet_lt [IsFiniteMeasure μ] (h : LimData A o tri μ) {y : R2d} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ∀ᶠ n in atTop, exMeet (tri n) (bigDisk A o n y s) < (μ.real (Metric.closedBall y s) + η) * radius (A n) := by
  classical
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ > 0, μ.real (Metric.closedBall y (s + 2 * δ)) < μ.real (Metric.closedBall y s) + η := by
    have h1 : Tendsto (fun r => μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (μ (Metric.cthickening r (Metric.closedBall y s))).toReal < μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨ρ / 4, by positivity, ?_⟩
    have h5 := h4 (y := 2 * (ρ / 4)) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [cthickening_closedBall (by positivity) hs, add_comm] at h5
    exact h5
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
  have hint : ∫ x, f x ∂μ < μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← MeasureTheory.integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  filter_upwards [(h.weak f hf hfc).eventually_lt_const hint, h.top.eventually_ge_atTop (2 / δ), h.top.eventually_gt_atTop 0] with n h1 h2 hR
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine lt_of_le_of_lt ?_ h1
  rw [exMeet, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have hex := (h.adm n T hT).exF_nonneg
  split_ifs with hm
  · obtain ⟨z, hz1, hz2⟩ := hm
    have h3 := (h.adm n T hT).dist_le_two_of_mem (centroid_mem ((h.del n).triple T hT).2.1) hz1
    have h4 : (radius (A n))⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + δ) := by
      rw [← mem_bigDisk hR]
      rw [bigDisk, Metric.mem_closedBall] at hz2 ⊢
      rw [div_le_iff₀ hδ] at h2
      have := dist_triangle (centroid T) z (o n + radius (A n) • y)
      linarith
    rw [hf3 _ h4, mul_one]
  · exact mul_nonneg hex (hf0 _)
theorem exists_fitsAt [IsFiniteMeasure μ] (h : LimData A o tri μ) (D2 : Lat.OneLatticeDiskLarge) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ (y : R2d) (s : ℝ), 0 < s → Metric.closedBall y s ⊆ Metric.ball 0 1 → μ.real (Metric.closedBall y s) < ϑ * s →
      ∃ d : ℕ → ℝ, FitsAt A o σ ε d y s := by
  obtain ⟨ϑ, hϑ, H₀, hD⟩ := D2 σ hσ ε hε
  refine ⟨ϑ, hϑ, fun y s hs hG hm => ?_⟩
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : R2d),
      Fits (unitLattice θ oL) (A n : Set R2d) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2) := by
    filter_upwards [h.cleanOn hs.le hG, h.exMeet_lt (y := y) hs.le (sub_pos.2 hm), h.top.eventually_ge_atTop (H₀ / s)] with n h1 h2 h3
    refine hD (A n) (tri n) _ _ ((div_le_iff₀ hs).1 h3) (h.sep n) (h.del n) h1 (h2.le.trans (le_of_eq ?_))
    ring
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : R2d), Fits (unitLattice θ oL) (A n : Set R2d) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec
end LimData
theorem exists_near (D5 : LatticeUnique) : ∃ σa > 0, ∀ {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d},
    LimData A o tri μ → ∀ {ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : R2d} {s s' t : ℝ}, FitsAt A o σa ε d y s → FitsAt A o σa ε' d' y' s' → 0 < t →
      Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → Near (fun n => radius (A n)) d d' := by
  obtain ⟨σa, hσa, Ha, C, hD⟩ := D5
  refine ⟨σa, hσa, fun {A o tri μ} h {ε ε' d d' y y' w s s' t} h1 h2 ht hw hw' hε hε' => ⟨C * σa / t, ?_⟩⟩
  filter_upwards [h1, h2, h.top.eventually_ge_atTop (Ha / t), h.top.eventually_gt_atTop 0] with n h1 h2 h3 hR
  obtain ⟨oL, h1⟩ := h1
  obtain ⟨oL', h2⟩ := h2
  have hsc : ∀ {a u : ℝ}, a * u ^ 2 ≤ t ^ 2 / 100 → a * (radius (A n) * u) ^ 2 ≤ (radius (A n) * t) ^ 2 / 100 := by
    intro a u hau
    have := mul_le_mul_of_nonneg_left hau (sq_nonneg (radius (A n)))
    calc a * (radius (A n) * u) ^ 2 = radius (A n) ^ 2 * (a * u ^ 2) := by ring
      _ ≤ radius (A n) ^ 2 * (t ^ 2 / 100) := this
      _ = _ := by ring
  have h4 := hD (A n) (o n + radius (A n) • w) (radius (A n) * t) σa (d n) (d' n) oL oL' ((div_le_iff₀ ht).1 h3) (by positivity) hσa.le le_rfl
    (h.sep n) (h1.mono (bigDisk_mono hR hw) le_rfl (hsc hε)) (h2.mono (bigDisk_mono hR hw') le_rfl (hsc hε'))
  calc radius (A n) * tiltDist (d n) (d' n) ≤ radius (A n) * (C * σa / (radius (A n) * t)) := mul_le_mul_of_nonneg_left h4 hR.le
    _ = C * σa / t := by field_simp
end
end E99Hoop.Limit
end
