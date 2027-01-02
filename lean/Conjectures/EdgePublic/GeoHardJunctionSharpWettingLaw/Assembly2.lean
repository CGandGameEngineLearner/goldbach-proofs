import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCharge
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightDeriv
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightHalf
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightMid
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness3
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Assembly

/-!
  Section 5 of V08:
  - `join_upper_asymp` `(U5)`,
  - `opt_wing_subseq` (compactness of near-optimal DS right-small-height wings with `u 0 ≥ a`),
  - `mark_compact` and `sigma_alpha_limit` `(U17)`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Helper: `opt_asymp` gives `halfH` representation of `sigma` for `opt` chains -/

lemma opt_left_energy {x u : ℤ → ℝ}
    (hp : Price x u sigma) (ht : Tail x u (1 / 2) hVal 1 0)
    (hcap : cap u) (hδ : ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) :
    ∃ eL : ℝ,
      Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) atTop (nhds eL) ∧
      eL + halfH (u 0) = sigma := by
  have h0_d0 : |u 0| ≤ δ₀ := by simpa using hδ 0
  have h0_d1 : |u 0| ≤ δ₁ := h0_d0.trans δ₀_lt_δ₁.le
  obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price hp 0
  have hds_lb := (wing_attach_ds_lb hp.1 hcap (abs_of_pos hVal_pos) heL ht.1 h0_d0).1
  let w : ℕ → ℝ := fun k => u (k : ℤ)
  have hw_adm : w ∈ halfAdm δ₁ (u 0) :=
    ⟨rfl, fun k => (hδ k).trans δ₀_lt_δ₁.le,
     Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
       (fun k => by simp only [sub_zero]; linarith [sq_nonneg (gap x (k : ℤ) - 1)]) ht.2⟩
  have hE_le : halfE w ≤ eR := by
    refine (halfE_summable hw_adm.2.1 hw_adm.2.2).tsum_le_of_sum_range_le fun N => ?_
    refine ge_of_tendsto heR (Filter.eventually_atTop.mpr ⟨N, fun q hNq => ?_⟩)
    have hrew : ∑ k ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR x u k = ∑ k ∈ Finset.range q, edgeR x u (k : ℤ) :=
      (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
        (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun _ _ => rfl)).symm
    rw [hrew]
    calc ∑ k ∈ Finset.range N, edgeL (w k) (w (k + 1))
        ≤ ∑ k ∈ Finset.range q, edgeL (w k) (w (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNq) fun k _ _ =>
            le_trans (by positivity) (edgeL_bounds (hw_adm.2.1 k) (hw_adm.2.1 (k + 1))).1
      _ ≤ ∑ k ∈ Finset.range q, edgeR x u (k : ℤ) :=
          Finset.sum_le_sum fun k _ => by
            unfold edgeL edgeR; dsimp [w]
            have ha := hard_adj hp.1 (k : ℤ)
            have hrr : rr (u (k : ℤ) + u ((k : ℤ) + 1)) ≤ gap x (k : ℤ) := by
              rw [rr, ← Real.sqrt_sq (hp.1.1 (k : ℤ))]; exact Real.sqrt_le_sqrt (by linarith)
            push_cast; linarith
  have hH_le : halfH (u 0) ≤ halfE w := (halfMin_spec h0_d1).2 w hw_adm
  exact ⟨eL, heL, by linarith⟩

/-! ### Maximum principle: `|finMin a b m k| ≤ δ₀` when `|a|, |b| ≤ δ₀` -/

lemma finMin_abs_le_delta0 {a0 b0 : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha0 : |a0| ≤ δ₀) (hb0 : |b0| ≤ δ₀) (j : Fin (m + 1)) :
    |finMin a0 b0 m j| ≤ δ₀ := by
  have ha1 : |a0| ≤ δ₁ := ha0.trans δ₀_lt_δ₁.le
  have hb1 : |b0| ≤ δ₁ := hb0.trans δ₀_lt_δ₁.le
  set fm := finMin a0 b0 m
  have hfm := finMin_spec hm ha1 hb1
  by_contra hgt; push Not at hgt
  let clip : Fin (m + 1) → ℝ := fun k => max (-δ₀) (min δ₀ (fm k))
  have hclip_adm : clip ∈ finAdm δ₁ a0 b0 m :=
    ⟨by dsimp [clip, fm]; rw [hfm.1.1, min_eq_right (abs_le.mp ha0).2, max_eq_right (abs_le.mp ha0).1],
     by dsimp [clip, fm]; rw [hfm.1.2.1, min_eq_right (abs_le.mp hb0).2, max_eq_right (abs_le.mp hb0).1],
     fun k => (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [δ₀_pos]) (min_le_left _ _)⟩).trans δ₀_lt_δ₁.le⟩
  have hdiff_le : ∀ a b : ℝ, |a| ≤ δ₁ → |b| ≤ δ₁ →
      edgeL (max (-δ₀) (min δ₀ a)) (max (-δ₀) (min δ₀ b)) ≤ edgeL a b ∧
      (δ₀ < |a| ∨ δ₀ < |b| → edgeL (max (-δ₀) (min δ₀ a)) (max (-δ₀) (min δ₀ b)) < edgeL a b) := by
    intro a b ha hb
    set ca := max (-δ₀) (min δ₀ a)
    set cb := max (-δ₀) (min δ₀ b)
    have hg_lip : ∀ s t : ℝ, |s| ≤ 1 / 8 → |t| ≤ 1 / 8 → |rr s - rr t| ≤ (25 / 198 : ℝ) * |s - t| := fun s t hs ht => by
      have hsq1 := rr_sq (hs.trans (by norm_num))
      have hsq2 := rr_sq (ht.trans (by norm_num))
      have hr1 : 99 / 100 ≤ rr s := by
        unfold rr; refine Real.le_sqrt_of_sq_le ?_; nlinarith only [sq_abs s, abs_nonneg s, hs]
      have hr2 : 99 / 100 ≤ rr t := by
        unfold rr; refine Real.le_sqrt_of_sq_le ?_; nlinarith only [sq_abs t, abs_nonneg t, ht]
      have hdiff : rr s - rr t = (t ^ 2 - s ^ 2) / (rr s + rr t) := by
        field_simp [(show 0 < rr s + rr t by linarith).ne']; nlinarith only [hsq1, hsq2]
      rw [hdiff, abs_div, abs_of_pos (show 0 < rr s + rr t by linarith), show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul]
      have hst : |t + s| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith)
      rw [abs_sub_comm t s]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith only [hr1, hr2, hst, abs_nonneg (s - t)])
    have hstep1 : ∀ x : ℝ, (x - max (-δ₀) (min δ₀ x)) ^ 2 + 2 * δ₀ * |x - max (-δ₀) (min δ₀ x)| ≤
        x ^ 2 - (max (-δ₀) (min δ₀ x)) ^ 2 := fun x => by
      by_cases h1 : x < -δ₀
      · rw [min_eq_right (by linarith [δ₀_pos]), max_eq_left h1.le, abs_of_neg (by linarith)]; nlinarith only [h1, δ₀_pos]
      · by_cases h2 : δ₀ < x
        · rw [min_eq_left h2.le, max_eq_right (by linarith [δ₀_pos]), abs_of_pos (by linarith)]; nlinarith only [h2, δ₀_pos]
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; simp
    have hca_bd : |ca| ≤ δ₀ := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [δ₀_pos]) (min_le_left _ _)⟩
    have hcb_bd : |cb| ≤ δ₀ := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [δ₀_pos]) (min_le_left _ _)⟩
    have hrr_bd := hg_lip (ca + cb) (a + b)
      ((abs_add_le _ _).trans (by unfold δ₀ at *; linarith))
      ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith))
    have htri : |(ca + cb) - (a + b)| ≤ |a - ca| + |b - cb| := by
      rw [show (ca + cb) - (a + b) = -(a - ca) - (b - cb) by ring]
      exact (abs_sub _ _).trans (by rw [abs_neg])
    have h1 := hstep1 a
    have h2 := hstep1 b
    have hmul : (3 : ℝ) / 8 * (rr (ca + cb) - rr (a + b)) ≤ (25 / 528 : ℝ) * (|a - ca| + |b - cb|) := by
      have := (le_abs_self (rr (ca + cb) - rr (a + b))).trans hrr_bd; linarith
    have hgap_c : (25 / 528 : ℝ) < δ₀ := by unfold δ₀; norm_num
    have hkey : edgeL ca cb - edgeL a b ≤ (25 / 528 - δ₀) * (|a - ca| + |b - cb|) := by
      unfold edgeL; nlinarith only [h1, h2, hmul, sq_nonneg (a - ca), sq_nonneg (b - cb), abs_nonneg (a - ca), abs_nonneg (b - cb), hgap_c]
    refine ⟨by nlinarith only [hkey, hgap_c, abs_nonneg (a - ca), abs_nonneg (b - cb)], fun hor => ?_⟩
    have hpos : 0 < |a - ca| + |b - cb| := by
      rcases hor with h | h
      · have : 0 < |a - ca| := abs_pos.mpr fun heq => by have := sub_eq_zero.mp heq; rw [this] at h; linarith [hca_bd]
        linarith [abs_nonneg (b - cb)]
      · have : 0 < |b - cb| := abs_pos.mpr fun heq => by have := sub_eq_zero.mp heq; rw [this] at h; linarith [hcb_bd]
        linarith [abs_nonneg (a - ca)]
    nlinarith only [hkey, hpos, hgap_c]
  have hF_lt : finF m clip < finF m fm := by
    unfold finF
    by_cases hj : j.val < m
    · exact Finset.sum_lt_sum (fun i _ => (hdiff_le (fm i.castSucc) (fm i.succ) (hfm.1.2.2 _) (hfm.1.2.2 _)).1)
        ⟨⟨j.val, hj⟩, Finset.mem_univ _, (hdiff_le (fm j) (fm ⟨j.val + 1, by omega⟩) (hfm.1.2.2 _) (hfm.1.2.2 _)).2 (Or.inl hgt)⟩
    · have hj_last : j = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      exact Finset.sum_lt_sum (fun i _ => (hdiff_le (fm i.castSucc) (fm i.succ) (hfm.1.2.2 _) (hfm.1.2.2 _)).1)
        ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by
          have := (hdiff_le (fm ⟨m - 1, by omega⟩) (fm j) (hfm.1.2.2 _) (hfm.1.2.2 _)).2 (Or.inr hgt)
          have hjeq : (⟨m - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by simp [hj_last]; omega)
          have hceq : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
          simpa only [clip, hjeq, hceq] using this⟩
  exact not_le_of_gt hF_lt (hfm.2 hclip_adm)

/-! ### `(U5)`: Glued odd chain upper bound and optimality -/

private lemma join_disp_bound {a0 b0 : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha0 : |a0| ≤ δ₀) (hb0 : |b0| ≤ δ₀) :
    let fm := finMin a0 b0 m
    let gfm : ℕ → ℝ := fun k => if h : k < m then rr (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩) else 0
    0 ≤ (m : ℝ) - ∑ k ∈ Finset.range m, gfm k ∧
    (m : ℝ) - ∑ k ∈ Finset.range m, gfm k ≤ 40 * (a0 ^ 2 + b0 ^ 2) := by
  have ha1 : |a0| ≤ δ₁ := ha0.trans δ₀_lt_δ₁.le
  have hb1 : |b0| ≤ δ₁ := hb0.trans δ₀_lt_δ₁.le
  have hfm_d0 : ∀ j : Fin (m + 1), |finMin a0 b0 m j| ≤ δ₀ := fun j => finMin_abs_le_delta0 hm ha0 hb0 j
  intro fm gfm
  have hzd : (m : ℝ) - ∑ k ∈ Finset.range m, gfm k = ∑ k ∈ Finset.range m, (1 - gfm k) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hzd]
  refine ⟨Finset.sum_nonneg fun k hk => by
    have hkm := Finset.mem_range.mp hk
    dsimp [gfm]; rw [dite_eq_left hkm]
    exact sub_nonneg.mpr (by unfold rr; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩)])), ?_⟩
  let fmExt : ℕ → ℝ := fun k => if h : k ≤ m then fm ⟨k, by omega⟩ else 0
  have hfmExt : ∀ (k : ℕ) (hk : k ≤ m), fmExt k = fm ⟨k, by omega⟩ := fun k hk => dite_eq_left hk
  have hterm : ∀ k ∈ Finset.range m, 1 - gfm k ≤ 2 * (fmExt k ^ 2 + fmExt (k + 1) ^ 2) := by
    intro k hk; have hkm := Finset.mem_range.mp hk
    dsimp [gfm]; rw [dite_eq_left hkm, hfmExt k (by omega), hfmExt (k + 1) (by omega)]
    have h1 := rr_sq ((abs_add_le _ _).trans (by
      have := hfm_d0 ⟨k, by omega⟩; have := hfm_d0 ⟨k + 1, by omega⟩; unfold δ₀ at *; linarith) : |fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩| ≤ 1)
    have h2 : 99 / 100 ≤ rr (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩) :=
      (rr_two_delta_gt_99 (hfm_d0 ⟨k, by omega⟩) (hfm_d0 ⟨k + 1, by omega⟩)).le
    have h3 : 1 - rr (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩) ≤ (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩) ^ 2 := by
      nlinarith only [h1, h2]
    nlinarith only [h3, sq_nonneg (fm ⟨k, by omega⟩ - fm ⟨k + 1, by omega⟩)]
  have hsum1 := Finset.sum_le_sum hterm
  have hdec : ∀ k : Fin (m + 1), fm k ^ 2 ≤ 8 * (a0 ^ 2 * qPow (2 * k.val) + b0 ^ 2 * qPow (2 * (m - k.val))) := fun k => by
    have hd := finMin_decay hm ha1 hb1 k
    have hsq : fm k ^ 2 ≤ (2 * |a0| * qPow k.val + 2 * |b0| * qPow (m - k.val)) ^ 2 := by
      nlinarith only [hd, sq_abs (fm k), abs_nonneg (fm k)]
    have hq1 : qPow k.val ^ 2 = qPow (2 * k.val) := (qPow_two_mul k.val).symm
    have hq2 : qPow (m - k.val) ^ 2 = qPow (2 * (m - k.val)) := (qPow_two_mul (m - k.val)).symm
    have hsq2 : (2 * |a0| * qPow k.val + 2 * |b0| * qPow (m - k.val)) ^ 2 ≤
        8 * (|a0| ^ 2 * qPow k.val ^ 2 + |b0| ^ 2 * qPow (m - k.val) ^ 2) := by
      nlinarith only [sq_nonneg (2 * |a0| * qPow k.val - 2 * |b0| * qPow (m - k.val))]
    rw [sq_abs, sq_abs, hq1, hq2] at hsq2
    exact hsq.trans hsq2
  have hgeo : ∀ N : ℕ, ∑ k ∈ Finset.range N, qPow (2 * k) ≤ 9 / 8 := fun N => by
    have hrew : ∀ k : ℕ, qPow (2 * k) = (1 / 9 : ℝ) ^ k := fun k => by
      unfold qPow
      rw [show -((2 * k : ℕ) : ℤ) = (-2 : ℤ) * (k : ℤ) by omega, zpow_mul,
          show (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 by norm_num, zpow_natCast]
    simp_rw [hrew]; rw [geom_sum_eq (by norm_num : (1 / 9 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 9 : ℝ) ^ N := by positivity
    have hval : ((1 / 9 : ℝ) ^ N - 1) / (1 / 9 - 1) = (9 / 8 : ℝ) * (1 - (1 / 9 : ℝ) ^ N) := by ring
    linarith
  have hsA : ∑ k ∈ Finset.range m, fmExt k ^ 2 ≤ 9 * (a0 ^ 2 + b0 ^ 2) := by
    have h1 : ∑ k ∈ Finset.range m, fmExt k ^ 2 ≤
        ∑ k ∈ Finset.range m, 8 * (a0 ^ 2 * qPow (2 * k) + b0 ^ 2 * qPow (2 * (m - k))) :=
      Finset.sum_le_sum fun k hk => by
        have hkm := Finset.mem_range.mp hk
        rw [hfmExt k (by omega)]; exact hdec ⟨k, by omega⟩
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hrev : ∑ k ∈ Finset.range m, qPow (2 * (m - k)) ≤ 9 / 8 := by
      have hbij : ∑ k ∈ Finset.range m, qPow (2 * (m - k)) = ∑ k ∈ Finset.range m, qPow (2 * (k + 1)) :=
        Finset.sum_bij (fun k _ => m - 1 - k)
          (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
          (fun k1 h1 k2 h2 h => by rw [Finset.mem_range] at h1 h2; omega)
          (fun r hr => ⟨m - 1 - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega), by rw [Finset.mem_range] at hr; omega⟩)
          (fun k hk => by rw [Finset.mem_range] at hk; congr 1; omega)
      rw [hbij]
      exact (Finset.sum_le_sum fun k _ => qPow_anti (by omega : 2 * k ≤ 2 * (k + 1))).trans (hgeo m)
    nlinarith only [h1, hgeo m, hrev, sq_nonneg a0, sq_nonneg b0]
  have hsB : ∑ k ∈ Finset.range m, fmExt (k + 1) ^ 2 ≤ 9 * (a0 ^ 2 + b0 ^ 2) := by
    have h1 : ∑ k ∈ Finset.range m, fmExt (k + 1) ^ 2 ≤
        ∑ k ∈ Finset.range m, 8 * (a0 ^ 2 * qPow (2 * (k + 1)) + b0 ^ 2 * qPow (2 * (m - (k + 1)))) :=
      Finset.sum_le_sum fun k hk => by
        have hkm := Finset.mem_range.mp hk
        rw [hfmExt (k + 1) (by omega)]; exact hdec ⟨k + 1, by omega⟩
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hrev : ∑ k ∈ Finset.range m, qPow (2 * (m - (k + 1))) ≤ 9 / 8 := by
      have hbij : ∑ k ∈ Finset.range m, qPow (2 * (m - (k + 1))) = ∑ k ∈ Finset.range m, qPow (2 * k) :=
        Finset.sum_bij (fun k _ => m - 1 - k)
          (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
          (fun k1 h1 k2 h2 h => by rw [Finset.mem_range] at h1 h2; omega)
          (fun r hr => ⟨m - 1 - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega), by rw [Finset.mem_range] at hr; omega⟩)
          (fun k hk => by rw [Finset.mem_range] at hk; congr 1; omega)
      rw [hbij]; exact hgeo m
    have hfwd : ∑ k ∈ Finset.range m, qPow (2 * (k + 1)) ≤ 9 / 8 :=
      (Finset.sum_le_sum fun k _ => qPow_anti (by omega : 2 * k ≤ 2 * (k + 1))).trans (hgeo m)
    nlinarith only [h1, hfwd, hrev, sq_nonneg a0, sq_nonneg b0]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
  nlinarith only [hsum1, hsA, hsB]

lemma join_upper_asymp (x u y v : ℤ → ℝ)
    (hx : Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀)
    (hy : Price y v sigma ∧ Tail y v (1 / 2) hVal 1 0 ∧ cap v ∧ ∀ i : ℕ, |v (i : ℤ)| ≤ δ₀)
    {m : ℕ} (hm : 1 ≤ m) :
    let join := fun z w E => Odd z w E ∧ cap w ∧ (∀ j : ℕ, j ≤ m → |w (j : ℤ)| ≤ δ₀) ∧
      ∀ i : ℤ, i ≤ 0 → z i = x i ∧ w i = u i ∧ z ((m : ℤ) - i) - z (m : ℤ) = y 0 - y i ∧ w ((m : ℤ) - i) = -v i
    ∃ z w E, join z w E ∧ IsLeast {e : ℝ | ∃ z' w', join z' w' e} E ∧
      |E - 2 * sigma - ampA (u 0) * ampA (v 0) * qPow m| ≤ 10 ^ 7 * (m : ℝ) * qPow m ^ 2 ∧
      0 ≤ (m : ℝ) - (z (m : ℤ) - z 0) ∧ (m : ℝ) - (z (m : ℤ) - z 0) ≤ 40 * (u 0 ^ 2 + v 0 ^ 2) := by
  intro join
  have hu0_d0 : |u 0| ≤ δ₀ := by simpa using hx.2.2.2 0
  have hv0_d0 : |v 0| ≤ δ₀ := by simpa using hy.2.2.2 0
  have hu0_d1 : |u 0| ≤ δ₁ := hu0_d0.trans δ₀_lt_δ₁.le
  have hnv0_d0 : |-v 0| ≤ δ₀ := by rwa [abs_neg]
  have hnv0_d1 : |-v 0| ≤ δ₁ := hnv0_d0.trans δ₀_lt_δ₁.le
  obtain ⟨eLx, heLx, hsigx⟩ := opt_left_energy hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  obtain ⟨eLy, heLy, hsigy⟩ := opt_left_energy hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  have hfm_d0 : ∀ j : Fin (m + 1), |finMin (u 0) (-v 0) m j| ≤ δ₀ :=
    fun j => finMin_abs_le_delta0 hm hu0_d0 hnv0_d0 j
  set fm := finMin (u 0) (-v 0) m
  have hfm := finMin_spec hm hu0_d1 hnv0_d1
  -- Construct `(z, w, E)`.
  let gfm : ℕ → ℝ := fun k => if h : k < m then rr (fm ⟨k, by omega⟩ + fm ⟨k + 1, by omega⟩) else 0
  let z : ℤ → ℝ := fun i =>
    if i ≤ 0 then x i
    else if h : i < (m : ℤ) then x 0 + ∑ k ∈ Finset.range i.toNat, gfm k
    else (x 0 + ∑ k ∈ Finset.range m, gfm k) + (y 0 - y ((m : ℤ) - i))
  let w : ℤ → ℝ := fun i =>
    if i ≤ 0 then u i
    else if h : i < (m : ℤ) then fm ⟨i.toNat, by omega⟩
    else -v ((m : ℤ) - i)
  let E : ℝ := eLx + finE (u 0) (-v 0) m + eLy
  have hv0_d1 : |v 0| ≤ δ₁ := hv0_d0.trans δ₀_lt_δ₁.le
  have hzm : z (m : ℤ) = x 0 + ∑ k ∈ Finset.range m, gfm k := by
    dsimp [z]; rw [if_neg (by omega), if_neg (lt_irrefl _), sub_self, sub_self, add_zero]
  have hgap : ∀ i : ℤ, gap z i =
      if i < 0 then gap x i
      else if i < (m : ℤ) then gfm i.toNat
      else gap y ((m : ℤ) - i - 1) := by
    intro i; unfold gap; dsimp only [z]
    by_cases h1 : i < 0
    · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
    · by_cases h2 : i = 0
      · subst h2
        simp only [zero_add, show ¬((1 : ℤ) ≤ 0) by omega, show (0 : ℤ) ≤ 0 by omega,
          show ¬((0 : ℤ) < 0) by omega, show (0 : ℤ) < (m : ℤ) by omega, ↓reduceIte]
        by_cases hm1 : (1 : ℤ) < (m : ℤ)
        · rw [dite_eq_left hm1]; simp only [Int.toNat_one, Finset.sum_range_one, Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero]; ring
        · have hm_eq : m = 1 := by omega
          subst hm_eq
          rw [dite_eq_right (by omega)]; simp only [Nat.cast_one, sub_self, Finset.sum_range_one, Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero]; ring
      · by_cases h3 : i < (m : ℤ)
        · simp only [show ¬(i + 1 ≤ 0) by omega, show ¬(i ≤ 0) by omega, show ¬(i < 0) by omega,
            h3, ↓reduceIte, ↓reduceDIte]
          by_cases h4 : i + 1 < (m : ℤ)
          · rw [dite_eq_left h4, show (i + 1).toNat = i.toNat + 1 by omega, Finset.sum_range_succ]; ring
          · have hi_eq : i + 1 = (m : ℤ) := by omega
            rw [dite_eq_right h4, hi_eq, sub_self, sub_self, add_zero]
            have hsum_eq : ∑ k ∈ Finset.range m, gfm k - ∑ k ∈ Finset.range i.toNat, gfm k = gfm i.toNat := by
              rw [show m = i.toNat + 1 by omega, Finset.sum_range_succ]; ring
            linarith
        · simp only [show ¬(i + 1 ≤ 0) by omega, show ¬(i ≤ 0) by omega, show ¬(i < 0) by omega,
            h3, show ¬(i + 1 < (m : ℤ)) by omega, ↓reduceIte, ↓reduceDIte]
          rw [show (m : ℤ) - (i + 1) = (m : ℤ) - i - 1 by omega, show (m : ℤ) - i - 1 + 1 = (m : ℤ) - i by omega]; ring
  have hw_mid : ∀ (j : ℕ) (hj : j ≤ m), w (j : ℤ) = fm ⟨j, by omega⟩ := fun j hj => by
    dsimp [w]; by_cases h0 : j = 0
    · subst h0; simp only [Nat.cast_zero, le_rfl, ↓reduceIte]; exact hfm.1.1.symm
    · by_cases hlt : j < m
      · rw [if_neg (by omega), dite_eq_left (by omega)]
      · have heq : j = m := by omega
        subst heq; rw [if_neg (by omega), dite_eq_right (lt_irrefl _), sub_self]
        exact hfm.1.2.1.symm
  have hhard_zw : Hard z w := by
    have hg_nn : ∀ i : ℤ, 0 ≤ gap z i := fun i => by
      rw [hgap i]; split_ifs with h1 h2
      · exact hx.1.1.1 i
      · dsimp [gfm]; rw [dif_pos (by omega)]; exact rr_nonneg _
      · exact hy.1.1.1 _
    refine ⟨hg_nn, ⟨1, fun i => by
      dsimp [w]; split_ifs with h1 h2
      · exact (hx.2.2.1 i).trans (by norm_num)
      · exact (hfm_d0 _).trans (by unfold δ₀; norm_num)
      · rw [abs_neg]; exact (hy.2.2.1 _).trans (by norm_num)⟩,
      fun a b hab => ?_⟩
    wlog hlt : a < b generalizing a b
    · have := this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)); linarith
    by_cases hb0 : b ≤ 0
    · dsimp [z, w]; simp only [show a ≤ 0 by omega, hb0, ↓reduceIte]; exact hx.1.1.2.2 a b hab
    · by_cases ham : (m : ℤ) ≤ a
      · dsimp [z, w]; simp only [show ¬(a ≤ 0) by omega, show ¬(b ≤ 0) by omega,
          show ¬(a < (m : ℤ)) by omega, show ¬(b < (m : ℤ)) by omega, ↓reduceIte, ↓reduceDIte]
        have hsep := hy.1.1.2.2 ((m : ℤ) - a) ((m : ℤ) - b) (by omega)
        have hdx : (z a - z b) ^ 2 = (y ((m : ℤ) - a) - y ((m : ℤ) - b)) ^ 2 := by
          dsimp [z]; simp only [show ¬(a ≤ 0) by omega, show ¬(b ≤ 0) by omega,
            show ¬(a < (m : ℤ)) by omega, show ¬(b < (m : ℤ)) by omega, ↓reduceIte]; ring
        have hpa : (-1 : ℝ) ^ a = (-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - a) := by
          rw [← zpow_add₀ (by norm_num), show (m : ℤ) + ((m : ℤ) - a) = 2 * (m : ℤ) - a by omega,
            zpow_sub₀ (by norm_num), show (-1 : ℝ) ^ (2 * (m : ℤ)) = 1 by rw [zpow_mul]; norm_num,
            one_div, show ((-1 : ℝ) ^ a)⁻¹ = (-1 : ℝ) ^ a by rw [← zpow_neg]; rw [show -a = a - 2 * a by omega,
              zpow_sub₀ (by norm_num), show (-1 : ℝ) ^ (2 * a) = 1 by rw [zpow_mul]; norm_num, div_one]]
        have hpb : (-1 : ℝ) ^ b = (-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - b) := by
          rw [← zpow_add₀ (by norm_num), show (m : ℤ) + ((m : ℤ) - b) = 2 * (m : ℤ) - b by omega,
            zpow_sub₀ (by norm_num), show (-1 : ℝ) ^ (2 * (m : ℤ)) = 1 by rw [zpow_mul]; norm_num,
            one_div, show ((-1 : ℝ) ^ b)⁻¹ = (-1 : ℝ) ^ b by rw [← zpow_neg]; rw [show -b = b - 2 * b by omega,
              zpow_sub₀ (by norm_num), show (-1 : ℝ) ^ (2 * b) = 1 by rw [zpow_mul]; norm_num, div_one]]
        have hdu : ((-1 : ℝ) ^ a * -v ((m : ℤ) - a) - (-1 : ℝ) ^ b * -v ((m : ℤ) - b)) ^ 2 =
            ((-1 : ℝ) ^ ((m : ℤ) - a) * v ((m : ℤ) - a) - (-1 : ℝ) ^ ((m : ℤ) - b) * v ((m : ℤ) - b)) ^ 2 := by
          rw [hpa, hpb]
          calc ((-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - a) * -v ((m : ℤ) - a) -
                  (-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - b) * -v ((m : ℤ) - b)) ^ 2
              = ((-1 : ℝ) ^ (m : ℤ)) ^ 2 *
                  ((-1 : ℝ) ^ ((m : ℤ) - a) * v ((m : ℤ) - a) - (-1 : ℝ) ^ ((m : ℤ) - b) * v ((m : ℤ) - b)) ^ 2 := by ring
            _ = ((-1 : ℝ) ^ ((m : ℤ) - a) * v ((m : ℤ) - a) - (-1 : ℝ) ^ ((m : ℤ) - b) * v ((m : ℤ) - b)) ^ 2 := by
                  rw [zpow_neg_one_sq, one_mul]
        nlinarith only [hsep, hdx, hdu]
      · -- At least one of `a, b` is strictly inside or crosses `[0, m]`!
        have hg_mid_lb : ∀ k : ℕ, k < m → 99 / 100 < gfm k := fun k hk => by
          dsimp [gfm]; rw [dif_pos hk]; exact rr_two_delta_gt_99 (hfm_d0 _) (hfm_d0 _)
        have hsum_mid : ∀ p q : ℤ, 0 ≤ p → p ≤ q → q ≤ (m : ℤ) →
            z q - z p = ∑ k ∈ Finset.Ico p.toNat q.toNat, gfm k := fun p q hp0 hpq hqm => by
          have hfp : z p = x 0 + ∑ k ∈ Finset.range p.toNat, gfm k := by
            dsimp [z]; by_cases h1 : p = 0
            · subst h1; simp
            · rw [if_neg (by omega)]; by_cases h2 : p < (m : ℤ)
              · rw [if_pos h2]
              · have he : p = (m : ℤ) := by omega
                subst he; rw [if_neg (lt_irrefl _), sub_self, sub_self, add_zero, Int.toNat_natCast]
          have hfq : z q = x 0 + ∑ k ∈ Finset.range q.toNat, gfm k := by
            dsimp [z]; by_cases h1 : q = 0
            · subst h1; simp
            · rw [if_neg (by omega)]; by_cases h2 : q < (m : ℤ)
              · rw [if_pos h2]
              · have he : q = (m : ℤ) := by omega
                subst he; rw [if_neg (lt_irrefl _), sub_self, sub_self, add_zero, Int.toNat_natCast]
          rw [hfp, hfq]
          have := Finset.sum_range_add_sum_Ico gfm (by omega : p.toNat ≤ q.toNat); linarith
        by_cases h1 : b = a + 1
        · subst h1
          have ha_lo : 0 ≤ a := by omega
          have hga : gap z a = rr (w a + w (a + 1)) := by
            rw [hgap a, if_neg (by omega), if_pos (by omega)]
            dsimp [gfm]; rw [dif_pos (by omega)]
            have hwa := hw_mid a.toNat (by omega)
            have hwa1 := hw_mid (a.toNat + 1) (by omega)
            rw [show (a.toNat : ℤ) = a by omega] at hwa
            rw [show ((a.toNat + 1 : ℕ) : ℤ) = a + 1 by omega] at hwa1
            rw [hwa, hwa1]
          have hdx : (z a - z (a + 1)) ^ 2 = rr (w a + w (a + 1)) ^ 2 := by
            unfold gap at hga; rw [show z a - z (a + 1) = -(z (a + 1) - z a) by ring, neg_sq, hga]
          have hdu : ((-1 : ℝ) ^ a * w a - (-1 : ℝ) ^ (a + 1) * w (a + 1)) ^ 2 = (w a + w (a + 1)) ^ 2 := by
            rw [zpow_neg_one_succ]
            calc _ = ((-1 : ℝ) ^ a) ^ 2 * (w a + w (a + 1)) ^ 2 := by ring
              _ = _ := by rw [zpow_neg_one_sq, one_mul]
          have hsum_le : |w a + w (a + 1)| ≤ 1 := by
            have hwa := hw_mid a.toNat (by omega)
            have hwa1 := hw_mid (a.toNat + 1) (by omega)
            rw [show (a.toNat : ℤ) = a by omega] at hwa
            rw [show ((a.toNat + 1 : ℕ) : ℤ) = a + 1 by omega] at hwa1
            rw [hwa, hwa1]
            exact (abs_add_le _ _).trans (by
              have hd1 := hfm_d0 ⟨a.toNat, by omega⟩
              have hd2 := hfm_d0 ⟨a.toNat + 1, by omega⟩
              unfold δ₀ at hd1 hd2; linarith)
          rw [hdx, hdu, rr_sq hsum_le]; linarith
        · -- `b ≥ a + 2`: show `1 ≤ z b - z a`!
          have hge1 : 1 ≤ z b - z a := by
            have hz_mono : ∀ p q : ℤ, p ≤ q → z p ≤ z q := fun p q hpq => by
              have := Finset.sum_nonneg (s := Finset.Ico p q) fun k _ => hg_nn k
              have htel : ∑ k ∈ Finset.Ico p q, gap z k = z q - z p := hard_sum_gap hpq
              linarith
            by_cases hmid2 : a + 2 ≤ b ∧ 0 ≤ a ∧ b ≤ (m : ℤ)
            · have hs := hsum_mid a b hmid2.2.1 (by omega) hmid2.2.2
              have hsub : ∑ k ∈ Finset.Ico a.toNat (a.toNat + 2), gfm k ≤ ∑ k ∈ Finset.Ico a.toNat b.toNat, gfm k :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) fun k _ _ => by
                  dsimp [gfm]; split_ifs; exact rr_nonneg _; norm_num
              rw [show a.toNat + 2 = (a.toNat + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top le_rfl] at hsub
              simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hsub
              linarith [hg_mid_lb a.toNat (by omega), hg_mid_lb (a.toNat + 1) (by omega)]
            · by_cases ha_neg : a < 0
              · have hgL : 7 / 10 < gap z (-1) := by
                  rw [hgap (-1), if_pos (by omega)]
                  have ha := hard_adj hx.1.1 (-1); rw [show (-1 : ℤ) + 1 = 0 by omega] at ha
                  have hrr : rr (u (-1) + u 0) ≤ gap x (-1) := by
                    rw [rr, ← Real.sqrt_sq (hx.1.1.1 (-1))]; exact Real.sqrt_le_sqrt (by linarith)
                  linarith [(rr_cap_plus_delta_gt_half (hx.2.2.1 (-1)) hu0_d0).resolve_right id]
                have hg0 : 99 / 100 < gap z 0 := by
                  rw [hgap 0, if_neg (by omega), if_pos (by omega)]; exact hg_mid_lb 0 (by omega)
                have h1' := hz_mono a (-1) (by omega)
                have h2' := hz_mono 1 b (by omega)
                unfold gap at hgL hg0; rw [show (-1 : ℤ) + 1 = 0 by omega] at hgL; linarith
              · have hb_gt : (m : ℤ) < b := by omega
                have hgR : 7 / 10 < gap z (m : ℤ) := by
                  rw [hgap (m : ℤ), if_neg (by omega), if_neg (lt_irrefl _), sub_self, show (0 : ℤ) - 1 = -1 by omega]
                  have ha := hard_adj hy.1.1 (-1); rw [show (-1 : ℤ) + 1 = 0 by omega] at ha
                  have hrr : rr (v (-1) + v 0) ≤ gap y (-1) := by
                    rw [rr, ← Real.sqrt_sq (hy.1.1.1 (-1))]; exact Real.sqrt_le_sqrt (by linarith)
                  linarith [(rr_cap_plus_delta_gt_half (hy.2.2.1 (-1)) hv0_d0).resolve_right id]
                have hgm1 : 99 / 100 < gap z ((m : ℤ) - 1) := by
                  rw [hgap ((m : ℤ) - 1), if_neg (by omega), if_pos (by omega), show ((m : ℤ) - 1).toNat = m - 1 by omega]
                  exact hg_mid_lb (m - 1) (by omega)
                have h1' := hz_mono a ((m : ℤ) - 1) (by omega)
                have h2' := hz_mono ((m : ℤ) + 1) b (by omega)
                unfold gap at hgR hgm1; rw [show (m : ℤ) - 1 + 1 = (m : ℤ) by omega] at hgm1; linarith
          have hsq1 : 1 ≤ (z a - z b) ^ 2 := by nlinarith only [hge1]
          linarith only [hsq1, sq_nonneg ((-1 : ℝ) ^ a * w a - (-1 : ℝ) ^ b * w b)]
  have hprice_zw : Price z w E := by
    refine ⟨hhard_zw, ?_⟩
    have hf1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop :=
      by rw [tendsto_atTop]; intro a; exact Filter.eventually_atTop.mpr ⟨(a, 0), fun _ h => h.1⟩
    have hf2 : Tendsto (fun p : ℕ × ℕ => p.2 - m) atTop atTop :=
      by rw [tendsto_atTop]; intro a; exact Filter.eventually_atTop.mpr ⟨(0, a + m), fun p hp => by have := hp.2; omega⟩
    have hlim := ((heLx.comp hf1).add_const (finE (u 0) (-v 0) m)).add (heLy.comp hf2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0, m)] with p hp
    dsimp only [Function.comp_def]
    have hp2 : m ≤ p.2 := hp.2
    have hsplit : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), edgeR z w i =
        (∑ i ∈ Finset.Ico (-(p.1 : ℤ)) 0, edgeR z w i + ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR z w i) +
        ∑ i ∈ Finset.Ico (m : ℤ) (p.2 : ℤ), edgeR z w i := by
      rw [← sum_Ico_int_consecutive (f := edgeR z w) (a := -(p.1 : ℤ)) (b := (0 : ℤ)) (c := (p.2 : ℤ)) (by omega) (by omega),
          ← sum_Ico_int_consecutive (f := edgeR z w) (a := (0 : ℤ)) (b := (m : ℤ)) (c := (p.2 : ℤ)) (by omega) (by omega)]
      ring
    rw [hsplit]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i hi => by
          have hi0 := (Finset.mem_Ico.mp hi).2
          unfold edgeR; rw [hgap i, if_pos hi0]; dsimp [w]; rw [if_pos (by omega), if_pos (by omega)]
      · unfold finE finF
        refine (Finset.sum_bij (fun (k : Fin m) _ => (k.val : ℤ))
          (fun k _ => Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun i hi => ⟨⟨i.toNat, by rw [Finset.mem_Ico] at hi; omega⟩, Finset.mem_univ _, by dsimp only; rw [Finset.mem_Ico] at hi; omega⟩)
          (fun k _ => by
            unfold edgeR edgeL; rw [hgap (k.val : ℤ), if_neg (by omega), if_pos (by omega)]
            dsimp [gfm]; rw [dite_eq_left k.isLt]
            have h1 := hw_mid k.val (by omega)
            have h2 := hw_mid (k.val + 1) (by omega)
            rw [show ((k.val + 1 : ℕ) : ℤ) = (k.val : ℤ) + 1 by omega] at h2
            have hc1 : k.castSucc = ⟨k.val, by omega⟩ := rfl
            have hc2 : k.succ = ⟨1 + k.val, by omega⟩ := Fin.ext (by simp; omega)
            rw [h1, h2, hc1, hc2]; dsimp [fm]; ring))
    · refine (Finset.sum_bij (fun i _ => (m : ℤ) - i - 1)
        (fun i hi => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨(m : ℤ) - j - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
        (fun i hi => by
          have him := (Finset.mem_Ico.mp hi).1
          unfold edgeR; rw [hgap i, if_neg (by omega), if_neg (by omega)]
          dsimp [w]; simp only [show ¬(i ≤ 0) by omega, show ¬(i < (m : ℤ)) by omega,
            show ¬(i + 1 ≤ 0) by omega, show ¬(i + 1 < (m : ℤ)) by omega, ↓reduceIte, ↓reduceDIte,
            show (m : ℤ) - (i + 1) = (m : ℤ) - i - 1 by omega, show (m : ℤ) - i - 1 + 1 = (m : ℤ) - i by omega]; ring)).symm
  have hodd_zw : Odd z w E := by
    refine ⟨hprice_zw, ?_, ?_⟩
    · refine hx.2.1.1.congr fun n => ?_
      rw [hgap (-(n : ℤ) - 1), if_pos (by omega)]; dsimp [w]; rw [if_pos (by omega)]
    · rw [← summable_nat_add_iff (m + 1)]
      have hg0 : Summable (fun n : ℕ => (gap y (-(n : ℤ) - 1) - 1 / 2) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (v (-(n : ℤ) - 1) - hVal)]) hy.2.1.1
      have hg : Summable (fun n : ℕ => (gap y (-(n : ℤ) - 1 - 1) - 1 / 2) ^ 2) :=
        ((summable_nat_add_iff 1).mpr hg0).congr fun n => by
          rw [show -(((n + 1 : ℕ) : ℤ)) - 1 = -(n : ℤ) - 1 - 1 by omega]
      have hu : Summable (fun n : ℕ => (v (-(n : ℤ) - 1) - hVal) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (gap y (-(n : ℤ) - 1) - 1 / 2)]) hy.2.1.1
      refine (hg.add hu).congr fun n => ?_
      rw [hgap ((n + (m + 1) : ℕ) : ℤ), if_neg (by omega), if_neg (by omega)]
      simp only [w, show ¬(((n + (m + 1) : ℕ) : ℤ) ≤ 0) by omega,
        show ¬(((n + (m + 1) : ℕ) : ℤ) < (m : ℤ)) by omega, ↓reduceIte, ↓reduceDIte]
      rw [show (m : ℤ) - ((n + (m + 1) : ℕ) : ℤ) - 1 = -(n : ℤ) - 1 - 1 by omega,
          show (m : ℤ) - ((n + (m + 1) : ℕ) : ℤ) = -(n : ℤ) - 1 by omega]; ring
  have hjoin_zw : join z w E := by
    refine ⟨hodd_zw, fun i => by
      dsimp [w]; split_ifs with h1 h2
      · exact hx.2.2.1 i
      · exact (hfm_d0 _).trans (by unfold δ₀; norm_num)
      · rw [abs_neg]; exact hy.2.2.1 _,
      fun j hj => by rw [hw_mid j hj]; exact hfm_d0 _,
      fun i hi => by
        refine ⟨by dsimp [z]; rw [if_pos hi], by dsimp [w]; rw [if_pos hi], ?_, ?_⟩
        · by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [hzm]; simp only [z, show ¬((m : ℤ) - i ≤ 0) by omega, show ¬((m : ℤ) - i < (m : ℤ)) by omega,
              show (m : ℤ) - ((m : ℤ) - i) = i by omega, ↓reduceIte, ↓reduceDIte]; ring
        · by_cases hi0 : i = 0
          · subst hi0; have hl : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
            rw [sub_zero, hw_mid m le_rfl, hl]; exact hfm.1.2.1
          · simp only [w, show ¬((m : ℤ) - i ≤ 0) by omega, show ¬((m : ℤ) - i < (m : ℤ)) by omega,
              show (m : ℤ) - ((m : ℤ) - i) = i by omega, ↓reduceIte, ↓reduceDIte]⟩
  have hleast : IsLeast {e : ℝ | ∃ z' w', join z' w' e} E := by
    refine ⟨⟨z, w, hjoin_zw⟩, fun E' ⟨z', w', ho', _, hmid', hagree'⟩ => ?_⟩
    obtain ⟨eL', eR0', heL', _, _⟩ := exists_left_right_price ho'.1 0
    obtain ⟨eLm', eRm', heLm', heRm', _⟩ := exists_left_right_price ho'.1 (m : ℤ)
    have hL_eq : eL' = eLx := tendsto_nhds_unique (heL'.congr fun p => Finset.sum_congr rfl fun i hi => by
      have hi0 := (Finset.mem_Ico.mp hi).2
      unfold edgeR gap
      rw [(hagree' i (by omega)).1, (hagree' (i + 1) (by omega)).1,
          (hagree' i (by omega)).2.1, (hagree' (i + 1) (by omega)).2.1]) heLx
    have hR_eq : eRm' = eLy := by
      have hbij : ∀ p : ℕ, ∑ i ∈ Finset.Ico (m : ℤ) ((m + p : ℕ) : ℤ), edgeR z' w' i =
          ∑ j ∈ Finset.Ico (-(p : ℤ)) 0, edgeR y v j := fun p =>
        Finset.sum_bij (fun i _ => (m : ℤ) - i - 1)
          (fun i hi => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨(m : ℤ) - j - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
          (fun i hi => by
            have him := (Finset.mem_Ico.mp hi).1
            unfold edgeR gap
            have h1 := (hagree' ((m : ℤ) - i) (by omega)).2.2.1
            have h2 := (hagree' ((m : ℤ) - (i + 1)) (by omega)).2.2.1
            have h3 := (hagree' ((m : ℤ) - i) (by omega)).2.2.2
            have h4 := (hagree' ((m : ℤ) - (i + 1)) (by omega)).2.2.2
            rw [show (m : ℤ) - ((m : ℤ) - i) = i by omega] at h1 h3
            rw [show (m : ℤ) - ((m : ℤ) - (i + 1)) = i + 1 by omega] at h2 h4
            rw [show (m : ℤ) - (i + 1) = (m : ℤ) - i - 1 by omega] at h2 h4
            have hdz : z' (i + 1) - z' i = y ((m : ℤ) - i) - y ((m : ℤ) - i - 1) := by linarith
            rw [hdz, h3, h4, show (m : ℤ) - i - 1 + 1 = (m : ℤ) - i by omega]; ring)
      have h1 := heRm'.comp (by rw [tendsto_atTop]; intro k; exact Filter.eventually_atTop.mpr ⟨k, fun p hp => by omega⟩ : Tendsto (fun p : ℕ => m + p) atTop atTop)
      exact tendsto_nhds_unique (h1.congr fun p => hbij p) heLy
    have hsum_eq : E' = eL' + (∑ i ∈ Finset.range m, edgeR z' w' (i : ℤ)) + eRm' := by
      have hc : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) (m : ℤ), edgeR z' w' i)
          atTop (nhds (eL' + ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR z' w' i)) :=
        (heL'.add_const _).congr' (Filter.eventually_atTop.mpr ⟨0, fun p _ => sum_Ico_int_consecutive (f := edgeR z' w') (a := -(p : ℤ)) (b := (0 : ℤ)) (c := (m : ℤ)) (by omega) (by omega)⟩)
      have hLm := tendsto_nhds_unique hc heLm'
      have hrew : ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR z' w' i = ∑ i ∈ Finset.range m, edgeR z' w' (i : ℤ) :=
        (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
          (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
          (fun _ _ => rfl)).symm
      obtain ⟨eLm2, eRm2, h1, h2, hs⟩ := exists_left_right_price ho'.1 (m : ℤ)
      rw [tendsto_nhds_unique h1 heLm', tendsto_nhds_unique h2 heRm'] at hs
      linarith
    let wv : Fin (m + 1) → ℝ := fun j => w' (j.val : ℤ)
    have hwv_adm : wv ∈ finAdm δ₁ (u 0) (-v 0) m :=
      ⟨by dsimp [wv]; exact (hagree' 0 le_rfl).2.1,
       by dsimp [wv]; have := (hagree' 0 le_rfl).2.2.2; simpa using this,
       fun j => (hmid' j.val (by omega)).trans δ₀_lt_δ₁.le⟩
    have hge_E : finE (u 0) (-v 0) m ≤ ∑ i ∈ Finset.range m, edgeR z' w' (i : ℤ) :=
      (hfm.2 hwv_adm).trans (by
        unfold finF; dsimp only [wv]
        simp_rw [Fin.val_castSucc, Fin.val_succ]
        rw [Fin.sum_univ_eq_sum_range (fun i => edgeL (w' (i : ℤ)) (w' ((i + 1 : ℕ) : ℤ))) m]
        exact Finset.sum_le_sum fun i _ => by
          unfold edgeL edgeR
          have ha := hard_adj ho'.1.1 (i : ℤ)
          have hrr : rr (w' (i : ℤ) + w' ((i : ℤ) + 1)) ≤ gap z' (i : ℤ) := by
            rw [rr, ← Real.sqrt_sq (ho'.1.1.1 (i : ℤ))]; exact Real.sqrt_le_sqrt (by linarith)
          push_cast; linarith)
    dsimp [E]; linarith
  have hE_as : |E - 2 * sigma - ampA (u 0) * ampA (v 0) * qPow m| ≤ 10 ^ 7 * (m : ℝ) * qPow m ^ 2 := by
    have hA_neg : ampA (-v 0) = -ampA (v 0) := ampA_props.2.2.1 (v 0)
    have hH_neg : halfH (-v 0) = halfH (v 0) := halfH_neg hv0_d1
    have hrew : E - 2 * sigma - ampA (u 0) * ampA (v 0) * qPow m =
        finE (u 0) (-v 0) m - halfH (u 0) - halfH (-v 0) + ampA (u 0) * ampA (-v 0) * qPow m := by
      dsimp [E]; rw [hA_neg]; linarith
    rw [hrew]
    exact finP_midpoint_asymp (u 0) (-v 0) hu0_d0 hnv0_d0 m hm
  have hdisp := join_disp_bound hm hu0_d0 hnv0_d0
  have hzd_eq : (m : ℝ) - (z (m : ℤ) - z 0) = (m : ℝ) - ∑ k ∈ Finset.range m, gfm k := by
    rw [hzm, show z 0 = x 0 by dsimp [z]]; ring
  refine ⟨z, w, E, hjoin_zw, hleast, hE_as, ?_, ?_⟩
  · rw [hzd_eq]; exact hdisp.1
  · rw [hzd_eq]; simpa only [neg_sq] using hdisp.2

/-! ### Compactness of `mark a` and existence of `opt` chains with `u 0 > 0` -/

lemma exists_mark_nonempty :
    ∃ a : ℝ, 0 < a ∧ ∃ x u, (Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) ∧ a ≤ u 0 := by
  obtain ⟨x, u, hp, ht⟩ := ds_isLeast.1
  have hcap : cap u := fun k => by
    have hlt := opt_u_lt_sqrt hp ht k
    rw [abs_of_pos hlt.1]
    exact hlt.2.le.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  obtain ⟨_, huR⟩ := tail_right_tendsto ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huR δ₀ δ₀_pos
  let s : ℤ := 2 * (((N : ℤ) + 1) / 2)
  let x' : ℤ → ℝ := fun k => x (k + s)
  let u' : ℤ → ℝ := fun k => u (k + s)
  have hp' : Price x' u' sigma := price_ishift hp s
  have ht' : Tail x' u' (1 / 2) hVal 1 0 := tail_ishift ht s
  have hδ' : ∀ i : ℕ, |u' (i : ℤ)| ≤ δ₀ := fun i => by
    have h1 := hN ((i : ℤ) + s).toNat (by omega)
    rw [show (((i : ℤ) + s).toNat : ℤ) = (i : ℤ) + s by omega, Real.dist_eq, sub_zero] at h1
    exact h1.le
  refine ⟨u' 0, opt_u_pos hp' ht' 0, x', u', ⟨hp', ht', fun k => hcap (k + s), hδ'⟩, le_rfl⟩

/-- Compactness of near-optimal DS chains with `cap u`, `∀ i : ℕ, |u i| ≤ δ₀`, and `u 0 ≥ a > 0`:
    every sequence with `e_n → sigma` has a subsequence with `u_n 0 → b` where `b` is attained by some `opt` chain! -/
lemma opt_wing_subseq {a : ℝ} (ha : 0 < a)
    (x u : ℕ → ℤ → ℝ) (e : ℕ → ℝ)
    (hp : ∀ n, Price (x n) (u n) (e n))
    (ht : ∀ n, Tail (x n) (u n) (1 / 2) hVal 1 0)
    (hcap : ∀ n, cap (u n))
    (hδ : ∀ n, ∀ i : ℕ, |u n (i : ℤ)| ≤ δ₀)
    (hge : ∀ n, a ≤ u n 0)
    (he_lim : Tendsto e atTop (nhds sigma)) :
    ∃ (φ : ℕ → ℕ) (xstar ustar : ℤ → ℝ),
      StrictMono φ ∧
      Tendsto (fun n => u (φ n) 0) atTop (nhds (ustar 0)) ∧
      Price xstar ustar sigma ∧ Tail xstar ustar (1 / 2) hVal 1 0 ∧
      cap ustar ∧ (∀ i : ℕ, |ustar (i : ℤ)| ≤ δ₀) ∧ a ≤ ustar 0 := by
  obtain ⟨K, _, ε₀, _, hε₀, hu15⟩ := u15_exit_marker
  obtain ⟨ε_cap, hε_cap, hsq_cap⟩ := ds_cap_implies_sqrt_cap
  obtain ⟨B, ε₁, hε₁, hdiam⟩ := ds_bad_diam_bound
  obtain ⟨R, εR, hεR, hfar⟩ := ds_far_good (δ := 1 / 200) (by norm_num) (by norm_num)
  -- Pick `J : ℕ` so `2 * δ₀ * qPow J < a`.
  have hJ_ex : ∃ J : ℕ, 2 * δ₀ * qPow J < a := by
    have hq0 : Tendsto qPow atTop (nhds 0) := by
      have hrew : qPow = fun n : ℕ => (1 / 3 : ℝ) ^ n := funext fun n => by
        unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [hrew]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ((hq0.const_mul (2 * δ₀)).eventually (gt_mem_nhds (by linarith))).exists
  obtain ⟨J, hJ⟩ := hJ_ex
  -- Pick `εm` small enough that every `n ≥ N0` has `j ∈ [-(K + J + 1), R + B]`.
  set gap_a := a - 2 * δ₀ * qPow J
  have hgap_a : 0 < gap_a := by dsimp [gap_a]; linarith
  set εm := min ε₀ (min ε_cap (min ε₁ (min εR ((1 / 10 : ℝ) * gap_a ^ 2))))
  have hεm : 0 < εm := lt_min hε₀ (lt_min hε_cap (lt_min hε₁ (lt_min hεR (by positivity))))
  obtain ⟨N0, hN0⟩ := (he_lim.eventually (gt_mem_nhds (by linarith : sigma < sigma + εm))).exists_forall_of_atTop
  have hloc_ev : ∃ M : ℕ, ∀ᶠ n in atTop, ∃ j : ℤ, isBad (1 / 100) (x n) (u n) j ∧ |j| ≤ (M : ℤ) := by
    refine ⟨max (K + J + 1) (R + B), Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩⟩
    have he_lt := hN0 n hn
    have he0' : e n ≤ sigma + ε₀ := by linarith [he_lt, show εm ≤ ε₀ from min_le_left _ _]
    have hecap' : e n ≤ sigma + ε_cap := by linarith [he_lt, show εm ≤ ε_cap from (min_le_right _ _).trans (min_le_left _ _)]
    have he1' : e n ≤ sigma + ε₁ := by linarith [he_lt, show εm ≤ ε₁ from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))]
    have heR' : e n ≤ sigma + εR := by linarith [he_lt, show εm ≤ εR from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
    have hegap' : e n < sigma + (1 / 10 : ℝ) * gap_a ^ 2 := by
      linarith [he_lt, show εm ≤ (1 / 10 : ℝ) * gap_a ^ 2 from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
    have hsq := hsq_cap (x n) (u n) (e n) (hp n) (ht n) (hcap n) hecap'
    obtain ⟨j, hns, hnd, hb1, hb2⟩ := exists_bad_edge_of_diff_tails (ht n)
      (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (η := 1 / 100) (by norm_num) (by norm_num)
    have hjb : isBad (1 / 100) (x n) (u n) j := ⟨fun hS => by
      rcases hb1 with h | h | h; linarith [hS.1]; linarith [hS.2.1]; linarith [hS.2.2],
      fun hD => by
        rcases hb2 with h | h | h | h; linarith [hD.1]; linarith [hD.2.1]; linarith [hD.2.2.1]; linarith [hD.2.2.2]⟩
    refine ⟨j, hjb, abs_le.mpr ⟨?_, ?_⟩⟩
    · -- Lower bound `j ≥ -(K + J + 1)` via `wing_attach_ds_lb` + `edgeL_strong_convex`!
      by_contra hlt; push Not at hlt
      set i0 : ℤ := j + (K : ℤ)
      set m : ℕ := (-i0).toNat
      have hm_gt : J < m := by omega
      have htail_d0 : ∀ k : ℤ, i0 ≤ k → |u n k| ≤ δ₀ := fun k hk =>
        ((hu15 (x n) (u n) (e n) (hp n) (ht n) hsq he0' j hjb).1 k hk).1
      have hi0_d0 : |u n i0| ≤ δ₀ := htail_d0 i0 le_rfl
      have hi0_d1 : |u n i0| ≤ δ₁ := hi0_d0.trans δ₀_lt_δ₁.le
      obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price (hp n) i0
      let s0 : ℤ := 2 * (i0 / 2)
      -- Use `wing_attach_ds_lb` directly on `price_shift (hp n) i0` (flip sign if `i0` is odd)!
      have hL_lb : sigma ≤ eL + halfH (u n i0) := by
        let xsh : ℤ → ℝ := fun k => x n (k + i0)
        let ush : ℤ → ℝ := fun k => u n (k + i0)
        have hpsh : Price xsh ush (e n) := price_ishift (hp n) i0
        have htsh : Tail xsh ush (1 / 2) hVal 1 0 := tail_ishift (ht n) i0
        have heLsh : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xsh ush k) atTop (nhds eL) := by
          have hbij : ∀ p : ℕ, ∑ k ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xsh ush k =
              ∑ k ∈ Finset.Ico (i0 - (p : ℤ)) i0, edgeR (x n) (u n) k := fun p =>
            Finset.sum_bij (fun k _ => k + i0)
              (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
              (fun _ _ _ _ h => by omega)
              (fun t ht => ⟨t - i0, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht; omega), by omega⟩)
              (fun k _ => by
                unfold edgeR gap; dsimp [xsh, ush]
                rw [show k + 1 + i0 = k + i0 + 1 by omega])
          have h1 := heL.comp (tendsto_atTop.mpr fun q => Filter.eventually_atTop.mpr ⟨q + i0.natAbs, fun p hp => by omega⟩ :
            Tendsto (fun p : ℕ => ((p : ℤ) - i0).toNat) atTop atTop)
          refine h1.congr' (Filter.eventually_atTop.mpr ⟨i0.natAbs, fun p hp => ?_⟩)
          dsimp only [Function.comp_def]; rw [hbij p]; congr 1; ext t; simp only [Finset.mem_Ico]; omega
        have hlb := (wing_attach_ds_lb hpsh.1 (fun k => hcap n _)
          (abs_of_pos hVal_pos) heLsh htsh.1 (by simpa [ush] using hi0_d0)).1
        simpa [ush] using hlb
      let w : ℕ → ℝ := fun k => u n (i0 + (k : ℤ))
      have hw_adm : w ∈ halfAdm δ₁ (u n i0) :=
        ⟨by simp [w], fun k => (htail_d0 _ (by omega)).trans δ₀_lt_δ₁.le, by
          have htR := (tail_ishift (ht n) i0).2
          refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
            (fun k => by
              have hw_eq : u n ((k : ℤ) + i0) = w k := by dsimp [w]; congr 1; omega
              rw [← hw_eq]; simp only [sub_zero]; linarith [sq_nonneg (gap (fun t => x n (t + i0)) (k : ℤ) - 1)])
            htR⟩
      have hE_le : halfE w ≤ eR := by
        refine (halfE_summable hw_adm.2.1 hw_adm.2.2).tsum_le_of_sum_range_le fun N => ?_
        have h1 := heR.comp (tendsto_atTop.mpr fun q => Filter.eventually_atTop.mpr ⟨q + i0.natAbs, fun p hp => by omega⟩ :
          Tendsto (fun p : ℕ => ((p : ℤ) + i0).toNat) atTop atTop)
        refine ge_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨N + i0.natAbs, fun q hNq => ?_⟩)
        dsimp only [Function.comp_def]
        rw [show ((((q : ℤ) + i0).toNat : ℕ) : ℤ) = i0 + (q : ℤ) by omega]
        have hrew : ∑ k ∈ Finset.Ico i0 (i0 + (q : ℤ)), edgeR (x n) (u n) k = ∑ k ∈ Finset.range q, edgeR (x n) (u n) (i0 + (k : ℤ)) :=
          (Finset.sum_bij (fun (k : ℕ) _ => i0 + (k : ℤ))
            (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun t ht => ⟨(t - i0).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at ht; omega), by rw [Finset.mem_Ico] at ht; omega⟩)
            (fun _ _ => rfl)).symm
        rw [hrew]
        calc ∑ k ∈ Finset.range N, edgeL (w k) (w (k + 1))
            ≤ ∑ k ∈ Finset.range q, edgeL (w k) (w (k + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ =>
                le_trans (by positivity) (edgeL_bounds (hw_adm.2.1 k) (hw_adm.2.1 (k + 1))).1
          _ ≤ ∑ k ∈ Finset.range q, edgeR (x n) (u n) (i0 + (k : ℤ)) :=
              Finset.sum_le_sum fun k _ => by
                unfold edgeL edgeR; dsimp [w]
                have ha' := hard_adj (hp n).1 (i0 + (k : ℤ))
                have hrr : rr (u n (i0 + (k : ℤ)) + u n (i0 + (k : ℤ) + 1)) ≤ gap (x n) (i0 + (k : ℤ)) := by
                  rw [rr, ← Real.sqrt_sq ((hp n).1.1 _)]; exact Real.sqrt_le_sqrt (by linarith)
                rw [show i0 + ((k : ℤ) + 1) = i0 + (k : ℤ) + 1 by omega]; linarith
      set s := halfMin (u n i0)
      have hs := halfMin_spec hi0_d1
      have hbd_d : ∀ i : ℕ, |dL1 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) ∧
          |dL2 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) := fun i => by
        have hsum_le : |s i + s (i + 1)| ≤ 1 / 8 :=
          (abs_add_le _ _).trans (by
            have h1 := hs.1.2.1 i; have h2 := hs.1.2.1 (i + 1)
            have hd1 : δ₁ = 1 / 16 := rfl; linarith)
        have hg := (gFun_diff_bounds hsum_le (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
        rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at hg
        have hgl : |gFun (s i + s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) :=
          hg.trans (by linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))])
        exact ⟨by unfold dL1; have := abs_sub (s i) ((3 / 8) * gFun (s i + s (i + 1)))
                  rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
                  linarith [hgl, abs_nonneg (s i), abs_nonneg (s (i + 1))],
               by unfold dL2; have := abs_sub (s (i + 1)) ((3 / 8) * gFun (s i + s (i + 1)))
                  rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
                  linarith [hgl, abs_nonneg (s i), abs_nonneg (s (i + 1))]⟩
      have hsu1 : Summable (fun i => dL1 (s i) (s (i + 1)) * (w i - s i)) :=
        Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (w i ^ 2 + s i ^ 2)))
          (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add (hw_adm.2.2.add hs.1.2.2)).mul_left 4)
          fun i => by
            rw [Real.norm_eq_abs, abs_mul]
            have hm := mul_le_mul (hbd_d i).1 (abs_sub (w i) (s i)) (abs_nonneg _) (by positivity)
            nlinarith only [hm,
              sq_nonneg (|s i| - |w i|), sq_nonneg (|s (i + 1)| - |w i|),
              sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (w i),
              abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (w i)]
      have hsu2 : Summable (fun i => dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) :=
        Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (w (i + 1) ^ 2 + s (i + 1) ^ 2)))
          (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add
            (((summable_nat_add_iff 1).mpr hw_adm.2.2).add ((summable_nat_add_iff 1).mpr hs.1.2.2))).mul_left 4)
          fun i => by
            rw [Real.norm_eq_abs, abs_mul]
            have hm := mul_le_mul (hbd_d i).2 (abs_sub (w (i + 1)) (s (i + 1))) (abs_nonneg _) (by positivity)
            nlinarith only [hm,
              sq_nonneg (|s i| - |w (i + 1)|), sq_nonneg (|s (i + 1)| - |w (i + 1)|),
              sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (w (i + 1)),
              abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (w (i + 1))]
      have hlin0 : ∑' i : ℕ, (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) = 0 := by
        have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
            (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) =
            dL2 (s (N - 1)) (s N) * (w N - s N) * (if 0 < N then 1 else 0) := fun N => by
          induction N with
          | zero => simp
          | succ r ih =>
            rw [Finset.sum_range_succ, ih]
            cases r with
            | zero => simp [show w 0 = s 0 from hw_adm.1.trans hs.1.1.symm]
            | succ k =>
              have hEL := halfMin_EL hi0_d1 (j := k + 1) (by omega)
              simp only [Nat.succ_pos, ↓reduceIte, mul_one, show k + 1 + 1 - 1 = k + 1 by omega,
                show k + 1 - 1 = k by omega]
              have hEL' : dL2 (s k) (s (k + 1)) + dL1 (s (k + 1)) (s (k + 1 + 1)) = 0 := by
                unfold dL1 dL2
                have : halfMin (u n i0) = s := rfl; rw [this, show k + 1 - 1 = k by omega] at hEL; linarith
              linear_combination hEL' * (w (k + 1) - s (k + 1))
        have h0' : Tendsto (fun N : ℕ => dL2 (s (N - 1)) (s N) * (w N - s N) * (if 0 < N then 1 else 0)) atTop (nhds 0) := by
          refine (hsu2.tendsto_atTop_zero.comp (tendsto_atTop.mpr fun q => Filter.eventually_atTop.mpr ⟨q + 1, fun N hN => by omega⟩ :
            Tendsto (fun N : ℕ => N - 1) atTop atTop)).congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          dsimp only [Function.comp_def]; rw [if_pos (by omega), mul_one, show N - 1 + 1 = N by omega]
        exact tendsto_nhds_unique (hsu1.add hsu2).hasSum.tendsto_sum_nat (h0'.congr fun N => (hpart N).symm)
      have hsc_sum : Summable (fun i : ℕ => (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2)) :=
        (((hw_adm.2.2.add hs.1.2.2).mul_left 2).add (((summable_nat_add_iff 1).mpr (hw_adm.2.2.add hs.1.2.2)).mul_left 2) |>.of_nonneg_of_le
          (fun _ => by positivity) fun i => by nlinarith only [sq_nonneg (w i + s i), sq_nonneg (w (i + 1) + s (i + 1))]).mul_left (1 / 10)
      have hsc : ∑' i : ℕ, (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2) ≤ halfE w - halfH (u n i0) := by
        have hpt : ∀ i : ℕ, (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2) ≤
            (edgeL (w i) (w (i + 1)) - edgeL (s i) (s (i + 1))) -
            (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) :=
          fun i => by
            have := (edgeL_strong_convex (hs.1.2.1 i) (hs.1.2.1 (i + 1)) (hw_adm.2.1 i) (hw_adm.2.1 (i + 1))).1
            linarith
        have h1 := hsc_sum.tsum_le_tsum hpt (((halfE_summable hw_adm.2.1 hw_adm.2.2).sub
          (halfE_summable hs.1.2.1 hs.1.2.2)).sub (hsu1.add hsu2))
        rw [Summable.tsum_sub ((halfE_summable hw_adm.2.1 hw_adm.2.2).sub (halfE_summable hs.1.2.1 hs.1.2.2)) (hsu1.add hsu2),
            Summable.tsum_sub (halfE_summable hw_adm.2.1 hw_adm.2.2) (halfE_summable hs.1.2.1 hs.1.2.2), hlin0, sub_zero] at h1
        exact h1
      have hterm := (hsc_sum.le_tsum m fun _ _ => by positivity).trans hsc
      have hwm : w m = u n 0 := by dsimp [w]; congr 1; omega
      have hsm_bd : |s m| ≤ 2 * δ₀ * qPow J :=
        (halfMin_decay hi0_d1 m).trans (mul_le_mul (by linarith) (qPow_anti hm_gt.le) (qPow_pos m).le (by linarith [δ₀_pos]))
      have hdiff_ge : gap_a ≤ w m - s m := by
        dsimp [gap_a]; rw [hwm]; linarith [hge n, (abs_le.mp hsm_bd).2]
      have hsq_ge : gap_a ^ 2 ≤ (w m - s m) ^ 2 := by nlinarith only [hdiff_ge, hgap_a]
      nlinarith only [hterm, hsq_ge, sq_nonneg (w (m + 1) - s (m + 1)), hL_lb, hE_le, hsum, hegap']
    · -- Upper bound `j ≤ R + B` via `hfar` + `hdiam`!
      by_contra hgt; push Not at hgt
      have hD0 := (hfar (x n) (u n) (e n) (hp n) (ht n) hsq heR').2 0 fun j' hj' => by
        have hd := (hdiam (x n) (u n) (e n) (hp n) (ht n) hsq he1').2.1 j' j hj' hjb
        have := (abs_le.mp hd).1; omega
      have h1 := (abs_lt.mp hD0.1.2.1).1
      rw [abs_of_pos hD0.2] at h1
      have h2 := (abs_le.mp (hδ n 0)).2
      rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h2
      unfold δ₀ at h2; linarith [hVal_ge]
  -- The rest of `opt_wing_subseq` follows cleanly from `hloc_ev` + `ds_subseq_limit`!
  obtain ⟨M, hM_ev⟩ := hloc_ev
  obtain ⟨N1', hN1'⟩ := hM_ev.exists_forall_of_atTop
  set N1 := max N0 N1'
  let x1 : ℕ → ℤ → ℝ := fun n k => x (n + N1) k - x (n + N1) 0
  let u1 : ℕ → ℤ → ℝ := fun n k => u (n + N1) k
  let e1 : ℕ → ℝ := fun n => e (n + N1)
  obtain ⟨φ0, xstar, ustar, hφ0, hlim, hp_star, ht_star, _⟩ :=
    ds_subseq_limit x1 u1 e1
      (fun n => by simpa only [← sub_eq_add_neg] using price_hshift (hp (n + N1)) (-x (n + N1) 0))
      (fun n => by
        have hgap_eq : ∀ k : ℤ, gap (x1 n) k = gap (x (n + N1)) k := fun k => by unfold gap; dsimp [x1]; ring
        exact ⟨(ht (n + N1)).1.congr fun k => by rw [hgap_eq], (ht (n + N1)).2.congr fun k => by rw [hgap_eq]⟩)
      (fun n k => by
        have hecap_n : e (n + N1) ≤ sigma + ε_cap := by
          have := hN0 (n + N1) (by omega)
          linarith [show εm ≤ ε_cap from (min_le_right _ _).trans (min_le_left _ _)]
        exact hsq_cap (x (n + N1)) (u (n + N1)) (e (n + N1)) (hp (n + N1)) (ht (n + N1)) (hcap (n + N1)) hecap_n k)
      (he_lim.comp (tendsto_add_atTop_nat N1))
      (fun n => by dsimp [x1]; ring)
      (fun n => by
        obtain ⟨j, hj, hjb⟩ := hN1' (n + N1) (by omega)
        refine ⟨j, ?_, hjb⟩
        unfold isBad isGoodS isGoodD at hj ⊢
        have hg : gap (x1 n) j = gap (x (n + N1)) j := by unfold gap; dsimp [x1]; ring
        rw [hg]; exact hj)
  refine ⟨fun n => φ0 n + N1, xstar, ustar, fun i j hij => Nat.add_lt_add_right (hφ0 hij) N1,
    (hlim 0).2, hp_star, ht_star,
    fun k => le_of_tendsto (hlim k).2.abs (Filter.eventually_atTop.mpr ⟨0, fun n _ => hcap _ k⟩),
    fun i => le_of_tendsto (hlim (i : ℤ)).2.abs (Filter.eventually_atTop.mpr ⟨0, fun n _ => hδ _ i⟩),
    ge_of_tendsto (hlim 0).2 (Filter.eventually_atTop.mpr ⟨0, fun n _ => hge _⟩)⟩

lemma mark_compact {a : ℝ} (ha : 0 < a) :
    IsCompact {b : ℝ | a ≤ b ∧ ∃ x u, (Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) ∧ u 0 = b} := by
  set S := {b : ℝ | a ≤ b ∧ ∃ x u, (Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) ∧ u 0 = b}
  have hsub : S ⊆ Set.Icc a δ₀ := fun b ⟨hab, _, u, hopt, hu0⟩ =>
    ⟨hab, by have := hopt.2.2.2 0; simpa [hu0] using (le_abs_self _).trans this⟩
  refine IsCompact.of_isClosed_subset isCompact_Icc ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro bs b hbs hlim
  choose x u hopt hu0 using fun n => (hbs n).2
  obtain ⟨φ, xstar, ustar, hφ, hlim', hp_s, ht_s, hcap_s, hδ_s, ha_s⟩ :=
    opt_wing_subseq ha x u (fun _ => sigma) (fun n => (hopt n).1) (fun n => (hopt n).2.1)
      (fun n => (hopt n).2.2.1) (fun n => (hopt n).2.2.2) (fun n => by rw [hu0 n]; exact (hbs n).1)
      tendsto_const_nhds
  have hb_eq : ustar 0 = b := by
    have h1 : Tendsto (fun n => bs (φ n)) atTop (nhds b) := hlim.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun n => bs (φ n)) atTop (nhds (ustar 0)) := hlim'.congr fun n => hu0 (φ n)
    exact tendsto_nhds_unique h2 h1
  exact ⟨hb_eq ▸ ha_s, xstar, ustar, ⟨hp_s, ht_s, hcap_s, hδ_s⟩, hb_eq⟩

/-! ### `(U17)`: Sharp wetting limit -/

lemma sigma_alpha_limit {a : ℝ} (ha : 0 < a)
    (hne : {b : ℝ | a ≤ b ∧ ∃ x u, (Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) ∧ u 0 = b}.Nonempty) :
    let mark := {b : ℝ | a ≤ b ∧ ∃ x u, (Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) ∧ u 0 = b}
    let costs := fun (m : ℕ) (exactTail : Bool) => {e : ℝ | ∃ x u,
      Odd x u e ∧ cap u ∧ (∀ j : ℕ, j ≤ m → |u (j : ℤ)| ≤ δ₀) ∧ a ≤ u 0 ∧ u (m : ℤ) ≤ -a ∧ (exactTail = true → Pure x u)}
    IsCompact mark ∧
    ∃ b : ℝ, 0 < b ∧ IsLeast ((fun z => (ampA z) ^ 2) '' mark) b ∧
    ∀ exactTail : Bool, (∀ᶠ m in atTop, (costs m exactTail).Nonempty) ∧
      Tendsto (fun m : ℕ => (3 : ℝ) ^ m * (sInf (costs m exactTail) - 2 * sigma)) atTop (nhds b) := by
  intro mark costs
  have hcomp := mark_compact ha
  have hcont : Continuous (fun z : ℝ => (ampA z) ^ 2) := ampA_props.1.pow 2
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  set b := (ampA z0) ^ 2
  have hb_pos : 0 < b := by
    have hA0 : ampA 0 = 0 := by have := ampA_props.2.2.1 0; rw [neg_zero] at this; linarith
    have hAz0 : 0 < ampA z0 := hA0 ▸ ampA_props.2.1 (lt_of_lt_of_le ha hz0_mem.1)
    exact sq_pos_of_pos hAz0
  have hb_least : IsLeast ((fun z => (ampA z) ^ 2) '' mark) b :=
    ⟨⟨z0, hz0_mem, rfl⟩, fun y ⟨z, hz, hy⟩ => hy ▸ hz0_min hz⟩
  obtain ⟨x0, u0, hopt0, hu0_eq⟩ := hz0_mem.2
  -- Upper bound for any `m ≥ 1` and `exactTail : Bool`!
  have hup_pt : ∀ (exactTail : Bool) (m : ℕ), 1 ≤ m →
      ∃ E ∈ costs m exactTail, E ≤ 2 * sigma + b * qPow m + (10 ^ 7 * (m : ℝ) + 1) * qPow m ^ 2 := by
    intro exactTail m hm
    obtain ⟨z, w, E, ⟨ho, hcw, hmw, hagree⟩, _, hEas, _, _⟩ := join_upper_asymp x0 u0 x0 u0 hopt0 hopt0 hm
    have hw0 : a ≤ w 0 := by rw [(hagree 0 le_rfl).2.1, hu0_eq]; exact hz0_mem.1
    have hwm : w (m : ℤ) ≤ -a := by
      have := (hagree 0 le_rfl).2.2.2; simp [hu0_eq] at this; linarith [hz0_mem.1]
    have hE_ub : E ≤ 2 * sigma + b * qPow m + 10 ^ 7 * (m : ℝ) * qPow m ^ 2 := by
      have := (abs_le.mp hEas).2; rw [hu0_eq] at this; dsimp [b]; linarith
    cases exactTail
    · exact ⟨E, ⟨z, w, ho, hcw, hmw, hw0, hwm, fun h => by cases h⟩,
        hE_ub.trans (by nlinarith only [sq_nonneg (qPow m)])⟩
    · set η : ℝ := min (1 / 100) (qPow m ^ 2 / 6)
      have hη0 : 0 < η := lt_min (by norm_num) (div_pos (pow_pos (qPow_pos m) 2) (by norm_num))
      have hη1 : η ≤ 1 / 100 := min_le_left _ _
      have hηq : 6 * η ≤ qPow m ^ 2 := by linarith [min_le_right (1 / 100) (qPow m ^ 2 / 6)]
      obtain ⟨hgL, huL⟩ := tail_left_tendsto ho.2
      obtain ⟨hgR, huR⟩ := tail_right_tendsto ho.2
      have hle_z := left_price_tendsto_zero ho.1
      have hre_z := right_price_tendsto_zero ho.1
      have hevL : ∃ N : ℕ, 1 ≤ N ∧ 1 / 2 - η ≤ gap z (-(N : ℤ)) ∧ |w (-(N : ℤ)) - hVal| ≤ η ∧
          |Classical.choose (exists_left_right_price ho.1 (-(N : ℤ)))| ≤ η := by
        have h1 := (Metric.tendsto_atTop.mp hgL η hη0)
        have h2 := (Metric.tendsto_atTop.mp huL η hη0)
        have h3 := (Metric.tendsto_atTop.mp hle_z η hη0)
        obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2; obtain ⟨N3, hN3⟩ := h3
        set N := max (max N1 N2) N3 + 1
        refine ⟨N, by omega, ?_, ?_, ?_⟩
        · have := hN1 (N - 1) (by omega); rw [show -((N - 1 : ℕ) : ℤ) - 1 = -(N : ℤ) by omega, Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        · have := hN2 (N - 1) (by omega); rw [show -((N - 1 : ℕ) : ℤ) - 1 = -(N : ℤ) by omega, Real.dist_eq] at this
          exact this.le
        · have := hN3 N (by omega); rw [Real.dist_eq, sub_zero] at this; exact this.le
      obtain ⟨NL, hNL1, hgL', huL', heL_bd⟩ := hevL
      obtain ⟨eL1, eR1, heL1, heR1, hsum1⟩ := exists_left_right_price ho.1 (-(NL : ℤ))
      have heL1_eq : eL1 = Classical.choose (exists_left_right_price ho.1 (-(NL : ℤ))) := by
        obtain ⟨_, h1', _, _⟩ := Classical.choose_spec (exists_left_right_price ho.1 (-(NL : ℤ)))
        exact tendsto_nhds_unique heL1 h1'
      obtain ⟨E1, hp1, hE1_le, ht1, hagree1, hcap1, _⟩ :=
        patchL_pureD_price_tail ho.1.1 (-(NL : ℤ)) hη0 hη1 hgL' huL' heR1 ho.2.2
      let z1 : ℤ → ℝ := fun k => if k < -(NL : ℤ) then z (-(NL : ℤ)) - (1 / 2 + 2 * η) - ((-(NL : ℤ) - 1 - k : ℤ) : ℝ) / 2 else z k
      let w1 : ℤ → ℝ := fun k => if k < -(NL : ℤ) then hVal else w k
      have hp1' : Price z1 w1 E1 := hp1
      have hcap_w1 : cap w1 := fun k => by
        have hh614 : hVal ≤ 614 / 1000 := by
          have : hVal ^ 2 ≤ (614 / 1000 : ℝ) ^ 2 := by rw [hVal_sq]; norm_num
          nlinarith only [hVal_pos, this]
        exact (hcap1 k).trans (max_le (hcw k) hh614)
      have hevR : ∃ N : ℕ, m + 1 ≤ N ∧ 1 / 2 - η ≤ gap z1 ((N : ℤ) - 1) ∧ |w1 (N : ℤ) - (-hVal)| ≤ η ∧
          |Classical.choose (Classical.choose_spec (exists_left_right_price hp1' (N : ℤ)))| ≤ η := by
        obtain ⟨hgR1, huR1⟩ := tail_right_tendsto ht1
        have hre1 := right_price_tendsto_zero hp1'
        obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hgR1 η hη0
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huR1 η hη0
        obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hre1 η hη0
        set N := max (max N1 N2) (max N3 (m + 1)) + 1
        refine ⟨N, by omega, ?_, ?_, ?_⟩
        · have := hN1 (N - 1) (by omega); rw [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega, Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        · have := hN2 N (by omega); rw [Real.dist_eq] at this; exact this.le
        · have := hN3 N (by omega); rw [Real.dist_eq, sub_zero] at this; exact this.le
      obtain ⟨NR, hNR1, hgR', huR', heR_bd⟩ := hevR
      obtain ⟨eL2, eR2, heL2, heR2, hsum2⟩ := exists_left_right_price hp1' (NR : ℤ)
      have heR2_eq : eR2 = Classical.choose (Classical.choose_spec (exists_left_right_price hp1' (NR : ℤ))) := by
        obtain ⟨_, h2', _⟩ := Classical.choose_spec (Classical.choose_spec (exists_left_right_price hp1' (NR : ℤ)))
        exact tendsto_nhds_unique heR2 h2'
      -- Apply `patchL_pureD_price_tail` on the reversed-negated chain so the pure right tail formula is explicit!
      let zr : ℤ → ℝ := fun k => -z1 (-k)
      let wr : ℤ → ℝ := fun k => -w1 (-k)
      have hpr1 : Price zr wr E1 := price_neg_u (by simpa only [zero_sub] using price_rev hp1' 0)
      have htr1 : Tail zr wr (1 / 2) hVal (1 / 2) (-hVal) := by
        simpa only [neg_neg, zero_sub] using tail_neg_u (tail_rev ht1 0)
      have heRr : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(NR : ℤ)) (p : ℤ), edgeR zr wr k) atTop (nhds eL2) := by
        have hbij : ∀ p : ℕ, ∑ k ∈ Finset.Ico (-(NR : ℤ)) (p : ℤ), edgeR zr wr k =
            ∑ t ∈ Finset.Ico (-(p : ℤ)) (NR : ℤ), edgeR z1 w1 t := fun p =>
          Finset.sum_bij (fun k _ => -k - 1)
            (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
            (fun _ _ _ _ h => by omega)
            (fun t ht => ⟨-t - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht; omega), by omega⟩)
            (fun k _ => by
              unfold edgeR gap; dsimp [zr, wr]
              rw [show -(k + 1) = -k - 1 by omega, show -k - 1 + 1 = -k by omega]; ring)
        simp_rw [hbij]; exact heL2
      have hgr_rev : 1 / 2 - η ≤ gap zr (-(NR : ℤ)) := by
        unfold gap; dsimp [zr]; rw [show -(-(NR : ℤ) + 1) = (NR : ℤ) - 1 by omega, neg_neg]
        unfold gap at hgR'; rw [show (NR : ℤ) - 1 + 1 = (NR : ℤ) by omega] at hgR'; linarith
      have hur_rev : |wr (-(NR : ℤ)) - hVal| ≤ η := by
        dsimp [wr]; rw [neg_neg, show -w1 (NR : ℤ) - hVal = -(w1 (NR : ℤ) - (-hVal)) by ring, abs_neg]; exact huR'
      obtain ⟨E2, hp2r, hE2_le, ht2r, hagree2r, hcap2r, _⟩ :=
        patchL_pureD_price_tail hpr1.1 (-(NR : ℤ)) hη0 hη1 hgr_rev hur_rev heRr htr1.2
      let z2r : ℤ → ℝ := fun k => if k < -(NR : ℤ) then zr (-(NR : ℤ)) - (1 / 2 + 2 * η) - ((-(NR : ℤ) - 1 - k : ℤ) : ℝ) / 2 else zr k
      let w2r : ℤ → ℝ := fun k => if k < -(NR : ℤ) then hVal else wr k
      let z2 : ℤ → ℝ := fun k => -z2r (-k)
      let w2 : ℤ → ℝ := fun k => -w2r (-k)
      have hp2 : Price z2 w2 E2 := price_neg_u (by simpa only [zero_sub] using price_rev hp2r 0)
      have ht2 : Tail z2 w2 (1 / 2) hVal (1 / 2) (-hVal) := by
        simpa only [neg_neg, zero_sub] using tail_neg_u (tail_rev ht2r 0)
      have hagree_mid : ∀ k : ℤ, 0 ≤ k → k ≤ (m : ℤ) → w2 k = w k := fun k h0 hm' => by
        dsimp [w2, w2r, wr]; rw [if_neg (by omega), neg_neg, neg_neg]
        exact (hagree1 k (by omega)).2
      have hcap_w2 : cap w2 := fun k => by
        have hh614 : hVal ≤ 614 / 1000 := by
          have : hVal ^ 2 ≤ (614 / 1000 : ℝ) ^ 2 := by rw [hVal_sq]; norm_num
          nlinarith only [hVal_pos, this]
        dsimp [w2]; rw [abs_neg]
        exact (hcap2r (-k)).trans (max_le (by dsimp [wr]; rw [abs_neg, neg_neg]; exact hcap_w1 k) hh614)
      have hpure2 : Pure z2 w2 := by
        refine ⟨max NL NR + 2, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
        · have hltL : k < -(NL : ℤ) - 1 := by omega
          have hgeR : ¬(-k < -(NR : ℤ)) := by omega
          have hgeR1 : ¬(-(k + 1) < -(NR : ℤ)) := by omega
          constructor
          · unfold gap; dsimp [z2, z2r, zr, z1]
            rw [if_neg hgeR, if_neg hgeR1, neg_neg, neg_neg, neg_neg, neg_neg,
                if_pos (by omega : k + 1 < -(NL : ℤ)), if_pos (by omega : k < -(NL : ℤ))]
            push_cast; ring
          · dsimp [w2, w2r, wr, w1]
            rw [if_neg hgeR, neg_neg, neg_neg, if_pos (by omega : k < -(NL : ℤ))]
        · have hltR : -k < -(NR : ℤ) - 1 := by omega
          constructor
          · unfold gap; dsimp [z2, z2r]
            rw [if_pos (by omega : -(k + 1) < -(NR : ℤ)), if_pos (by omega : -k < -(NR : ℤ))]
            push_cast; ring
          · dsimp [w2, w2r]; rw [if_pos (by omega : -k < -(NR : ℤ))]
      exact ⟨E2, ⟨z2, w2, ⟨hp2, ht2⟩, hcap_w2, fun j hj => by rw [hagree_mid j (by omega) (by omega)]; exact hmw j hj,
        by rw [hagree_mid 0 le_rfl (by omega)]; exact hw0,
        by rw [hagree_mid (m : ℤ) (by omega) le_rfl]; exact hwm,
        fun _ => hpure2⟩, by
        have h1 : E1 ≤ E + 3 * η := by linarith [(abs_le.mp (heL1_eq ▸ heL_bd)).1, hE1_le, hsum1]
        have h2 : E2 ≤ E1 + 3 * η := by linarith [(abs_le.mp (heR2_eq ▸ heR_bd)).1, hE2_le, hsum2]
        linarith [hηq, h1, h2, hE_ub]⟩
  refine ⟨hcomp, b, hb_pos, hb_least, fun exactTail => ?_⟩
  have hne_ev : ∀ᶠ m in atTop, (costs m exactTail).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun m hm => let ⟨E, hE, _⟩ := hup_pt exactTail m hm; ⟨E, hE⟩⟩
  refine ⟨hne_ev, ?_⟩
  -- Prove upper bound on `3^m * (sInf (costs m exactTail) - 2*sigma)`!
  have hup_lim : ∀ ε > 0, ∀ᶠ m in atTop, (3 : ℝ) ^ m * (sInf (costs m exactTail) - 2 * sigma) ≤ b + ε := by
    intro ε hε
    have hmq0 : Tendsto (fun m : ℕ => (10 ^ 7 * (m : ℝ) + 1) * qPow m) atTop (nhds 0) := by
      have hrew : ∀ m : ℕ, (3 : ℝ) ^ m * qPow m = 1 := fun m => by
        unfold qPow; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have ht : Tendsto (fun m : ℕ => ((m : ℝ) / (3 : ℝ) ^ m)) atTop (nhds 0) := by
        simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3))
      have hq : Tendsto qPow atTop (nhds 0) := by
        have h : qPow = fun m : ℕ => (1 / 3 : ℝ) ^ m := funext fun m => by
          unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [h]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hcomb := (ht.const_mul (10 ^ 7 : ℝ)).add hq
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun m => ?_
      unfold qPow; rw [zpow_neg, zpow_natCast]; ring
    filter_upwards [eventually_ge_atTop 1, hmq0.eventually (gt_mem_nhds hε)] with m hm hsmall
    obtain ⟨E, hE, hE_bd⟩ := hup_pt exactTail m hm
    have hbdd : BddBelow (costs m exactTail) := ⟨2 * sigma, fun e' ⟨_, _, ho', _, _, _, _, _⟩ => (odd_two_sigma_lt ho').le⟩
    have hle : sInf (costs m exactTail) ≤ E := csInf_le hbdd hE
    have hq_inv : (3 : ℝ) ^ m * qPow m = 1 := by
      unfold qPow; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hmul : (3 : ℝ) ^ m * (sInf (costs m exactTail) - 2 * sigma) ≤ b + (10 ^ 7 * (m : ℝ) + 1) * qPow m := by
      calc _ ≤ (3 : ℝ) ^ m * (b * qPow m + (10 ^ 7 * (m : ℝ) + 1) * qPow m ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = b * ((3 : ℝ) ^ m * qPow m) + (10 ^ 7 * (m : ℝ) + 1) * ((3 : ℝ) ^ m * qPow m) * qPow m := by ring
        _ = _ := by rw [hq_inv]; ring
    linarith
  -- Prove lower bound on `3^m * (sInf (costs m false) - 2*sigma)` via `u14_decomp` + `finP_midpoint_asymp` + `opt_wing_subseq`!
  have hlo_lim : ∀ ε > 0, ∀ᶠ m in atTop, b - ε ≤ (3 : ℝ) ^ m * (sInf (costs m false) - 2 * sigma) := by
    intro ε hε
    by_contra hno
    have hfreq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, 1 ≤ φ k ∧
        (3 : ℝ) ^ (φ k) * (sInf (costs (φ k) false) - 2 * sigma) < b - ε := by
      have hinf : {m : ℕ | 1 ≤ m ∧ (3 : ℝ) ^ m * (sInf (costs m false) - 2 * sigma) < b - ε}.Infinite := by
        refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => hno ?_
        filter_upwards [eventually_ge_atTop (max 1 (N + 1))] with m hm
        by_contra hlt; push Not at hlt
        have := hN ⟨le_trans (le_max_left _ _) hm, hlt⟩; omega
      exact ⟨Nat.nth (· ∈ {m : ℕ | 1 ≤ m ∧ (3 : ℝ) ^ m * (sInf (costs m false) - 2 * sigma) < b - ε}),
        Nat.nth_strictMono hinf, fun k => Nat.nth_mem_of_infinite hinf k⟩
    obtain ⟨φ, hφ, hlt_k⟩ := hfreq
    have hpick : ∀ k : ℕ, ∃ x u e, (Odd x u e ∧ cap u ∧ (∀ j : ℕ, j ≤ φ k → |u (j : ℤ)| ≤ δ₀) ∧ a ≤ u 0 ∧ u (φ k : ℤ) ≤ -a) ∧
        e ≤ sInf (costs (φ k) false) + qPow (φ k) ^ 2 := fun k => by
      obtain ⟨E, hE, _⟩ := hup_pt false (φ k) (hlt_k k).1
      have hlt_s : sInf (costs (φ k) false) < sInf (costs (φ k) false) + qPow (φ k) ^ 2 := by
        linarith [pow_pos (qPow_pos (φ k)) 2]
      obtain ⟨e, he, hlt_e⟩ := exists_lt_of_csInf_lt ⟨E, hE⟩ hlt_s
      obtain ⟨x, u, ho, hcu, hmu, h0, hm', _⟩ := he
      exact ⟨x, u, e, ⟨ho, hcu, hmu, h0, hm'⟩, hlt_e.le⟩
    choose x u e hmem he_le using hpick
    -- Apply `u14_decomp` to extract optimal left/right DS wings with `dL + dR → 0`!
    have hwings : ∀ k : ℕ, ∃ (xL uL xR uR : ℤ → ℝ) (eL eR : ℝ),
        Price xL uL eL ∧ Tail xL uL (1 / 2) hVal 1 0 ∧ cap uL ∧ (∀ i : ℕ, |uL (i : ℤ)| ≤ δ₀) ∧ uL 0 = u k 0 ∧
        Price xR uR eR ∧ Tail xR uR (1 / 2) hVal 1 0 ∧ cap uR ∧ (∀ i : ℕ, |uR (i : ℤ)| ≤ δ₀) ∧ uR 0 = -u k (φ k : ℤ) ∧
        eL + eR + (finE (u k 0) (u k (φ k : ℤ)) (φ k) - halfH (u k 0) - halfH (u k (φ k : ℤ))) ≤ e k := fun k => by
      obtain ⟨ho, hcu, hmu, h0, hm'⟩ := hmem k
      have hsgn : u k 0 * u k (φ k : ℤ) ≤ 0 := by nlinarith only [ha, h0, hm']
      have hu14 := u14_decomp ho.1 hcu (abs_of_pos hVal_pos) (by rw [abs_neg, abs_of_pos hVal_pos]) ho.2 (hlt_k k).1 (fun j hj => by simpa only [zero_add] using hmu j hj) hsgn
      obtain ⟨⟨zL, vL, hpL, hcL, ⟨rL, hrL, htL⟩, hagreeL, hvδL⟩, _⟩ := hu14.1
      obtain ⟨⟨zR, vR, hpR, hcR, ⟨rR, hrR, htR⟩, hagreeR, hvδR⟩, _⟩ := hu14.2.1
      -- Fix signs of `rL = hVal` and `rR = -hVal`: wait, `wing x u` agrees with `u` on `i ≤ 0`, so `rL = hVal` and `rR = -hVal`!
      have hrL_eq : rL = hVal := by
        have h1 := (tail_left_tendsto htL).2
        have h2 := (tail_left_tendsto ho.2).2
        have heq : Tendsto (fun n : ℕ => vL (-(n : ℤ) - 1)) atTop (nhds hVal) :=
          h2.congr fun n => ((hagreeL (-(n : ℤ) - 1) (by omega)).2).symm
        exact tendsto_nhds_unique h1 heq
      have hrR_eq : rR = -hVal := by
        have h1 := (tail_left_tendsto htR).2
        have h2 := (tail_right_tendsto ho.2).2
        have heq : Tendsto (fun n : ℕ => vR (-(n : ℤ) - 1)) atTop (nhds (-hVal)) :=
          (h2.comp (tendsto_atTop.mpr fun q => Filter.eventually_atTop.mpr ⟨q, fun n hn => by omega⟩ :
            Tendsto (fun n : ℕ => n + 1 + φ k) atTop atTop)).congr fun n => by
              dsimp only [Function.comp_def]
              have := (hagreeR (-(n : ℤ) - 1) (by omega)).2
              rw [this]; congr 1; omega
        exact tendsto_nhds_unique h1 heq
      subst hrL_eq hrR_eq
      -- Wait: `eL = sInf (wing x u)` and `eR = sInf (wing xr ur)` satisfy `eL + eR + P_m ≤ e` by `wing_isLeast`!
      -- Use `wing_isLeast` directly (from `u14_decomp` line 350–352)!
      have hL0 : |u k 0| ≤ δ₀ := by simpa using hmu 0 (Nat.zero_le _)
      have hm0 : |u k (φ k : ℤ)| ≤ δ₀ := by simpa using hmu (φ k) le_rfl
      obtain ⟨eL0, _, heL0, _, _⟩ := exists_left_right_price ho.1 0
      obtain ⟨eLm0, eRm0, heLm0, heRm0, hsum_m⟩ := exists_left_right_price ho.1 (φ k : ℤ)
      have hLL := (wing_isLeast ho.1.1 hcu (abs_of_pos hVal_pos) heL0 ho.2.1 hL0).csInf_eq
      let xr : ℤ → ℝ := fun i => x k (φ k : ℤ) - x k ((φ k : ℤ) - i)
      let ur : ℤ → ℝ := fun i => u k ((φ k : ℤ) - i)
      have hpr : Price xr ur (e k) := by
        simpa only [xr, ur, sub_eq_add_neg, add_comm] using price_hshift (price_rev ho.1 (φ k : ℤ)) (x k (φ k : ℤ))
      have htr : Tail xr ur (1 / 2) (-hVal) (1 / 2) hVal := by
        have hg_eq : ∀ i : ℤ, gap xr i = gap (fun j => -x k ((φ k : ℤ) - j)) i := fun i => by unfold gap; dsimp [xr]; ring
        have h0 := tail_rev ho.2 (φ k : ℤ)
        exact ⟨h0.1.congr fun n => by rw [hg_eq], h0.2.congr fun n => by rw [hg_eq]⟩
      have heRr : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xr ur i) atTop (nhds eRm0) := by
        have hbij : ∀ p : ℕ, ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xr ur i =
            ∑ j ∈ Finset.Ico (φ k : ℤ) ((φ k + p : ℕ) : ℤ), edgeR (x k) (u k) j := fun p =>
          Finset.sum_bij (fun i _ => (φ k : ℤ) - i - 1)
            (fun i hi => by rw [Finset.mem_Ico] at hi ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨(φ k : ℤ) - j - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
            (fun i _ => by
              unfold edgeR gap; dsimp [xr, ur]
              rw [show (φ k : ℤ) - (i + 1) = (φ k : ℤ) - i - 1 by omega,
                  show (φ k : ℤ) - i - 1 + 1 = (φ k : ℤ) - i by omega]; ring)
        simp_rw [hbij]
        exact heRm0.comp (tendsto_atTop.mpr fun q => Filter.eventually_atTop.mpr ⟨q, fun p hp => by omega⟩)
      have hRR := (wing_isLeast hpr.1 (fun i => hcu _) (by rw [abs_neg, abs_of_pos hVal_pos]) heRr htr.1 (by simpa [ur] using hm0)).csInf_eq
      have hmid_eq : eL0 + ∑ i ∈ Finset.range (φ k), edgeR (x k) (u k) (i : ℤ) + eRm0 = e k := by
        have hc : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) (φ k : ℤ), edgeR (x k) (u k) i)
            atTop (nhds (eL0 + ∑ i ∈ Finset.Ico (0 : ℤ) (φ k : ℤ), edgeR (x k) (u k) i)) :=
          (heL0.add_const _).congr' (Filter.eventually_atTop.mpr ⟨0, fun p _ => sum_Ico_int_consecutive (f := edgeR (x k) (u k)) (a := -(p : ℤ)) (b := (0 : ℤ)) (c := (φ k : ℤ)) (by omega) (by omega)⟩)
        have hLm := tendsto_nhds_unique hc heLm0
        have hrew : ∑ i ∈ Finset.Ico (0 : ℤ) (φ k : ℤ), edgeR (x k) (u k) i = ∑ i ∈ Finset.range (φ k), edgeR (x k) (u k) (i : ℤ) :=
          (Finset.sum_bij (fun (r : ℕ) _ => (r : ℤ))
            (fun r hr => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
            (fun _ _ => rfl)).symm
        linarith
      have huv_adm : (fun j : Fin (φ k + 1) => u k (j.val : ℤ)) ∈ finAdm δ₁ (u k 0) (u k (φ k : ℤ)) (φ k) :=
        ⟨rfl, rfl, fun j => (by simpa using (hmu j.val (by omega)).trans δ₀_lt_δ₁.le)⟩
      have hge_E : finE (u k 0) (u k (φ k : ℤ)) (φ k) ≤ ∑ i ∈ Finset.range (φ k), edgeR (x k) (u k) (i : ℤ) :=
        ((finMin_spec (hlt_k k).1 (hL0.trans δ₀_lt_δ₁.le) (hm0.trans δ₀_lt_δ₁.le)).2 huv_adm).trans (by
          unfold finF; dsimp only
          simp_rw [Fin.val_castSucc, Fin.val_succ]
          rw [Fin.sum_univ_eq_sum_range (fun i => edgeL (u k (i : ℤ)) (u k ((i + 1 : ℕ) : ℤ))) (φ k)]
          exact Finset.sum_le_sum fun i _ => by
            unfold edgeL edgeR
            have ha' := hard_adj ho.1.1 (i : ℤ)
            have hrr : rr (u k (i : ℤ) + u k ((i : ℤ) + 1)) ≤ gap (x k) (i : ℤ) := by
              rw [rr, ← Real.sqrt_sq (ho.1.1.1 (i : ℤ))]; exact Real.sqrt_le_sqrt (by linarith)
            push_cast; linarith)
      refine ⟨zL, vL, zR, fun i => -vR i, sInf (wing (x k) (u k)), sInf (wing xr ur),
        hpL, htL, hcL, hvδL, (hagreeL 0 le_rfl).2,
        price_neg_u hpR, by simpa only [neg_neg, neg_zero] using tail_neg_u htR,
        fun i => by rw [abs_neg]; exact hcR i, fun i => by rw [abs_neg]; exact hvδR i,
        by dsimp only; rw [(hagreeR 0 le_rfl).2]; simp [ur], ?_⟩
      dsimp [ur] at hRR; rw [sub_zero] at hRR
      rw [hLL, hRR]; linarith
    choose xL uL xR uR eL eR hpL htL hcL hδL huL0 hpR htR hcR hδR huR0 hsum_k using hwings
    have hP_asymp : ∀ k : ℕ,
        ampA (u k 0) * ampA (-u k (φ k : ℤ)) * qPow (φ k) - 10 ^ 7 * (φ k : ℝ) * qPow (φ k) ^ 2 ≤
        finE (u k 0) (u k (φ k : ℤ)) (φ k) - halfH (u k 0) - halfH (u k (φ k : ℤ)) := fun k => by
      have h1 := (abs_le.mp (finP_midpoint_asymp (u k 0) (u k (φ k : ℤ))
        (by simpa using (hmem k).2.2.1 0 (Nat.zero_le _)) (by simpa using (hmem k).2.2.1 (φ k) le_rfl) (φ k) (hlt_k k).1)).1
      have hAn : ampA (u k (φ k : ℤ)) = -ampA (-u k (φ k : ℤ)) := by
        have := ampA_props.2.2.1 (-u k (φ k : ℤ)); rw [neg_neg] at this; exact this
      rw [hAn] at h1; linarith
    have heL_lim : Tendsto eL atTop (nhds sigma) := by
      have hq0 : Tendsto (fun k => qPow (φ k)) atTop (nhds 0) := by
        have h : ∀ m : ℕ, qPow m = (1 / 3 : ℝ) ^ m := fun m => by
          unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        simp_rw [h]; exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hφ.tendsto_atTop
      have hmq0 : Tendsto (fun k => (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2) atTop (nhds 0) := by
        have ht : Tendsto (fun m : ℕ => (m : ℝ) / (3 : ℝ) ^ m) atTop (nhds 0) := by
          simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
        have h1 := ((ht.comp hφ.tendsto_atTop).const_mul (10 ^ 7 : ℝ)).add hq0
        simp only [mul_zero, add_zero] at h1
        have h2 := h1.mul hq0; simp only [mul_zero] at h2
        refine h2.congr fun k => ?_
        dsimp only [Function.comp_def]; unfold qPow; rw [zpow_neg, zpow_natCast]; ring
      have hub : Tendsto (fun k => sigma + (b - ε) * qPow (φ k) + (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2) atTop (nhds sigma) := by
        simpa using ((hq0.const_mul (b - ε)).const_add sigma).add hmq0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun k => csInf_le ds_bddBelow ⟨xL k, uL k, hpL k, htL k⟩) fun k => ?_
      have hR_ge : sigma ≤ eR k := csInf_le ds_bddBelow ⟨xR k, uR k, hpR k, htR k⟩
      have hA_nn : 0 ≤ ampA (u k 0) * ampA (-u k (φ k : ℤ)) * qPow (φ k) := by
        have h0A : ampA 0 = 0 := by have := ampA_props.2.2.1 0; rw [neg_zero] at this; linarith
        exact mul_nonneg (mul_nonneg
          (h0A ▸ ampA_props.2.1.monotone (by linarith [(hmem k).2.2.2.1, ha]))
          (h0A ▸ ampA_props.2.1.monotone (by linarith [(hmem k).2.2.2.2, ha]))) (qPow_pos _).le
      have hq_inv : (3 : ℝ) ^ (φ k) * qPow (φ k) = 1 := by
        unfold qPow; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have hs_ub : sInf (costs (φ k) false) ≤ 2 * sigma + (b - ε) * qPow (φ k) := by
        have := (hlt_k k).2
        calc sInf (costs (φ k) false) = 2 * sigma + ((3 : ℝ) ^ (φ k) * (sInf (costs (φ k) false) - 2 * sigma)) * qPow (φ k) := by
              rw [mul_assoc, mul_comm (sInf (costs (φ k) false) - 2 * sigma), ← mul_assoc, hq_inv, one_mul]; ring
          _ ≤ _ := by nlinarith only [this, qPow_pos (φ k)]
      linarith [hsum_k k, he_le k, hP_asymp k]
    have heR_lim : Tendsto eR atTop (nhds sigma) := by
      -- Symmetric bound for `eR` using `eL ≥ sigma`!
      have hq0 : Tendsto (fun k => qPow (φ k)) atTop (nhds 0) := by
        have h : qPow = fun m : ℕ => (1 / 3 : ℝ) ^ m := funext fun m => by
          unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [h]; exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hφ.tendsto_atTop
      have hmq0 : Tendsto (fun k => (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2) atTop (nhds 0) := by
        have ht : Tendsto (fun m : ℕ => (m : ℝ) / (3 : ℝ) ^ m) atTop (nhds 0) := by
          simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
        have h1 := ((ht.comp hφ.tendsto_atTop).const_mul (10 ^ 7 : ℝ)).add hq0
        simp only [mul_zero, add_zero] at h1
        have h2 := h1.mul hq0; simp only [mul_zero] at h2
        refine h2.congr fun k => ?_
        dsimp only [Function.comp_def]; unfold qPow; rw [zpow_neg, zpow_natCast]; ring
      have hub : Tendsto (fun k => sigma + (b - ε) * qPow (φ k) + (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2) atTop (nhds sigma) := by
        simpa using ((hq0.const_mul (b - ε)).const_add sigma).add hmq0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun k => csInf_le ds_bddBelow ⟨xR k, uR k, hpR k, htR k⟩) fun k => ?_
      have hL_ge : sigma ≤ eL k := csInf_le ds_bddBelow ⟨xL k, uL k, hpL k, htL k⟩
      have hA_nn : 0 ≤ ampA (u k 0) * ampA (-u k (φ k : ℤ)) * qPow (φ k) := by
        have h0A : ampA 0 = 0 := by have := ampA_props.2.2.1 0; rw [neg_zero] at this; linarith
        exact mul_nonneg (mul_nonneg
          (h0A ▸ ampA_props.2.1.monotone (by linarith [(hmem k).2.2.2.1, ha]))
          (h0A ▸ ampA_props.2.1.monotone (by linarith [(hmem k).2.2.2.2, ha]))) (qPow_pos _).le
      have hq_inv : (3 : ℝ) ^ (φ k) * qPow (φ k) = 1 := by
        unfold qPow; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have hs_ub : sInf (costs (φ k) false) ≤ 2 * sigma + (b - ε) * qPow (φ k) := by
        have := (hlt_k k).2
        calc sInf (costs (φ k) false) = 2 * sigma + ((3 : ℝ) ^ (φ k) * (sInf (costs (φ k) false) - 2 * sigma)) * qPow (φ k) := by
              rw [mul_assoc, mul_comm (sInf (costs (φ k) false) - 2 * sigma), ← mul_assoc, hq_inv, one_mul]; ring
          _ ≤ _ := by nlinarith only [this, qPow_pos (φ k)]
      linarith [hsum_k k, he_le k, hP_asymp k]
    obtain ⟨ψ1, xLs, uLs, hψ1, hlimL, hpLs, htLs, hcLs, hδLs, haLs⟩ :=
      opt_wing_subseq ha xL uL eL hpL htL hcL hδL (fun k => by rw [huL0 k]; exact (hmem k).2.2.2.1) heL_lim
    obtain ⟨ψ2, xRs, uRs, hψ2, hlimR, hpRs, htRs, hcRs, hδRs, haRs⟩ :=
      opt_wing_subseq ha (fun n => xR (ψ1 n)) (fun n => uR (ψ1 n)) (fun n => eR (ψ1 n))
        (fun n => hpR (ψ1 n)) (fun n => htR (ψ1 n)) (fun n => hcR (ψ1 n)) (fun n => hδR (ψ1 n))
        (fun n => by rw [huR0 (ψ1 n)]; linarith [(hmem (ψ1 n)).2.2.2.2])
        (heR_lim.comp hψ1.tendsto_atTop)
    have hL_in : uLs 0 ∈ mark := ⟨haLs, xLs, uLs, ⟨hpLs, htLs, hcLs, hδLs⟩, rfl⟩
    have hR_in : uRs 0 ∈ mark := ⟨haRs, xRs, uRs, ⟨hpRs, htRs, hcRs, hδRs⟩, rfl⟩
    have hbL : b ≤ (ampA (uLs 0)) ^ 2 := hb_least.2 ⟨uLs 0, hL_in, rfl⟩
    have hbR : b ≤ (ampA (uRs 0)) ^ 2 := hb_least.2 ⟨uRs 0, hR_in, rfl⟩
    have hprod_ge : b ≤ ampA (uLs 0) * ampA (uRs 0) := by
      have h0A : ampA 0 = 0 := by have := ampA_props.2.2.1 0; rw [neg_zero] at this; linarith
      have hAL : 0 < ampA (uLs 0) := h0A ▸ ampA_props.2.1 (lt_of_lt_of_le ha haLs)
      have hAR : 0 < ampA (uRs 0) := h0A ▸ ampA_props.2.1 (lt_of_lt_of_le ha haRs)
      nlinarith only [hbL, hbR, hAL, hAR, sq_nonneg (ampA (uLs 0) - ampA (uRs 0))]
    have hprod_lim : Tendsto (fun n => ampA (u (ψ1 (ψ2 n)) 0) * ampA (-u (ψ1 (ψ2 n)) (φ (ψ1 (ψ2 n)) : ℤ)))
        atTop (nhds (ampA (uLs 0) * ampA (uRs 0))) := by
      have h1 : Tendsto (fun n => u (ψ1 (ψ2 n)) 0) atTop (nhds (uLs 0)) :=
        (hlimL.comp hψ2.tendsto_atTop).congr fun n => huL0 (ψ1 (ψ2 n))
      have h2 : Tendsto (fun n => -u (ψ1 (ψ2 n)) (φ (ψ1 (ψ2 n)) : ℤ)) atTop (nhds (uRs 0)) :=
        hlimR.congr fun n => huR0 (ψ1 (ψ2 n))
      exact (ampA_props.1.continuousAt.tendsto.comp h1).mul (ampA_props.1.continuousAt.tendsto.comp h2)
    have hprod_le : ampA (uLs 0) * ampA (uRs 0) ≤ b - ε := by
      have herr0 : Tendsto (fun n => (10 ^ 7 * (φ (ψ1 (ψ2 n)) : ℝ) + 1) * qPow (φ (ψ1 (ψ2 n)))) atTop (nhds 0) := by
        have ht : Tendsto (fun m : ℕ => (m : ℝ) / (3 : ℝ) ^ m) atTop (nhds 0) := by
          simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
        have hq : Tendsto qPow atTop (nhds 0) := by
          have h : qPow = fun m : ℕ => (1 / 3 : ℝ) ^ m := funext fun m => by
            unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
          rw [h]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hcomb := ((ht.const_mul (10 ^ 7 : ℝ)).add hq).comp (hφ.comp (hψ1.comp hψ2)).tendsto_atTop
        simp only [mul_zero, add_zero] at hcomb
        refine hcomb.congr fun n => ?_; dsimp only [Function.comp_def]; unfold qPow; rw [zpow_neg, zpow_natCast]; ring
      have hsub_lim : Tendsto (fun n => ampA (u (ψ1 (ψ2 n)) 0) * ampA (-u (ψ1 (ψ2 n)) (φ (ψ1 (ψ2 n)) : ℤ)) -
          (10 ^ 7 * (φ (ψ1 (ψ2 n)) : ℝ) + 1) * qPow (φ (ψ1 (ψ2 n)))) atTop (nhds (ampA (uLs 0) * ampA (uRs 0))) := by
        simpa using hprod_lim.sub herr0
      refine le_of_tendsto hsub_lim (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
      set k := ψ1 (ψ2 n)
      have hL_ge : sigma ≤ eL k := csInf_le ds_bddBelow ⟨xL k, uL k, hpL k, htL k⟩
      have hR_ge : sigma ≤ eR k := csInf_le ds_bddBelow ⟨xR k, uR k, hpR k, htR k⟩
      have hq_inv : (3 : ℝ) ^ (φ k) * qPow (φ k) = 1 := by
        unfold qPow; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have h1 : ampA (u k 0) * ampA (-u k (φ k : ℤ)) * qPow (φ k) - (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2 ≤
          sInf (costs (φ k) false) - 2 * sigma := by linarith [hsum_k k, he_le k, hP_asymp k]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (φ k))
      have hrew : (3 : ℝ) ^ (φ k) * (ampA (u k 0) * ampA (-u k (φ k : ℤ)) * qPow (φ k) - (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) ^ 2) =
          ampA (u k 0) * ampA (-u k (φ k : ℤ)) - (10 ^ 7 * (φ k : ℝ) + 1) * qPow (φ k) := by
        calc _ = ampA (u k 0) * ampA (-u k (φ k : ℤ)) * ((3 : ℝ) ^ (φ k) * qPow (φ k)) -
              (10 ^ 7 * (φ k : ℝ) + 1) * ((3 : ℝ) ^ (φ k) * qPow (φ k)) * qPow (φ k) := by ring
          _ = _ := by rw [hq_inv]; ring
      rw [hrew] at h2; linarith [(hlt_k k).2]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth : ∀ᶠ m in atTop, |(3 : ℝ) ^ m * (sInf (costs m exactTail) - 2 * sigma) - b| < ε := by
    filter_upwards [hup_lim (ε / 2) (by linarith), hlo_lim (ε / 2) (by linarith), hne_ev] with m h1 hlo hnem
    have hbdd : BddBelow (costs m false) := ⟨2 * sigma, fun e' ⟨_, _, ho', _, _, _, _, _⟩ => (odd_two_sigma_lt ho').le⟩
    have hsub : costs m exactTail ⊆ costs m false := fun e' ⟨x, u, ho, hc, hm', h0, hm'', _⟩ =>
      ⟨x, u, ho, hc, hm', h0, hm'', fun h => by cases h⟩
    have hle : sInf (costs m false) ≤ sInf (costs m exactTail) := csInf_le_csInf hbdd hnem hsub
    have h2 : b - ε / 2 ≤ (3 : ℝ) ^ m * (sInf (costs m exactTail) - 2 * sigma) :=
      hlo.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := hboth.exists_forall_of_atTop
  exact ⟨M, fun m hm => by rw [Real.dist_eq]; exact hM m hm⟩

end GeoHardJunction
