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

/-!
  Section 4 of V08:
  - Cross-junction feasibility when attaching small-height segments to a `cap` wing,
  - `wing_attained_and_u14` (existence of `IsLeast (wing x u)` and `(U14)` decomposition),
  - DS near-minimizer compactness (`ds_near_min_compact`), yielding `IsLeast ds sigma`,
  - `(U15)` uniform exit marker `(K, α, ε₀)`,
  - `run` lemma for near-optimal odd chains,
  - `opt_asymp` `(U2)` for optimal DS chains with `∀ i : ℕ, |u i| ≤ δ₀`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Helper: joining a small-height segment to a `cap` left wing -/

lemma rr_cap_plus_delta_gt_half {u v : ℝ} (hu : |u| ≤ 614 / 1000) (hv : |v| ≤ δ₀) :
    7 / 10 < rr (u + v) ∨ False := by
  left
  have h1 : |u + v| ≤ 664 / 1000 := (abs_add_le _ _).trans (by unfold δ₀ at hv; linarith)
  have h2 : (7 / 10 : ℝ) ^ 2 < 1 - (u + v) ^ 2 := by
    have hsq : (u + v) ^ 2 ≤ (664 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  exact (Real.lt_sqrt (by norm_num)).mpr h2

lemma rr_two_delta_gt_99 {v w : ℝ} (hv : |v| ≤ δ₀) (hw : |w| ≤ δ₀) :
    99 / 100 < rr (v + w) := by
  have h1 : |v + w| ≤ 1 / 10 := (abs_add_le _ _).trans (by unfold δ₀ at *; linarith)
  have h2 : (99 / 100 : ℝ) ^ 2 < 1 - (v + w) ^ 2 := by nlinarith only [sq_abs (v + w), abs_nonneg (v + w), h1]
  exact (Real.lt_sqrt (by norm_num)).mpr h2

lemma wing_attach_hard {x u : ℤ → ℝ} (hh : Hard x u) (hcap : cap u)
    (h0 : |u 0| ≤ δ₀) {w : ℕ → ℝ} (hw0 : w 0 = u 0) (hw : ∀ i : ℕ, |w i| ≤ δ₀) :
    let z : ℤ → ℝ := fun i => if i ≤ 0 then x i else x 0 + ∑ k ∈ Finset.range i.toNat, rr (w k + w (k + 1))
    let v : ℤ → ℝ := fun i => if i ≤ 0 then u i else w i.toNat
    Hard z v := by
  intro z v
  have hgap : ∀ i : ℤ, gap z i = if i < 0 then gap x i else rr (w i.toNat + w (i.toNat + 1)) := by
    intro i; unfold gap; dsimp only [z]
    by_cases h1 : i < 0
    · simp [h1, show i ≤ 0 by omega, show i + 1 ≤ 0 by omega]
    · by_cases h2 : i = 0
      · subst h2; simp
      · simp only [h1, show ¬(i ≤ 0) by omega, show ¬(i + 1 ≤ 0) by omega, ↓reduceIte]
        rw [show (i + 1).toNat = i.toNat + 1 by omega, Finset.sum_range_succ]; ring
  refine ⟨fun i => by rw [hgap]; split_ifs; exact hh.1 i; exact rr_nonneg _,
    ⟨1, fun i => by dsimp [v]; split_ifs; exact (hcap i).trans (by norm_num); exact (hw _).trans (by unfold δ₀; norm_num)⟩,
    fun i j hij => ?_⟩
  wlog hlt : i < j generalizing i j
  · have := this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)); linarith
  by_cases hj : j ≤ 0
  · dsimp [z, v]; simp [show i ≤ 0 by omega, hj]; exact hh.2.2 i j (by omega)
  · by_cases hi : i ≤ 0
    · dsimp [z, v]; simp only [hi, hj, ↓reduceIte]
      by_cases hcase : i = 0 ∧ j = 1
      · rcases hcase with ⟨rfl, rfl⟩
        simp only [Finset.sum_range_one, Int.toNat_one, zpow_zero, one_mul, zpow_one, neg_mul, sub_neg_eq_add]
        have hsq : (x 0 - (x 0 + rr (w 0 + w 1))) ^ 2 = rr (w 0 + w 1) ^ 2 := by ring
        rw [hsq, hw0, rr_sq (by exact (abs_add_le _ _).trans (by unfold δ₀ at *; linarith [h0, hw 1]))]
        linarith
      · have hge1 : 1 ≤ (x 0 + ∑ k ∈ Finset.range j.toNat, rr (w k + w (k + 1))) - x i := by
          have hj_pos : 1 ≤ j.toNat := by omega
          have hsum_nn : ∀ a b : ℕ, a ≤ b →
              ∑ k ∈ Finset.range a, rr (w k + w (k + 1)) ≤ ∑ k ∈ Finset.range b, rr (w k + w (k + 1)) :=
            fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => rr_nonneg _
          by_cases hi0 : i = 0
          · subst hi0
            have hj2 : 2 ≤ j.toNat := by omega
            have h2 : ∑ k ∈ Finset.range 2, rr (w k + w (k + 1)) ≤ ∑ k ∈ Finset.range j.toNat, rr (w k + w (k + 1)) :=
              hsum_nn 2 j.toNat hj2
            rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
            linarith [rr_two_delta_gt_99 (hw 0) (hw 1), rr_two_delta_gt_99 (hw 1) (hw 2)]
          · have hi_le : i ≤ -1 := by omega
            have hxm : x i + gap x (-1) ≤ x 0 := by
              have := hard_mono hh (by omega : i ≤ -1)
              unfold gap; rw [show (-1 : ℤ) + 1 = 0 by omega]; linarith
            have hg_lb : rr (u (-1) + u 0) ≤ gap x (-1) := by
              have ha := hard_adj hh (-1); rw [show (-1 : ℤ) + 1 = 0 by omega] at ha
              rw [rr, ← Real.sqrt_sq (hh.1 (-1))]; exact Real.sqrt_le_sqrt (by linarith)
            have h1' : rr (w 0 + w 1) ≤ ∑ k ∈ Finset.range j.toNat, rr (w k + w (k + 1)) := by
              have := hsum_nn 1 j.toNat hj_pos; rwa [Finset.sum_range_one] at this
            have h34 : 7 / 10 < rr (u (-1) + u 0) :=
              (rr_cap_plus_delta_gt_half (hcap (-1)) h0).resolve_right id
            linarith [rr_two_delta_gt_99 (hw 0) (hw 1)]
        nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * w j.toNat)]
    · dsimp [z, v]; simp only [hi, hj, ↓reduceIte]
      by_cases h1 : j = i + 1
      · subst h1
        have hdx : ((x 0 + ∑ k ∈ Finset.range i.toNat, rr (w k + w (k + 1))) -
            (x 0 + ∑ k ∈ Finset.range (i + 1).toNat, rr (w k + w (k + 1)))) ^ 2 =
            rr (w i.toNat + w (i.toNat + 1)) ^ 2 := by
          rw [show (i + 1).toNat = i.toNat + 1 by omega, Finset.sum_range_succ]; ring
        have hdu : ((-1 : ℝ) ^ i * w i.toNat - (-1 : ℝ) ^ (i + 1) * w (i + 1).toNat) ^ 2 =
            (w i.toNat + w (i.toNat + 1)) ^ 2 := by
          rw [zpow_neg_one_succ, show (i + 1).toNat = i.toNat + 1 by omega]
          calc _ = ((-1 : ℝ) ^ i) ^ 2 * (w i.toNat + w (i.toNat + 1)) ^ 2 := by ring
            _ = _ := by rw [zpow_neg_one_sq, one_mul]
        rw [hdx, hdu, rr_sq ((abs_add_le _ _).trans (by unfold δ₀ at *; linarith [hw i.toNat, hw (i.toNat + 1)]))]; linarith
      · have hge1 : 1 ≤ ∑ k ∈ Finset.Ico i.toNat j.toNat, rr (w k + w (k + 1)) := by
          have hi2 : i.toNat + 2 ≤ j.toNat := by omega
          have hsub : ∑ k ∈ Finset.Ico i.toNat (i.toNat + 2), rr (w k + w (k + 1)) ≤
              ∑ k ∈ Finset.Ico i.toNat j.toNat, rr (w k + w (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hi2) fun _ _ _ => rr_nonneg _
          rw [show i.toNat + 2 = (i.toNat + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            Finset.sum_Ico_succ_top le_rfl] at hsub
          simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hsub
          linarith [rr_two_delta_gt_99 (hw i.toNat) (hw (i.toNat + 1)),
            rr_two_delta_gt_99 (hw (i.toNat + 1)) (hw (i.toNat + 2))]
        have hsum_eq : ∑ k ∈ Finset.range j.toNat, rr (w k + w (k + 1)) -
            ∑ k ∈ Finset.range i.toNat, rr (w k + w (k + 1)) =
            ∑ k ∈ Finset.Ico i.toNat j.toNat, rr (w k + w (k + 1)) := by
          have := Finset.sum_range_add_sum_Ico (fun k => rr (w k + w (k + 1))) (by omega : i.toNat ≤ j.toNat)
          linarith
        nlinarith only [hge1, hsum_eq, sq_nonneg ((-1 : ℝ) ^ i * w i.toNat - (-1 : ℝ) ^ j * w j.toNat)]

lemma wing_attach_price_tail {x u : ℤ → ℝ} {eL b : ℝ}
    (hh : Hard x u) (hcap : cap u) (h0 : |u 0| ≤ δ₀)
    (heL : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) atTop (nhds eL))
    (htL : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - 1 / 2) ^ 2 + (u (-(n : ℤ) - 1) - b) ^ 2))
    {w : ℕ → ℝ} (hw0 : w 0 = u 0) (hw : ∀ i : ℕ, |w i| ≤ δ₀) (hws : Summable (fun i : ℕ => w i ^ 2)) :
    let z : ℤ → ℝ := fun i => if i ≤ 0 then x i else x 0 + ∑ k ∈ Finset.range i.toNat, rr (w k + w (k + 1))
    let v : ℤ → ℝ := fun i => if i ≤ 0 then u i else w i.toNat
    Price z v (eL + halfE w) ∧ Tail z v (1 / 2) b 1 0 := by
  intro z v
  have hhzv := wing_attach_hard hh hcap h0 hw0 hw
  have hgap : ∀ i : ℤ, gap z i = if i < 0 then gap x i else rr (w i.toNat + w (i.toNat + 1)) := by
    intro i; unfold gap; dsimp only [z]
    by_cases h1 : i < 0; simp [h1, show i ≤ 0 by omega, show i + 1 ≤ 0 by omega]
    by_cases h2 : i = 0; subst h2; simp
    simp only [h1, show ¬(i ≤ 0) by omega, show ¬(i + 1 ≤ 0) by omega, ↓reduceIte]
    rw [show (i + 1).toNat = i.toNat + 1 by omega, Finset.sum_range_succ]; ring
  have hR_eq : ∀ k : ℕ, edgeR z v (k : ℤ) = edgeL (w k) (w (k + 1)) := fun k => by
    unfold edgeR edgeL; rw [hgap (k : ℤ)]; simp only [show ¬((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    have hvk : v (k : ℤ) = w k := by
      dsimp [v]; cases k; simp [hw0]; simp
    have hvk1 : v ((k : ℤ) + 1) = w (k + 1) := by
      dsimp [v]; simp [show ¬((k : ℤ) + 1 ≤ 0) by omega]
    rw [hvk, hvk1]; ring
  have hR_lt : ∀ i : ℤ, i < 0 → edgeR z v i = edgeR x u i := fun i hi => by
    unfold edgeR; rw [hgap i, ite_eq_left hi]; dsimp [v]; simp [show i ≤ 0 by omega, show i + 1 ≤ 0 by omega]
  have hw_sum : Summable (fun k : ℕ => edgeL (w k) (w (k + 1))) :=
    halfE_summable (fun k => (hw k).trans δ₀_lt_δ₁.le) hws
  have hp : Price z v (eL + halfE w) := by
    refine ⟨hhzv, ?_⟩
    have hf1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(m, 0), fun _ h => h.1⟩
    have hf2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m), fun _ h => h.2⟩
    have hlim := (heL.comp hf1).add (hw_sum.hasSum.tendsto_sum_nat.comp hf2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0, 0)] with p _
    dsimp only [Function.comp_def]
    rw [← sum_Ico_int_consecutive (by omega : -(p.1 : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ (p.2 : ℤ))]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => (hR_lt i (Finset.mem_Ico.mp hi).2).symm
    · refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
        (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun k _ => (hR_eq k).symm))
  have ht : Tail z v (1 / 2) b 1 0 := by
    constructor
    · refine htL.congr fun n => ?_
      rw [hgap (-(n : ℤ) - 1), ite_eq_left (by omega)]; dsimp [v]; simp [show -(n : ℤ) - 1 ≤ 0 by omega]
    · refine Summable.of_nonneg_of_le (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun n => ?_) ((hws.add ((summable_nat_add_iff 1).mpr hws)).mul_left 3)
      rw [hgap (n : ℤ), ite_eq_right (by omega), Int.toNat_natCast]
      have hvn : v (n : ℤ) = w n := by
        dsimp [v]; cases n; simp [hw0]; simp
      rw [hvn, sub_zero]
      have hsum_ab : |w n + w (n + 1)| ≤ 1 / 10 :=
        (abs_add_le _ _).trans (by unfold δ₀ at *; linarith [hw n, hw (n + 1)])
      have hrr_err : 1 - rr (w n + w (n + 1)) ≤ (w n + w (n + 1)) ^ 2 := by
        have h1 := rr_sq (hsum_ab.trans (by norm_num))
        have h2 : 1 / 2 ≤ rr (w n + w (n + 1)) := by
          have := rr_two_delta_gt_99 (hw n) (hw (n + 1)); linarith
        nlinarith only [h1, h2]
      have hrr_nn : 0 ≤ 1 - rr (w n + w (n + 1)) := sub_nonneg.mpr (rr_le_one _)
      have hsq1 : (rr (w n + w (n + 1)) - 1) ^ 2 ≤ (w n + w (n + 1)) ^ 2 := by
        have : 1 - rr (w n + w (n + 1)) ≤ 1 := by linarith [rr_nonneg (w n + w (n + 1))]
        nlinarith only [hrr_err, hrr_nn, this]
      nlinarith only [hsq1, sq_nonneg (w n - w (n + 1))]
  exact ⟨hp, ht⟩

/-! ### `(U14)` and `IsLeast (wing x u)` for chains satisfying `cap u` and `run u 0 m` -/

lemma wing_attach_ds_lb {x u : ℤ → ℝ} {eL r : ℝ}
    (hh : Hard x u) (hcap : cap u) (hr : |r| = hVal)
    (heL : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) atTop (nhds eL))
    (htL : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - 1 / 2) ^ 2 + (u (-(n : ℤ) - 1) - r) ^ 2))
    (h0 : |u 0| ≤ δ₀) :
    sigma ≤ eL + halfH (u 0) ∧ eL + halfH (u 0) ∈ wing x u := by
  have hu0_1 : |u 0| ≤ δ₁ := h0.trans δ₀_lt_δ₁.le
  have hs := halfMin_spec hu0_1
  have hs_d0 : ∀ i : ℕ, |halfMin (u 0) i| ≤ δ₀ := fun i => by
    -- Wait: `|halfMin (u 0) i| ≤ |u 0| ≤ δ₀` by the max principle!
    -- Even easier: `halfMin` satisfies `|s i| ≤ max (|u 0|, 0) = |u 0|` (from `halfMin_mono_lip` against `0`!).
    have := (halfMin_mono_lip (by rw [abs_zero]; exact δ₁_pos.le) hu0_1).2 i
    rw [halfMin_zero, sub_zero, sub_zero] at this
    exact this.trans h0
  obtain ⟨hp, ht⟩ := wing_attach_price_tail hh hcap h0 heL htL hs.1.1 hs_d0 hs.1.2.2
  have hsig : sigma ≤ eL + halfH (u 0) := by
    rcases le_or_gt 0 r with hrp | hrn
    · have : r = hVal := by rwa [abs_of_nonneg hrp] at hr
      exact csInf_le ds_bddBelow ⟨_, _, hp, this ▸ ht⟩
    · have : -r = hVal := by rwa [abs_of_neg hrn] at hr
      exact csInf_le ds_bddBelow ⟨_, _, price_neg_u hp, by simpa [this] using tail_neg_u ht⟩
  have hmem : eL + halfH (u 0) ∈ wing x u :=
    ⟨_, _, hp, fun i => by
      dsimp; split_ifs; exact hcap i; exact (hs_d0 _).trans (by unfold δ₀; norm_num),
      ⟨r, hr, ht⟩, fun i hi => by simp [hi],
      fun i => by dsimp; cases i with
        | zero => simp [h0]
        | succ n => simp [show ¬((n : ℤ) < 0) by omega, hs_d0]⟩
  exact ⟨hsig, hmem⟩

lemma wing_isLeast {x u : ℤ → ℝ} {eL r : ℝ}
    (hh : Hard x u) (hcap : cap u) (hr : |r| = hVal)
    (heL : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) atTop (nhds eL))
    (htL : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - 1 / 2) ^ 2 + (u (-(n : ℤ) - 1) - r) ^ 2))
    (h0 : |u 0| ≤ δ₀) :
    IsLeast (wing x u) (eL + halfH (u 0)) := by
  obtain ⟨_, hmem⟩ := wing_attach_ds_lb hh hcap hr heL htL h0
  refine ⟨hmem, fun e' ⟨z, v, hp, hvcap, ⟨r', _, htz⟩, hagree, hvδ⟩ => ?_⟩
  obtain ⟨eLz, eRz, heLz, heRz, hsumz⟩ := exists_left_right_price hp 0
  have heLz_eq : eLz = eL := by
    have hcongr : ∀ p : ℕ, ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR z v i =
        ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i := fun p =>
      Finset.sum_congr rfl fun i hi => by
        have hi0 := (Finset.mem_Ico.mp hi).2
        unfold edgeR gap
        rw [(hagree i (by omega)).1, (hagree (i + 1) (by omega)).1,
            (hagree i (by omega)).2, (hagree (i + 1) (by omega)).2]
    simp_rw [hcongr] at heLz
    exact tendsto_nhds_unique heLz heL
  let w : ℕ → ℝ := fun k => v (k : ℤ)
  have hw_adm : w ∈ halfAdm δ₁ (u 0) :=
    ⟨by dsimp [w]; exact (hagree 0 le_rfl).2,
     fun k => (hvδ k).trans δ₀_lt_δ₁.le,
     Summable.of_nonneg_of_le (f := fun k : ℕ => (gap z (k : ℤ) - 1) ^ 2 + v (k : ℤ) ^ 2) (g := fun k : ℕ => w k ^ 2)
       (fun _ => sq_nonneg _)
       (fun k => by dsimp only [w]; linarith [sq_nonneg (gap z (k : ℤ) - 1)])
       (by simpa only [sub_zero] using htz.2)⟩
  have hge_E : halfE w ≤ eRz := by
    refine (halfE_summable hw_adm.2.1 hw_adm.2.2).tsum_le_of_sum_range_le fun N => ?_
    have h1 : ∑ k ∈ Finset.range N, edgeL (w k) (w (k + 1)) ≤
        ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), edgeR z v k := by
      have hrew : ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), edgeR z v k =
          ∑ k ∈ Finset.range N, edgeR z v (k : ℤ) :=
        (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
          (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
          (fun _ _ => rfl)).symm
      rw [hrew]; refine Finset.sum_le_sum fun k _ => ?_
      unfold edgeL edgeR; dsimp [w]
      have ha := hard_adj hp.1 (k : ℤ)
      have hrr : rr (v (k : ℤ) + v ((k : ℤ) + 1)) ≤ gap z (k : ℤ) := by
        rw [rr, ← Real.sqrt_sq (hp.1.1 (k : ℤ))]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    -- Also tail `∑_{k ≥ N} edgeR z v k ≥ -o(1)`!
    have htail_nn : ∀ q : ℕ, N ≤ q →
        ∑ k ∈ Finset.range N, edgeL (w k) (w (k + 1)) ≤ ∑ k ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR z v k := by
      intro q hNq
      have hrew : ∑ k ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR z v k =
          ∑ k ∈ Finset.range q, edgeR z v (k : ℤ) :=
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
        _ ≤ ∑ k ∈ Finset.range q, edgeR z v (k : ℤ) :=
            Finset.sum_le_sum fun k _ => by
              unfold edgeL edgeR; dsimp [w]
              have ha := hard_adj hp.1 (k : ℤ)
              have hrr : rr (v (k : ℤ) + v ((k : ℤ) + 1)) ≤ gap z (k : ℤ) := by
                rw [rr, ← Real.sqrt_sq (hp.1.1 (k : ℤ))]; exact Real.sqrt_le_sqrt (by linarith)
              linarith
    exact ge_of_tendsto heRz (Filter.eventually_atTop.mpr ⟨N, htail_nn⟩)
  have hH_le : halfH (u 0) ≤ halfE w := (halfMin_spec (by rw [← (hagree 0 le_rfl).2]; exact (hvδ 0).trans δ₀_lt_δ₁.le)).2 w hw_adm
  linarith

lemma u14_decomp {x u : ℤ → ℝ} {e l r : ℝ}
    (hp : Price x u e) (hcap : cap u) (hl : |l| = hVal) (hr : |r| = hVal)
    (ht : Tail x u (1 / 2) l (1 / 2) r) {m : ℕ} (hm : 1 ≤ m)
    (hrun : run u 0 m) (hsgn : u 0 * u (m : ℤ) ≤ 0) :
    let xr : ℤ → ℝ := fun i => x (m : ℤ) - x ((m : ℤ) - i)
    let ur : ℤ → ℝ := fun i => u ((m : ℤ) - i)
    IsLeast (wing x u) (sInf (wing x u)) ∧
    IsLeast (wing xr ur) (sInf (wing xr ur)) ∧
    sInf (wing x u) + sInf (wing xr ur) +
      |u 0 * u (m : ℤ)| / ((3 : ℝ) ^ m - (3 : ℝ) ^ (-(m : ℤ))) +
      (1 / 10 : ℝ) * (u 0 ^ 2 + u (m : ℤ) ^ 2) * (3 : ℝ) ^ (-2 * (m : ℤ)) +
      (3 : ℝ) / 8 * (∑ i ∈ Finset.range m, (gap x (i : ℤ) - rr (u (i : ℤ) + u ((i : ℤ) + 1)))) +
      (1 / 10 : ℝ) * (∑ i ∈ Finset.range m, (u (i : ℤ) - if h : i ≤ m then finMin (u 0) (u (m : ℤ)) m ⟨i, by omega⟩ else 0) ^ 2) ≤ e := by
  intro xr ur
  obtain ⟨eL, eR0, heL, heR0, hsum0⟩ := exists_left_right_price hp 0
  obtain ⟨eLm, eRm, heLm, heRm, hsumm⟩ := exists_left_right_price hp (m : ℤ)
  have hmid_eq : eL + (∑ i ∈ Finset.range m, edgeR x u (i : ℤ)) + eRm = e := by
    have hc : Tendsto (fun p : ℕ => (∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) +
        ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR x u i)
        atTop (nhds (eL + ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR x u i)) := heL.add_const _
    have hc' : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) (m : ℤ), edgeR x u i)
        atTop (nhds (eL + ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR x u i)) :=
      hc.congr' (Filter.eventually_atTop.mpr ⟨0, fun p _ => sum_Ico_int_consecutive (a := -(p : ℤ)) (b := 0) (c := (m : ℤ)) (by omega) (by omega)⟩)
    have hLm := tendsto_nhds_unique hc' heLm
    have hrew : ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), edgeR x u i = ∑ i ∈ Finset.range m, edgeR x u (i : ℤ) :=
      (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
        (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun _ _ => rfl)).symm
    linarith
  have h0_d0 : |u 0| ≤ δ₀ := by simpa using hrun 0 (Nat.zero_le m)
  have hm_d0 : |u (m : ℤ)| ≤ δ₀ := by simpa using hrun m le_rfl
  have hL_least := wing_isLeast hp.1 hcap hl heL ht.1 h0_d0
  have hpr : Price xr ur e := by
    have h1 := price_rev hp (m : ℤ)
    have hgap_eq : ∀ i : ℤ, gap xr i = gap (fun j => -x ((m : ℤ) - j)) i := fun i => by
      unfold gap; dsimp [xr]; ring
    have hR_eq : ∀ i : ℤ, edgeR xr ur i = edgeR (fun j => -x ((m : ℤ) - j)) ur i := fun i => by
      unfold edgeR; rw [hgap_eq i]
    refine ⟨⟨fun i => by rw [hgap_eq]; exact h1.1.1 i, h1.1.2.1, fun i j hij => ?_⟩, ?_⟩
    · have hdx : xr i - xr j = (-x ((m : ℤ) - i)) - (-x ((m : ℤ) - j)) := by dsimp [xr]; ring
      rw [hdx]; exact h1.1.2.2 i j hij
    · exact h1.2.congr fun p => Finset.sum_congr rfl fun i _ => (hR_eq i).symm
  have htr : Tail xr ur (1 / 2) r (1 / 2) l := by
    have h1 := tail_rev ht (m : ℤ)
    have hgap_eq : ∀ i : ℤ, gap xr i = gap (fun j => -x ((m : ℤ) - j)) i := fun i => by
      unfold gap; dsimp [xr]; ring
    exact ⟨h1.1.congr fun n => by rw [hgap_eq], h1.2.congr fun n => by rw [hgap_eq]⟩
  have heRr : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xr ur i) atTop (nhds eRm) := by
    have hbij : ∀ p : ℕ, ∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR xr ur i =
        ∑ j ∈ Finset.Ico (m : ℤ) ((m + p : ℕ) : ℤ), edgeR x u j := fun p =>
      Finset.sum_bij (fun i _ => (m : ℤ) - i - 1)
        (fun i hi => by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨(m : ℤ) - j - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
        (fun i _ => by
          unfold edgeR gap; dsimp [xr, ur]
          rw [show (m : ℤ) - (i + 1) = (m : ℤ) - i - 1 by omega,
              show (m : ℤ) - i - 1 + 1 = (m : ℤ) - i by omega]; ring)
    simp_rw [hbij]
    exact heRm.comp (by rw [tendsto_atTop]; intro k; exact Filter.eventually_atTop.mpr ⟨k, fun p hp => by omega⟩)
  have hR_least := wing_isLeast hpr.1 (fun i => hcap _) hr heRr htr.1 (by simpa [ur] using hm_d0)
  have hL_sInf : sInf (wing x u) = eL + halfH (u 0) := hL_least.csInf_eq
  have hR_sInf : sInf (wing xr ur) = eRm + halfH (u (m : ℤ)) := by
    simpa [ur] using hR_least.csInf_eq
  refine ⟨hL_sInf ▸ hL_least, hR_sInf ▸ hR_least, ?_⟩
  have h0_1 : |u 0| ≤ δ₁ := h0_d0.trans δ₀_lt_δ₁.le
  have hm_1 : |u (m : ℤ)| ≤ δ₁ := hm_d0.trans δ₀_lt_δ₁.le
  let uv : Fin (m + 1) → ℝ := fun j => u (j.val : ℤ)
  have huv_adm : uv ∈ finAdm δ₁ (u 0) (u (m : ℤ)) m :=
    ⟨rfl, rfl, fun j => (by simpa [uv] using (hrun j.val (by omega)).trans δ₀_lt_δ₁.le)⟩
  have hmid_rew : ∑ i ∈ Finset.range m, edgeR x u (i : ℤ) =
      finF m uv + (3 : ℝ) / 8 * ∑ i ∈ Finset.range m, (gap x (i : ℤ) - rr (u (i : ℤ) + u ((i : ℤ) + 1))) := by
    unfold finF
    have hsum_uv : ∑ i : Fin m, edgeL (uv i.castSucc) (uv i.succ) =
        ∑ i ∈ Finset.range m, edgeL (u (i : ℤ)) (u ((i : ℤ) + 1)) := by
      refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp only [uv, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one])
    rw [hsum_uv, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold edgeR edgeL; ring
  set vm := finMin (u 0) (u (m : ℤ)) m
  have hvm := finMin_spec hm h0_1 hm_1
  have hlin0 : ∑ i : Fin m, (dL1 (vm i.castSucc) (vm i.succ) * (uv i.castSucc - vm i.castSucc) +
      dL2 (vm i.castSucc) (vm i.succ) * (uv i.succ - vm i.succ)) = 0 := by
    rw [finF_linear_sum_eq vm (fun j => uv j - vm j)
      (by rw [huv_adm.1, show vm 0 = u 0 from hvm.1.1, sub_self])
      (by rw [huv_adm.2.1, show vm (Fin.last m) = u (m : ℤ) from hvm.1.2.1, sub_self])]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj; rw [finMin_EL hm h0_1 hm_1 j hj.1 hj.2, zero_mul]; rfl
  have hsc := (finF_strong_convex hvm.1.2.2 huv_adm.2.2).1
  rw [hlin0, sub_zero] at hsc
  have hsc_lb : (1 / 10 : ℝ) * ∑ i ∈ Finset.range m, (u (i : ℤ) - if h : i ≤ m then vm ⟨i, by omega⟩ else 0) ^ 2 ≤
      finF m uv - finE (u 0) (u (m : ℤ)) m := by
    have h1 : ∑ i : Fin m, (uv i.castSucc - vm i.castSucc) ^ 2 ≤
        ∑ i : Fin m, ((uv i.castSucc - vm i.castSucc) ^ 2 + (uv i.succ - vm i.succ) ^ 2) :=
      Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
    have h2 : ∑ i : Fin m, (uv i.castSucc - vm i.castSucc) ^ 2 =
        ∑ i ∈ Finset.range m, (u (i : ℤ) - if h : i ≤ m then vm ⟨i, by omega⟩ else 0) ^ 2 := by
      refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by rw [dite_eq_left (by omega : i.val ≤ m)]; rfl)
    unfold finE; linarith
  have hP := finP_lower_bound hm h0_1 hm_1 hsgn
  have hq2m : qPow (2 * m) = (3 : ℝ) ^ (-2 * (m : ℤ)) := by
    unfold qPow; congr 1
  rw [hq2m, zpow_natCast] at hP
  rw [hL_sInf, hR_sInf]; linarith

end GeoHardJunction
