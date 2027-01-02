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

/-!
  Section 4 (part 2) of V08:
  - Finite pure-tail patching helpers with explicit `O(η)` cost,
  - `chargeC` window and gap bounds,
  - DS near-minimizer compactness (`ds_bad_diam_bound`, `ds_far_good`, `ds_subseq_limit`),
  - `ds_isLeast : IsLeast ds sigma`,
  - `(U15)` uniform exit marker `u15_exit_marker`,
  - `run_lemma` for near-optimal odd chains.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Finite pure-tail patching with explicit `O(η)` boundary cost -/

lemma hard_patchL_pureD {x u : ℤ → ℝ} (hh : Hard x u) (i : ℤ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hg : 1 / 2 - η ≤ gap x i) (hu : |u i - hVal| ≤ η) :
    let z : ℤ → ℝ := fun k => if k < i then x i - (1 / 2 + 2 * η) - ((i - 1 - k : ℤ) : ℝ) / 2 else x k
    let v : ℤ → ℝ := fun k => if k < i then hVal else u k
    Hard z v ∧
      (∀ k : ℤ, gap z k = if k < i - 1 then 1 / 2 else if k = i - 1 then 1 / 2 + 2 * η else gap x k) ∧
      (∀ k : ℤ, edgeR z v k = if k < i - 1 then 0
        else if k = i - 1 then (3 : ℝ) / 8 * (1 / 2 + 2 * η - 1) + (hVal ^ 2 + u i ^ 2) / 2
        else edgeR x u k) ∧
      ((3 : ℝ) / 8 * (1 / 2 + 2 * η - 1) + (hVal ^ 2 + u i ^ 2) / 2 ≤ 2 * η) := by
  intro z v
  have hgap : ∀ k : ℤ, gap z k = if k < i - 1 then 1 / 2 else if k = i - 1 then 1 / 2 + 2 * η else gap x k := by
    intro k; unfold gap; dsimp only [z]
    by_cases h1 : k < i - 1
    · simp only [h1, show k < i by omega, show k + 1 < i by omega, ↓reduceIte]; push_cast; ring
    · by_cases h2 : k = i - 1
      · subst h2; simp only [h1, show i - 1 < i by omega,
          show i - 1 + 1 = i by omega, lt_irrefl, ↓reduceIte]; push_cast; ring
      · simp only [h1, h2, show ¬(k < i) by omega, show ¬(k + 1 < i) by omega, ↓reduceIte]
  have hedge : ∀ k : ℤ, edgeR z v k = if k < i - 1 then 0
      else if k = i - 1 then (3 : ℝ) / 8 * (1 / 2 + 2 * η - 1) + (hVal ^ 2 + u i ^ 2) / 2
      else edgeR x u k := by
    intro k; unfold edgeR; rw [hgap k]; dsimp only [v]
    by_cases h1 : k < i - 1
    · simp only [h1, show k < i by omega, show k + 1 < i by omega, ↓reduceIte]
      nlinarith only [hVal_sq]
    · by_cases h2 : k = i - 1
      · subst h2; simp only [lt_irrefl, show i - 1 < i by omega, show i - 1 + 1 = i by omega, ↓reduceIte]
      · simp only [h1, h2, show ¬(k < i) by omega, show ¬(k + 1 < i) by omega, ↓reduceIte]
  have hbd : (3 : ℝ) / 8 * (1 / 2 + 2 * η - 1) + (hVal ^ 2 + u i ^ 2) / 2 ≤ 2 * η := by
    have hui : u i ≤ hVal + η := by linarith only [(abs_le.mp hu).2]
    have hui0 : 0 ≤ u i := by linarith only [(abs_le.mp hu).1, hVal_ge, hη1]
    have hsq : u i ^ 2 ≤ (hVal + η) ^ 2 := by nlinarith only [hui, hui0]
    nlinarith only [hsq, hVal_sq, hVal_le, hη0, hη1]
  have hh_zv : Hard z v := by
    obtain ⟨M, hM⟩ := hh.2.1
    refine ⟨fun k => by rw [hgap k]; split_ifs; norm_num; linarith only [hη0]; exact hh.1 k,
      ⟨max M hVal, fun k => by
        dsimp [v]; split_ifs
        · rw [abs_of_pos hVal_pos]; exact le_max_right _ _
        · exact (hM k).trans (le_max_left _ _)⟩,
      fun a b hab => ?_⟩
    wlog hlt : a < b generalizing a b
    · have := this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)); linarith only [this]
    by_cases ha : a < i
    · by_cases hb : b < i
      · dsimp [z, v]; simp only [ha, hb, ↓reduceIte]
        have hdx : (x i - (1 / 2 + 2 * η) - ((i - 1 - a : ℤ) : ℝ) / 2) -
            (x i - (1 / 2 + 2 * η) - ((i - 1 - b : ℤ) : ℝ) / 2) = -(((b - a : ℤ) : ℝ) / 2) := by
          push_cast; ring
        rw [hdx]
        by_cases h1 : b = a + 1
        · subst h1
          rw [show a + 1 - a = 1 by omega, zpow_neg_one_succ]
          have hsq : ((-1 : ℝ) ^ a * hVal - -(-1 : ℝ) ^ a * hVal) ^ 2 =
              ((-1 : ℝ) ^ a) ^ 2 * (2 * hVal) ^ 2 := by ring
          rw [hsq, zpow_neg_one_sq, one_mul, two_hVal_sq]; norm_num
        · have hba : (2 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ b - a by omega)
          nlinarith only [hba, sq_nonneg ((-1 : ℝ) ^ a * hVal - (-1 : ℝ) ^ b * hVal)]
      · dsimp [z, v]; simp only [ha, hb, ↓reduceIte]
        by_cases hcase : a = i - 1 ∧ b = i
        · rcases hcase with ⟨rfl, rfl⟩
          simp only [sub_self, Int.cast_zero, zero_div, sub_zero]
          have hdx : (x b - (1 / 2 + 2 * η) - x b) ^ 2 = (1 / 2 + 2 * η) ^ 2 := by ring
          have hdu : ((-1 : ℝ) ^ (b - 1) * hVal - (-1 : ℝ) ^ b * u b) ^ 2 = (hVal + u b) ^ 2 := by
            have hs : (-1 : ℝ) ^ b = -(-1 : ℝ) ^ (b - 1) := by
              conv_lhs => rw [show b = (b - 1) + 1 by omega]
              exact zpow_neg_one_succ (b - 1)
            rw [hs]
            calc _ = ((-1 : ℝ) ^ (b - 1)) ^ 2 * (hVal + u b) ^ 2 := by ring
              _ = _ := by rw [zpow_neg_one_sq, one_mul]
          rw [hdx, hdu]
          have hlb : 2 * hVal - η ≤ hVal + u b := by linarith only [(abs_le.mp hu).1]
          have hlb0 : 0 ≤ 2 * hVal - η := by linarith only [hVal_ge, hη1]
          have hsq : (2 * hVal - η) ^ 2 ≤ (hVal + u b) ^ 2 := by nlinarith only [hlb, hlb0]
          nlinarith only [hsq, hVal_sq, hVal_le, hη0]
        · have hge1 : 1 ≤ x b - (x i - (1 / 2 + 2 * η) - ((i - 1 - a : ℤ) : ℝ) / 2) := by
            by_cases ha1 : a = i - 1
            · subst ha1
              have hxb : x (i + 1) ≤ x b := hard_mono hh (by omega)
              unfold gap at hg
              simp only [sub_self, Int.cast_zero, zero_div, sub_zero]
              linarith only [hxb, hg, hη0]
            · have hxb : x i ≤ x b := hard_mono hh (by omega)
              have hd : (1 : ℝ) ≤ ((i - 1 - a : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ i - 1 - a by omega)
              linarith only [hxb, hd, hη0]
          nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ a * hVal - (-1 : ℝ) ^ b * u b)]
    · dsimp [z, v]; simp only [ha, show ¬(b < i) by omega, ↓reduceIte]
      exact hh.2.2 a b hab
  exact ⟨hh_zv, hgap, hedge, hbd⟩

lemma patchL_pureD_price_tail {x u : ℤ → ℝ} {eR c d : ℝ}
    (hh : Hard x u) (i : ℤ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hg : 1 / 2 - η ≤ gap x i) (hu : |u i - hVal| ≤ η)
    (heR : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico i (p : ℤ), edgeR x u k) atTop (nhds eR))
    (htR : Summable (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2 + (u (n : ℤ) - d) ^ 2)) :
    let z : ℤ → ℝ := fun k => if k < i then x i - (1 / 2 + 2 * η) - ((i - 1 - k : ℤ) : ℝ) / 2 else x k
    let v : ℤ → ℝ := fun k => if k < i then hVal else u k
    ∃ e', Price z v e' ∧ e' ≤ eR + 2 * η ∧ Tail z v (1 / 2) hVal c d ∧
      (∀ k : ℤ, i ≤ k → z k = x k ∧ v k = u k) ∧
      (∀ k : ℤ, |v k| ≤ max (|u k|) hVal) ∧
      (∀ k : ℤ, i + 1 ≤ k → chargeC z v k = chargeC x u k) := by
  intro z v
  obtain ⟨hhzv, hgap, hedge, hbd⟩ := hard_patchL_pureD hh i hη0 hη1 hg hu
  set bcost : ℝ := (3 : ℝ) / 8 * (1 / 2 + 2 * η - 1) + (hVal ^ 2 + u i ^ 2) / 2
  have hp : Price z v (eR + bcost) := by
    refine ⟨hhzv, ?_⟩
    have hcomp : Tendsto (fun p : ℕ × ℕ => (∑ k ∈ Finset.Ico i (p.2 : ℤ), edgeR x u k) + bcost)
        atTop (nhds (eR + bcost)) :=
      (heR.comp (by rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m), fun _ h => h.2⟩)).add_const _
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (i.natAbs + 2, i.natAbs + 2)] with p hp
    have h1 : -(p.1 : ℤ) ≤ i - 1 := by have := hp.1; omega
    have h2 : i ≤ (p.2 : ℤ) := by have := hp.2; omega
    rw [← sum_Ico_int_consecutive h1 (by omega : i - 1 ≤ (p.2 : ℤ)),
        ← sum_Ico_int_consecutive (by omega : i - 1 ≤ i) h2]
    have hL0 : ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (i - 1), edgeR z v k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hedge k, ite_eq_left (Finset.mem_Ico.mp hk).2]
    have hmid : ∑ k ∈ Finset.Ico (i - 1) i, edgeR z v k = bcost := by
      have hsing : Finset.Ico (i - 1) i = {i - 1} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton, hedge (i - 1), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have hRs : ∑ k ∈ Finset.Ico i (p.2 : ℤ), edgeR z v k = ∑ k ∈ Finset.Ico i (p.2 : ℤ), edgeR x u k :=
      Finset.sum_congr rfl fun k hk => by
        have hki := (Finset.mem_Ico.mp hk).1
        rw [hedge k, ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith only [hL0, hmid, hRs]
  have ht : Tail z v (1 / 2) hVal c d := by
    constructor
    · rw [← summable_nat_add_iff (i.natAbs + 2)]
      refine summable_zero.congr fun n => ?_
      have hk1 : -((n + (i.natAbs + 2) : ℕ) : ℤ) - 1 < i - 1 := by omega
      have hk2 : -((n + (i.natAbs + 2) : ℕ) : ℤ) - 1 < i := by omega
      rw [hgap, ite_eq_left hk1]; dsimp only [v]; rw [ite_eq_left (by omega)]; ring
    · rw [← summable_nat_add_iff (i.natAbs + 2)]
      refine ((summable_nat_add_iff (i.natAbs + 2)).mpr htR).congr fun n => ?_
      have hk1 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) < i - 1) := by omega
      have hk2 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) = i - 1) := by omega
      have hk3 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) < i) := by omega
      rw [hgap, ite_eq_right hk1, ite_eq_right hk2]; dsimp only [v]; rw [ite_eq_right (by omega)]
  have hc_eq : ∀ k : ℤ, i + 1 ≤ k → chargeC z v k = chargeC x u k := by
    intro k hk
    have hER : ∀ j : ℤ, i ≤ j → edgeR z v j = edgeR x u j := fun j hj => by
      rw [hedge j, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hv : ∀ j : ℤ, i ≤ j → v j = u j := fun j hj => by dsimp [v]; rw [ite_eq_right (by omega)]
    unfold chargeC nuR nuL deficit
    rw [hER (k - 1) (by omega), hER k (by omega), hER (k + 1) (by omega),
        show k - 1 + 1 = k by omega,
        hv (k - 1) (by omega), hv k (by omega), hv (k + 1) (by omega), hv (k + 1 + 1) (by omega)]
  refine ⟨eR + bcost, hp, by linarith only [hbd], ht,
    fun k hk => ⟨by dsimp [z]; rw [ite_eq_right (by omega)], by dsimp [v]; rw [ite_eq_right (by omega)]⟩,
    fun k => by dsimp [v]; split_ifs; rw [abs_of_pos hVal_pos]; exact le_max_right _ _; exact le_max_left _ _,
    hc_eq⟩

lemma patchR_pureD_price_tail {x u : ℤ → ℝ} {eL a b r : ℝ}
    (hh : Hard x u) (i : ℤ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hr : |r| = hVal) (hg : 1 / 2 - η ≤ gap x (i - 1)) (hu : |u i - r| ≤ η)
    (heL : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(p : ℤ)) i, edgeR x u k) atTop (nhds eL))
    (htL : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - a) ^ 2 + (u (-(n : ℤ) - 1) - b) ^ 2)) :
    ∃ z v e', Price z v e' ∧ e' ≤ eL + 2 * η ∧ Tail z v a b (1 / 2) r ∧
      (∀ k : ℤ, k ≤ i → z k = x k ∧ v k = u k) ∧
      (∀ k : ℤ, |v k| ≤ max (|u k|) hVal) ∧
      (∀ k : ℤ, k ≤ i - 2 → chargeC z v k = chargeC x u k) := by
  have hsign : r = hVal ∨ r = -hVal := by
    rcases le_or_gt 0 r with hp | hn
    · left; rwa [abs_of_nonneg hp] at hr
    · right; rw [abs_of_neg hn] at hr; linarith
  have hrev_case : ∀ (x' u' : ℤ → ℝ) (eL' a' b' : ℝ),
      Hard x' u' → 1 / 2 - η ≤ gap x' (i - 1) → |u' i - hVal| ≤ η →
      Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(p : ℤ)) i, edgeR x' u' k) atTop (nhds eL') →
      Summable (fun n : ℕ => (gap x' (-(n : ℤ) - 1) - a') ^ 2 + (u' (-(n : ℤ) - 1) - b') ^ 2) →
      ∃ z v e', Price z v e' ∧ e' ≤ eL' + 2 * η ∧ Tail z v a' b' (1 / 2) hVal ∧
        (∀ k : ℤ, k ≤ i → z k = x' k ∧ v k = u' k) ∧
        (∀ k : ℤ, |v k| ≤ max (|u' k|) hVal) ∧
        (∀ k : ℤ, k ≤ i - 2 → chargeC z v k = chargeC x' u' k) := by
    intro x' u' eL' a' b' hh' hg' hu' heL' htL'
    let xr : ℤ → ℝ := fun k => -x' (0 - k)
    let ur : ℤ → ℝ := fun k => u' (0 - k)
    have hhr : Hard xr ur := hard_rev hh' 0
    have hgr : 1 / 2 - η ≤ gap xr (-i) := by
      have : gap xr (-i) = gap x' (i - 1) := by
        unfold gap; dsimp only [xr]
        rw [show (0 : ℤ) - (-i + 1) = i - 1 by omega, show (0 : ℤ) - -i = i - 1 + 1 by omega]; ring
      rwa [this]
    have hur : |ur (-i) - hVal| ≤ η := by simpa only [ur, zero_sub, neg_neg] using hu'
    have heRr : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-i) (p : ℤ), edgeR xr ur k) atTop (nhds eL') := by
      have hbij : ∀ p : ℕ, ∑ k ∈ Finset.Ico (-i) (p : ℤ), edgeR xr ur k =
          ∑ t ∈ Finset.Ico (-(p : ℤ)) i, edgeR x' u' t := fun p =>
        Finset.sum_bij (fun k _ => -k - 1)
          (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
          (fun _ _ _ _ h => by omega)
          (fun t ht => ⟨-t - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht; omega), by omega⟩)
          (fun k _ => by have := edgeR_rev x' u' 0 k; simpa only [xr, ur, zero_sub] using this)
      simp_rw [hbij]; exact heL'
    have htRr : Summable (fun n : ℕ => (gap xr (n : ℤ) - a') ^ 2 + (ur (n : ℤ) - b') ^ 2) := by
      have hg_s : Summable (fun n : ℕ => (gap x' (-(n : ℤ) - 1) - a') ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_right (sq_nonneg _)) htL'
      have hu_s : Summable (fun n : ℕ => (u' (-(n : ℤ) - 1) - b') ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_left (sq_nonneg _)) htL'
      rw [← summable_nat_add_iff 1]
      exact (((summable_nat_add_iff 1).mpr hg_s).add hu_s).congr fun n => by
        unfold gap; dsimp only [xr, ur]
        rw [show (0 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
            show (0 : ℤ) - (((n + 1 : ℕ) : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) - 1 by omega,
            show -((n + 1 : ℕ) : ℤ) - 1 + 1 = -(n : ℤ) - 1 by omega]; ring
    obtain ⟨e', hpr, hle, htr, hag, hbd, hcc⟩ :=
      patchL_pureD_price_tail hhr (-i) hη0 hη1 hgr hur heRr htRr
    set zr : ℤ → ℝ := fun k => if k < -i then xr (-i) - (1 / 2 + 2 * η) - ((-i - 1 - k : ℤ) : ℝ) / 2 else xr k
    set vr : ℤ → ℝ := fun k => if k < -i then hVal else ur k
    refine ⟨fun k => -zr (0 - k), fun k => vr (0 - k), e', price_rev hpr 0, hle,
      tail_rev htr 0,
      fun k hk => by
        have h := hag (-k) (by omega)
        dsimp only [xr, ur] at h ⊢
        simp only [zero_sub] at h ⊢
        exact ⟨by rw [h.1, neg_neg, neg_neg], by simpa only [neg_neg] using h.2⟩,
      fun k => by simpa only [ur, zero_sub, neg_neg] using hbd (-k),
      fun k hk => ?_⟩
    have hv_eq : ∀ j : ℤ, j ≤ i → vr (0 - j) = u' j := fun j hj => by
      simpa only [ur, zero_sub, neg_neg] using (hag (-j) (by omega)).2
    have hER_eq : ∀ j : ℤ, j ≤ i - 1 → edgeR (fun k => -zr (0 - k)) (fun k => vr (0 - k)) j = edgeR x' u' j := fun j hj => by
      rw [edgeR_rev zr vr 0 j]
      have h1 : ∀ t : ℤ, -i ≤ t → edgeR zr vr t = edgeR xr ur t := fun t ht => by
        unfold edgeR gap
        rw [(hag t ht).1, (hag (t + 1) (by omega)).1, (hag t ht).2, (hag (t + 1) (by omega)).2]
      rw [h1 (0 - j - 1) (by omega), edgeR_rev x' u' 0 (0 - j - 1), show (0 : ℤ) - (0 - j - 1) - 1 = j by omega]
    unfold chargeC nuR nuL deficit
    rw [hER_eq (k - 1) (by omega), hER_eq k (by omega), hER_eq (k + 1) (by omega),
        show k - 1 + 1 = k by omega]
    dsimp only
    rw [hv_eq (k - 1) (by omega), hv_eq k (by omega), hv_eq (k + 1) (by omega), hv_eq (k + 1 + 1) (by omega)]
  rcases hsign with rfl | rfl
  · exact hrev_case x u eL a b hh hg hu heL htL
  · obtain ⟨z, v, e', hp', hle, ht', hag, hbd, hcc⟩ :=
      hrev_case x (fun k => -u k) eL a (-b) (hard_neg_u hh) hg
        (by rw [show -u i - hVal = -(u i - -hVal) by ring, abs_neg]; exact hu)
        (by convert heL using 1; ext p; exact Finset.sum_congr rfl fun k _ => by unfold edgeR; ring)
        (htL.congr fun n => by ring)
    refine ⟨z, fun k => -v k, e', price_neg_u hp', hle,
      by simpa only [neg_neg] using tail_neg_u ht',
      fun k hk => ⟨(hag k hk).1, by dsimp only; rw [(hag k hk).2, neg_neg]⟩,
      fun k => by simpa only [abs_neg] using hbd k,
      fun k hk => by
        have hce : ∀ (X U : ℤ → ℝ) (t : ℤ), chargeC X (fun j => -U j) t = chargeC X U t := fun X U t => by
          unfold chargeC nuR nuL deficit edgeR; simp only [abs_neg, neg_sq]
        rw [hce z v k, hcc k hk, hce x u k]⟩

lemma patchR_pureS_price_tail {x u : ℤ → ℝ} {eL a b : ℝ}
    (hh : Hard x u) (i : ℤ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hg : 1 - η ≤ gap x (i - 1)) (hu : |u i| ≤ η)
    (heL : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(p : ℤ)) i, edgeR x u k) atTop (nhds eL))
    (htL : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - a) ^ 2 + (u (-(n : ℤ) - 1) - b) ^ 2)) :
    ∃ z v e', Price z v e' ∧ e' ≤ eL + η ∧ Tail z v a b 1 0 ∧
      (∀ k : ℤ, k ≤ i → z k = x k ∧ v k = u k) ∧
      (∀ k : ℤ, |v k| ≤ |u k|) ∧
      (∀ k : ℤ, k ≤ i - 2 → chargeC z v k = chargeC x u k) := by
  have hrr_ge : 9 / 10 ≤ rr (u i) := by
    have h1 := rr_sq (hu.trans (by linarith only [hη1]))
    nlinarith only [rr_nonneg (u i), h1, sq_abs (u i), abs_nonneg (u i), hu, hη1]
  have hsep : ∀ j : ℤ, j < i → 1 ≤ (x i + rr (u i) - x j) ^ 2 + u j ^ 2 := fun j hj => by
    have hxm : x j ≤ x (i - 1) := hard_mono hh (by omega)
    have hgap1 : x i - x (i - 1) = gap x (i - 1) := by unfold gap; rw [show i - 1 + 1 = i by omega]
    have hd : 1 ≤ x i + rr (u i) - x j := by linarith only [hxm, hgap1, hg, hrr_ge, hη1]
    nlinarith only [hd, sq_nonneg (u j)]
  have hp := exists_price_patchRX_eq hh i (rr_nonneg (u i)) hsep le_rfl heL
  have hbd : (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2 ≤ η := by
    have h1 : rr (u i) ≤ 1 := by unfold rr; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (u i)])
    have h2 : u i ^ 2 ≤ η ^ 2 := by nlinarith only [hu, sq_abs (u i), abs_nonneg (u i)]
    nlinarith only [h1, h2, hη0, hη1]
  have htzv : Tail (patchRX x i (rr (u i))) (patchRU u i) a b 1 0 := by
    constructor
    · rw [← summable_nat_add_iff (i.natAbs + 2)]
      refine ((summable_nat_add_iff (i.natAbs + 2)).mpr htL).congr fun n => ?_
      have hk1 : -((n + (i.natAbs + 2) : ℕ) : ℤ) - 1 < i := by omega
      have hk2 : -((n + (i.natAbs + 2) : ℕ) : ℤ) - 1 ≤ i := by omega
      rw [gap_patchRX, ite_eq_left hk1]; unfold patchRU; rw [ite_eq_left hk2]
    · rw [← summable_nat_add_iff (i.natAbs + 2)]
      refine summable_zero.congr fun n => ?_
      have hk1 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) < i) := by omega
      have hk2 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) = i) := by omega
      have hk3 : ¬(((n + (i.natAbs + 2) : ℕ) : ℤ) ≤ i) := by omega
      rw [gap_patchRX, ite_eq_right hk1, ite_eq_right hk2]; unfold patchRU; rw [ite_eq_right hk3]; ring
  refine ⟨patchRX x i (rr (u i)), patchRU u i, _, hp, by linarith only [hbd], htzv,
    fun k hk => ⟨by unfold patchRX; rw [ite_eq_left hk], by unfold patchRU; rw [ite_eq_left hk]⟩,
    fun k => by unfold patchRU; split_ifs; exact le_rfl; simp,
    fun k hk => ?_⟩
  have hER_eq : ∀ j : ℤ, j ≤ i - 1 → edgeR (patchRX x i (rr (u i))) (patchRU u i) j = edgeR x u j := fun j hj => by
    unfold edgeR patchRU; rw [gap_patchRX, ite_eq_left (by omega : j < i),
      ite_eq_left (by omega : j ≤ i), ite_eq_left (by omega : j + 1 ≤ i)]
  have hv_eq : ∀ j : ℤ, j ≤ i → patchRU u i j = u j := fun j hj => by unfold patchRU; rw [ite_eq_left hj]
  unfold chargeC nuR nuL deficit
  rw [hER_eq (k - 1) (by omega), hER_eq k (by omega), hER_eq (k + 1) (by omega),
      show k - 1 + 1 = k by omega,
      hv_eq (k - 1) (by omega), hv_eq k (by omega), hv_eq (k + 1) (by omega), hv_eq (k + 1 + 1) (by omega)]

lemma patchL_pureS_price_tail {x u : ℤ → ℝ} {eR c d : ℝ}
    (hh : Hard x u) (i : ℤ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hg : 1 - η ≤ gap x i) (hu : |u i| ≤ η)
    (heR : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico i (p : ℤ), edgeR x u k) atTop (nhds eR))
    (htR : Summable (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2 + (u (n : ℤ) - d) ^ 2)) :
    ∃ z v e', Price z v e' ∧ e' ≤ eR + η ∧ Tail z v 1 0 c d ∧
      (∀ k : ℤ, i ≤ k → z k = x k ∧ v k = u k) ∧
      (∀ k : ℤ, |v k| ≤ |u k|) ∧
      (∀ k : ℤ, i + 1 ≤ k → chargeC z v k = chargeC x u k) := by
  let xr : ℤ → ℝ := fun k => -x (0 - k)
  let ur : ℤ → ℝ := fun k => u (0 - k)
  have hhr : Hard xr ur := hard_rev hh 0
  have hgr : 1 - η ≤ gap xr (-i - 1) := by
    have : gap xr (-i - 1) = gap x i := by
      unfold gap; dsimp only [xr]
      rw [show (0 : ℤ) - (-i - 1 + 1) = i by omega, show (0 : ℤ) - (-i - 1) = i + 1 by omega]; ring
    rwa [this]
  have hur : |ur (-i)| ≤ η := by simpa only [ur, zero_sub, neg_neg] using hu
  have heLr : Tendsto (fun p : ℕ => ∑ k ∈ Finset.Ico (-(p : ℤ)) (-i), edgeR xr ur k) atTop (nhds eR) := by
    have hbij : ∀ p : ℕ, ∑ k ∈ Finset.Ico (-(p : ℤ)) (-i), edgeR xr ur k =
        ∑ t ∈ Finset.Ico i (p : ℤ), edgeR x u t := fun p =>
      Finset.sum_bij (fun k _ => -k - 1)
        (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨-t - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht; omega), by omega⟩)
        (fun k _ => by have := edgeR_rev x u 0 k; simpa only [xr, ur, zero_sub] using this)
    simp_rw [hbij]; exact heR
  have htLr : Summable (fun n : ℕ => (gap xr (-(n : ℤ) - 1) - c) ^ 2 + (ur (-(n : ℤ) - 1) - d) ^ 2) := by
    have hg_s : Summable (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_right (sq_nonneg _)) htR
    have hu_s : Summable (fun n : ℕ => (u (n : ℤ) - d) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_left (sq_nonneg _)) htR
    exact (hg_s.add ((summable_nat_add_iff 1).mpr hu_s)).congr fun n => by
      unfold gap; dsimp only [xr, ur]
      rw [show (0 : ℤ) - (-(n : ℤ) - 1 + 1) = (n : ℤ) by omega,
          show (0 : ℤ) - (-(n : ℤ) - 1) = (n : ℤ) + 1 by omega,
          show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]; ring
  obtain ⟨zr, vr, e', hpr, hle, htr, hag, hbd, hcc⟩ :=
    patchR_pureS_price_tail hhr (-i) hη0 hη1 hgr hur heLr htLr
  refine ⟨fun k => -zr (0 - k), fun k => vr (0 - k), e', price_rev hpr 0, hle,
    tail_rev htr 0,
    fun k hk => by
      have h := hag (-k) (by omega)
      dsimp only [xr, ur] at h ⊢
      simp only [zero_sub, neg_neg] at h ⊢
      exact ⟨by rw [h.1, neg_neg], h.2⟩,
    fun k => by simpa only [ur, zero_sub, neg_neg] using hbd (-k),
    fun k hk => ?_⟩
  have hv_eq : ∀ j : ℤ, i ≤ j → vr (0 - j) = u j := fun j hj => by
    simpa only [ur, zero_sub, neg_neg] using (hag (-j) (by omega)).2
  have hER_eq : ∀ j : ℤ, i ≤ j → edgeR (fun k => -zr (0 - k)) (fun k => vr (0 - k)) j = edgeR x u j := fun j hj => by
    rw [edgeR_rev zr vr 0 j]
    have h1 : ∀ t : ℤ, t ≤ -i - 1 → edgeR zr vr t = edgeR xr ur t := fun t ht => by
      unfold edgeR gap
      rw [(hag t (by omega)).1, (hag (t + 1) (by omega)).1, (hag t (by omega)).2, (hag (t + 1) (by omega)).2]
    rw [h1 (0 - j - 1) (by omega), edgeR_rev x u 0 (0 - j - 1), show (0 : ℤ) - (0 - j - 1) - 1 = j by omega]
  unfold chargeC nuR nuL deficit
  rw [hER_eq (k - 1) (by omega), hER_eq k (by omega), hER_eq (k + 1) (by omega),
      show k - 1 + 1 = k by omega]
  dsimp only
  rw [hv_eq (k - 1) (by omega), hv_eq k (by omega), hv_eq (k + 1) (by omega), hv_eq (k + 1 + 1) (by omega)]

/-! ### `chargeC` running-sum and gap bounds -/

lemma sum_chargeC_le_price {x u : ℤ → ℝ} {e a b c d : ℝ}
    (hp : Price x u e) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    (ht : Tail x u a b c d)
    (hL : (a = 1 ∧ b = 0) ∨ (a = 1 / 2 ∧ |b| = hVal))
    (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal))
    {L R : ℤ} :
    ∑ i ∈ Finset.Ico L R, chargeC x u i ≤ e := by
  obtain ⟨htend, _⟩ := price_eq_tsum_chargeC hp hcap ht hL hR
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (L.natAbs + 1, R.natAbs + 1)] with p hp_ge
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico (by have := hp_ge.1; omega) (by have := hp_ge.2; omega))
    fun i _ _ => chargeC_nonneg hp.1 hcap i

lemma gap_le_of_chargeC_le {x u : ℤ → ℝ} (hh : Hard x u) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    {i : ℤ} {B : ℝ} (hC : chargeC x u i ≤ B) :
    gap x i ≤ 1 + (8 / 3) * (B + 3 / 2) := by
  have hsqrt_le : Real.sqrt (3 / 8) ≤ 614 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdef_le : ∀ j : ℤ, deficit x u j ≤ 3 / 8 := fun j => by
    unfold deficit edgeR
    have := hh.1 j; have := sq_nonneg (u j); have := sq_nonneg (u (j + 1))
    exact max_le (by linarith) (by norm_num)
  have hdef_nn : ∀ j : ℤ, 0 ≤ deficit x u j := fun j => le_max_right _ _
  have hsh_le : ∀ a b : ℝ, |a| ≤ 614 / 1000 → |b| ≤ 614 / 1000 → share |a| |b| ≤ 2 := fun a b ha hb => by
    unfold share; linarith [abs_nonneg a, hb]
  have hnuR : nuR x u (i - 1) ≤ 3 / 4 := by
    unfold nuR
    calc share |u (i - 1)| |u (i - 1 + 1)| * deficit x u (i - 1)
        ≤ 2 * (3 / 8) := mul_le_mul (hsh_le _ _ ((hcap _).trans hsqrt_le) ((hcap _).trans hsqrt_le))
          (hdef_le _) (hdef_nn _) (by norm_num)
      _ = 3 / 4 := by norm_num
  have hnuL : nuL x u (i + 1) ≤ 3 / 4 := by
    unfold nuL
    calc share |u (i + 1 + 1)| |u (i + 1)| * deficit x u (i + 1)
        ≤ 2 * (3 / 8) := mul_le_mul (hsh_le _ _ ((hcap _).trans hsqrt_le) ((hcap _).trans hsqrt_le))
          (hdef_le _) (hdef_nn _) (by norm_num)
      _ = 3 / 4 := by norm_num
  unfold chargeC edgeR at hC
  linarith [hdef_nn i, sq_nonneg (u i), sq_nonneg (u (i + 1))]

/-! ### Good/bad edge predicates and DS near-minimizer compactness -/

def isGoodS (η : ℝ) (x u : ℤ → ℝ) (i : ℤ) : Prop :=
  |gap x i - 1| < η ∧ |u i| < η ∧ |u (i + 1)| < η

def isGoodD (η : ℝ) (x u : ℤ → ℝ) (i : ℤ) : Prop :=
  |gap x i - 1 / 2| < η ∧ abs (|u i| - hVal) < η ∧ abs (|u (i + 1)| - hVal) < η ∧ 0 < u i * u (i + 1)

def isBad (η : ℝ) (x u : ℤ → ℝ) (i : ℤ) : Prop :=
  ¬isGoodS η x u i ∧ ¬isGoodD η x u i

lemma isBad_iff_bad_edge_pos {η : ℝ} (hη : 0 < η) {x u : ℤ → ℝ} {i : ℤ} (hbd : isBad η x u i) :
    ¬(gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) ∧
    ¬(gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) ∧
    (η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)|) ∧
    (η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0) := by
  have h1 : η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)| := by
    by_contra hc; push Not at hc; exact hbd.1 hc
  have h2 : η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0 := by
    by_contra hc; push Not at hc; exact hbd.2 hc
  exact ⟨fun ⟨hg, h0, h1'⟩ => hbd.1 (by unfold isGoodS; simp [hg, h0, h1', hη]),
    fun ⟨hg, h0, h1', hs⟩ => hbd.2 (by unfold isGoodD; simp [hg, h0, h1', hs, hη]), h1, h2⟩

lemma not_switch_good {η : ℝ} (hη : η < 1 / 10) {x u : ℤ → ℝ} (i : ℤ) :
    ¬(isGoodS η x u i ∧ isGoodD η x u (i + 1)) ∧
    ¬(isGoodD η x u i ∧ isGoodS η x u (i + 1)) ∧
    (isGoodD η x u i → isGoodD η x u (i + 1) → (0 < u i ↔ 0 < u (i + 1))) := by
  have hh4 : 433 / 1000 ≤ hVal := hVal_ge
  refine ⟨fun ⟨hS, hD⟩ => ?_, fun ⟨hD, hS⟩ => ?_, fun hD1 hD2 => ?_⟩
  · have h1 := hS.2.2; have h2 := (abs_lt.mp hD.2.1).1
    have := abs_sub_abs_le_abs_sub (u (i + 1)) 0
    linarith [abs_lt.mp h1]
  · have h1 := hS.2.1; have h2 := (abs_lt.mp hD.2.2.1).1
    linarith
  · have hp := hD1.2.2.2
    constructor <;> intro h <;> nlinarith only [hp, h]

lemma good_implies_not_bad_iff {η : ℝ} {x u : ℤ → ℝ} {i : ℤ} :
    ¬isBad η x u i ↔ isGoodS η x u i ∨ isGoodD η x u i := by
  unfold isBad; tauto

/-- Any `DS` chain with `|u| ≤ √(3/8)` and `e ≤ sigma + 1` has at most `M` bad edges (at `η = 1/100`). -/
lemma ds_bad_card_le {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
      (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + 1 →
      ∀ S : Finset ℤ, (∀ i ∈ S, isBad η x u i) → S.card ≤ M := by
  obtain ⟨c, hc, hbad⟩ := bad_edge_pos η hη
  refine ⟨Nat.ceil (3 * (sigma + 1) / c), fun x u e hp ht hcap he S hS => ?_⟩
  by_cases hne : S.Nonempty
  · set L := S.min' hne - 1
    set R := S.max' hne + 2
    have hsum1 : (S.card : ℝ) * c ≤ ∑ i ∈ S, (chargeC x u (i - 1) + chargeC x u i + chargeC x u (i + 1)) := by
      have := Finset.sum_le_sum fun i hi => by
        obtain ⟨h1, h2, h3, h4⟩ := isBad_iff_bad_edge_pos hη (hS i hi)
        exact hbad x u hp.1 hcap i h1 h2 h3 h4
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hsub : ∀ sh : ℤ, -1 ≤ sh → sh ≤ 1 →
        ∑ i ∈ S, chargeC x u (i + sh) ≤ ∑ k ∈ Finset.Ico L R, chargeC x u k := fun sh hs1 hs2 => by
      have hbij : ∑ i ∈ S, chargeC x u (i + sh) = ∑ k ∈ S.image (· + sh), chargeC x u k :=
        (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => chargeC_nonneg hp.1 hcap k)
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_Ico.mpr ⟨by have := Finset.min'_le S i hi; dsimp [L]; omega,
        by have := Finset.le_max' S i hi; dsimp [R]; omega⟩
    have hsum2 : ∑ i ∈ S, (chargeC x u (i - 1) + chargeC x u i + chargeC x u (i + 1)) ≤ 3 * e := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha := hsub (-1) le_rfl (by omega)
      have hb := hsub 0 (by omega) (by omega)
      have hc' := hsub 1 (by omega) le_rfl
      have hIco := sum_chargeC_le_price hp hcap ht (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩) (L := L) (R := R)
      simp only [add_zero, show ∀ i : ℤ, i + (-1) = i - 1 by intro i; ring] at ha hb hc'
      linarith
    have hcard : (S.card : ℝ) ≤ 3 * (sigma + 1) / c := by
      rw [le_div_iff₀ hc]; linarith
    exact_mod_cast hcard.trans (Nat.le_ceil _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma exists_clean_cut_of_long {x u : ℤ → ℝ} {e δ cδ : ℝ} (hδ : 0 < δ) (hcδ : 0 < cδ)
    (hbad : ∀ (x u : ℤ → ℝ), Hard x u → (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → ∀ i : ℤ,
      ¬(gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) →
      ¬(gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) →
      (δ ≤ |gap x i - 1| ∨ δ ≤ |u i| ∨ δ ≤ |u (i + 1)|) →
      (δ ≤ |gap x i - 1 / 2| ∨ δ ≤ abs (|u i| - hVal) ∨ δ ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0) →
      cδ ≤ chargeC x u (i - 1) + chargeC x u i + chargeC x u (i + 1))
    (hp : Price x u e) (ht : Tail x u (1 / 2) hVal 1 0)
    (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    {A B : ℤ} (hstep : A + (5 * (Nat.floor (e / cδ) + 2) : ℤ) ≤ B) :
    ∃ m : ℤ, A + 2 ≤ m ∧ m + 2 ≤ B ∧ ¬isBad δ x u (m - 1) ∧ ¬isBad δ x u m ∧ ¬isBad δ x u (m + 1) := by
  set K := Nat.floor (e / cδ) + 2
  by_contra hall; push Not at hall
  have hslot : ∀ t ∈ Finset.range K,
      cδ ≤ ∑ j ∈ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5), chargeC x u j := by
    intro t ht'
    have ht_lt : t < K := Finset.mem_range.mp ht'
    set m : ℤ := A + 5 * (t : ℤ) + 2
    have hbad_one : isBad δ x u (m - 1) ∨ isBad δ x u m ∨ isBad δ x u (m + 1) := by
      by_contra hnone; push Not at hnone
      exact hnone.2.2 (hall m (by dsimp [m]; omega) (by dsimp [m]; omega) hnone.1 hnone.2.1)
    have hbound_at : ∀ r : ℤ, isBad δ x u r → m - 1 ≤ r → r ≤ m + 1 →
        cδ ≤ ∑ j ∈ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5), chargeC x u j := fun r hr h1 h2 => by
      obtain ⟨b1, b2, b3, b4⟩ := isBad_iff_bad_edge_pos hδ hr
      have hc := hbad x u hp.1 hcap r b1 b2 b3 b4
      have hsub : Finset.Ico (r - 1) (r + 2) ⊆ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5) :=
        Finset.Ico_subset_Ico (by dsimp [m] at h1; omega) (by dsimp [m] at h2; omega)
      have hseq : ∑ j ∈ Finset.Ico (r - 1) (r + 2), chargeC x u j =
          chargeC x u (r - 1) + chargeC x u r + chargeC x u (r + 1) := by
        have e1 : Finset.Ico (r - 1) (r + 2) = {r - 1, r, r + 1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [e1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      exact (hc.trans_eq hseq.symm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun j _ _ => chargeC_nonneg hp.1 hcap j)
    rcases hbad_one with h | h | h
    · exact hbound_at (m - 1) h le_rfl (by omega)
    · exact hbound_at m h (by omega) (by omega)
    · exact hbound_at (m + 1) h (by omega) le_rfl
  have hsum_lb : (K : ℝ) * cδ ≤ ∑ t ∈ Finset.range K,
      ∑ j ∈ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5), chargeC x u j := by
    have := Finset.sum_le_sum hslot
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsum_ub : ∑ t ∈ Finset.range K,
      ∑ j ∈ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5), chargeC x u j ≤ e := by
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n,
        ∑ j ∈ Finset.Ico (A + 5 * (t : ℤ)) (A + 5 * (t : ℤ) + 5), chargeC x u j =
        ∑ j ∈ Finset.Ico A (A + 5 * (n : ℤ)), chargeC x u j := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih,
          show A + 5 * ((n + 1 : ℕ) : ℤ) = A + 5 * (n : ℤ) + 5 by push_cast; ring,
          sum_Ico_int_consecutive (by omega) (by omega)]
    rw [htele K]
    exact sum_chargeC_le_price hp hcap ht (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩)
  have hgt : e < (K : ℝ) * cδ := by
    have h1 : e / cδ < (K : ℝ) := by
      have : e / cδ < (Nat.floor (e / cδ) : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [K]; push_cast; linarith
    exact (div_lt_iff₀ hcδ).mp h1
  linarith

/-- Uniform bad-edge diameter bound (using `η₀ = 1/100`). -/
lemma ds_bad_diam_bound :
    ∃ (B : ℕ) (ε₁ : ℝ), 0 < ε₁ ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + ε₁ →
        (∃ i : ℤ, isBad (1 / 100) x u i) ∧
        (∀ i j : ℤ, isBad (1 / 100) x u i → isBad (1 / 100) x u j → |i - j| ≤ (B : ℤ)) ∧
        (∀ i : ℤ, (∀ j, isBad (1 / 100) x u j → j + (B : ℤ) < i) → isGoodS (1 / 100) x u i) ∧
        (∀ i : ℤ, (∀ j, isBad (1 / 100) x u j → i + (B : ℤ) < j) → isGoodD (1 / 100) x u i ∧ 0 < u i) := by
  have hη0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hη1 : (1 / 100 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨c0, hc0, hbad0⟩ := bad_edge_pos (1 / 100) hη0
  obtain ⟨M, hM⟩ := ds_bad_card_le hη0
  set δ : ℝ := min (1 / 1000) (c0 / 16)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 1000 := min_le_left _ _
  have hδc : δ ≤ c0 / 16 := min_le_right _ _
  obtain ⟨cδ, hcδ, hbadδ⟩ := bad_edge_pos δ hδ0
  set G : ℕ := 5 * (Nat.floor ((sigma + 1) / cδ) + 2) + 8
  set B : ℕ := M * G + G
  set ε₁ : ℝ := min (c0 / 4) (1 / 1000)
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  refine ⟨B, ε₁, hε₁, fun x u e hp ht hcap he => ?_⟩
  have he1 : e ≤ sigma + 1 := he.trans (by linarith [min_le_right (c0 / 4) (1 / 1000)])
  have hcap_le : ∀ k, |u k| ≤ 614 / 1000 := fun k =>
    (hcap k).trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hex_bad : ∃ i : ℤ, isBad (1 / 100) x u i := by
    obtain ⟨i, h1, h2, h3, h4⟩ := exists_bad_edge_of_diff_tails ht
      (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hη0 hη1
    exact ⟨i, fun hS => by rcases h3 with h | h | h; linarith [hS.1]; linarith [hS.2.1]; linarith [hS.2.2],
      fun hD => by rcases h4 with h | h | h | h; linarith [hD.1]; linarith [hD.2.1]; linarith [hD.2.2.1]; linarith [hD.2.2.2]⟩
  -- Key lemma: NO two bad edges `a < b` can have an all-good gap of length `≥ G` between them!
  have hno_gap : ∀ a b : ℤ, a + (G : ℤ) ≤ b → isBad (1 / 100) x u a → isBad (1 / 100) x u b →
      (∀ k : ℤ, a < k → k < b → ¬isBad (1 / 100) x u k) → False := by
    intro a b hab hba hbb hgood
    have hstep : (a + 4) + (5 * (Nat.floor (e / cδ) + 2) : ℤ) ≤ b - 4 := by
      have hf : Nat.floor (e / cδ) ≤ Nat.floor ((sigma + 1) / cδ) :=
        Nat.floor_mono (div_le_div_of_nonneg_right he1 hcδ.le)
      dsimp [G] at hab; omega
    obtain ⟨m, hm1, hm2, hg1, hg2, hg3⟩ :=
      exists_clean_cut_of_long hδ0 hcδ hbadδ hp ht hcap hstep
    obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price hp m
    -- All edges in `(a, b)` are good and cannot switch type!
    have htype : (∀ k : ℤ, a < k → k < b → isGoodS (1 / 100) x u k) ∨
        (∀ k : ℤ, a < k → k < b → isGoodD (1 / 100) x u k) := by
      have h1 := good_implies_not_bad_iff.mp (hgood (a + 1) (by omega) (by omega))
      rcases h1 with hS1 | hD1
      · left
        have hgen : ∀ n : ℕ, ∀ k : ℤ, a < k → k < b → (k - (a + 1)).toNat = n → isGoodS (1 / 100) x u k := by
          intro n; induction n with
          | zero =>
            intro k hk1 _ hk
            have : k = a + 1 := by omega
            rwa [this]
          | succ n ih =>
            intro k hk1 hk2 hk
            have hprev := ih (k - 1) (by omega) (by omega) (by omega)
            rcases good_implies_not_bad_iff.mp (hgood k hk1 hk2) with hSk | hDk
            · exact hSk
            · exfalso; exact (not_switch_good hη1 (k - 1)).1 ⟨hprev, by rwa [show k - 1 + 1 = k by omega]⟩
        exact fun k hk1 hk2 => hgen _ k hk1 hk2 rfl
      · right
        have hgen : ∀ n : ℕ, ∀ k : ℤ, a < k → k < b → (k - (a + 1)).toNat = n → isGoodD (1 / 100) x u k := by
          intro n; induction n with
          | zero =>
            intro k hk1 _ hk
            have : k = a + 1 := by omega
            rwa [this]
          | succ n ih =>
            intro k hk1 hk2 hk
            have hprev := ih (k - 1) (by omega) (by omega) (by omega)
            rcases good_implies_not_bad_iff.mp (hgood k hk1 hk2) with hSk | hDk
            · exfalso; exact (not_switch_good hη1 (k - 1)).2.1 ⟨hprev, by rwa [show k - 1 + 1 = k by omega]⟩
            · exact hDk
        exact fun k hk1 hk2 => hgen _ k hk1 hk2 rfl
    have hbad_sum : c0 ≤ chargeC x u (a - 1) + chargeC x u a + chargeC x u (a + 1) ∧
        c0 ≤ chargeC x u (b - 1) + chargeC x u b + chargeC x u (b + 1) := by
      obtain ⟨a1, a2, a3, a4⟩ := isBad_iff_bad_edge_pos hη0 hba
      obtain ⟨b1, b2, b3, b4⟩ := isBad_iff_bad_edge_pos hη0 hbb
      exact ⟨hbad0 x u hp.1 hcap a a1 a2 a3 a4, hbad0 x u hp.1 hcap b b1 b2 b3 b4⟩
    have hcharge_win : ∀ (z v : ℤ → ℝ) (r : ℤ),
        (∀ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k = chargeC x u k) →
        c0 ≤ chargeC x u (r - 1) + chargeC x u r + chargeC x u (r + 1) →
        c0 ≤ ∑ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k := fun z v r heq hlb => by
      have hseq : ∑ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k =
          chargeC x u (r - 1) + chargeC x u r + chargeC x u (r + 1) := by
        have e1 : Finset.Ico (r - 1) (r + 2) = {r - 1, r, r + 1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [e1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
            heq (r - 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
            heq r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            heq (r + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]; ring
      linarith
    rcases htype with hSt | hDt
    · -- Good segment is type `S` → `m - 1, m` are `δ`-good of type `S`!
      have hSm1 : isGoodS δ x u (m - 1) := by
        rcases good_implies_not_bad_iff.mp hg1 with h | h
        · exact h
        · exfalso; exact (not_switch_good hη1 (m - 1)).2.1
            ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.1.trans (by linarith), h.2.2.2⟩,
             by simpa [show m - 1 + 1 = m by omega] using hSt m (by omega) (by omega)⟩
      have hSm : isGoodS δ x u m := by
        rcases good_implies_not_bad_iff.mp hg2 with h | h
        · exact h
        · exfalso; exact (not_switch_good hη1 m).2.1
            ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.1.trans (by linarith), h.2.2.2⟩,
             hSt (m + 1) (by omega) (by omega)⟩
      obtain ⟨zL, vL, eL', hpL, hleL, htL, _, hvLcap, hccL⟩ :=
        patchR_pureS_price_tail hp.1 m hδ0 (by linarith) (by linarith [(abs_lt.mp hSm1.1).1]) hSm.2.1.le heL ht.1
      obtain ⟨zR, vR, eR', hpR, hleR, htR, _, hvRcap, hccR⟩ :=
        patchL_pureS_price_tail hp.1 m hδ0 (by linarith) (by linarith [(abs_lt.mp hSm.1).1]) hSm.2.1.le heR ht.2
      have hsigL : sigma ≤ eL' := csInf_le ds_bddBelow ⟨zL, vL, hpL, htL⟩
      have hcR : c0 ≤ eR' := by
        have h1 := hcharge_win zR vR b (fun k hk => hccR k (by rw [Finset.mem_Ico] at hk; omega)) hbad_sum.2
        exact h1.trans (sum_chargeC_le_price hpR (fun k => (hvRcap k).trans (hcap k)) htR
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      linarith [min_le_left (c0 / 4) (1 / 1000)]
    · -- Good segment is type `D` → `m - 1, m` are `δ`-good of type `D`!
      have hDm1 : isGoodD δ x u (m - 1) := by
        rcases good_implies_not_bad_iff.mp hg1 with h | h
        · exfalso; exact (not_switch_good hη1 (m - 1)).1
            ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.trans (by linarith)⟩,
             by simpa [show m - 1 + 1 = m by omega] using hDt m (by omega) (by omega)⟩
        · exact h
      have hDm : isGoodD δ x u m := by
        rcases good_implies_not_bad_iff.mp hg2 with h | h
        · exfalso; exact (not_switch_good hη1 m).1
            ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.trans (by linarith)⟩,
             hDt (m + 1) (by omega) (by omega)⟩
        · exact h
      set r : ℝ := if 0 < u m then hVal else -hVal
      have hr : |r| = hVal := by dsimp [r]; split_ifs <;> simp [abs_of_pos hVal_pos]
      have hum_r : |u m - r| ≤ δ := by
        dsimp [r]; split_ifs with hpos
        · simpa [abs_of_pos hpos] using hDm.2.1.le
        · push Not at hpos
          have hd' := hDm.2.1.le
          rw [abs_of_nonpos hpos] at hd'
          rwa [show u m - -hVal = -(-u m - hVal) by ring, abs_neg]
      obtain ⟨zL, vL, eL', hpL, hleL, htL, _, hvLcap, hccL⟩ :=
        patchR_pureD_price_tail hp.1 m hδ0 (by linarith) hr (by linarith [(abs_lt.mp hDm1.1).1]) hum_r heL ht.1
      have hcap_h : ∀ k, max (|u k|) hVal ≤ Real.sqrt (3 / 8) := fun k =>
        max_le (hcap k) (by rw [Real.le_sqrt hVal_pos.le (by norm_num)]; nlinarith [hVal_sq])
      have hcL : c0 ≤ eL' := by
        have h1 := hcharge_win zL vL a (fun k hk => hccL k (by rw [Finset.mem_Ico] at hk; omega)) hbad_sum.1
        exact h1.trans (sum_chargeC_le_price hpL (fun k => (hvLcap k).trans (hcap_h k)) htL
          (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, hr⟩))
      have hbad_r : ∀ (zR vR : ℤ → ℝ) (eR' : ℝ), Price zR vR eR' → eR' ≤ eR + 2 * δ →
          Tail zR vR (1 / 2) r 1 0 → False := fun zR vR eR' hpR hleR htR => by
        have hsigR := ds_ge_sigma_of_left_double hr hpR htR
        linarith [min_le_left (c0 / 4) (1 / 1000)]
      rcases le_or_gt 0 r with hrp | hrn
      · have hreq : r = hVal := by rwa [abs_of_nonneg hrp] at hr
        obtain ⟨eR', hpR, hleR, htR, _, _, _⟩ :=
          patchL_pureD_price_tail hp.1 m hδ0 (by linarith) (by linarith [(abs_lt.mp hDm.1).1])
            (by rwa [← hreq]) heR ht.2
        exact hbad_r _ _ eR' hpR hleR (hreq ▸ htR)
      · have hreq : r = -hVal := by rw [abs_of_neg hrn] at hr; linarith
        obtain ⟨e', hp', hle', ht', _, _, _⟩ :=
          patchL_pureD_price_tail (c := 1) (d := 0) (hard_neg_u hp.1) m hδ0 (by linarith) (by linarith [(abs_lt.mp hDm.1).1])
            (by rw [show -u m - hVal = -(u m - r) by rw [hreq]; ring, abs_neg]; exact hum_r)
            (by convert heR using 1; ext p; exact Finset.sum_congr rfl fun k _ => by unfold edgeR; ring)
            (ht.2.congr fun n => by simp only [sub_zero, neg_sq])
        exact hbad_r _ _ e' (price_neg_u hp') hle'
          (by rw [hreq]; simpa only [neg_zero] using tail_neg_u ht')
  -- Bound the diameter of the bad-edge set!
  have hfin_bad : ∃ N : ℕ, ∀ k : ℤ, isBad (1 / 100) x u k → -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
    obtain ⟨hgL, huL⟩ := tail_left_tendsto ht
    obtain ⟨hgR, huR⟩ := tail_right_tendsto ht
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hgL (1 / 100) hη0
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huL (1 / 100) hη0
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hgR (1 / 100) hη0
    obtain ⟨N4, hN4⟩ := Metric.tendsto_atTop.mp huR (1 / 100) hη0
    refine ⟨max (max N1 N2) (max N3 N4) + 2, fun k hk => ?_⟩
    constructor
    · by_contra hlt; push Not at hlt
      have hm1 : (-k - 1).toNat ≥ max N1 N2 := by omega
      have hgk := hN1 (-k - 1).toNat (le_trans (le_max_left _ _) hm1)
      have huk := hN2 (-k - 1).toNat (le_trans (le_max_right _ _) hm1)
      have huk1 := hN2 (-k - 2).toNat (by omega)
      rw [show -(((-k - 1).toNat : ℤ)) - 1 = k by omega, Real.dist_eq] at hgk huk
      rw [show -(((-k - 2).toNat : ℤ)) - 1 = k + 1 by omega, Real.dist_eq] at huk1
      have hpos1 : 0 < u k := by linarith [(abs_lt.mp huk).1, hVal_ge]
      have hpos2 : 0 < u (k + 1) := by linarith [(abs_lt.mp huk1).1, hVal_ge]
      exact hk.2 ⟨hgk, by rw [abs_of_pos hpos1]; exact huk, by rw [abs_of_pos hpos2]; exact huk1, mul_pos hpos1 hpos2⟩
    · by_contra hgt; push Not at hgt
      have hm1 : k.toNat ≥ max N3 N4 := by omega
      have hgk := hN3 k.toNat (le_trans (le_max_left _ _) hm1)
      have huk := hN4 k.toNat (le_trans (le_max_right _ _) hm1)
      have huk1 := hN4 (k.toNat + 1) (by omega)
      rw [show (k.toNat : ℤ) = k by omega, Real.dist_eq] at hgk huk
      rw [show ((k.toNat + 1 : ℕ) : ℤ) = k + 1 by omega, Real.dist_eq] at huk1
      simp only [sub_zero] at huk huk1
      exact hk.1 ⟨hgk, huk, huk1⟩
  obtain ⟨Nbad, hNbad⟩ := hfin_bad
  classical
  let badSet : Finset ℤ := (Finset.Ico (-(Nbad : ℤ)) ((Nbad : ℤ) + 1)).filter (fun k => isBad (1 / 100) x u k)
  have hmem_iff : ∀ k : ℤ, k ∈ badSet ↔ isBad (1 / 100) x u k := fun k => by
    simp only [badSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨by have := hNbad k h; omega, h⟩⟩
  have hcard : badSet.card ≤ M := hM x u e hp ht hcap he1 badSet (fun i hi => (hmem_iff i).mp hi)
  have hdiam : ∀ i j : ℤ, isBad (1 / 100) x u i → isBad (1 / 100) x u j → |i - j| ≤ (B : ℤ) := by
    have hsort : ∀ (n : ℕ) (S : Finset ℤ), S.card = n → (∀ k ∈ S, isBad (1 / 100) x u k) →
        (∀ k : ℤ, isBad (1 / 100) x u k → ∀ u ∈ S, ∀ v ∈ S, u ≤ k → k ≤ v → k ∈ S) →
        ∀ a ∈ S, ∀ b ∈ S, b - a ≤ (n : ℤ) * (G : ℤ) := by
      intro n; induction n with
      | zero => intro S hn _ _ a ha; exact absurd (Finset.card_eq_zero.mp hn ▸ ha) (Finset.notMem_empty _)
      | succ n ih =>
        intro S hn hS hconv a ha b hb
        by_cases hab : b ≤ a
        · have : 0 ≤ ((n + 1 : ℕ) : ℤ) * (G : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          omega
        push Not at hab
        have hneS : S.Nonempty := ⟨a, ha⟩
        set mn := S.min' hneS
        have hS1 : (S.erase mn).card = n := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem S hneS), hn]; omega
        have hconv' : ∀ k : ℤ, isBad (1 / 100) x u k → ∀ u ∈ S.erase mn,
            ∀ v ∈ S.erase mn, u ≤ k → k ≤ v → k ∈ S.erase mn := by
          intro k hk u hu v hv huk hkv
          have hmin_lt_u : mn < u :=
            lt_of_le_of_ne (Finset.min'_le S u (Finset.mem_of_mem_erase hu))
              (Ne.symm (Finset.mem_erase.mp hu).1)
          exact Finset.mem_erase.mpr ⟨by omega,
            hconv k hk u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huk hkv⟩
        by_cases ha_min : a = mn
        · have hne' : (S.erase mn).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨by omega, hb⟩⟩
          set next := (S.erase mn).min' hne'
          have hnext_mem : next ∈ S := Finset.mem_of_mem_erase (Finset.min'_mem _ hne')
          have hnext_gt : mn < next := lt_of_le_of_ne (Finset.min'_le S next hnext_mem)
            (Ne.symm (Finset.mem_erase.mp (Finset.min'_mem _ hne')).1)
          have hgap_le : next - mn < (G : ℤ) := by
            by_contra hge; push Not at hge
            exact hno_gap mn next (by omega) (hS mn (Finset.min'_mem S hneS)) (hS next hnext_mem) fun k hk1 hk2 hkbad => by
              have hkm : k ∈ S.erase mn := Finset.mem_erase.mpr ⟨by omega,
                hconv k hkbad mn (Finset.min'_mem S hneS) next hnext_mem (by omega) (by omega)⟩
              have := Finset.min'_le (S.erase mn) k hkm; omega
          have hrest := ih (S.erase mn) hS1
            (fun k hk => hS k (Finset.mem_of_mem_erase hk)) hconv' next (Finset.min'_mem _ hne') b
            (Finset.mem_erase.mpr ⟨by omega, hb⟩)
          have hrew : ((n + 1 : ℕ) : ℤ) * (G : ℤ) = (n : ℤ) * (G : ℤ) + (G : ℤ) := by push_cast; ring
          omega
        · have h1 := ih (S.erase mn) hS1
            (fun k hk => hS k (Finset.mem_of_mem_erase hk)) hconv'
            a (Finset.mem_erase.mpr ⟨ha_min, ha⟩)
            b (Finset.mem_erase.mpr ⟨by have := Finset.min'_le S a ha; omega, hb⟩)
          have hrew : ((n + 1 : ℕ) : ℤ) * (G : ℤ) = (n : ℤ) * (G : ℤ) + (G : ℤ) := by push_cast; ring
          omega
    intro i j hi hj
    have hconv0 : ∀ k : ℤ, isBad (1 / 100) x u k → ∀ u ∈ badSet, ∀ v ∈ badSet, u ≤ k → k ≤ v → k ∈ badSet :=
      fun k hk _ _ _ _ _ _ => (hmem_iff k).mpr hk
    have h1 := hsort badSet.card badSet rfl (fun k hk => (hmem_iff k).mp hk) hconv0 i ((hmem_iff i).mpr hi) j ((hmem_iff j).mpr hj)
    have h2 := hsort badSet.card badSet rfl (fun k hk => (hmem_iff k).mp hk) hconv0 j ((hmem_iff j).mpr hj) i ((hmem_iff i).mpr hi)
    have hleB : (badSet.card : ℤ) * (G : ℤ) ≤ (B : ℤ) := by
      dsimp only [B]; push_cast
      have hcard_z : (badSet.card : ℤ) ≤ (M : ℤ) := by exact_mod_cast hcard
      nlinarith only [hcard_z, Nat.cast_nonneg (α := ℤ) G]
    exact abs_le.mpr ⟨by linarith only [h1, hleB], by linarith only [h2, hleB]⟩
  refine ⟨hex_bad, hdiam, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨hgR, huR⟩ := tail_right_tendsto ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huR (1 / 100) hη0
    set hK : ℕ := max i.toNat N + 1
    have hSk : isGoodS (1 / 100) x u (hK : ℤ) := by
      have h1 := hN hK (by omega); simp only [Real.dist_eq, sub_zero] at h1
      have hnb : ¬isBad (1 / 100) x u (hK : ℤ) := fun hb => by
        have := hi (hK : ℤ) hb; omega
      rcases good_implies_not_bad_iff.mp hnb with hS | hD
      · exact hS
      · exfalso; linarith [(abs_lt.mp hD.2.1).1, hVal_ge]
    have hgen : ∀ n : ℕ, ∀ j : ℤ, j ≤ (hK : ℤ) → (∀ t, isBad (1 / 100) x u t → t + (B : ℤ) < j) →
        ((hK : ℤ) - j).toNat = n → isGoodS (1 / 100) x u j := by
      intro n; induction n with
      | zero =>
        intro j hle _ hd
        have : j = (hK : ℤ) := by omega
        rwa [this]
      | succ n ih =>
        intro j hle hj hd
        have hnext := ih (j + 1) (by omega) (fun t ht => by have := hj t ht; omega) (by omega)
        have hnb : ¬isBad (1 / 100) x u j := fun hb => by have := hj j hb; omega
        rcases good_implies_not_bad_iff.mp hnb with hS | hD
        · exact hS
        · exfalso; exact (not_switch_good hη1 j).2.1 ⟨hD, hnext⟩
    exact hgen _ i (by omega) hi rfl
  · obtain ⟨hgL, huL⟩ := tail_left_tendsto ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huL (1 / 100) hη0
    set L : ℤ := -(max ((-i).toNat) N + 2 : ℤ)
    have hDL : isGoodD (1 / 100) x u L ∧ 0 < u L := by
      have h1 := hN (-L - 1).toNat (by omega); rw [show -(((-L - 1).toNat : ℤ)) - 1 = L by omega, Real.dist_eq] at h1
      have hpL : 0 < u L := by linarith [(abs_lt.mp h1).1, hVal_ge]
      have hnb : ¬isBad (1 / 100) x u L := fun hb => by have := hi L hb; omega
      rcases good_implies_not_bad_iff.mp hnb with hS | hD
      · exfalso; have := hS.2.1; rw [abs_of_pos hpL] at this; linarith [(abs_lt.mp h1).1, hVal_ge]
      · exact ⟨hD, hpL⟩
    have hgen : ∀ n : ℕ, ∀ j : ℤ, L ≤ j → (∀ t, isBad (1 / 100) x u t → j + (B : ℤ) < t) →
        (j - L).toNat = n → isGoodD (1 / 100) x u j ∧ 0 < u j := by
      intro n; induction n with
      | zero =>
        intro j hge _ hd
        have : j = L := by omega
        rwa [this]
      | succ n ih =>
        intro j hge hj hd
        have hprev := ih (j - 1) (by omega) (fun t ht => by have := hj t ht; omega) (by omega)
        have hnb : ¬isBad (1 / 100) x u j := fun hb => by have := hj j hb; omega
        rcases good_implies_not_bad_iff.mp hnb with hS | hD
        · exfalso; exact (not_switch_good hη1 (j - 1)).2.1 ⟨hprev.1, by rwa [show j - 1 + 1 = j by omega]⟩
        · exact ⟨hD, by
            have := (not_switch_good hη1 (j - 1)).2.2 hprev.1 (by rwa [show j - 1 + 1 = j by omega])
            simpa only [show j - 1 + 1 = j by omega] using this.mp hprev.2⟩
    exact hgen _ i (by omega) hi rfl

end GeoHardJunction
