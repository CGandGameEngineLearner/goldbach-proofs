import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCharge

/-!
  Lemma Q (V08): running-sum splitting, `ds_nonempty`, `sigma_pos`, pure-tail patching (`B5`),
  `IsGLB oddPrices (2 * sigma)`, `IsGLB pureOdd (2 * sigma)`, `Q3` margin lemma,
  single-row cut lower bound, strict `2 * sigma < e`, `opt_u_pos`, and `wetting_window`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Partial-sum splitting from `Price` -/

lemma exists_left_right_price {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) (N : ℤ) :
    ∃ eL eR : ℝ,
      Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) N, edgeR x u i) atTop (nhds eL) ∧
      Tendsto (fun q : ℕ => ∑ i ∈ Finset.Ico N (q : ℤ), edgeR x u i) atTop (nhds eR) ∧
      eL + eR = e := by
  have hQ0 : ∀ ε > 0, ∃ P Q : ℕ, ∀ p ≥ P, ∀ q ≥ Q,
      |∑ i ∈ Finset.Ico (-(p : ℤ)) (q : ℤ), edgeR x u i - e| < ε := by
    intro ε hε
    obtain ⟨⟨P, Q⟩, hPQ⟩ := Metric.tendsto_atTop.mp hp.2 ε hε
    exact ⟨P, Q, fun p hp' q hq' => by
      have := hPQ (p, q) ⟨hp', hq'⟩
      rwa [Real.dist_eq] at this⟩
  have hCauchyL : CauchySeq (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) N, edgeR x u i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := hQ0 (ε / 2) (by linarith)
    refine ⟨max P N.natAbs, fun p1 hp1 p2 hp2 => ?_⟩
    set q0 := max Q (N.natAbs + 1)
    have hN1 : -(p1 : ℤ) ≤ N := by omega
    have hN2 : -(p2 : ℤ) ≤ N := by omega
    have hNq : N ≤ (q0 : ℤ) := by omega
    have s1 := sum_Ico_int_consecutive (f := edgeR x u) hN1 hNq
    have s2 := sum_Ico_int_consecutive (f := edgeR x u) hN2 hNq
    have d1 := hPQ p1 (le_trans (le_max_left _ _) hp1) q0 (le_max_left _ _)
    have d2 := hPQ p2 (le_trans (le_max_left _ _) hp2) q0 (le_max_left _ _)
    rw [Real.dist_eq]
    have hdiff : (∑ i ∈ Finset.Ico (-(p1 : ℤ)) N, edgeR x u i) -
        (∑ i ∈ Finset.Ico (-(p2 : ℤ)) N, edgeR x u i) =
        ((∑ i ∈ Finset.Ico (-(p1 : ℤ)) (q0 : ℤ), edgeR x u i) - e) -
        ((∑ i ∈ Finset.Ico (-(p2 : ℤ)) (q0 : ℤ), edgeR x u i) - e) := by linarith only [s1, s2]
    rw [hdiff]
    have htri := abs_sub ((∑ i ∈ Finset.Ico (-(p1 : ℤ)) (q0 : ℤ), edgeR x u i) - e)
      ((∑ i ∈ Finset.Ico (-(p2 : ℤ)) (q0 : ℤ), edgeR x u i) - e)
    linarith only [htri, d1, d2]
  have hCauchyR : CauchySeq (fun q : ℕ => ∑ i ∈ Finset.Ico N (q : ℤ), edgeR x u i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := hQ0 (ε / 2) (by linarith)
    refine ⟨max Q (N.natAbs + 1), fun q1 hq1 q2 hq2 => ?_⟩
    set p0 := max P N.natAbs
    have hNp : -(p0 : ℤ) ≤ N := by omega
    have hN1 : N ≤ (q1 : ℤ) := by omega
    have hN2 : N ≤ (q2 : ℤ) := by omega
    have s1 := sum_Ico_int_consecutive (f := edgeR x u) hNp hN1
    have s2 := sum_Ico_int_consecutive (f := edgeR x u) hNp hN2
    have d1 := hPQ p0 (le_max_left _ _) q1 (le_trans (le_max_left _ _) hq1)
    have d2 := hPQ p0 (le_max_left _ _) q2 (le_trans (le_max_left _ _) hq2)
    rw [Real.dist_eq]
    have hdiff : (∑ i ∈ Finset.Ico N (q1 : ℤ), edgeR x u i) -
        (∑ i ∈ Finset.Ico N (q2 : ℤ), edgeR x u i) =
        ((∑ i ∈ Finset.Ico (-(p0 : ℤ)) (q1 : ℤ), edgeR x u i) - e) -
        ((∑ i ∈ Finset.Ico (-(p0 : ℤ)) (q2 : ℤ), edgeR x u i) - e) := by linarith only [s1, s2]
    rw [hdiff]
    have htri := abs_sub ((∑ i ∈ Finset.Ico (-(p0 : ℤ)) (q1 : ℤ), edgeR x u i) - e)
      ((∑ i ∈ Finset.Ico (-(p0 : ℤ)) (q2 : ℤ), edgeR x u i) - e)
    linarith only [htri, d1, d2]
  obtain ⟨eL, heL⟩ := cauchySeq_tendsto_of_complete hCauchyL
  obtain ⟨eR, heR⟩ := cauchySeq_tendsto_of_complete hCauchyR
  refine ⟨eL, eR, heL, heR, ?_⟩
  have hdiag : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Ico (-(n : ℤ)) N, edgeR x u i) + (∑ i ∈ Finset.Ico N (n : ℤ), edgeR x u i))
      atTop (nhds (eL + eR)) := heL.add heR
  have hdiag' : Tendsto (fun n : ℕ => ∑ i ∈ Finset.Ico (-(n : ℤ)) (n : ℤ), edgeR x u i)
      atTop (nhds e) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := hQ0 ε hε
    exact ⟨max P Q, fun n hn => by
      rw [Real.dist_eq]
      exact hPQ n (le_trans (le_max_left _ _) hn) n (le_trans (le_max_right _ _) hn)⟩
  have hcongr : Tendsto (fun n : ℕ => ∑ i ∈ Finset.Ico (-(n : ℤ)) (n : ℤ), edgeR x u i)
      atTop (nhds (eL + eR)) := by
    refine hdiag.congr' (Filter.eventually_atTop.mpr ⟨N.natAbs, fun n hn => ?_⟩)
    exact sum_Ico_int_consecutive (by omega) (by omega)
  exact tendsto_nhds_unique hcongr hdiag'

lemma left_price_tendsto_zero {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) :
    Tendsto (fun n : ℕ =>
      (Classical.choose (exists_left_right_price hp (-(n : ℤ))))) atTop (nhds 0) := by
  obtain ⟨eL0, _, heL0, _, _⟩ := exists_left_right_price hp 0
  have hval : ∀ n : ℕ,
      Classical.choose (exists_left_right_price hp (-(n : ℤ))) =
        eL0 - ∑ i ∈ Finset.Ico (-(n : ℤ)) 0, edgeR x u i := by
    intro n
    obtain ⟨eR, h1, _, _⟩ := Classical.choose_spec (exists_left_right_price hp (-(n : ℤ)))
    have hdiff : Tendsto (fun p : ℕ =>
        (∑ i ∈ Finset.Ico (-(p : ℤ)) 0, edgeR x u i) - ∑ i ∈ Finset.Ico (-(n : ℤ)) 0, edgeR x u i)
        atTop (nhds (eL0 - ∑ i ∈ Finset.Ico (-(n : ℤ)) 0, edgeR x u i)) := heL0.sub_const _
    have hcongr : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) (-(n : ℤ)), edgeR x u i)
        atTop (nhds (eL0 - ∑ i ∈ Finset.Ico (-(n : ℤ)) 0, edgeR x u i)) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop n] with p hp'
      have hs := sum_Ico_int_consecutive (f := edgeR x u) (by omega : -(p : ℤ) ≤ -(n : ℤ)) (by omega : -(n : ℤ) ≤ 0)
      linarith
    exact tendsto_nhds_unique h1 hcongr
  simp_rw [hval]
  simpa using (tendsto_const_nhds (x := eL0)).sub heL0

lemma right_price_tendsto_zero {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) :
    Tendsto (fun n : ℕ =>
      (Classical.choose (Classical.choose_spec (exists_left_right_price hp (n : ℤ))))) atTop (nhds 0) := by
  obtain ⟨_, eR0, _, heR0, _⟩ := exists_left_right_price hp 0
  have hval : ∀ n : ℕ,
      Classical.choose (Classical.choose_spec (exists_left_right_price hp (n : ℤ))) =
        eR0 - ∑ i ∈ Finset.Ico 0 (n : ℤ), edgeR x u i := by
    intro n
    obtain ⟨_, h2, _⟩ := Classical.choose_spec (Classical.choose_spec (exists_left_right_price hp (n : ℤ)))
    have hdiff : Tendsto (fun q : ℕ =>
        (∑ i ∈ Finset.Ico 0 (q : ℤ), edgeR x u i) - ∑ i ∈ Finset.Ico 0 (n : ℤ), edgeR x u i)
        atTop (nhds (eR0 - ∑ i ∈ Finset.Ico 0 (n : ℤ), edgeR x u i)) := heR0.sub_const _
    have hcongr : Tendsto (fun q : ℕ => ∑ i ∈ Finset.Ico (n : ℤ) (q : ℤ), edgeR x u i)
        atTop (nhds (eR0 - ∑ i ∈ Finset.Ico 0 (n : ℤ), edgeR x u i)) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop n] with q hq'
      have hs := sum_Ico_int_consecutive (f := edgeR x u) (by omega : (0 : ℤ) ≤ (n : ℤ)) (by omega : (n : ℤ) ≤ (q : ℤ))
      linarith
    exact tendsto_nhds_unique h2 hcongr
  simp_rw [hval]
  simpa using (tendsto_const_nhds (x := eR0)).sub heR0

/-! ### `ds_nonempty` and `sigma_pos` -/

lemma ds_nonempty : ds.Nonempty := by
  let x : ℤ → ℝ := fun i => if i ≤ 0 then (i : ℝ) / 2 else (i : ℝ)
  let u : ℤ → ℝ := fun i => if i ≤ 0 then hVal else 0
  have hgap : ∀ i : ℤ, gap x i = if i < 0 then 1 / 2 else 1 := by
    intro i; unfold gap; dsimp only [x]
    by_cases h1 : i < 0
    · simp [h1, show i + 1 ≤ 0 by omega, show i ≤ 0 by omega]; ring
    · by_cases h2 : i = 0
      · subst h2; simp
      · simp [h1, show ¬(i + 1 ≤ 0) by omega, show ¬(i ≤ 0) by omega]
  have hh : Hard x u := by
    refine ⟨fun i => by rw [hgap]; split_ifs <;> norm_num,
      ⟨hVal, fun i => by dsimp [u]; split_ifs; exact le_of_eq (abs_of_pos hVal_pos); simp [hVal_pos.le]⟩,
      fun i j hij => ?_⟩
    wlog hlt : i < j generalizing i j
    · have := this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)); linarith
    by_cases hj : j ≤ 0
    · by_cases hd : j = i + 1
      · subst hd
        have hx : x i - x (i + 1) = -(1 / 2) := by dsimp [x]; simp [show i ≤ 0 by omega, hj]; ring
        have hu1 : u i = hVal := by dsimp [u]; simp [show i ≤ 0 by omega]
        have hu2 : u (i + 1) = hVal := by dsimp [u]; simp [hj]
        rw [hx, hu1, hu2, zpow_neg_one_succ]
        have hsq : ((-1 : ℝ) ^ i * hVal - -(-1 : ℝ) ^ i * hVal) ^ 2 = 4 * hVal ^ 2 := by
          calc ((-1 : ℝ) ^ i * hVal - -(-1 : ℝ) ^ i * hVal) ^ 2
              = ((-1 : ℝ) ^ i) ^ 2 * (2 * hVal) ^ 2 := by ring
            _ = 4 * hVal ^ 2 := by rw [zpow_neg_one_sq]; ring
        rw [hsq, hVal_sq]; norm_num
      · have hx : 1 ≤ x j - x i := by
          dsimp [x]; simp [show i ≤ 0 by omega, hj]
          have : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show i + 2 ≤ j by omega)
          linarith
        nlinarith only [hx, sq_nonneg ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j)]
    · have hx : 1 ≤ x j - x i := by
        dsimp [x]; simp only [hj, ↓reduceIte]
        by_cases hi : i ≤ 0
        · simp only [hi, ↓reduceIte]
          have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
          linarith
        · simp only [hi, ↓reduceIte]
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
          linarith
      nlinarith only [hx, sq_nonneg ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j)]
  have hR0 : ∀ i : ℤ, i ≠ 0 → edgeR x u i = 0 := by
    intro i hi; unfold edgeR; rw [hgap]; dsimp [u]
    by_cases hn : i < 0
    · simp [hn, show i ≤ 0 by omega, show i + 1 ≤ 0 by omega, hVal_sq]; norm_num
    · simp [hn, show ¬(i ≤ 0) by omega, show ¬(i + 1 ≤ 0) by omega]
  refine ⟨edgeR x u 0, x, u, ⟨hh, tendsto_const_nhds.congr' ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1, 1)] with p hp
    have h1 : -(p.1 : ℤ) ≤ 0 := by have := hp.1; omega
    have h2 : (1 : ℤ) ≤ (p.2 : ℤ) := by have := hp.2; omega
    have s1 := (sum_Ico_int_consecutive (f := edgeR x u) h1 (by omega : (0 : ℤ) ≤ 1)).symm
    have s2 := (sum_Ico_int_consecutive (f := edgeR x u) (by omega : -(p.1 : ℤ) ≤ 1) h2).symm
    have hz1 : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) 0, edgeR x u i = 0 :=
      Finset.sum_eq_zero fun i hi => hR0 i (by simp only [Finset.mem_Ico] at hi; omega)
    have hz2 : ∑ i ∈ Finset.Ico 1 (p.2 : ℤ), edgeR x u i = 0 :=
      Finset.sum_eq_zero fun i hi => hR0 i (by simp only [Finset.mem_Ico] at hi; omega)
    have hm : ∑ i ∈ Finset.Ico (0 : ℤ) 1, edgeR x u i = edgeR x u 0 := by
      rw [show (1 : ℤ) = (0 : ℤ) + 1 by omega, sum_Ico_int_succ_top le_rfl]; simp
    linarith
  · refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
    rw [hgap]; dsimp [u]; simp [show -(n : ℤ) - 1 < 0 by omega, show -(n : ℤ) - 1 ≤ 0 by omega]
  · refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    rw [hgap]; dsimp [u]; simp [show ¬((n : ℤ) < 0) by omega, show n ≠ 0 by omega]

lemma exists_bad_edge_of_diff_tails {x u : ℤ → ℝ} {a b c d : ℝ}
    (ht : Tail x u a b c d)
    (hL : (a = 1 / 2 ∧ |b| = hVal) ∨ (a = 1 ∧ b = 0))
    (hR : (c = 1 / 2 ∧ |d| = hVal) ∨ (c = 1 ∧ d = 0))
    (hdiff : (a = 1 / 2 ∧ c = 1) ∨ (a = 1 ∧ c = 1 / 2))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    ∃ i : ℤ,
      ¬(gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) ∧
      ¬(gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) ∧
      (η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)|) ∧
      (η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0) := by
  let isS : ℤ → Prop := fun i => |gap x i - 1| < η ∧ |u i| < η ∧ |u (i + 1)| < η
  let isD : ℤ → Prop := fun i =>
    |gap x i - 1 / 2| < η ∧ abs (|u i| - hVal) < η ∧ abs (|u (i + 1)| - hVal) < η ∧ 0 < u i * u (i + 1)
  have hno_switch : ∀ i : ℤ, ¬(isS i ∧ isD (i + 1)) ∧ ¬(isD i ∧ isS (i + 1)) := by
    have hh_ge := hVal_ge
    intro i; constructor
    · rintro ⟨⟨_, _, h1⟩, ⟨_, h2, _, _⟩⟩
      have h1' : |u (i + 1)| < η := h1
      rw [abs_lt] at h2; linarith
    · rintro ⟨⟨_, _, h1, _⟩, ⟨_, h2, _⟩⟩
      have h2' : |u (i + 1)| < η := h2
      rw [abs_lt] at h1; linarith
  obtain ⟨hgL, huL⟩ := tail_left_tendsto ht
  obtain ⟨hgR, huR⟩ := tail_right_tendsto ht
  have hnear : ∃ N : ℕ, (if a = 1 then isS (-(N : ℤ) - 1) else isD (-(N : ℤ) - 1)) ∧
      (if c = 1 then isS (N : ℤ) else isD (N : ℤ)) := by
    have hh_ge := hVal_ge
    rw [Metric.tendsto_atTop] at hgL huL hgR huR
    obtain ⟨N1, hN1⟩ := hgL η hη0
    obtain ⟨N2, hN2⟩ := huL η hη0
    obtain ⟨N3, hN3⟩ := hgR η hη0
    obtain ⟨N4, hN4⟩ := huR η hη0
    refine ⟨max (max N1 N2) (max N3 N4) + 1, ?_, ?_⟩
    · set n := max (max N1 N2) (max N3 N4) + 1
      have hg1 : |gap x (-(n : ℤ) - 1) - a| < η := by simpa [Real.dist_eq] using hN1 n (by omega)
      have hu1 : |u (-(n : ℤ) - 1) - b| < η := by simpa [Real.dist_eq] using hN2 n (by omega)
      have hu2 : |u (-(n : ℤ) - 1 + 1) - b| < η := by
        have := hN2 (n - 1) (by omega)
        rw [show -((n - 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 1 + 1 by omega, Real.dist_eq] at this; exact this
      rcases hL with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst ha
        simp only [show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        have hpos : 0 < u (-(n : ℤ) - 1) * u (-(n : ℤ) - 1 + 1) := by
          have hb2 : 433 / 1000 ≤ |b| := by linarith
          rcases le_or_gt 0 b with hbp | hbn
          · rw [abs_of_nonneg hbp] at hb hb2; rw [abs_lt] at hu1 hu2; nlinarith only [hb2, hu1, hu2, hη1]
          · rw [abs_of_neg hbn] at hb hb2; rw [abs_lt] at hu1 hu2; nlinarith only [hb2, hu1, hu2, hη1]
        have ha1 : abs (|u (-(n : ℤ) - 1)| - hVal) < η := by
          rw [← hb]; exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hu1
        have ha2 : abs (|u (-(n : ℤ) - 1 + 1)| - hVal) < η := by
          rw [← hb]; exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hu2
        exact ⟨hg1, ha1, ha2, hpos⟩
      · subst ha hb; simp only [↓reduceIte, sub_zero] at hu1 hu2 ⊢; exact ⟨hg1, hu1, hu2⟩
    · set n := max (max N1 N2) (max N3 N4) + 1
      have hg1 : |gap x (n : ℤ) - c| < η := by simpa [Real.dist_eq] using hN3 n (by omega)
      have hu1 : |u (n : ℤ) - d| < η := by simpa [Real.dist_eq] using hN4 n (by omega)
      have hu2 : |u ((n : ℤ) + 1) - d| < η := by
        have := hN4 (n + 1) (by omega)
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, Real.dist_eq] at this; exact this
      rcases hR with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · subst hc
        simp only [show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        have hpos : 0 < u (n : ℤ) * u ((n : ℤ) + 1) := by
          have hd2 : 433 / 1000 ≤ |d| := by linarith
          rcases le_or_gt 0 d with hdp | hdn
          · rw [abs_of_nonneg hdp] at hd hd2; rw [abs_lt] at hu1 hu2; nlinarith only [hd2, hu1, hu2, hη1]
          · rw [abs_of_neg hdn] at hd hd2; rw [abs_lt] at hu1 hu2; nlinarith only [hd2, hu1, hu2, hη1]
        have ha1 : abs (|u (n : ℤ)| - hVal) < η := by
          rw [← hd]; exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hu1
        have ha2 : abs (|u ((n : ℤ) + 1)| - hVal) < η := by
          rw [← hd]; exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hu2
        exact ⟨hg1, ha1, ha2, hpos⟩
      · subst hc hd; simp only [↓reduceIte, sub_zero] at hu1 hu2 ⊢; exact ⟨hg1, hu1, hu2⟩
  obtain ⟨N, hNL, hNR⟩ := hnear
  by_contra hnone; push Not at hnone
  have hall : ∀ i : ℤ, isS i ∨ isD i := by
    intro i; by_cases hS : isS i
    · exact Or.inl hS
    · by_cases hD : isD i
      · exact Or.inr hD
      · exfalso
        have hb1 : η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)| := by
          by_contra h; push Not at h; exact hS h
        have hb2 : η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0 := by
          by_contra h; push Not at h; exact hD h
        have hns : ¬(gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) := by
          rintro ⟨hg, ha, hb⟩; rcases hb1 with h | h | h
          · rw [hg] at h; simp at h; linarith
          · rw [ha] at h; simp at h; linarith
          · rw [hb] at h; simp at h; linarith
        have hnd : ¬(gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) := by
          rintro ⟨hg, ha, hb, hs⟩; rcases hb2 with h | h | h | h
          · rw [hg] at h; simp at h; linarith
          · rw [ha] at h; simp at h; linarith
          · rw [hb] at h; simp at h; linarith
          · linarith
        exact hD (hnone i (fun hg ha hb => hns ⟨hg, ha, hb⟩)
          (fun hg ha hb => by by_contra hc; push Not at hc; exact hnd ⟨hg, ha, hb, hc⟩) hb1)
  have hconst : ∀ k : ℕ, (isD (-(N : ℤ) - 1) → isD (-(N : ℤ) - 1 + k)) ∧
      (isS (-(N : ℤ) - 1) → isS (-(N : ℤ) - 1 + k)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 : -(N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = (-(N : ℤ) - 1 + k) + 1 := by omega
      rw [h1]; constructor
      · intro hD; rcases hall ((-(N : ℤ) - 1 + k) + 1) with hS' | hD'
        · exact absurd ⟨ih.1 hD, hS'⟩ (hno_switch _).2
        · exact hD'
      · intro hS; rcases hall ((-(N : ℤ) - 1 + k) + 1) with hS' | hD'
        · exact hS'
        · exact absurd ⟨ih.2 hS, hD'⟩ (hno_switch _).1
  have hstep := hconst (2 * N + 1)
  have heq : -(N : ℤ) - 1 + ((2 * N + 1 : ℕ) : ℤ) = (N : ℤ) := by omega
  rw [heq] at hstep
  rcases hdiff with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · simp [ha] at hNL; simp [hc] at hNR
    have hD := hstep.1 hNL
    have hh_ge := hVal_ge
    have h1 := hD.2.1; have h2 := hNR.2.1
    have huN : |u (N : ℤ)| < η := h2
    rw [abs_lt] at h1; linarith
  · simp [ha] at hNL; simp [hc] at hNR
    have hS := hstep.2 hNL
    have hh_ge := hVal_ge
    have h1 := hS.2.1; have h2 := hNR.2.1
    have huN : |u (N : ℤ)| < η := h1
    rw [abs_lt] at h2; linarith

lemma sigma_pos : 0 < sigma := by
  obtain ⟨c, hc, hbad⟩ := bad_edge_pos (1 / 100) (by norm_num)
  refine lt_of_lt_of_le hc (le_csInf ds_nonempty ?_)
  rintro e ⟨x, u, hp, ht⟩
  have hhlt : hVal < Real.sqrt (3 / 8) := by
    have : hVal ^ 2 < Real.sqrt (3 / 8) ^ 2 := by rw [hVal_sq, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hVal_pos, Real.sqrt_nonneg (3 / 8), this]
  obtain ⟨x', u', e', d', hp', ht', hd', hcap', he', _⟩ := exists_cap_del hp ht
    (by rw [abs_of_pos hVal_pos]; exact hhlt) (by simp)
  have hd0 : d' = 0 := by simpa using hd'
  subst hd0
  obtain ⟨i, hns, hnd, hb1, hb2⟩ := exists_bad_edge_of_diff_tails ht'
    (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (η := 1 / 100) (by norm_num) (by norm_num)
  have hc_ge := hbad x' u' hp'.1 hcap' i hns hnd hb1 hb2
  obtain ⟨htend, _⟩ := price_eq_tsum_chargeC hp' hcap' ht'
    (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩)
  have hsum_le : chargeC x' u' (i - 1) + chargeC x' u' i + chargeC x' u' (i + 1) ≤ e' := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (i.natAbs + 2, i.natAbs + 2)] with p hp_ge
    have h1 : -(p.1 : ℤ) ≤ i - 1 := by have := hp_ge.1; omega
    have h2 : i + 2 ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
    have hs1 := (sum_Ico_int_consecutive (f := chargeC x' u') h1 (by omega : i - 1 ≤ i + 2)).symm
    have hs2 := (sum_Ico_int_consecutive (f := chargeC x' u') (by omega : -(p.1 : ℤ) ≤ i + 2) h2).symm
    have hn1 : 0 ≤ ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (i - 1), chargeC x' u' k :=
      Finset.sum_nonneg fun k _ => chargeC_nonneg hp'.1 hcap' k
    have hn2 : 0 ≤ ∑ k ∈ Finset.Ico (i + 2) (p.2 : ℤ), chargeC x' u' k :=
      Finset.sum_nonneg fun k _ => chargeC_nonneg hp'.1 hcap' k
    have hmid : ∑ k ∈ Finset.Ico (i - 1) (i + 2), chargeC x' u' k =
        chargeC x' u' (i - 1) + chargeC x' u' i + chargeC x' u' (i + 1) := by
      have s1 := sum_Ico_int_succ_top (f := chargeC x' u') (a := i - 1) (b := i + 1) (by omega)
      have s2 := sum_Ico_int_succ_top (f := chargeC x' u') (a := i - 1) (b := i) (by omega)
      have s3 := sum_Ico_int_succ_top (f := chargeC x' u') (a := i - 1) (b := i - 1) le_rfl
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at s3
      rw [show i - 1 + 1 = i by omega] at s3
      rw [show i + 1 + 1 = i + 2 by omega] at s1
      linarith
    linarith
  linarith

/-! ### Pure-tail patching (`B5`) and `odd_glb` -/

lemma pure_patch_ds {x u : ℤ → ℝ} {e : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) hVal 1 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' u' e', Price x' u' e' ∧ e' < e + ε ∧
      ∃ K : ℕ, (∀ i : ℤ, i < -(K : ℤ) → gap x' i = 1 / 2 ∧ u' i = hVal) ∧
        (∀ i : ℤ, (K : ℤ) < i → gap x' i = 1 ∧ u' i = 0) := by
  -- Step 1: Patch right tail at large `N` with `g0 = 1`.
  obtain ⟨hgR, huR⟩ := tail_right_tendsto ht
  have hre_z := right_price_tendsto_zero hp
  have hevR : ∀ᶠ N : ℕ in atTop,
      (u (N : ℤ)) ^ 2 / 2 < ε / 4 ∧
      |Classical.choose (Classical.choose_spec (exists_left_right_price hp (N : ℤ)))| < ε / 4 := by
    have h1 : Tendsto (fun N : ℕ => u (N : ℤ) ^ 2 / 2) atTop (nhds 0) := by
      simpa using (huR.pow 2).div_const 2
    have h2 : ∀ᶠ N : ℕ in atTop, u (N : ℤ) ^ 2 / 2 < ε / 4 :=
      h1.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ N : ℕ in atTop,
        |Classical.choose (Classical.choose_spec (exists_left_right_price hp (N : ℤ)))| < ε / 4 := by
      have := Metric.tendsto_atTop.mp hre_z (ε / 4) (by linarith)
      obtain ⟨N0, hN0⟩ := this
      exact Filter.eventually_atTop.mpr ⟨N0, fun N hN => by simpa [Real.dist_eq] using hN0 N hN⟩
    exact h2.and h3
  obtain ⟨N, huN, hrN⟩ := hevR.exists
  obtain ⟨eL1, eR1, heL1, _, hsum1⟩ := exists_left_right_price hp (N : ℤ)
  have heR1_eq : eR1 = Classical.choose (Classical.choose_spec (exists_left_right_price hp (N : ℤ))) := by
    obtain ⟨eR', h1', _, _⟩ := Classical.choose_spec (exists_left_right_price hp (N : ℤ))
    obtain ⟨_, h2'', hs''⟩ := Classical.choose_spec (Classical.choose_spec (exists_left_right_price hp (N : ℤ)))
    have := tendsto_nhds_unique h1' heL1
    linarith
  let x1 := patchRX x (N : ℤ) 1
  let u1 := patchRU u (N : ℤ)
  have hp1 : Price x1 u1 (eL1 + u (N : ℤ) ^ 2 / 2) := by
    have h := exists_price_patchRX_eq hp.1 (N : ℤ) (g0 := 1) (by norm_num)
      (fun j hj => by
        have hxm := hard_mono hp.1 hj.le
        nlinarith only [hxm, sq_nonneg (u j)])
      (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (u (N : ℤ))]))
      heL1
    simpa only [sub_self, mul_zero, add_zero] using h
  have ht1 : Tail x1 u1 (1 / 2) hVal 1 0 := tail_patchRX ht (N : ℤ) 1
  have he1_lt : eL1 + u (N : ℤ) ^ 2 / 2 < e + ε / 2 := by
    rw [heR1_eq] at hsum1; rw [abs_lt] at hrN; linarith
  -- Step 2: Reverse `x1, u1` and patch its left tail (originally double row `(1/2, hVal)`) via `patchLeft`.
  obtain ⟨hgL, huL⟩ := tail_left_tendsto ht1
  have hle_z := left_price_tendsto_zero hp1
  have hη : 0 < min (1 / 20) (ε / 16) := lt_min (by norm_num) (by linarith)
  set η := min (1 / 20) (ε / 16)
  have hevL : ∀ᶠ M : ℕ in atTop,
      M ≥ N + 2 ∧
      |gap x1 (-(M : ℤ)) - 1 / 2| < η ∧
      |u1 (-(M : ℤ)) - hVal| < η ∧
      (3 / 8 : ℝ) * (rr (u1 (-(M : ℤ)) + hVal) - 1 / 2) < ε / 8 ∧
      (u1 (-(M : ℤ)) ^ 2 - hVal ^ 2) / 2 < ε / 8 ∧
      |Classical.choose (exists_left_right_price hp1 (-(M : ℤ)))| < ε / 8 := by
    have hg_ev : ∀ᶠ M : ℕ in atTop, |gap x1 (-(M : ℤ)) - 1 / 2| < η := by
      have := Metric.tendsto_atTop.mp hgL η hη
      obtain ⟨M0, hM0⟩ := this
      refine Filter.eventually_atTop.mpr ⟨M0 + 1, fun M hM => ?_⟩
      have hh := hM0 (M - 1) (by omega)
      rw [show -((M - 1 : ℕ) : ℤ) - 1 = -(M : ℤ) by omega, Real.dist_eq] at hh; exact hh
    have hu_ev : ∀ᶠ M : ℕ in atTop, |u1 (-(M : ℤ)) - hVal| < η := by
      have := Metric.tendsto_atTop.mp huL η hη
      obtain ⟨M0, hM0⟩ := this
      refine Filter.eventually_atTop.mpr ⟨M0 + 1, fun M hM => ?_⟩
      have hh := hM0 (M - 1) (by omega)
      rw [show -((M - 1 : ℕ) : ℤ) - 1 = -(M : ℤ) by omega, Real.dist_eq] at hh; exact hh
    have huM_lim : Tendsto (fun M : ℕ => u1 (-(M : ℤ))) atTop (nhds hVal) := by
      refine (huL.comp (tendsto_atTop.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, fun M hM => by omega⟩ :
        Tendsto (fun M : ℕ => M - 1) atTop atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      dsimp only [Function.comp_def]; congr 1; omega
    have hrr_lim : Tendsto (fun M : ℕ => (3 / 8 : ℝ) * (rr (u1 (-(M : ℤ)) + hVal) - 1 / 2)) atTop (nhds 0) := by
      have hc : Continuous rr := Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
      have h1 := ((hc.tendsto (hVal + hVal)).comp (huM_lim.add_const hVal)).sub_const (1 / 2) |>.const_mul (3 / 8)
      simpa only [Function.comp_def, show hVal + hVal = 2 * hVal by ring, rr_two_hVal, sub_self, mul_zero] using h1
    have hu2_lim : Tendsto (fun M : ℕ => (u1 (-(M : ℤ)) ^ 2 - hVal ^ 2) / 2) atTop (nhds 0) := by
      rw [show (0 : ℝ) = (hVal ^ 2 - hVal ^ 2) / 2 by ring]
      exact ((huM_lim.pow 2).sub_const (hVal ^ 2)).div_const 2
    have hle_ev : ∀ᶠ M : ℕ in atTop, |Classical.choose (exists_left_right_price hp1 (-(M : ℤ)))| < ε / 8 := by
      obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp hle_z (ε / 8) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨M0, fun M hM => by simpa [Real.dist_eq] using hM0 M hM⟩
    exact (eventually_ge_atTop (N + 2)).and (hg_ev.and (hu_ev.and
      ((hrr_lim.eventually (gt_mem_nhds (by linarith))).and
      ((hu2_lim.eventually (gt_mem_nhds (by linarith))).and hle_ev))))
  obtain ⟨M, hMN, hgM, huM, hrrM, hu2M, hlM⟩ := hevL.exists
  set g0 : ℝ := max (1 / 2 + η) (rr (u1 (-(M : ℤ)) + hVal))
  let x2 : ℤ → ℝ := fun i => if -(M : ℤ) ≤ i then x1 i else x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - i : ℤ) : ℝ) / 2)
  let u2 : ℤ → ℝ := fun i => if -(M : ℤ) ≤ i then u1 i else hVal
  have hgap2 : ∀ i : ℤ, gap x2 i =
      if -(M : ℤ) ≤ i then gap x1 i else if i = -(M : ℤ) - 1 then g0 else 1 / 2 := by
    intro i; unfold gap; dsimp only [x2]
    by_cases h1 : -(M : ℤ) ≤ i
    · simp [h1, show -(M : ℤ) ≤ i + 1 by omega]
    · by_cases h2 : i = -(M : ℤ) - 1
      · subst h2; simp [show ¬(-(M : ℤ) ≤ -(M : ℤ) - 1) by omega]
      · simp [h1, h2, show ¬(-(M : ℤ) ≤ i + 1) by omega]; ring
  have hg0_ge : 1 / 2 + η ≤ g0 := le_max_left _ _
  have hg0_rr : rr (u1 (-(M : ℤ)) + hVal) ≤ g0 := le_max_right _ _
  have hη_le : η ≤ 1 / 20 := min_le_left _ _
  have hη_e : η ≤ ε / 16 := min_le_right _ _
  have hh2 : Hard x2 u2 := by
    refine ⟨fun i => by rw [hgap2]; split_ifs <;> linarith [hp1.1.1 i, hη], ?_, fun i j hij => ?_⟩
    · obtain ⟨B, hB⟩ := hp1.1.2.1
      exact ⟨max B hVal, fun i => by dsimp [u2]; split_ifs; exact (hB i).trans (le_max_left _ _); rw [abs_of_pos hVal_pos]; exact le_max_right _ _⟩
    · wlog hlt : i < j generalizing i j
      · have := this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)); linarith
      by_cases hi : -(M : ℤ) ≤ i
      · dsimp [x2, u2]; simp only [hi, show -(M : ℤ) ≤ j by omega, ↓reduceIte]
        exact hp1.1.2.2 i j (by omega)
      · by_cases hj : -(M : ℤ) ≤ j
        · dsimp [x2, u2]; simp only [hi, hj, ↓reduceIte]
          by_cases heq : i = -(M : ℤ) - 1 ∧ j = -(M : ℤ)
          · rcases heq with ⟨rfl, rfl⟩
            have hd : (x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - (-(M : ℤ) - 1) : ℤ) : ℝ) / 2) - x1 (-(M : ℤ))) ^ 2 = g0 ^ 2 := by
              push_cast; ring
            have hu_eq : ((-1 : ℝ) ^ (-(M : ℤ) - 1) * hVal - (-1 : ℝ) ^ (-(M : ℤ)) * u1 (-(M : ℤ))) ^ 2 =
                (u1 (-(M : ℤ)) + hVal) ^ 2 := by
              have hp_s : (-1 : ℝ) ^ (-(M : ℤ)) = -(-1 : ℝ) ^ (-(M : ℤ) - 1) := by
                simpa using zpow_neg_one_succ (-(M : ℤ) - 1)
              rw [hp_s]
              calc _ = ((-1 : ℝ) ^ (-(M : ℤ) - 1)) ^ 2 * (hVal + u1 (-(M : ℤ))) ^ 2 := by ring
                _ = (u1 (-(M : ℤ)) + hVal) ^ 2 := by rw [zpow_neg_one_sq]; ring
            rw [hd, hu_eq]
            have hgr : rr (u1 (-(M : ℤ)) + hVal) ^ 2 ≤ g0 ^ 2 := by nlinarith only [rr_nonneg (u1 (-(M : ℤ)) + hVal), hg0_rr]
            by_cases hab : |u1 (-(M : ℤ)) + hVal| ≤ 1
            · rw [rr_sq hab] at hgr; linarith
            · push Not at hab; nlinarith only [sq_abs (u1 (-(M : ℤ)) + hVal), abs_nonneg (u1 (-(M : ℤ)) + hVal), hab, sq_nonneg g0]
          · have hge1 : 1 ≤ x1 j - (x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - i : ℤ) : ℝ) / 2)) := by
              by_cases hi1 : i = -(M : ℤ) - 1
              · have hj1 : -(M : ℤ) + 1 ≤ j := by omega
                have hxm := hard_mono hp1.1 hj1
                have hgM' := (abs_lt.mp hgM).1
                unfold gap at hgM'
                subst hi1; simp only [sub_self, Int.cast_zero, zero_div, sub_zero]
                linarith
              · have hi2 : i ≤ -(M : ℤ) - 2 := by omega
                have hxm := hard_mono hp1.1 hj
                have hd : (1 : ℝ) / 2 ≤ (((-(M : ℤ) - 1 - i : ℤ) : ℝ) / 2) := by
                  have : (1 : ℝ) ≤ ((-(M : ℤ) - 1 - i : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -(M : ℤ) - 1 - i by omega)
                  linarith
                linarith
            nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ i * hVal - (-1 : ℝ) ^ j * u1 j)]
        · dsimp [x2, u2]; simp only [hi, hj, ↓reduceIte]
          by_cases hd : j = i + 1
          · subst hd
            have hxd : (x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - i : ℤ) : ℝ) / 2) -
                (x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - (i + 1) : ℤ) : ℝ) / 2))) ^ 2 = 1 / 4 := by
              push_cast; ring
            have hud : ((-1 : ℝ) ^ i * hVal - (-1 : ℝ) ^ (i + 1) * hVal) ^ 2 = 3 / 4 := by
              rw [zpow_neg_one_succ]
              calc _ = ((-1 : ℝ) ^ i) ^ 2 * (2 * hVal) ^ 2 := by ring
                _ = 3 / 4 := by rw [zpow_neg_one_sq, two_hVal_sq, one_mul]
            rw [hxd, hud]; norm_num
          · have hge1 : 1 ≤ ((x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - j : ℤ) : ℝ) / 2)) -
                (x1 (-(M : ℤ)) - g0 - (((-(M : ℤ) - 1 - i : ℤ) : ℝ) / 2))) := by
              have : (2 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by exact_mod_cast (show 2 ≤ j - i by omega)
              push_cast; linarith
            nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ i * hVal - (-1 : ℝ) ^ j * hVal)]
  obtain ⟨eL2, eR2, heL2, heR2, hsum2⟩ := exists_left_right_price hp1 (-(M : ℤ))
  have heL2_eq' : eL2 = Classical.choose (exists_left_right_price hp1 (-(M : ℤ))) := by
    obtain ⟨_, h1', _, _⟩ := Classical.choose_spec (exists_left_right_price hp1 (-(M : ℤ)))
    exact tendsto_nhds_unique heL2 h1'
  have hR2_cost : edgeR x2 u2 (-(M : ℤ) - 1) = (3 / 8 : ℝ) * (g0 - 1 / 2) + (u1 (-(M : ℤ)) ^ 2 - hVal ^ 2) / 2 := by
    unfold edgeR; rw [hgap2]; dsimp [u2]
    simp [show ¬(-(M : ℤ) ≤ -(M : ℤ) - 1) by omega]
    rw [hVal_sq]; ring
  set e2 := eR2 + edgeR x2 u2 (-(M : ℤ) - 1)
  have hp2 : Price x2 u2 e2 := by
    refine ⟨hh2, ?_⟩
    have hcomp : Tendsto (fun p : ℕ × ℕ => (∑ i ∈ Finset.Ico (-(M : ℤ)) (p.2 : ℤ), edgeR x1 u1 i) +
        edgeR x2 u2 (-(M : ℤ) - 1)) atTop (nhds e2) :=
      (heR2.comp (by rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m), fun p hp => hp.2⟩)).add_const _
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (M + 2, M + 2)] with p hp_ge
    have h1 : -(p.1 : ℤ) ≤ -(M : ℤ) - 1 := by have := hp_ge.1; omega
    have h2 : -(M : ℤ) ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
    have hs1 := (sum_Ico_int_consecutive (f := edgeR x2 u2) h1 (by omega : -(M : ℤ) - 1 ≤ -(M : ℤ))).symm
    have hs2 := (sum_Ico_int_consecutive (f := edgeR x2 u2) (by omega : -(p.1 : ℤ) ≤ -(M : ℤ)) h2).symm
    have hz : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (-(M : ℤ) - 1), edgeR x2 u2 i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_Ico] at hi; unfold edgeR; rw [hgap2]; dsimp [u2]
      simp [show ¬(-(M : ℤ) ≤ i) by omega, show i ≠ -(M : ℤ) - 1 by omega, show ¬(-(M : ℤ) ≤ i + 1) by omega, hVal_sq]
      norm_num
    have hm : ∑ i ∈ Finset.Ico (-(M : ℤ) - 1) (-(M : ℤ)), edgeR x2 u2 i = edgeR x2 u2 (-(M : ℤ) - 1) := by
      have h := sum_Ico_int_succ_top (f := edgeR x2 u2) (a := -(M : ℤ) - 1) (b := -(M : ℤ) - 1) le_rfl
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at h
      rwa [show -(M : ℤ) - 1 + 1 = -(M : ℤ) by omega] at h
    have hrt : ∑ i ∈ Finset.Ico (-(M : ℤ)) (p.2 : ℤ), edgeR x2 u2 i =
        ∑ i ∈ Finset.Ico (-(M : ℤ)) (p.2 : ℤ), edgeR x1 u1 i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi; unfold edgeR; rw [hgap2]; dsimp [u2]
      simp [hi.1, show -(M : ℤ) ≤ i + 1 by omega]
    linarith
  have he2_lt : e2 < e + ε := by
    have hL2_lt : -eL2 < ε / 8 := by
      rw [heL2_eq']; exact (abs_lt.mp hlM).1 |> fun h => by linarith
    have hg0_c : (3 / 8 : ℝ) * (g0 - 1 / 2) < ε / 8 := by
      dsimp [g0]
      rcases max_choice (1 / 2 + η) (rr (u1 (-(M : ℤ)) + hVal)) with h | h <;> rw [h]
      · linarith
      · exact hrrM
    dsimp [e2]; rw [hR2_cost]; linarith
  refine ⟨x2, u2, e2, hp2, he2_lt, M + 1, ?_, ?_⟩
  · intro i hi
    have h1 : ¬(-(M : ℤ) ≤ i) := by omega
    have h2 : i ≠ -(M : ℤ) - 1 := by omega
    rw [hgap2]; dsimp [u2]; simp [h1, h2]
  · intro i hi
    have h1 : -(M : ℤ) ≤ i := by omega
    have h2 : ¬(i < (N : ℤ)) := by omega
    have h3 : i ≠ (N : ℤ) := by omega
    have h4 : ¬(i ≤ (N : ℤ)) := by omega
    rw [hgap2]; dsimp [u2]; simp only [h1, ↓reduceIte]
    dsimp [x1, u1]; rw [gap_patchRX]; unfold patchRU; simp [h2, h3, h4]

lemma glue_pure_odd {ε : ℝ} (hε : 0 < ε) :
    ∃ x u e, Odd x u e ∧ Pure x u ∧ e < 2 * sigma + ε := by
  have hlt : sigma < sigma + ε / 4 := by linarith
  obtain ⟨e0, ⟨x0, u0, hp0, ht0⟩, he0⟩ := exists_lt_of_csInf_lt ds_nonempty hlt
  obtain ⟨x1, u1, e1, hp1, he1, K, hKL, hKR⟩ := pure_patch_ds hp0 ht0 (by linarith : 0 < ε / 4)
  set N : ℤ := (K : ℤ) + 1
  -- Glue `(x1, u1)` on `i ≤ N` with reversed+negated copy `(-x1(2N+1-i) + C, -u1(2N+1-i))` on `i > N`
  -- Choose `C = x1 N + 1 + x1 (N + 1)` so `z (N + 1) - z N = 1`!
  let z : ℤ → ℝ := fun i =>
    if i ≤ N then x1 i else x1 N + 1 + (x1 N - x1 (2 * N + 1 - i))
  let w : ℤ → ℝ := fun i =>
    if i ≤ N then u1 i else -u1 (2 * N + 1 - i)
  have hgap_z : ∀ i : ℤ, gap z i =
      if i < N then gap x1 i else if i = N then 1 else gap x1 (2 * N - i) := by
    intro i; unfold gap; dsimp only [z]
    by_cases h1 : i < N
    · simp [h1, show i ≤ N by omega, show i + 1 ≤ N by omega]
    · by_cases h2 : i = N
      · subst h2; simp [show ¬(N + 1 ≤ N) by omega, show 2 * N + 1 - (N + 1) = N by omega]
      · simp [h1, h2, show ¬(i ≤ N) by omega, show ¬(i + 1 ≤ N) by omega,
          show 2 * N + 1 - (i + 1) = 2 * N - i by omega,
          show 2 * N + 1 - i = 2 * N - i + 1 by omega]
  have hw_gt : ∀ i : ℤ, N ≤ i → w i = 0 ∨ i > N := fun i hi => by
    by_cases h : i = N
    · left; subst h; simp [w, (hKR N (by omega)).2]
    · right; omega
  have hhz : Hard z w := by
    refine ⟨fun i => by rw [hgap_z]; split_ifs <;> linarith [hp1.1.1 i, hp1.1.1 (2 * N - i)],
      ?_, fun i j hij => ?_⟩
    · obtain ⟨M, hM⟩ := hp1.1.2.1
      exact ⟨M, fun i => by dsimp [w]; split_ifs <;> simpa using hM _⟩
    · wlog hlt : i < j generalizing i j
      · have := this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)); linarith
      by_cases hj : j ≤ N
      · dsimp [z, w]; simp [show i ≤ N by omega, hj]; exact hp1.1.2.2 i j (by omega)
      · by_cases hi : i ≤ N
        · have hge1 : 1 ≤ z j - z i := by
            dsimp [z]; simp only [hi, hj, ↓reduceIte]
            have h1 := hard_mono hp1.1 hi
            have h2 : x1 (2 * N + 1 - j) ≤ x1 N := hard_mono hp1.1 (by omega)
            linarith
          nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ i * w i - (-1 : ℝ) ^ j * w j)]
        · dsimp [z, w]; simp only [hi, hj, ↓reduceIte]
          have hsep := hp1.1.2.2 (2 * N + 1 - i) (2 * N + 1 - j) (by omega)
          have hdx : (x1 N + 1 + (x1 N - x1 (2 * N + 1 - i)) -
              (x1 N + 1 + (x1 N - x1 (2 * N + 1 - j)))) ^ 2 =
              (x1 (2 * N + 1 - i) - x1 (2 * N + 1 - j)) ^ 2 := by ring
          have hdu : ((-1 : ℝ) ^ i * -u1 (2 * N + 1 - i) - (-1 : ℝ) ^ j * -u1 (2 * N + 1 - j)) ^ 2 =
              ((-1 : ℝ) ^ (2 * N + 1 - i) * u1 (2 * N + 1 - i) -
                (-1 : ℝ) ^ (2 * N + 1 - j) * u1 (2 * N + 1 - j)) ^ 2 := by
            rw [zpow_neg_one_sub (2 * N + 1) i, zpow_neg_one_sub (2 * N + 1) j]
            calc _ = ((-1 : ℝ) ^ (2 * N + 1)) ^ 2 * _ := by rw [zpow_neg_one_sq, one_mul]
              _ = _ := by ring
          rw [hdx, hdu]; exact hsep
  have hR_zero_gt : ∀ i : ℤ, K < i → edgeR x1 u1 i = 0 := by
    intro i hi; unfold edgeR
    rw [(hKR i hi).1, (hKR i hi).2, (hKR (i + 1) (by omega)).2]; norm_num
  have hR_zero_lt : ∀ i : ℤ, i < -(K : ℤ) - 1 → edgeR x1 u1 i = 0 := by
    intro i hi; unfold edgeR
    rw [(hKL i (by omega)).1, (hKL i (by omega)).2, (hKL (i + 1) (by omega)).2, hVal_sq]; norm_num
  have hsum_x1 : ∑ i ∈ Finset.Ico (-(K : ℤ) - 1) N, edgeR x1 u1 i = e1 := by
    have htend : Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), edgeR x1 u1 i)
        atTop (nhds (∑ i ∈ Finset.Ico (-(K : ℤ) - 1) N, edgeR x1 u1 i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K + 2, K + 2)] with p hp_ge
      have h1 : -(p.1 : ℤ) ≤ -(K : ℤ) - 1 := by have := hp_ge.1; omega
      have h2 : N ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
      have s1 := (sum_Ico_int_consecutive (f := edgeR x1 u1) h1 (by omega : -(K : ℤ) - 1 ≤ N)).symm
      have s2 := (sum_Ico_int_consecutive (f := edgeR x1 u1) (by omega : -(p.1 : ℤ) ≤ N) h2).symm
      have z1 : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (-(K : ℤ) - 1), edgeR x1 u1 i = 0 :=
        Finset.sum_eq_zero fun i hi => hR_zero_lt i (by simp only [Finset.mem_Ico] at hi; omega)
      have z2 : ∑ i ∈ Finset.Ico N (p.2 : ℤ), edgeR x1 u1 i = 0 :=
        Finset.sum_eq_zero fun i hi => hR_zero_gt i (by simp only [Finset.mem_Ico] at hi; omega)
      linarith
    exact tendsto_nhds_unique htend hp1.2
  have hpure_z : Pure z w := by
    refine ⟨3 * K + 3, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [hgap_z]; dsimp [w]
      have h1 : i < N := by omega
      have h2 : i ≤ N := by omega
      simp only [h1, h2, ↓reduceIte]; exact hKL i (by omega)
    · rw [hgap_z]; dsimp [w]
      have h1 : ¬(i < N) := by omega
      have h2 : i ≠ N := by omega
      have h3 : ¬(i ≤ N) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hL1 := hKL (2 * N - i) (by omega)
      have hL2 := hKL (2 * N + 1 - i) (by omega)
      exact ⟨hL1.1, by rw [hL2.2]⟩
  have hRz_lt : ∀ i : ℤ, i < -(K : ℤ) - 1 → edgeR z w i = 0 := by
    intro i hi; unfold edgeR; rw [hgap_z]; dsimp [w]
    simp [show i < N by omega, show i ≤ N by omega, show i + 1 ≤ N by omega,
      (hKL i (by omega)).1, (hKL i (by omega)).2, (hKL (i + 1) (by omega)).2, hVal_sq]; norm_num
  have hRz_gt : ∀ i : ℤ, 3 * (K : ℤ) + 4 ≤ i → edgeR z w i = 0 := by
    intro i hi; unfold edgeR; rw [hgap_z]; dsimp [w]
    simp [show ¬(i < N) by omega, show i ≠ N by omega, show ¬(i ≤ N) by omega, show ¬(i + 1 ≤ N) by omega,
      show 2 * N + 1 - (i + 1) = 2 * N - i by omega,
      (hKL (2 * N - i) (by omega)).1, (hKL (2 * N - i) (by omega)).2,
      (hKL (2 * N + 1 - i) (by omega)).2, hVal_sq]; norm_num
  have hRz_mid : edgeR z w N = 0 := by
    unfold edgeR; rw [hgap_z]; dsimp [w]
    simp [show ¬(N + 1 ≤ N) by omega, (hKR N (by omega)).2,
      show 2 * N + 1 - (N + 1) = N by omega]
  have hp_z : Price z w (2 * e1) := by
    refine ⟨hhz, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (K + 2, 3 * K + 5)] with p hp_ge
    have h1 : -(p.1 : ℤ) ≤ -(K : ℤ) - 1 := by have := hp_ge.1; omega
    have h2 : 3 * (K : ℤ) + 4 ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
    have s1 := (sum_Ico_int_consecutive (f := edgeR z w) h1 (by omega : -(K : ℤ) - 1 ≤ 3 * (K : ℤ) + 4)).symm
    have s2 := (sum_Ico_int_consecutive (f := edgeR z w) (by omega : -(p.1 : ℤ) ≤ 3 * (K : ℤ) + 4) h2).symm
    have z1 : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (-(K : ℤ) - 1), edgeR z w i = 0 :=
      Finset.sum_eq_zero fun i hi => hRz_lt i (by simp only [Finset.mem_Ico] at hi; omega)
    have z2 : ∑ i ∈ Finset.Ico (3 * (K : ℤ) + 4) (p.2 : ℤ), edgeR z w i = 0 :=
      Finset.sum_eq_zero fun i hi => hRz_gt i (by simp only [Finset.mem_Ico] at hi; omega)
    have sL := (sum_Ico_int_consecutive (f := edgeR z w) (by omega : -(K : ℤ) - 1 ≤ N) (by omega : N ≤ 3 * (K : ℤ) + 4)).symm
    have sR := (sum_Ico_int_consecutive (f := edgeR z w) (by omega : N ≤ N + 1) (by omega : N + 1 ≤ 3 * (K : ℤ) + 4)).symm
    have hmid1 : ∑ i ∈ Finset.Ico N (N + 1), edgeR z w i = 0 := by
      rw [sum_Ico_int_succ_top le_rfl]; simp [hRz_mid]
    have hL_eq : ∑ i ∈ Finset.Ico (-(K : ℤ) - 1) N, edgeR z w i = e1 := by
      rw [← hsum_x1]; refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi; unfold edgeR; rw [hgap_z]; dsimp [w]
      simp [hi.2, show i ≤ N by omega, show i + 1 ≤ N by omega]
    have hR_eq : ∑ i ∈ Finset.Ico (N + 1) (3 * (K : ℤ) + 4), edgeR z w i = e1 := by
      rw [← hsum_x1]
      refine Finset.sum_bij (fun i _ => 2 * N - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨2 * N - b, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi; unfold edgeR; rw [hgap_z]; dsimp [w]
        simp [show ¬(i < N) by omega, show i ≠ N by omega, show ¬(i ≤ N) by omega, show ¬(i + 1 ≤ N) by omega,
          show 2 * N + 1 - i = 2 * N - i + 1 by omega, show 2 * N + 1 - (i + 1) = 2 * N - i by omega]
        ring
    linarith
  have ht_z : Tail z w (1 / 2) hVal (1 / 2) (-hVal) := by
    obtain ⟨M, hM⟩ := hpure_z
    constructor
    · refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      have h := (hM (-(n : ℤ) - 1)).1 (by omega)
      rw [h.1, h.2]; ring
    · refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      have h := (hM (n : ℤ)).2 (by omega)
      rw [h.1, h.2]; ring
  exact ⟨z, w, 2 * e1, ⟨hp_z, ht_z⟩, hpure_z, by linarith⟩

/-! ### `Q3` margin lemma (V08 lines 22–50) -/

private lemma q5_lb {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 228 / 1000) :
    (5 : ℝ) / 1000 < 1 / 2 - (1 / 1000) * h + (3 / 8) * (Real.sqrt (3 * (1 - h ^ 2)) - 3) := by
  have hs : (1686 : ℝ) / 1000 ≤ Real.sqrt (3 * (1 - h ^ 2)) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [hh0, hh1])]; nlinarith only [hh0, hh1]
  linarith

private lemma q5_rho_mono {h r : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 228 / 1000) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    Real.sqrt (3 * (1 - h ^ 2)) - 3 ≤
      (4 / 3) * (r - 1) + (Real.sqrt ((1 - h ^ 2 / r) * (4 - r)) - 3) := by
  have h1 : 3 * (1 - h ^ 2) ≤ (1 - h ^ 2 / r) * (4 - r) ∨
      Real.sqrt (3 * (1 - h ^ 2)) - (4 / 3) * (r - 1) ≤ Real.sqrt ((1 - h ^ 2 / r) * (4 - r)) := by
    right
    set s0 := Real.sqrt (3 * (1 - h ^ 2))
    have hs0_lo : 1686 / 1000 ≤ s0 := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith only [hh0, hh1])]; nlinarith only [hh0, hh1]
    have hs0_hi : s0 ≤ 1733 / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hh0, hh1]
    by_cases hneg : s0 - (4 / 3) * (r - 1) ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg.le]
      apply Real.sqrt_le_sqrt
      have hrp : 0 < r := by linarith
      rw [show (1 - h ^ 2 / r) * (4 - r) = (r - h ^ 2) * (4 - r) / r by field_simp [hrp.ne']]
      rw [le_div_iff₀ hrp]
      have hsq : s0 ^ 2 = 3 * (1 - h ^ 2) := Real.sq_sqrt (by nlinarith only [hh0, hh1])
      have hlin : (s0 - (4 / 3) * (r - 1)) ^ 2 * r =
          s0 ^ 2 * r - (8 / 3) * s0 * r * (r - 1) + (16 / 9) * r * (r - 1) ^ 2 := by ring
      rw [hlin, hsq]
      have hdiff : (r - h ^ 2) * (4 - r) - (3 * (1 - h ^ 2) * r - (8 / 3) * s0 * r * (r - 1) +
          (16 / 9) * r * (r - 1) ^ 2) =
          (r - 1) * ((8 / 3) * s0 * r - r + 4 * h ^ 2 - (16 / 9) * r * (r - 1)) := by ring
      have hfac : 0 ≤ (8 / 3) * s0 * r - r + 4 * h ^ 2 - (16 / 9) * r * (r - 1) := by
        nlinarith only [hs0_lo, hr1, hr2, hh0, hh1]
      nlinarith only [hdiff, hfac, hr1]
  rcases h1 with hbad | hok
  · have := Real.sqrt_le_sqrt hbad; linarith
  · linarith

private lemma pair_lb_helper {A C U h ρ2 ρ D d z : ℝ}
    (hU : U = A + C) (hρ_def : ρ2 = U ^ 2 + h ^ 2)
    (hρ1 : 1 ≤ ρ2) (hρ2_hi : ρ2 ≤ 2) (hh0 : 0 ≤ h) (hh_lt' : h < 228 / 1000)
    (hρ_sq : ρ ^ 2 = ρ2) (hD_def : D = U / (2 * ρ) * Real.sqrt (4 - ρ2))
    (hD_nn : 0 ≤ D) (hD_sq : D ^ 2 = (1 - h ^ 2 / ρ2) * (4 - ρ2) / 4)
    (hd : 0 ≤ d) (hzl : -C ≤ z) (hzh : z ≤ A)
    (hs1 : 1 ≤ d ^ 2 + (z + C) ^ 2) (hs2 : 1 ≤ (d + h) ^ 2 + (A - z) ^ 2) :
    D - h / 2 ≤ d := by
  by_contra hlt; push Not at hlt
  have hD_ge_half : h / 2 ≤ D := by
    have hdiv : h ^ 2 / ρ2 ≤ h ^ 2 := div_le_self (sq_nonneg h) hρ1
    have hsq_h : h ^ 2 ≤ (228 / 1000 : ℝ) ^ 2 := by nlinarith only [hh0, hh_lt']
    have h1 : (h / 2) ^ 2 ≤ (1 - h ^ 2) * (4 - ρ2) / 4 := by nlinarith only [hsq_h, hρ2_hi]
    have h2 : (1 - h ^ 2) * (4 - ρ2) / 4 ≤ D ^ 2 := by
      rw [hD_sq]; nlinarith only [hdiv, hρ2_hi]
    nlinarith only [h1, h2, hh0, hD_nn]
  set t := z - (A - C) / 2
  have h1 : (z + C) ^ 2 = (U / 2 + t) ^ 2 := by rw [hU]; dsimp [t]; ring
  have h2 : (A - z) ^ 2 = (U / 2 - t) ^ 2 := by rw [hU]; dsimp [t]; ring
  rw [h1] at hs1; rw [h2] at hs2
  set t0 := h * Real.sqrt (4 - ρ2) / (2 * ρ)
  have hDt0 : D ^ 2 + t0 ^ 2 = (4 - ρ2) / 4 := by
    rw [hD_def]; dsimp [t0]
    rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow, hρ_sq, Real.sq_sqrt (by linarith only [hρ2_hi] : 0 ≤ 4 - ρ2)]
    field_simp [show ρ2 ≠ 0 by linarith only [hρ1]]; rw [hρ_def]; ring
  have hDh : D * h = U * t0 := by rw [hD_def]; dsimp [t0]; ring
  have hcalc1 : (D - h / 2) ^ 2 + (U / 2 + t0) ^ 2 = 1 := by
    have hq : (D - h / 2) ^ 2 + (U / 2 + t0) ^ 2 = D ^ 2 + t0 ^ 2 + h ^ 2 / 4 + U ^ 2 / 4 := by
      linear_combination -hDh
    rw [hq, hDt0, hρ_def]; ring
  have hcalc2 : (D + h / 2) ^ 2 + (U / 2 - t0) ^ 2 = 1 := by
    have hq : (D + h / 2) ^ 2 + (U / 2 - t0) ^ 2 = D ^ 2 + t0 ^ 2 + h ^ 2 / 4 + U ^ 2 / 4 := by
      linear_combination hDh
    rw [hq, hDt0, hρ_def]; ring
  by_cases ht_le : t ≤ t0
  · have hnn : 0 ≤ U / 2 + t := by rw [hU]; dsimp [t]; linarith only [hzl]
    have ha : (U / 2 + t) ^ 2 ≤ (U / 2 + t0) ^ 2 := by nlinarith only [hnn, ht_le]
    have hb : d ^ 2 < (D - h / 2) ^ 2 := by nlinarith only [hd, hlt]
    linarith only [hs1, ha, hb, hcalc1]
  · push Not at ht_le
    have hnn : 0 ≤ U / 2 - t := by rw [hU]; dsimp [t]; linarith only [hzh]
    have ha : (U / 2 - t) ^ 2 ≤ (U / 2 - t0) ^ 2 := by nlinarith only [hnn, ht_le]
    have hb : (d + h) ^ 2 < (D + h / 2) ^ 2 := by nlinarith only [hd, hh0, hlt]
    linarith only [hs2, ha, hb, hcalc2]

private lemma q3_k_lb {x u : ℤ → ℝ} {c A C U h D : ℝ} {i : ℤ}
    (hh : Hard x u) (hcap : ∀ k, |u k| ≤ if c = 1 then 614 / 1000 else 68 / 100)
    (h68 : ∀ k, |u k| ≤ 68 / 100) (hA : A = |u i|) (hC : C = |u (i - 1)|)
    (hU : U = A + C) (hh_def : h = x i - x (i - 1))
    (hsame : 0 < u (i - 1) * u i) (hh0 : 0 ≤ h) (hU_lb2 : 973 / 1000 ≤ U)
    (hA_lo : 283 / 1000 ≤ A) (hC_lo : 283 / 1000 ≤ C)
    (hA_hi : A ≤ 68 / 100) (hC_hi : C ≤ 68 / 100)
    (hAC_rr : h - 1 / 1000 < rr C - rr A) (hD_ub : D ≤ Real.sqrt 3 / 2)
    (hpair_lb : ∀ (d z : ℝ), 0 ≤ d → -C ≤ z → z ≤ A →
      1 ≤ d ^ 2 + (z + C) ^ 2 → 1 ≤ (d + h) ^ 2 + (A - z) ^ 2 → D - h / 2 ≤ d) :
    D - h / 2 ≤ gap x (i - 2) := by
  set k := gap x (i - 2)
  let sgn : ℝ := if 0 < u i then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsu_i : sgn * u i = A := by
    rw [hA]; dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul]; exact (abs_of_pos hpos).symm
    · rw [neg_one_mul]; exact (abs_of_nonpos (not_lt.mp hpos)).symm
  have hsu_im1 : sgn * u (i - 1) = C := by
    rw [hC]; dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul]; exact (abs_of_pos (pos_of_mul_pos_left hsame hpos.le)).symm
    · have hni : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) fun hz => by rw [hz, mul_zero] at hsame; exact lt_irrefl 0 hsame
      rw [neg_one_mul]; exact (abs_of_neg (neg_of_mul_pos_left hsame hni.le)).symm
  set z' := sgn * u (i - 2)
  have hz'_bnd : |z'| ≤ 68 / 100 := by dsimp [z', sgn]; split_ifs <;> simpa using h68 (i - 2)
  have hs1 : 1 ≤ k ^ 2 + (z' + C) ^ 2 := by
    have ha := hard_adj hh (i - 2); rw [show i - 2 + 1 = i - 1 by omega] at ha
    have heu : (z' + C) ^ 2 = (u (i - 2) + u (i - 1)) ^ 2 := by
      rw [← hsu_im1]; dsimp [z']
      calc _ = sgn ^ 2 * (u (i - 2) + u (i - 1)) ^ 2 := by ring
        _ = (u (i - 2) + u (i - 1)) ^ 2 := by rw [hsgn_sq, one_mul]
    linarith only [ha, heu]
  have hs2 : 1 ≤ (k + h) ^ 2 + (A - z') ^ 2 := by
    have hsk := hard_skip hh (i - 2)
    rw [show i - 2 + 1 = i - 1 by omega, show i - 2 + 2 = i by omega] at hsk
    have hgh : gap x (i - 1) = h := by unfold gap; rw [show i - 1 + 1 = i by omega]; exact hh_def.symm
    have heu : (A - z') ^ 2 = (u (i - 2) - u i) ^ 2 := by
      rw [← hsu_i]; dsimp [z']
      calc _ = sgn ^ 2 * (u i - u (i - 2)) ^ 2 := by ring
        _ = (u (i - 2) - u i) ^ 2 := by rw [hsgn_sq]; ring
    rw [hgh] at hsk; linarith only [hsk, heu]
  by_cases hin : -C ≤ z' ∧ z' ≤ A
  · exact hpair_lb k z' (hh.1 (i - 2)) hin.1 hin.2 hs1 hs2
  · by_cases hc1 : c = 1
    · have hA1 : A ≤ 614 / 1000 := by rw [hA]; have := hcap i; simp [hc1] at this; exact this
      have hC1 : C ≤ 614 / 1000 := by rw [hC]; have := hcap (i - 1); simp [hc1] at this; exact this
      have hz1 : |z'| ≤ 614 / 1000 := by
        have := hcap (i - 2); simp [hc1] at this; dsimp [z', sgn]; split_ifs <;> simpa using this
      have hA359 : 359 / 1000 ≤ A := by linarith only [hU, hU_lb2, hC1]
      have hC359 : 359 / 1000 ≤ C := by linarith only [hU, hU_lb2, hA1]
      have hrr359 : rr (359 / 1000) ≤ 934 / 1000 := by
        have := rr_sq (show |(359 / 1000 : ℝ)| ≤ 1 by norm_num); nlinarith only [rr_nonneg (359 / 1000), this]
      have hrr614 : 789 / 1000 ≤ rr (614 / 1000) := by
        have := rr_sq (show |(614 / 1000 : ℝ)| ≤ 1 by norm_num); nlinarith only [rr_nonneg (614 / 1000), this]
      have hh15 : h ≤ 15 / 100 := by
        have hrc : rr C ≤ rr (359 / 1000) := Real.sqrt_le_sqrt (by nlinarith only [hC359, hC1])
        have hra : rr (614 / 1000) ≤ rr A := Real.sqrt_le_sqrt (by nlinarith only [hA359, hA1])
        linarith only [hAC_rr, hrc, hra, hrr359, hrr614]
      have hsq3 : Real.sqrt 3 / 2 ≤ 867 / 1000 := by
        have : Real.sqrt 3 ≤ 1734 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith only [this]
      rcases (show z' < -C ∨ A < z' by by_contra h; push Not at h; exact hin ⟨h.1, h.2⟩) with hlo | hhi
      · have hb : |z' + C| ≤ 255 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hz1).1, hC359], by linarith only [hlo]⟩
        have hb2 : (z' + C) ^ 2 ≤ (255 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (z' + C), abs_nonneg (z' + C)]
        have hk966 : 966 / 1000 ≤ k := by nlinarith only [hh.1 (i - 2), hs1, hb2]
        linarith only [hk966, hD_ub, hsq3, hh0]
      · have hb : |A - z'| ≤ 255 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hz1).2, hA359], by linarith only [hhi]⟩
        have hb2 : (A - z') ^ 2 ≤ (255 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (A - z'), abs_nonneg (A - z')]
        have hk966 : 966 / 1000 ≤ k + h := by nlinarith only [hh.1 (i - 2), hh0, hs2, hb2]
        linarith only [hk966, hD_ub, hsq3, hh15]
    · have hsq3 : Real.sqrt 3 / 2 ≤ 8661 / 10000 := by
        have : Real.sqrt 3 ≤ 17322 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith only [this]
      rcases (show z' < -C ∨ A < z' by by_contra h; push Not at h; exact hin ⟨h.1, h.2⟩) with hlo | hhi
      · have hb : |z' + C| ≤ 397 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hz'_bnd).1, hC_lo], by linarith only [hlo]⟩
        have hb2 : (z' + C) ^ 2 ≤ (397 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (z' + C), abs_nonneg (z' + C)]
        have hk917 : 917 / 1000 ≤ k := by nlinarith only [hh.1 (i - 2), hs1, hb2]
        linarith only [hk917, hD_ub, hsq3, hh0]
      · have hA485 : 485 / 1000 ≤ A := by
          have hrr_C_ub : rr C ≤ 960 / 1000 := by
            have := rr_sq (show |C| ≤ 1 by rw [abs_of_nonneg (by linarith only [hC_lo])]; linarith only [hC_hi])
            nlinarith only [rr_nonneg C, this, hC_lo]
          have hrr_A_lb : 733 / 1000 ≤ rr A := by
            have := rr_sq (show |A| ≤ 1 by rw [abs_of_nonneg (by linarith only [hA_lo])]; linarith only [hA_hi])
            nlinarith only [rr_nonneg A, this, hA_hi, hA_lo]
          have h1 : rr A ^ 2 - rr C ^ 2 = (C - A) * U := by
            rw [rr_sq (by rw [abs_of_nonneg (by linarith only [hA_lo])]; linarith only [hA_hi]),
              rr_sq (by rw [abs_of_nonneg (by linarith only [hC_lo])]; linarith only [hC_hi]), hU]; ring
          have h2 : rr A ^ 2 - rr C ^ 2 = (rr A - rr C) * (rr A + rr C) := by ring
          have h3 : rr A + rr C ≤ 2 := by
            rw [rr, rr]; linarith [Real.sqrt_le_one.mpr (by linarith [sq_nonneg A] : 1 - A ^ 2 ≤ 1),
              Real.sqrt_le_one.mpr (by linarith [sq_nonneg C] : 1 - C ^ 2 ≤ 1)]
          have hCA : (C - A) * U ≤ 2 / 1000 := by nlinarith only [h1, h2, h3, hAC_rr, hh0, rr_nonneg A, rr_nonneg C]
          have hdiff : C - A ≤ (2 / 1000) / U := (le_div_iff₀ (by linarith only [hU_lb2])).mpr hCA
          have hdu : (2 / 1000 : ℝ) / U ≤ 21 / 10000 := (div_le_iff₀ (by linarith only [hU_lb2])).mpr (by linarith only [hU_lb2])
          linarith only [hU, hU_lb2, hdiff, hdu]
        have hb : |A - z'| ≤ 195 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hz'_bnd).2, hA485], by linarith only [hhi]⟩
        have hb2 : (A - z') ^ 2 ≤ (195 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (A - z'), abs_nonneg (A - z')]
        have hk980 : 9805 / 10000 ≤ k + h := by nlinarith only [hh.1 (i - 2), hh0, hs2, hb2]
        have hh228 : h < 228 / 1000 := by
          have hrr_C_ub : rr C ≤ 960 / 1000 := by
            have := rr_sq (show |C| ≤ 1 by rw [abs_of_nonneg (by linarith only [hC_lo])]; linarith only [hC_hi])
            nlinarith only [rr_nonneg C, this, hC_lo]
          have hrr_A_lb : 733 / 1000 ≤ rr A := by
            have := rr_sq (show |A| ≤ 1 by rw [abs_of_nonneg (by linarith only [hA_lo])]; linarith only [hA_hi])
            nlinarith only [rr_nonneg A, this, hA_hi, hA_lo]
          linarith only [hAC_rr, hrr_C_ub, hrr_A_lb]
        linarith only [hk980, hD_ub, hsq3, hh228]

private lemma q3_l_lb {x u : ℤ → ℝ} {c A C U h D : ℝ} {i : ℤ}
    (hh : Hard x u) (hcap : ∀ k, |u k| ≤ if c = 1 then 614 / 1000 else 68 / 100)
    (h68 : ∀ k, |u k| ≤ 68 / 100) (hsgn : c = 1 ∨ u i * u (i + 1) ≤ 0)
    (hA : A = |u i|) (hC : C = |u (i - 1)|) (hU : U = A + C) (hh_def : h = x i - x (i - 1))
    (hsame : 0 < u (i - 1) * u i) (hh0 : 0 ≤ h) (hU_lb2 : 973 / 1000 ≤ U)
    (hA_485 : 485 / 1000 ≤ A) (hA_hi : A ≤ 68 / 100) (_hC_hi : C ≤ 68 / 100)
    (hAC_rr : h - 1 / 1000 < rr C - rr A) (hD_ub : D ≤ Real.sqrt 3 / 2)
    (hpair_lb : ∀ (d z : ℝ), 0 ≤ d → -C ≤ z → z ≤ A →
      1 ≤ d ^ 2 + (z + C) ^ 2 → 1 ≤ (d + h) ^ 2 + (A - z) ^ 2 → D - h / 2 ≤ d) :
    D - h / 2 ≤ gap x i := by
  set l := gap x i
  let sgn : ℝ := if 0 < u i then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsu_i : sgn * u i = A := by
    rw [hA]; dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul]; exact (abs_of_pos hpos).symm
    · rw [neg_one_mul]; exact (abs_of_nonpos (not_lt.mp hpos)).symm
  have hsu_im1 : sgn * u (i - 1) = C := by
    rw [hC]; dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul]; exact (abs_of_pos (pos_of_mul_pos_left hsame hpos.le)).symm
    · have hni : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) fun hz => by rw [hz, mul_zero] at hsame; exact lt_irrefl 0 hsame
      rw [neg_one_mul]; exact (abs_of_neg (neg_of_mul_pos_left hsame hni.le)).symm
  set w' := -sgn * u (i + 1)
  have hw'_bnd : |w'| ≤ 68 / 100 := by dsimp [w', sgn]; split_ifs <;> simpa using h68 (i + 1)
  have hs1 : 1 ≤ l ^ 2 + (A - w') ^ 2 := by
    have ha := hard_adj hh i
    have heu : (A - w') ^ 2 = (u i + u (i + 1)) ^ 2 := by
      rw [← hsu_i]; dsimp [w']
      calc _ = sgn ^ 2 * (u i + u (i + 1)) ^ 2 := by ring
        _ = (u i + u (i + 1)) ^ 2 := by rw [hsgn_sq, one_mul]
    linarith only [ha, heu]
  have hs2 : 1 ≤ (l + h) ^ 2 + (w' + C) ^ 2 := by
    have hsk := hard_skip hh (i - 1)
    rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hsk
    have hgh : gap x (i - 1) = h := by unfold gap; rw [show i - 1 + 1 = i by omega]; exact hh_def.symm
    have heu : (w' + C) ^ 2 = (u (i - 1) - u (i + 1)) ^ 2 := by
      rw [← hsu_im1]; dsimp [w']
      calc _ = sgn ^ 2 * (u (i - 1) - u (i + 1)) ^ 2 := by ring
        _ = (u (i - 1) - u (i + 1)) ^ 2 := by rw [hsgn_sq, one_mul]
    rw [hgh] at hsk; linarith only [hsk, heu]
  by_cases hin : -C ≤ w' ∧ w' ≤ A
  · exact hpair_lb l (-w' + A - C) (hh.1 i) (by linarith only [hin.2]) (by linarith only [hin.1])
      (by convert hs1 using 2; ring) (by convert hs2 using 2; ring)
  · have hsq3 : Real.sqrt 3 / 2 ≤ 8661 / 10000 := by
      have : Real.sqrt 3 ≤ 17322 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith only [this]
    rcases hsgn with hc1 | hopp
    · have hA1 : A ≤ 614 / 1000 := by rw [hA]; have := hcap i; simp [hc1] at this; exact this
      have hC1 : C ≤ 614 / 1000 := by rw [hC]; have := hcap (i - 1); simp [hc1] at this; exact this
      have hw1 : |w'| ≤ 614 / 1000 := by
        have := hcap (i + 1); simp [hc1] at this; dsimp [w', sgn]; split_ifs <;> simpa using this
      have hA359 : 359 / 1000 ≤ A := by linarith only [hU, hU_lb2, hC1]
      have hC359 : 359 / 1000 ≤ C := by linarith only [hU, hU_lb2, hA1]
      have hh15 : h ≤ 15 / 100 := by
        have hrr359 : rr (359 / 1000) ≤ 934 / 1000 := by
          have := rr_sq (show |(359 / 1000 : ℝ)| ≤ 1 by norm_num); nlinarith only [rr_nonneg (359 / 1000), this]
        have hrr614 : 789 / 1000 ≤ rr (614 / 1000) := by
          have := rr_sq (show |(614 / 1000 : ℝ)| ≤ 1 by norm_num); nlinarith only [rr_nonneg (614 / 1000), this]
        have hrc : rr C ≤ rr (359 / 1000) := Real.sqrt_le_sqrt (by nlinarith only [hC359, hC1])
        have hra : rr (614 / 1000) ≤ rr A := Real.sqrt_le_sqrt (by nlinarith only [hA359, hA1])
        linarith only [hAC_rr, hrc, hra, hrr359, hrr614]
      rcases (show w' < -C ∨ A < w' by by_contra h; push Not at h; exact hin ⟨h.1, h.2⟩) with hlo | hhi
      · have hb : |w' + C| ≤ 255 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hw1).1, hC359], by linarith only [hlo]⟩
        have hb2 : (w' + C) ^ 2 ≤ (255 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (w' + C), abs_nonneg (w' + C)]
        have hl966 : 966 / 1000 ≤ l + h := by nlinarith only [hh.1 i, hh0, hs2, hb2]
        linarith only [hl966, hD_ub, hsq3, hh15]
      · have hb : |A - w'| ≤ 255 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hw1).2, hA359], by linarith only [hhi]⟩
        have hb2 : (A - w') ^ 2 ≤ (255 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (A - w'), abs_nonneg (A - w')]
        have hl966 : 966 / 1000 ≤ l := by nlinarith only [hh.1 i, hs1, hb2]
        linarith only [hl966, hD_ub, hsq3, hh0]
    · have hw_nn : 0 ≤ w' := by
        dsimp only [w', sgn]; split_ifs with hpos
        · have : u (i + 1) ≤ 0 := by nlinarith only [hpos, hopp]
          linarith only [this]
        · have hni : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) fun hz => by rw [hz, mul_zero] at hsame; exact lt_irrefl 0 hsame
          have : 0 ≤ u (i + 1) := by nlinarith only [hni, hopp]
          linarith only [this]
      have hhi : A < w' := by by_contra h; exact hin ⟨by linarith only [hw_nn, hA_485, hU, hU_lb2, hA_hi], not_lt.mp h⟩
      have hb : |A - w'| ≤ 195 / 1000 := abs_le.mpr ⟨by linarith only [(abs_le.mp hw'_bnd).2, hA_485], by linarith only [hhi]⟩
      have hb2 : (A - w') ^ 2 ≤ (195 / 1000 : ℝ) ^ 2 := by nlinarith only [hb, sq_abs (A - w'), abs_nonneg (A - w')]
      have hl980 : 980 / 1000 ≤ l := by nlinarith only [hh.1 i, hs1, hb2]
      linarith only [hl980, hD_ub, hsq3, hh0]

private lemma q3_cut_pair_lb {x u : ℤ → ℝ} {e b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b c d)
    (hL : |b| = hVal) (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal)) (i : ℤ) :
    (if c = 1 then sigma else 2 * sigma) ≤
      e - ((u i) ^ 2 + (u (i - 1)) ^ 2 + (3 / 8 : ℝ) * (gap x (i - 2) + gap x (i - 1) + gap x i - 3)) := by
  have hds_lb : ∀ (x' u' : ℤ → ℝ) (e' s : ℝ), |s| = hVal → Price x' u' e' →
      Tail x' u' (1 / 2) s 1 0 → sigma ≤ e' := by
    intro x' u' e' s hs hp' ht'
    rcases le_or_gt 0 s with hsp | hsn
    · have : s = hVal := by rwa [abs_of_nonneg hsp] at hs
      exact csInf_le ds_bddBelow ⟨x', u', hp', this ▸ ht'⟩
    · have : -s = hVal := by rwa [abs_of_neg hsn] at hs
      exact csInf_le ds_bddBelow ⟨x', fun k => -u' k, price_neg_u hp',
        by simpa only [this, neg_zero] using tail_neg_u ht'⟩
  obtain ⟨eL, _, heL, _, _⟩ := exists_left_right_price hp (i - 1)
  obtain ⟨eL', eR', heL', heR', hsum_all'⟩ := exists_left_right_price hp (i + 1)
  have hmid_sum : ∑ t ∈ Finset.Ico (i - 1) (i + 1), edgeR x u t = edgeR x u (i - 1) + edgeR x u i := by
    have s1 := sum_Ico_int_succ_top (f := edgeR x u) (a := i - 1) (b := i) (by omega)
    have s2 := sum_Ico_int_succ_top (f := edgeR x u) (a := i - 1) (b := i - 1) le_rfl
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at s2
    rw [show i - 1 + 1 = i by omega] at s2; linarith
  have heL_rel : eL + edgeR x u (i - 1) + edgeR x u i = eL' := by
    have hdiff : Tendsto (fun p : ℕ =>
        (∑ t ∈ Finset.Ico (-(p : ℤ)) (i - 1), edgeR x u t) + (edgeR x u (i - 1) + edgeR x u i))
        atTop (nhds (eL + (edgeR x u (i - 1) + edgeR x u i))) := heL.add_const _
    have hc : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (i + 1), edgeR x u t)
        atTop (nhds (eL + (edgeR x u (i - 1) + edgeR x u i))) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop ((i - 1).natAbs + 1)] with p hp_ge
      have := sum_Ico_int_consecutive (f := edgeR x u) (by omega : -(p : ℤ) ≤ i - 1) (by omega : i - 1 ≤ i + 1)
      linarith
    linarith [tendsto_nhds_unique hc heL']
  have htot : eL + (edgeR x u (i - 1) + edgeR x u i) + eR' = e := by linarith
  obtain ⟨eLm2, _, heLm2, _, _⟩ := exists_left_right_price hp (i - 2)
  have heL_split : eLm2 + edgeR x u (i - 2) = eL := by
    have hd : Tendsto (fun p : ℕ => (∑ t ∈ Finset.Ico (-(p : ℤ)) (i - 2), edgeR x u t) + edgeR x u (i - 2))
        atTop (nhds (eLm2 + edgeR x u (i - 2))) := heLm2.add_const _
    have hc : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (i - 1), edgeR x u t)
        atTop (nhds (eLm2 + edgeR x u (i - 2))) := by
      refine hd.congr' ?_
      filter_upwards [eventually_ge_atTop ((i - 2).natAbs + 1)] with p hp_ge
      have := sum_Ico_int_succ_top (f := edgeR x u) (by omega : -(p : ℤ) ≤ i - 2)
      rw [show i - 2 + 1 = i - 1 by omega] at this; exact this.symm
    exact tendsto_nhds_unique hc heL
  have hleft_ds : sigma ≤ eLm2 + u (i - 2) ^ 2 / 2 := by
    have hpL := exists_price_patchRX_eq hp.1 (i - 2) (g0 := 1) (by norm_num)
      (fun t ht' => by have := hard_mono hp.1 ht'.le; nlinarith only [this, sq_nonneg (u t)])
      (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (u (i - 2))]))
      heLm2
    simp only [sub_self, mul_zero, add_zero] at hpL
    exact hds_lb _ _ _ b hL hpL (tail_patchRX ht (i - 2) 1)
  let xr : ℤ → ℝ := fun t => -x (-t)
  let ur : ℤ → ℝ := fun t => u (-t)
  have hpr' : Price xr ur e := by simpa only [zero_sub] using price_rev hp 0
  have htr' : Tail xr ur c d (1 / 2) b := by simpa only [zero_sub] using tail_rev ht 0
  obtain ⟨eRm1, _, heRm1, _, _⟩ := exists_left_right_price hpr' (-(i + 1))
  have heRm1_eq : eRm1 = eR' := by
    have hsum_eq : ∀ p : ℕ,
        ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t =
        ∑ t ∈ Finset.Ico (i + 1) (p : ℤ), edgeR x u t := fun p =>
      Finset.sum_bij (fun t _ => -t - 1)
        (fun t ht' => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht'; omega))
        (fun _ _ _ _ h => by omega)
        (fun s hs => ⟨-s - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by omega⟩)
        (fun t _ => by have := edgeR_rev x u 0 t; simpa only [zero_sub] using this)
    simp_rw [hsum_eq] at heRm1
    exact tendsto_nhds_unique heRm1 heR'
  have hright_lb : (if c = 1 then 0 else sigma) ≤ eR' + u (i + 1) ^ 2 / 2 := by
    have hpR := exists_price_patchRX_eq hpr'.1 (-(i + 1)) (g0 := 1) (by norm_num)
      (fun t ht' => by have := hard_mono hpr'.1 ht'.le; nlinarith only [this, sq_nonneg (ur t)])
      (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (ur (-(i + 1)))]))
      heRm1
    simp only [sub_self, mul_zero, add_zero, heRm1_eq, show ur (-(i + 1)) = u (i + 1) by dsimp [ur]; congr 1; omega] at hpR
    have htR := tail_patchRX htr' (-(i + 1)) 1
    rcases hR with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · simp only [hc, ↓reduceIte]
      have htR' : Tail (patchRX xr (-(i + 1)) 1) (patchRU ur (-(i + 1))) 1 0 1 0 := by
        simpa only [hc, hd] using htR
      exact price_nonneg_of_tail hpR htR' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · simp only [show c ≠ 1 by rw [hc]; norm_num, ↓reduceIte]
      have htR' : Tail (patchRX xr (-(i + 1)) 1) (patchRU ur (-(i + 1))) (1 / 2) d 1 0 := by
        simpa only [hc] using htR
      exact hds_lb _ _ _ d hd hpR htR'
  have h1 : edgeR x u (i - 2) = (3 / 8 : ℝ) * (gap x (i - 2) - 1) + (u (i - 2) ^ 2 + u (i - 1) ^ 2) / 2 := by
    unfold edgeR; rw [show i - 2 + 1 = i - 1 by omega]
  have h2 : edgeR x u (i - 1) = (3 / 8 : ℝ) * (gap x (i - 1) - 1) + (u (i - 1) ^ 2 + u i ^ 2) / 2 := by
    unfold edgeR; rw [show i - 1 + 1 = i by omega]
  have h3 : edgeR x u i = (3 / 8 : ℝ) * (gap x i - 1) + (u i ^ 2 + u (i + 1) ^ 2) / 2 := rfl
  split_ifs with hc1 <;> [simp [hc1] at hright_lb; simp [hc1] at hright_lb] <;> linarith

private lemma q3_no_skip_margin {x u : ℤ → ℝ} {i j : ℤ}
    (hh : Hard x u) (h68 : ∀ k, |u k| ≤ 68 / 100) (hji : j < i)
    (hh_lt : x i - x j < 268 / 1000) : j = i - 1 := by
  by_contra hne
  have hji2 : j + 2 ≤ i := by omega
  set h := x i - x j
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hard_mono hh hji.le]
  have hpy : ∀ a b : ℤ, j ≤ a → a < b → b ≤ i → 963 / 1000 ≤ |(-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ b * u b| := by
    intro a b ha hab hb
    have hsp' := hh.2.2 a b (by omega)
    have hdx : (x a - x b) ^ 2 ≤ h ^ 2 := by
      have h1 := hard_mono hh ha; have h2 := hard_mono hh hb; have h3 := hard_mono hh hab.le
      nlinarith only [h1, h2, h3, hh0]
    nlinarith only [hsp', hdx, hh0, hh_lt, sq_abs ((-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ b * u b),
      abs_nonneg ((-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ b * u b)]
  have hy_bnd : ∀ a : ℤ, |(-1 : ℝ) ^ a * u a| ≤ 68 / 100 := fun a => by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact h68 a
  have d01 := hpy j (j + 1) le_rfl (by omega) (by omega)
  have d12 := hpy (j + 1) (j + 2) (by omega) (by omega) hji2
  have d02 := hpy j (j + 2) le_rfl (by omega) hji2
  have b0 := abs_le.mp (hy_bnd j); have b1 := abs_le.mp (hy_bnd (j + 1)); have b2 := abs_le.mp (hy_bnd (j + 2))
  set y0 := (-1 : ℝ) ^ j * u j; set y1 := (-1 : ℝ) ^ (j + 1) * u (j + 1); set y2 := (-1 : ℝ) ^ (j + 2) * u (j + 2)
  rcases le_or_gt y0 y1 with h01 | h01 <;> rcases le_or_gt y1 y2 with h12 | h12 <;> rcases le_or_gt y0 y2 with h02 | h02 <;>
    first
      | (rw [abs_of_nonpos (by linarith only [h01])] at d01; rw [abs_of_nonpos (by linarith only [h12])] at d12; linarith only [d01, d12, b0, b2])
      | (rw [abs_of_pos (by linarith only [h01])] at d01; rw [abs_of_pos (by linarith only [h12])] at d12; linarith only [d01, d12, b0, b2])
      | (rw [abs_of_nonpos (by linarith only [h01])] at d01; rw [abs_of_nonpos (by linarith only [h02])] at d02; rw [abs_of_pos (by linarith only [h12])] at d12; linarith only [d01, d02, d12, b0, b1, b2])
      | (rw [abs_of_pos (by linarith only [h01])] at d01; rw [abs_of_pos (by linarith only [h02])] at d02; rw [abs_of_nonpos (by linarith only [h12])] at d12; linarith only [d01, d02, d12, b0, b1, b2])
      | (rw [abs_of_nonpos (by linarith only [h02])] at d02; rw [abs_of_pos (by linarith only [h01])] at d01; rw [abs_of_nonpos (by linarith only [h12])] at d12; linarith only [d01, d02, d12, b0, b1, b2])
      | (rw [abs_of_pos (by linarith only [h02])] at d02; rw [abs_of_nonpos (by linarith only [h01])] at d01; rw [abs_of_pos (by linarith only [h12])] at d12; linarith only [d01, d02, d12, b0, b1, b2])

private lemma q3_left_margin_core {x u : ℤ → ℝ} {e c : ℝ}
    (hh : Hard x u) (hcap : ∀ k, |u k| ≤ if c = 1 then 614 / 1000 else 68 / 100)
    (he : e ≤ (if c = 1 then sigma else 2 * sigma) + 1 / 1000)
    (i : ℤ) (hsgn : c = 1 ∨ u i * u (i + 1) ≤ 0)
    (hcut : (if c = 1 then sigma else 2 * sigma) ≤
      e - ((u i) ^ 2 + (u (i - 1)) ^ 2 + (3 / 8 : ℝ) * (gap x (i - 2) + gap x (i - 1) + gap x i - 3))) :
    ∀ j : ℤ, j < i → rr (u j) - (x i - x j) ≤ rr (u i) - 1 / 1000 := by
  set τ : ℝ := 1 / 1000
  by_contra hviol; push Not at hviol
  obtain ⟨j, hji, hlt_v⟩ := hviol
  have h68 : ∀ k, |u k| ≤ 68 / 100 := fun k => by
    have hk := hcap k; split_ifs at hk <;> linarith
  have hrr68 : 733 / 1000 ≤ rr (68 / 100) := by
    have hsq := rr_sq (show |(68 / 100 : ℝ)| ≤ 1 by norm_num)
    nlinarith only [rr_nonneg (68 / 100), hsq]
  have hrr_j_lb : rr (u j) ≤ 1 := by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (u j)])
  have hrr_i_lb : 733 / 1000 ≤ rr (u i) := by
    rw [← rr_abs]; have := h68 i
    exact hrr68.trans (Real.sqrt_le_sqrt (by nlinarith only [abs_nonneg (u i), this]))
  set h := x i - x j
  have hh0 : 0 ≤ h := by dsimp [h]; linarith [hard_mono hh hji.le]
  have hh_lt : h < 268 / 1000 := by dsimp [τ] at hlt_v; linarith [hrr_j_lb, hrr_i_lb, hlt_v]
  have hji_eq : j = i - 1 := q3_no_skip_margin hh h68 hji hh_lt
  subst hji_eq
  -- Orient vertically so `(-1)^i u i ≥ 0` (let `A = |u i|`, `C = |u (i-1)|`).
  -- Notice `u i * u (i - 1) > 0` because `|u i + u (i-1)| ≥ rr(0.268) > 0.963`!
  have hsep_p : 1 ≤ h ^ 2 + (u (i - 1) + u i) ^ 2 := by
    have hadj := hard_adj hh (i - 1)
    rw [show i - 1 + 1 = i by omega] at hadj
    have hgeq : gap x (i - 1) = h := by unfold gap; rw [show i - 1 + 1 = i by omega]
    rw [hgeq] at hadj; exact hadj
  have hsum_lb : 963 / 1000 ≤ |u (i - 1) + u i| := by
    nlinarith only [hsep_p, hh0, hh_lt, sq_abs (u (i - 1) + u i), abs_nonneg (u (i - 1) + u i)]
  have hsame : 0 < u (i - 1) * u i := by
    have b1 := abs_le.mp (h68 (i - 1)); have b2 := abs_le.mp (h68 i)
    nlinarith only [hsum_lb, sq_abs (u (i - 1) + u i), b1, b2]
  set A := |u i|
  set C := |u (i - 1)|
  set U := A + C
  set ρ2 := U ^ 2 + h ^ 2
  have hU_eq : U = |u (i - 1) + u i| := by
    dsimp [U, A, C]
    rcases lt_or_gt_of_ne (show u i ≠ 0 by intro hz; rw [hz, mul_zero] at hsame; exact lt_irrefl 0 hsame) with hn | hp'
    · rw [abs_of_neg hn, abs_of_neg (by nlinarith only [hn, hsame] : u (i - 1) < 0),
        abs_of_neg (by nlinarith only [hn, hsame] : u (i - 1) + u i < 0)]; ring
    · rw [abs_of_pos hp', abs_of_pos (by nlinarith only [hp', hsame] : 0 < u (i - 1)),
        abs_of_pos (by nlinarith only [hp', hsame] : 0 < u (i - 1) + u i)]; ring
  have hρ1 : 1 ≤ ρ2 := by dsimp [ρ2]; rw [hU_eq, sq_abs]; linarith [hsep_p]
  have hA_hi : A ≤ 68 / 100 := h68 i
  have hC_hi : C ≤ 68 / 100 := h68 (i - 1)
  have hA_nn : 0 ≤ A := abs_nonneg (u i)
  have hC_nn : 0 ≤ C := abs_nonneg (u (i - 1))
  have hρ2_hi : ρ2 ≤ 2 := by dsimp [ρ2, U]; nlinarith only [hA_hi, hC_hi, hA_nn, hC_nn, hh0, hh_lt]
  have hU_lb : 963 / 1000 ≤ U := by linarith
  have hA_lo : 283 / 1000 ≤ A := by linarith
  have hC_lo : 283 / 1000 ≤ C := by linarith
  have hrr_C_ub : rr C ≤ 960 / 1000 := by
    have := rr_sq (show |C| ≤ 1 by rw [abs_of_nonneg hC_nn]; linarith)
    nlinarith only [rr_nonneg C, this, hC_lo]
  have hrr_A_lb : 733 / 1000 ≤ rr A := by
    have := rr_sq (show |A| ≤ 1 by rw [abs_of_nonneg hA_nn]; linarith)
    nlinarith only [rr_nonneg A, this, hA_hi, hA_nn]
  have hAC_rr : h - τ < rr C - rr A := by
    rw [rr_abs, rr_abs]; linarith
  have hh_lt' : h < 228 / 1000 := by dsimp [τ] at hAC_rr; linarith
  have hA_ge_C : rr A ≤ rr C + τ := by linarith [rr_abs (u i), rr_abs (u (i - 1))]
  have hCA_diff : (C - A) * U ≤ 2 * τ := by
    have h1 : rr A ^ 2 - rr C ^ 2 = (C - A) * U := by
      rw [rr_sq (by rw [abs_of_nonneg hA_nn]; linarith),
        rr_sq (by rw [abs_of_nonneg hC_nn]; linarith)]; dsimp [U]; ring
    have h2 : rr A ^ 2 - rr C ^ 2 = (rr A - rr C) * (rr A + rr C) := by ring
    have h3 : rr A + rr C ≤ 2 := by
      rw [rr, rr]
      linarith [Real.sqrt_le_one.mpr (by linarith [sq_nonneg A] : 1 - A ^ 2 ≤ 1),
        Real.sqrt_le_one.mpr (by linarith [sq_nonneg C] : 1 - C ^ 2 ≤ 1)]
    have hτ_nn : 0 ≤ τ := by dsimp [τ]; norm_num
    nlinarith only [h1, h2, h3, hA_ge_C, rr_nonneg A, rr_nonneg C, hτ_nn]
  have hU_lb2 : 973 / 1000 ≤ U := by
    have hU2 : U ^ 2 = ρ2 - h ^ 2 := by dsimp [ρ2]; ring
    nlinarith only [hρ1, hU2, hh0, hh_lt', hU_lb]
  have hA_485 : 485 / 1000 ≤ A := by
    have hdiff : C - A ≤ 2 * τ / U := by rw [le_div_iff₀ (by linarith)]; linarith
    have : 2 * τ / U ≤ 21 / 10000 := by rw [div_le_iff₀ (by linarith)]; dsimp [τ]; linarith
    linarith
  have hAC_sq : h ^ 2 - 2 * τ * h ≤ (A - C) ^ 2 := by
    by_cases hle : A ≤ C
    · have hrr_le : rr C ≤ rr A := Real.sqrt_le_sqrt (by nlinarith only [hle, hA_lo])
      have hht : h < τ := by linarith
      nlinarith only [hh0, hht, sq_nonneg (A - C)]
    · push Not at hle
      have hsq1 : rr C - rr A = (A - C) * (A + C) / (rr C + rr A) := by
        have hpos : 0 < rr C + rr A := by linarith [hrr_A_lb, rr_nonneg C]
        field_simp [hpos.ne']
        have hCs : rr C ^ 2 = 1 - C ^ 2 := rr_sq (by rw [abs_of_nonneg hC_nn]; linarith)
        have hAs : rr A ^ 2 = 1 - A ^ 2 := rr_sq (by rw [abs_of_nonneg hA_nn]; linarith)
        nlinarith only [hCs, hAs]
      have hslope : (A + C) / (rr C + rr A) ≤ 1 := by
        have hpos : 0 < rr C + rr A := by linarith [hrr_A_lb, rr_nonneg C]
        rw [div_le_one hpos]
        have h1 : A ≤ rr C := by
          have hCs : rr C ^ 2 = 1 - C ^ 2 := rr_sq (by rw [abs_of_nonneg hC_nn]; linarith)
          nlinarith only [rr_nonneg C, hCs, hA_hi, hC_hi, hA_nn, hC_nn]
        have h2 : C ≤ rr A := by
          have hAs : rr A ^ 2 = 1 - A ^ 2 := rr_sq (by rw [abs_of_nonneg hA_nn]; linarith)
          nlinarith only [rr_nonneg A, hAs, hA_hi, hC_hi, hA_nn, hC_nn]
        linarith
      have hlb : h - τ ≤ A - C := by
        have : rr C - rr A ≤ A - C := by
          rw [hsq1, mul_div_assoc]; nlinarith only [hslope, hle]
        linarith
      by_cases hτ : h ≤ τ
      · nlinarith only [hτ, hh0, sq_nonneg (A - C)]
      · push Not at hτ; have hτ0 : 0 ≤ τ := by dsimp [τ]; norm_num
        nlinarith only [hτ, hlb, hh0, hτ0]
  set k := gap x (i - 2)
  set l := gap x i
  set ρ := Real.sqrt ρ2
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_sq : ρ ^ 2 = ρ2 := Real.sq_sqrt (by linarith)
  set D := U / (2 * ρ) * Real.sqrt (4 - ρ2)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hD_sq : D ^ 2 = (1 - h ^ 2 / ρ2) * (4 - ρ2) / 4 := by
    dsimp [D]; rw [mul_pow, div_pow, mul_pow, hρ_sq, Real.sq_sqrt (by linarith : 0 ≤ 4 - ρ2)]
    have hU2 : U ^ 2 = ρ2 - h ^ 2 := by dsimp [ρ2]; ring
    field_simp [show ρ2 ≠ 0 by linarith]; rw [hU2]; ring
  have hD_ub : D ≤ Real.sqrt 3 / 2 := by
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
    rw [← Real.sqrt_sq hD_nn]
    apply Real.sqrt_le_sqrt; rw [hD_sq]
    have : (1 - h ^ 2 / ρ2) * (4 - ρ2) ≤ 3 := by
      have : 0 ≤ h ^ 2 / ρ2 := by positivity
      nlinarith only [this, hρ1, hρ2_hi]
    linarith
  have hpair_lb : ∀ (d z : ℝ), 0 ≤ d → -C ≤ z → z ≤ A →
      1 ≤ d ^ 2 + (z + C) ^ 2 → 1 ≤ (d + h) ^ 2 + (A - z) ^ 2 → D - h / 2 ≤ d :=
    fun d z hd hzl hzh hs1 hs2 =>
      pair_lb_helper rfl rfl hρ1 hρ2_hi hh0 hh_lt' hρ_sq rfl hD_nn hD_sq hd hzl hzh hs1 hs2
  have hk_lb : D - h / 2 ≤ k :=
    q3_k_lb hh hcap h68 rfl rfl rfl rfl hsame hh0 hU_lb2 hA_lo hC_lo hA_hi hC_hi hAC_rr hD_ub hpair_lb
  have hl_lb : D - h / 2 ≤ l :=
    q3_l_lb hh hcap h68 hsgn rfl rfl rfl rfl hsame hh0 hU_lb2 hA_485 hA_hi hC_hi hAC_rr hD_ub hpair_lb
  have hsum_A2C2 : ρ2 / 2 - τ * h ≤ A ^ 2 + C ^ 2 := by
    have hpar : (A - C) ^ 2 + U ^ 2 = 2 * (A ^ 2 + C ^ 2) := by
      change (A - C) ^ 2 + (A + C) ^ 2 = 2 * (A ^ 2 + C ^ 2); ring
    have hρe : ρ2 = U ^ 2 + h ^ 2 := rfl
    have hτe : τ = 1 / 1000 := rfl
    rw [hτe] at hAC_sq ⊢
    linarith only [hAC_sq, hpar, hρe]
  have hkhl : Real.sqrt ((1 - h ^ 2 / ρ2) * (4 - ρ2)) ≤ k + l + h := by
    have h1 : 2 * D ≤ k + l + h := by linarith only [hk_lb, hl_lb]
    have h2 : 2 * D = Real.sqrt ((1 - h ^ 2 / ρ2) * (4 - ρ2)) := by
      rw [← Real.sqrt_sq (by linarith only [hD_nn] : 0 ≤ 2 * D)]
      congr 1; rw [mul_pow, hD_sq]; ring
    linarith only [h1, h2]
  have hgh : gap x (i - 1) = h := by unfold gap; rw [show i - 1 + 1 = i by omega]
  have hq5_1 := q5_lb hh0 hh_lt'.le
  have hq5_2 := q5_rho_mono hh0 hh_lt'.le hρ1 hρ2_hi
  have hdrop : (5 : ℝ) / 1000 < A ^ 2 + C ^ 2 + (3 / 8 : ℝ) * (k + h + l - 3) := by
    dsimp [τ] at hsum_A2C2; linarith only [hq5_1, hq5_2, hsum_A2C2, hkhl]
  rw [hgh, ← sq_abs (u i), ← sq_abs (u (i - 1))] at hcut
  dsimp [τ] at he
  split_ifs at hcut he <;> linarith only [hcut, hdrop, he]

lemma q3_left_margin {x u : ℤ → ℝ} {e b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b c d)
    (hL : |b| = hVal) (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal))
    (hcap : ∀ k, |u k| ≤ if c = 1 then 614 / 1000 else 68 / 100)
    (he : e ≤ (if c = 1 then sigma else 2 * sigma) + 1 / 1000)
    (i : ℤ) (hsgn : c = 1 ∨ u i * u (i + 1) ≤ 0) :
    ∀ j : ℤ, j < i → rr (u j) - (x i - x j) ≤ rr (u i) - 1 / 1000 :=
  q3_left_margin_core hp.1 hcap he i hsgn (q3_cut_pair_lb hp ht hL hR i)

lemma q3_right_margin_ds_any {x u : ℤ → ℝ} {e b : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b 1 0) (hL : |b| = hVal)
    (hcap : ∀ k, |u k| ≤ 614 / 1000) (he : e ≤ sigma + 1 / 1000)
    (i : ℤ) :
    ∀ j : ℤ, i < j → rr (u j) - (x j - x i) ≤ rr (u i) - 1 / 1000 := by
  let xr : ℤ → ℝ := fun t => -x (-t)
  let ur : ℤ → ℝ := fun t => u (-t)
  have hpr : Price xr ur e := by simpa only [zero_sub] using price_rev hp 0
  have htr : Tail xr ur 1 0 (1 / 2) b := by simpa only [zero_sub] using tail_rev ht 0
  have hcut_r : (if (1 : ℝ) = 1 then sigma else 2 * sigma) ≤
      e - ((ur (-i)) ^ 2 + (ur (-i - 1)) ^ 2 +
        (3 / 8 : ℝ) * (gap xr (-i - 2) + gap xr (-i - 1) + gap xr (-i) - 3)) := by
    simp only [↓reduceIte]
    obtain ⟨eL, _, heL, _, _⟩ := exists_left_right_price hpr (-i - 1)
    obtain ⟨eL', eR', heL', heR', hsum_all'⟩ := exists_left_right_price hpr (-i + 1)
    have hmid_sum : ∑ t ∈ Finset.Ico (-i - 1) (-i + 1), edgeR xr ur t = edgeR xr ur (-i - 1) + edgeR xr ur (-i) := by
      have s1 := sum_Ico_int_succ_top (f := edgeR xr ur) (a := -i - 1) (b := -i) (by omega)
      have s2 := sum_Ico_int_succ_top (f := edgeR xr ur) (a := -i - 1) (b := -i - 1) le_rfl
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at s2
      rw [show -i - 1 + 1 = -i by omega] at s2; linarith
    have heL_rel : eL + edgeR xr ur (-i - 1) + edgeR xr ur (-i) = eL' := by
      have hdiff : Tendsto (fun p : ℕ =>
          (∑ t ∈ Finset.Ico (-(p : ℤ)) (-i - 1), edgeR xr ur t) + (edgeR xr ur (-i - 1) + edgeR xr ur (-i)))
          atTop (nhds (eL + (edgeR xr ur (-i - 1) + edgeR xr ur (-i)))) := heL.add_const _
      have hc : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (-i + 1), edgeR xr ur t)
          atTop (nhds (eL + (edgeR xr ur (-i - 1) + edgeR xr ur (-i)))) := by
        refine hdiff.congr' ?_
        filter_upwards [eventually_ge_atTop ((-i - 1).natAbs + 1)] with p hp_ge
        have := sum_Ico_int_consecutive (f := edgeR xr ur) (by omega : -(p : ℤ) ≤ -i - 1) (by omega : -i - 1 ≤ -i + 1)
        linarith
      linarith [tendsto_nhds_unique hc heL']
    obtain ⟨eLm2, _, heLm2, _, _⟩ := exists_left_right_price hpr (-i - 2)
    have heL_split : eLm2 + edgeR xr ur (-i - 2) = eL := by
      have hd : Tendsto (fun p : ℕ => (∑ t ∈ Finset.Ico (-(p : ℤ)) (-i - 2), edgeR xr ur t) + edgeR xr ur (-i - 2))
          atTop (nhds (eLm2 + edgeR xr ur (-i - 2))) := heLm2.add_const _
      have hc : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (-i - 1), edgeR xr ur t)
          atTop (nhds (eLm2 + edgeR xr ur (-i - 2))) := by
        refine hd.congr' ?_
        filter_upwards [eventually_ge_atTop ((-i - 2).natAbs + 1)] with p hp_ge
        have := sum_Ico_int_succ_top (f := edgeR xr ur) (by omega : -(p : ℤ) ≤ -i - 2)
        rw [show -i - 2 + 1 = -i - 1 by omega] at this; exact this.symm
      exact tendsto_nhds_unique hc heL
    have hleft_nn : 0 ≤ eLm2 + ur (-i - 2) ^ 2 / 2 := by
      have hpL := exists_price_patchRX_eq hpr.1 (-i - 2) (g0 := 1) (by norm_num)
        (fun t ht' => by have := hard_mono hpr.1 ht'.le; nlinarith only [this, sq_nonneg (ur t)])
        (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (ur (-i - 2))])) heLm2
      simp only [sub_self, mul_zero, add_zero] at hpL
      exact price_nonneg_of_tail hpL (tail_patchRX htr (-i - 2) 1) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    let xrr : ℤ → ℝ := fun t => -xr (-t)
    let urr : ℤ → ℝ := fun t => ur (-t)
    have hprr : Price xrr urr e := by simpa only [zero_sub] using price_rev hpr 0
    have htrr : Tail xrr urr (1 / 2) b 1 0 := by simpa only [zero_sub] using tail_rev htr 0
    obtain ⟨eRm1, _, heRm1, _, _⟩ := exists_left_right_price hprr (-(-i + 1))
    have heRm1_eq : eRm1 = eR' := by
      have hsum_eq : ∀ p : ℕ,
          ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(-i + 1)), edgeR xrr urr t =
          ∑ t ∈ Finset.Ico (-i + 1) (p : ℤ), edgeR xr ur t := fun p =>
        Finset.sum_bij (fun t _ => -t - 1)
          (fun t ht' => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht'; omega))
          (fun _ _ _ _ h => by omega)
          (fun s hs => ⟨-s - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by omega⟩)
          (fun t _ => by have := edgeR_rev xr ur 0 t; simpa only [zero_sub] using this)
      simp_rw [hsum_eq] at heRm1; exact tendsto_nhds_unique heRm1 heR'
    have hright_ds : sigma ≤ eR' + ur (-i + 1) ^ 2 / 2 := by
      have hpR := exists_price_patchRX_eq hprr.1 (-(-i + 1)) (g0 := 1) (by norm_num)
        (fun t ht' => by have := hard_mono hprr.1 ht'.le; nlinarith only [this, sq_nonneg (urr t)])
        (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (urr (-(-i + 1)))])) heRm1
      simp only [sub_self, mul_zero, add_zero, heRm1_eq,
        show urr (-(-i + 1)) = ur (-i + 1) by dsimp [urr]; congr 1; omega] at hpR
      have htR := tail_patchRX htrr (-(-i + 1)) 1
      rcases le_or_gt 0 b with hbp | hbn
      · have hbe : b = hVal := by rwa [abs_of_nonneg hbp] at hL
        exact csInf_le ds_bddBelow ⟨_, _, hpR, hbe ▸ htR⟩
      · have hbe : -b = hVal := by rwa [abs_of_neg hbn] at hL
        exact csInf_le ds_bddBelow ⟨_, fun k => -patchRU urr (-(-i + 1)) k, price_neg_u hpR,
          by simpa only [hbe, neg_zero] using tail_neg_u htR⟩
    have h1 : edgeR xr ur (-i - 2) = (3 / 8 : ℝ) * (gap xr (-i - 2) - 1) + (ur (-i - 2) ^ 2 + ur (-i - 1) ^ 2) / 2 := by
      unfold edgeR; rw [show -i - 2 + 1 = -i - 1 by omega]
    have h2 : edgeR xr ur (-i - 1) = (3 / 8 : ℝ) * (gap xr (-i - 1) - 1) + (ur (-i - 1) ^ 2 + ur (-i) ^ 2) / 2 := by
      unfold edgeR; rw [show -i - 1 + 1 = -i by omega]
    have h3 : edgeR xr ur (-i) = (3 / 8 : ℝ) * (gap xr (-i) - 1) + (ur (-i) ^ 2 + ur (-i + 1) ^ 2) / 2 := rfl
    linarith
  intro j hij
  have h := q3_left_margin_core hpr.1 (c := 1) (fun k => by simp only [↓reduceIte]; exact hcap (-k))
    (by simp only [↓reduceIte]; exact he) (-i)
    (Or.inl rfl) hcut_r (-j) (by omega)
  dsimp [xr, ur] at h
  rw [show -(-j) = j by omega, show -(-i) = i by omega] at h
  linarith

lemma q3_right_margin_ds {x u : ℤ → ℝ} {e b : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b 1 0) (hL : |b| = hVal)
    (hcap : ∀ k, |u k| ≤ 614 / 1000) (he : e ≤ sigma + 1 / 1000)
    (i : ℤ) (_hsgn : u (i - 1) * u i ≤ 0) :
    ∀ j : ℤ, i < j → rr (u j) - (x j - x i) ≤ rr (u i) - 1 / 1000 :=
  q3_right_margin_ds_any hp ht hL hcap he i

lemma q3_right_margin {x u : ℤ → ℝ} {e b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u b c (1 / 2) d)
    (hR : |d| = hVal) (hL : (b = 1 ∧ c = 0) ∨ (b = 1 / 2 ∧ |c| = hVal))
    (hcap : ∀ k, |u k| ≤ if b = 1 then 614 / 1000 else 68 / 100)
    (he : e ≤ (if b = 1 then sigma else 2 * sigma) + 1 / 1000)
    (i : ℤ) (hsgn : b = 1 ∨ u (i - 1) * u i ≤ 0) :
    ∀ j : ℤ, i < j → rr (u j) - (x j - x i) ≤ rr (u i) - 1 / 1000 := by
  intro j hij
  let xr : ℤ → ℝ := fun t => -x (-t)
  let ur : ℤ → ℝ := fun t => u (-t)
  have hpr : Price xr ur e := by simpa only [zero_sub] using price_rev hp 0
  have htr : Tail xr ur (1 / 2) d b c := by simpa only [zero_sub] using tail_rev ht 0
  have hsgn' : b = 1 ∨ ur (-i) * ur (-i + 1) ≤ 0 := by
    rcases hsgn with h | h
    · left; exact h
    · right; dsimp [ur]
      rw [show -(-i) = i by omega, show -(-i + 1) = i - 1 by omega, mul_comm]; exact h
  have h := q3_left_margin hpr htr hR hL (fun k => hcap (-k)) he (-i) hsgn' (-j) (by omega)
  dsimp [xr, ur] at h
  rw [show -(-j) = j by omega, show -(-i) = i by omega] at h
  linarith


end GeoHardJunction
