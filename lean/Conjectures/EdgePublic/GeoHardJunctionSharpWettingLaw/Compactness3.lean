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

/-!
  Section 4 (part 3) of V08:
  - `ds_far_good`: beyond distance `R(δ)` from bad edges, all edges are `δ`-good,
  - `ds_subseq_limit`: sequential compactness of near-optimal DS chains,
  - `ds_isLeast : IsLeast ds sigma`,
  - `u15_exit_marker`: `(U15)` uniform `(K, α, ε₀)`,
  - `run_lemma`: near-optimal odd chains contain arbitrarily long small-height runs from `≥ a` to `≤ -a`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Uniform far-field rigidity (`ds_far_good`) -/

lemma ds_far_good {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ (R : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + ε →
        (∀ i : ℤ, (∀ j, isBad (1 / 100) x u j → j + (R : ℤ) < i) → isGoodS δ x u i) ∧
        (∀ i : ℤ, (∀ j, isBad (1 / 100) x u j → i + (R : ℤ) < j) → isGoodD δ x u i ∧ 0 < u i) := by
  obtain ⟨B, ε₁, hε₁, hdiam⟩ := ds_bad_diam_bound
  obtain ⟨cδ, hcδ, hbadδ⟩ := bad_edge_pos δ hδ0
  set η : ℝ := min δ (min (1 / 1000) (cδ / 16))
  have hη0 : 0 < η := lt_min hδ0 (lt_min (by norm_num) (by linarith))
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ cδ / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cη, hcη, hbadη⟩ := bad_edge_pos η hη0
  set R : ℕ := B + 5 * (Nat.floor ((sigma + 1) / cη) + 2) + 12
  set ε : ℝ := min ε₁ (min (cδ / 4) (1 / 1000))
  have hε0 : 0 < ε := lt_min hε₁ (lt_min (by linarith) (by norm_num))
  refine ⟨R, ε, hε0, fun x u e hp ht hcap he => ?_⟩
  have he₁ : e ≤ sigma + ε₁ := he.trans (by linarith [min_le_left ε₁ (min (cδ / 4) (1 / 1000))])
  have he1 : e ≤ sigma + 1 := he.trans (by linarith [(min_le_right ε₁ _).trans (min_le_right (cδ / 4) (1 / 1000))])
  have hεc : e ≤ sigma + cδ / 4 := he.trans (by linarith [(min_le_right ε₁ _).trans (min_le_left (cδ / 4) (1 / 1000))])
  obtain ⟨_, _, hRS, hLD⟩ := hdiam x u e hp ht hcap he₁
  have hcharge_win : ∀ (z v : ℤ → ℝ) (r : ℤ),
      (∀ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k = chargeC x u k) →
      cδ ≤ chargeC x u (r - 1) + chargeC x u r + chargeC x u (r + 1) →
      cδ ≤ ∑ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k := fun z v r heq hlb => by
    have hseq : ∑ k ∈ Finset.Ico (r - 1) (r + 2), chargeC z v k =
        chargeC x u (r - 1) + chargeC x u r + chargeC x u (r + 1) := by
      have e1 : Finset.Ico (r - 1) (r + 2) = {r - 1, r, r + 1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [e1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
          heq (r - 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
          heq r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          heq (r + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]; ring
    linarith
  have hη10 : (1 / 100 : ℝ) < 1 / 10 := by norm_num
  have hcap_h : ∀ k, max (|u k|) hVal ≤ Real.sqrt (3 / 8) := fun k =>
    max_le (hcap k) (by rw [Real.le_sqrt hVal_pos.le (by norm_num)]; nlinarith [hVal_sq])
  constructor
  · intro i hi
    by_contra hnb
    have hSi := hRS i (fun j hj => by have := hi j hj; dsimp [R] at this; omega)
    have hbad_i : isBad δ x u i := ⟨hnb, fun hDi => by
      have h1 : |u i| < 1 / 100 := hSi.2.1
      have h2 := (abs_lt.mp hDi.2.1).1
      linarith [hVal_ge]⟩
    have hstep : (i - (R - B : ℤ) + 4) + (5 * (Nat.floor (e / cη) + 2) : ℤ) ≤ i - 4 := by
      have hf : Nat.floor (e / cη) ≤ Nat.floor ((sigma + 1) / cη) :=
        Nat.floor_mono (div_le_div_of_nonneg_right he1 hcη.le)
      dsimp [R]; omega
    obtain ⟨m, hm1, hm2, hg1, hg2, _⟩ := exists_clean_cut_of_long hη0 hcη hbadη hp ht hcap hstep
    obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price hp m
    have hSm1 : isGoodS η x u (m - 1) := by
      rcases good_implies_not_bad_iff.mp hg1 with h | h
      · exact h
      · exfalso; exact (not_switch_good hη10 (m - 1)).2.1
          ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.1.trans (by linarith), h.2.2.2⟩,
           by simpa only [show m - 1 + 1 = m by omega] using hRS m (fun j hj => by have := hi j hj; dsimp [R] at this hm1; omega)⟩
    have hSm : isGoodS η x u m := by
      rcases good_implies_not_bad_iff.mp hg2 with h | h
      · exact h
      · exfalso; exact (not_switch_good hη10 m).2.1
          ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.1.trans (by linarith), h.2.2.2⟩,
           hRS (m + 1) (fun j hj => by have := hi j hj; dsimp [R] at this hm1; omega)⟩
    obtain ⟨zL, vL, eL', hpL, hleL, htL, _, _, _⟩ :=
      patchR_pureS_price_tail hp.1 m hη0 (by linarith) (by linarith [(abs_lt.mp hSm1.1).1]) hSm.2.1.le heL ht.1
    obtain ⟨zR, vR, eR', hpR, hleR, htR, _, hvRcap, hccR⟩ :=
      patchL_pureS_price_tail hp.1 m hη0 (by linarith) (by linarith [(abs_lt.mp hSm.1).1]) hSm.2.1.le heR ht.2
    have hsigL : sigma ≤ eL' := csInf_le ds_bddBelow ⟨zL, vL, hpL, htL⟩
    obtain ⟨b1, b2, b3, b4⟩ := isBad_iff_bad_edge_pos hδ0 hbad_i
    have hcR : cδ ≤ eR' := (hcharge_win zR vR i (fun k hk => hccR k (by rw [Finset.mem_Ico] at hk; omega))
      (hbadδ x u hp.1 hcap i b1 b2 b3 b4)).trans
      (sum_chargeC_le_price hpR (fun k => (hvRcap k).trans (hcap k)) htR (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    linarith
  · intro i hi
    have ⟨hDi, hpos⟩ := hLD i (fun j hj => by have := hi j hj; dsimp [R] at this; omega)
    refine ⟨?_, hpos⟩
    by_contra hnb
    have hbad_i : isBad δ x u i := ⟨fun hSi => by
      have h1 : |u i| < δ := hSi.2.1
      have h2 := (abs_lt.mp hDi.2.1).1
      linarith [hVal_ge], hnb⟩
    have hstep : (i + 4) + (5 * (Nat.floor (e / cη) + 2) : ℤ) ≤ i + (R - B : ℤ) - 4 := by
      have hf : Nat.floor (e / cη) ≤ Nat.floor ((sigma + 1) / cη) :=
        Nat.floor_mono (div_le_div_of_nonneg_right he1 hcη.le)
      dsimp [R]; omega
    obtain ⟨m, hm1, hm2, hg1, hg2, _⟩ := exists_clean_cut_of_long hη0 hcη hbadη hp ht hcap hstep
    obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price hp m
    have hDm1 : isGoodD η x u (m - 1) := by
      rcases good_implies_not_bad_iff.mp hg1 with h | h
      · exfalso; exact (not_switch_good hη10 (m - 1)).1
          ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.trans (by linarith)⟩,
           by simpa only [show m - 1 + 1 = m by omega] using (hLD m (fun j hj => by have := hi j hj; dsimp [R] at this hm2; omega)).1⟩
      · exact h
    have hDm : isGoodD η x u m := by
      rcases good_implies_not_bad_iff.mp hg2 with h | h
      · exfalso; exact (not_switch_good hη10 m).1
          ⟨⟨h.1.trans (by linarith), h.2.1.trans (by linarith), h.2.2.trans (by linarith)⟩,
           (hLD (m + 1) (fun j hj => by have := hi j hj; dsimp [R] at this hm2; omega)).1⟩
      · exact h
    have hum_pos : 0 < u m := (hLD m (fun j hj => by have := hi j hj; dsimp [R] at this hm2; omega)).2
    have hum_r : |u m - hVal| ≤ η := by simpa [abs_of_pos hum_pos] using hDm.2.1.le
    obtain ⟨zL, vL, eL', hpL, hleL, htL, _, hvLcap, hccL⟩ :=
      patchR_pureD_price_tail hp.1 m hη0 (by linarith) (abs_of_pos hVal_pos)
        (by linarith [(abs_lt.mp hDm1.1).1]) hum_r heL ht.1
    obtain ⟨eR', hpR, hleR, htR, _, _, _⟩ :=
      patchL_pureD_price_tail hp.1 m hη0 (by linarith) (by linarith [(abs_lt.mp hDm.1).1]) hum_r heR ht.2
    have hsigR : sigma ≤ eR' := csInf_le ds_bddBelow ⟨_, _, hpR, htR⟩
    obtain ⟨b1, b2, b3, b4⟩ := isBad_iff_bad_edge_pos hδ0 hbad_i
    have hcL : cδ ≤ eL' := (hcharge_win zL vL i (fun k hk => hccL k (by rw [Finset.mem_Ico] at hk; omega))
      (hbadδ x u hp.1 hcap i b1 b2 b3 b4)).trans
      (sum_chargeC_le_price hpL (fun k => (hvLcap k).trans (hcap_h k)) htL
        (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩))
    linarith

private lemma ds_D_pos_er {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar) :
    ∀ j : ℤ, isGoodD (1 / 200) xstar ustar j → 0 < ustar j → 1 / 2 ≤ gap xstar j →
      (1 / 10 : ℝ) * (gap xstar j - 1 / 2) +
        (1 / 4) * ((ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2) ≤ edgeR xstar ustar j ∧
      (1 / 10 : ℝ) * ((gap xstar j - 1 / 2) ^ 2 + (ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2) ≤ edgeR xstar ustar j := by
  intro j hj hpu hgj
  set d := gap xstar j - 1 / 2
  set s0 := ustar j - hVal
  set s1 := ustar (j + 1) - hVal
  have hpu1 : 0 < ustar (j + 1) := by nlinarith only [hj.2.2.2, hpu]
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 200 := by dsimp [d]; linarith [(abs_lt.mp hj.1).2]
  have hs0 : |s0| ≤ 1 / 200 := by
    have := hj.2.1; rw [abs_of_pos hpu] at this; exact this.le
  have hs1 : |s1| ≤ 1 / 200 := by
    have := hj.2.2.1; rw [abs_of_pos hpu1] at this; exact this.le
  have her_eq : edgeR xstar ustar j = (3 / 8) * d + hVal * (s0 + s1) + (s0 ^ 2 + s1 ^ 2) / 2 := by
    unfold edgeR; dsimp [d, s0, s1]; nlinarith only [hVal_sq]
  have hadj : 0 ≤ d + d ^ 2 + 4 * hVal * (s0 + s1) + (s0 + s1) ^ 2 := by
    have ha := hard_adj hhard_star j
    dsimp [d, s0, s1]; nlinarith only [ha, hVal_sq]
  have hw_le : |s0 + s1| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
  have h1 : (1 / 10 : ℝ) * d + (1 / 4) * (s0 ^ 2 + s1 ^ 2) ≤ edgeR xstar ustar j := by
    rw [her_eq]
    by_cases hw : 0 ≤ s0 + s1
    · nlinarith only [hd0, hw, hVal_pos, sq_nonneg s0, sq_nonneg s1]
    · push Not at hw
      have hA : -(s0 + s1) * (4 * hVal - 1 / 100) ≤ d * (1 + 1 / 200) := by
        have hsq : (s0 + s1) ^ 2 ≤ -(s0 + s1) * (1 / 100) := by
          nlinarith only [hw, hw_le, abs_of_neg hw]
        have hdd : d ^ 2 ≤ d * (1 / 200) := by nlinarith only [hd0, hd1]
        linarith only [hadj, hsq, hdd]
      have hrem : 0 ≤ (11 / 40 : ℝ) * d + hVal * (s0 + s1) := by
        have hcoef : (1 + 1 / 200 : ℝ) * hVal ≤ (11 / 40) * (4 * hVal - 1 / 100) := by
          linarith only [hVal_ge, hVal_le]
        have h1' := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 11 / 40)
        have h2' := mul_le_mul_of_nonneg_right hcoef (by linarith only [hw] : 0 ≤ -(s0 + s1))
        linarith only [h1', h2']
      linarith only [hrem, sq_nonneg s0, sq_nonneg s1]
  have h2 : (1 / 10 : ℝ) * (d ^ 2 + s0 ^ 2 + s1 ^ 2) ≤ edgeR xstar ustar j := by
    have hd2 : d ^ 2 ≤ d := by nlinarith only [hd0, hd1]
    linarith only [h1, hd2, sq_nonneg s0, sq_nonneg s1]
  exact ⟨h1, h2⟩

private lemma ds_D_two_sided_local {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar) :
    ∀ j : ℤ,
      isGoodD (1 / 200) xstar ustar j → isGoodD (1 / 200) xstar ustar (j + 1) →
      0 < ustar j → gap xstar j < 1 / 2 → 1 / 2 ≤ gap xstar (j + 1) →
      (1 / 100 : ℝ) * ((ustar j - ustar (j + 1)) ^ 2 + (ustar (j + 1) - ustar (j + 2)) ^ 2) +
        (30 / 100) * |(1 / 2 - gap xstar j) + (gap xstar (j + 1) - 1 / 2) -
          (rr (gap xstar j) + rr (gap xstar (j + 1))) / (1 + (gap xstar (j + 1) - 1 / 2) - (1 / 2 - gap xstar j)) *
            (ustar j - ustar (j + 2))| ≤
      4 * edgeR xstar ustar (j + 1) +
        (23 / 10) * (gap xstar (j + 1) - 1 / 2) * (ustar (j + 1) - ustar (j + 2)) -
        2 * share (ustar j) (ustar (j + 1)) * (-4 * edgeR xstar ustar j) := by
  intro j hj hj1 hpj hgj hgj1
  have hpj1 : 0 < ustar (j + 1) := by nlinarith only [hj.2.2.2, hpj]
  have hpj2 : 0 < ustar (j + 2) := by
    have := hj1.2.2.2; rw [show j + 1 + 1 = j + 2 by omega] at this; nlinarith only [this, hpj1]
  have hg0_lo : 819 / 2048 ≤ gap xstar j := by linarith [(abs_lt.mp hj.1).1]
  have hh1_hi : gap xstar (j + 1) ≤ 1229 / 2048 := by linarith [(abs_lt.mp hj1.1).2]
  have hs_bd : |ustar j - ustar (j + 1)| ≤ 204 / 2048 := by
    have hj_a := hj.2.1; rw [abs_of_pos hpj] at hj_a
    have hj_b := hj.2.2.1; rw [abs_of_pos hpj1] at hj_b
    have := abs_sub (ustar j - hVal) (ustar (j + 1) - hVal)
    rw [show ustar j - hVal - (ustar (j + 1) - hVal) = ustar j - ustar (j + 1) by ring] at this
    linarith
  have ht_bd : |ustar (j + 1) - ustar (j + 2)| ≤ 204 / 2048 := by
    have hj1_a := hj1.2.1; rw [abs_of_pos hpj1] at hj1_a
    have hj1_b := hj1.2.2.1; rw [show j + 1 + 1 = j + 2 by omega, abs_of_pos hpj2] at hj1_b
    have := abs_sub (ustar (j + 1) - hVal) (ustar (j + 2) - hVal)
    rw [show ustar (j + 1) - hVal - (ustar (j + 2) - hVal) = ustar (j + 1) - ustar (j + 2) by ring] at this
    linarith
  have hsep1 := hard_adj hhard_star j
  have hsep2 : rr (gap xstar (j + 1)) ≤ ustar (j + 1) + ustar (j + 2) := by
    have ha := hard_adj hhard_star (j + 1); rw [show j + 1 + 1 = j + 2 by omega] at ha
    have h1 := rr_sq (show |gap xstar (j + 1)| ≤ 1 by rw [abs_of_nonneg (by linarith)]; linarith)
    nlinarith only [ha, h1, rr_nonneg (gap xstar (j + 1)), hpj1, hpj2]
  have hskip : rr (ustar j - ustar (j + 2)) ≤ gap xstar j + gap xstar (j + 1) := by
    have ha := hard_skip hhard_star j
    rw [rr, ← Real.sqrt_sq (add_nonneg (hhard_star.1 j) (hhard_star.1 (j + 1)))]
    exact Real.sqrt_le_sqrt (by linarith)
  set u := 1 / 2 - gap xstar j
  set v := gap xstar (j + 1) - 1 / 2
  set s := ustar j - ustar (j + 1)
  set t := ustar (j + 1) - ustar (j + 2)
  set e := ustar j - ustar (j + 2)
  set X := rr (gap xstar j)
  set Y := rr (gap xstar (j + 1))
  set k := (X + Y) / (1 + v - u)
  set m := u + v
  set p := v - u
  set η1 := m - k * e
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 101 / 1000 := by dsimp [u]; linarith [(abs_lt.mp hj.1).1]
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 101 / 1000 := by dsimp [v]; linarith [(abs_lt.mp hj1.1).2]
  have hs_le : |s| ≤ 1 / 10 := hs_bd.trans (by norm_num)
  have ht_le : |t| ≤ 1 / 10 := ht_bd.trans (by norm_num)
  have he_eq : e = s + t := by dsimp [e, s, t]; ring
  have he_le : |e| ≤ 1 / 5 := by rw [he_eq]; linarith [abs_add_le s t]
  have he_sq_le : e ^ 2 ≤ 1 / 25 := by nlinarith only [he_le, sq_abs e, abs_nonneg e]
  have hX2 : X ^ 2 = 1 - gap xstar j ^ 2 := rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hY2 : Y ^ 2 = 1 - gap xstar (j + 1) ^ 2 := rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hX_lo : 866 / 1000 ≤ X := by nlinarith only [rr_nonneg (gap xstar j), hX2, hg0_lo, hgj]
  have hX_hi : X ≤ 917 / 1000 := by nlinarith only [rr_nonneg (gap xstar j), hX2, hg0_lo, hgj]
  have hY_lo : 799 / 1000 ≤ Y := by nlinarith only [rr_nonneg (gap xstar (j + 1)), hY2, hgj1, hh1_hi]
  have hY_hi : Y ≤ 867 / 1000 := by nlinarith only [rr_nonneg (gap xstar (j + 1)), hY2, hgj1, hh1_hi]
  have hrre_lo : 979 / 1000 ≤ rr e := by
    have hre2 : rr e ^ 2 = 1 - e ^ 2 := rr_sq (he_le.trans (by norm_num))
    nlinarith only [rr_nonneg e, hre2, he_sq_le]
  have hvu : -(506 / 1000) * e ^ 2 ≤ v - u := by
    have h1 : rr e - 1 ≤ v - u := by dsimp [u, v]; linarith
    have h2 : (1 - rr e) * (1 + rr e) = e ^ 2 := by nlinarith only [rr_sq (he_le.trans (by norm_num))]
    nlinarith only [h1, h2, hrre_lo, sq_nonneg e]
  have hvu_lo : -(2024 / 100000) ≤ v - u := by nlinarith only [hvu, he_sq_le]
  have hvu_hi : v - u ≤ 101 / 1000 := by linarith
  have hab_ge_X : X ≤ ustar j + ustar (j + 1) := by nlinarith only [rr_nonneg (gap xstar j), hX2, hsep1, hpj, hpj1]
  have hfac_lo : 66 / 100 ≤ 1 - 17 / 5 * s := by linarith [(abs_le.mp hs_le).2]
  have hbc_ge : 0 ≤ (ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2 := by nlinarith only [rr_nonneg (gap xstar (j + 1)), hsep2]
  have hab_ge : 0 ≤ (ustar j + ustar (j + 1)) ^ 2 - X ^ 2 := by nlinarith only [rr_nonneg (gap xstar j), hab_ge_X]
  have h1vu_lo : 97976 / 100000 ≤ 1 + v - u := by linarith only [hvu_lo]
  have hk_lo : 151 / 100 ≤ k := by dsimp [k]; rw [le_div_iff₀ (by linarith only [h1vu_lo])]; linarith only [hX_lo, hY_lo, hvu_hi]
  have hk_hi : k ≤ 178 / 100 := by
    dsimp [k]; rw [div_le_iff₀ (by linarith only [h1vu_lo])]
    have hX_lin : X ≤ 86603 / 100000 + 5774 / 10000 * u := by
      have hsq : X ^ 2 ≤ (86603 / 100000 + 5774 / 10000 * u) ^ 2 := by
        have hd : (86603 / 100000 + 5774 / 10000 * u) ^ 2 - (1 - gap xstar j ^ 2) =
            (86603 / 100000) ^ 2 - 3 / 4 + (2 * (86603 / 100000) * (5774 / 10000) - 1) * u +
            ((5774 / 10000) ^ 2 + 1) * u ^ 2 := by dsimp [u]; ring
        rw [hX2]; linarith only [hd, hu0, sq_nonneg u]
      nlinarith only [rr_nonneg (gap xstar j), hsq, hu0]
    have hY_lin : Y ≤ 86603 / 100000 - 5773 / 10000 * v := by
      have hsq : Y ^ 2 ≤ (86603 / 100000 - 5773 / 10000 * v) ^ 2 := by
        have hd : (86603 / 100000 - 5773 / 10000 * v) ^ 2 - (1 - gap xstar (j + 1) ^ 2) =
            (86603 / 100000) ^ 2 - 3 / 4 + (1 - 2 * (86603 / 100000) * (5773 / 10000)) * v +
            ((5773 / 10000) ^ 2 + 1) * v ^ 2 := by dsimp [v]; ring
        rw [hY2]; linarith only [hd, hv0, sq_nonneg v]
      nlinarith only [rr_nonneg (gap xstar (j + 1)), hsq, hv1]
    linarith only [hX_lin, hY_lin, hu0, hu1, hv0, hvu_lo]
  set w := X - Y - e
  have hXY_diff : X - Y = m * (1 + v - u) / (X + Y) := by
    have hne : X + Y ≠ 0 := by linarith only [hX_lo, hY_lo]
    field_simp [hne]
    have hd : X ^ 2 - Y ^ 2 = m * (1 + v - u) := by rw [hX2, hY2]; dsimp [m, u, v]; ring
    linarith only [hd]
  have hη1_eq : η1 = k * w := by
    dsimp [η1, w, k, m]; rw [hXY_diff]
    have hne1 : X + Y ≠ 0 := by linarith only [hX_lo, hY_lo]
    have hne2 : 1 + v - u ≠ 0 := by linarith only [h1vu_lo]
    field_simp [hne1, hne2]; ring
  have hsep_eta : (if 0 ≤ η1 then (89 / 100) * η1 else (64 / 100) * (-η1)) ≤
      ((ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2) + (1 - 17 / 5 * s) * ((ustar j + ustar (j + 1)) ^ 2 - X ^ 2) := by
    have hrel : ustar (j + 1) + ustar (j + 2) - Y = (ustar j + ustar (j + 1) - X) + w := by dsimp [w, e]; ring
    split_ifs with hη
    · have hw : 0 ≤ w := by nlinarith only [hη, hη1_eq, hk_lo]
      have hw2 : 2 * Y * w ≤ (ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2 := by
        nlinarith only [hrel, hw, hab_ge_X, hsep2, rr_nonneg (gap xstar (j + 1))]
      have hη_le : (89 / 100) * η1 ≤ 2 * Y * w := by rw [hη1_eq]; nlinarith only [hw, hk_hi, hY_lo]
      nlinarith only [hw2, hη_le, hfac_lo, hab_ge]
    · push Not at hη
      have hw : w < 0 := by nlinarith only [hη, hη1_eq, hk_lo]
      have hw2 : 2 * X * (-w) ≤ (ustar j + ustar (j + 1)) ^ 2 - X ^ 2 := by
        nlinarith only [hrel, hw, hab_ge_X, hsep2, rr_nonneg (gap xstar j), rr_nonneg (gap xstar (j + 1))]
      have hη_le : (64 / 100) * (-η1) ≤ (1 - 17 / 5 * s) * (2 * X * (-w)) := by
        rw [hη1_eq]
        have hc1 : (64 / 100 : ℝ) * k ≤ (1 - 17 / 5 * s) * (2 * X) := by
          have h1 : (64 / 100 : ℝ) * k ≤ 64 / 100 * (178 / 100) := by linarith only [hk_hi]
          have h2 := mul_le_mul hfac_lo (by linarith only [hX_lo] : 2 * (866 / 1000 : ℝ) ≤ 2 * X)
            (by norm_num) (by linarith only [hfac_lo])
          linarith only [h1, h2]
        linarith only [mul_le_mul_of_nonneg_right hc1 (by linarith only [hw] : 0 ≤ -w)]
      nlinarith only [hw2, hη_le, hfac_lo, hbc_ge]
  have hη_lb := small_box_eta_lb (add_nonneg hu0 hv0) (by linarith only [hu1, hv1])
    (abs_le.mp hs_le).1 (abs_le.mp hs_le).2 (abs_le.mp ht_le).1 (abs_le.mp ht_le).2 hk_lo hk_hi
    (by dsimp [η1, m])
  have hp_lo : 249 / 1000 ≤ 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s := by
    dsimp [p]; linarith only [hu0, hv1, (abs_le.mp hs_le).2, (abs_le.mp ht_le).1]
  have hp_hi : 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s ≤ 711 / 1000 := by
    linarith only [hvu_lo, (abs_le.mp hs_le).1, (abs_le.mp ht_le).2]
  have hcore := small_box_core hu0 hu1 hv0 hv1 (abs_le.mp hs_le).1 (abs_le.mp hs_le).2
    he_eq he_le hk_lo hk_hi rfl rfl rfl hvu hp_lo hp_hi
  have hR4_eq : 4 * edgeR xstar ustar (j + 1) =
      v * (1 / 2 - v) + t ^ 2 + ((ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2) := by
    unfold edgeR; rw [show j + 1 + 1 = j + 2 by omega, hY2]; dsimp [v, t]; ring
  have hD4_eq : -4 * edgeR xstar ustar j =
      u * (1 / 2 + u) - s ^ 2 - ((ustar j + ustar (j + 1)) ^ 2 - X ^ 2) := by
    unfold edgeR; rw [hX2]; dsimp [u, s]; ring
  have hmain_id :
      4 * edgeR xstar ustar (j + 1) + (23 / 10) * v * t - 2 * share (ustar j) (ustar (j + 1)) * (-4 * edgeR xstar ustar j) =
      (s ^ 2 + t ^ 2 - (1 / 2) * k ^ 2 * e ^ 2 + k * e * ((85 / 100) * s + (115 / 100) * t)) +
      (p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s)) +
      ((17 / 5) * s * (u ^ 2 - s ^ 2)) +
      (-(1 / 2) * η1 ^ 2 + η1 * (-k * e + (85 / 100) * s + (115 / 100) * t)) +
      (((ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2) + (1 - 17 / 5 * s) * ((ustar j + ustar (j + 1)) ^ 2 - X ^ 2)) := by
    rw [hR4_eq, hD4_eq]; unfold share
    have hu_eq : u = (m - p) / 2 := by dsimp [m, p]; ring
    have hv_eq : v = (m + p) / 2 := by dsimp [m, p]; ring
    have hm_eq : m = k * e + η1 := by dsimp [η1]; ring
    rw [show 2 * (1 / 2 - 17 / 10 * (ustar j - ustar (j + 1))) = 1 - 17 / 5 * s by dsimp [s]; ring]
    change v * (1 / 2 - v) + t ^ 2 + ((ustar (j + 1) + ustar (j + 2)) ^ 2 - Y ^ 2) + (23 / 10) * v * t -
      (1 - 17 / 5 * s) * (u * (1 / 2 + u) - s ^ 2 - ((ustar j + ustar (j + 1)) ^ 2 - X ^ 2)) = _
    rw [show v = (m + p) / 2 from hv_eq, show u = (m - p) / 2 from hu_eq, hm_eq]; ring
  rw [hmain_id]
  have hη_lb' : (48 / 100) * |η1| ≤
      (-(1 / 2) * η1 ^ 2 + η1 * (-k * e + (85 / 100) * s + (115 / 100) * t)) +
      (if 0 ≤ η1 then (89 / 100) * η1 else (64 / 100) * (-η1)) := by
    dsimp only [η1, m]; simpa only [he_eq] using hη_lb
  linarith only [hsep_eta, hη_lb', hcore]

private lemma ds_D_short_pair {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar) : ∀ j : ℤ,
    isGoodD (1 / 200) xstar ustar j → isGoodD (1 / 200) xstar ustar (j + 1) →
    0 < ustar j → gap xstar j < 1 / 2 → gap xstar (j + 1) < 1 / 2 →
    (1 / 2 - gap xstar j) ≤ (51 / 100) * (ustar j - ustar (j + 2)) ^ 2 ∧
    (1 / 2 - gap xstar (j + 1)) ≤ (51 / 100) * (ustar j - ustar (j + 2)) ^ 2 ∧
    (edgeR xstar ustar j ≤ 0 →
      0 ≤ (ustar j - hVal) + (ustar (j + 1) - hVal) ∧
      (ustar j - hVal) + (ustar (j + 1) - hVal) ≤ (1 / 2 - gap xstar j)) ∧
    (0 ≤ (ustar (j + 1) - hVal) + (ustar (j + 2) - hVal)) ∧
    (nuR xstar ustar j ≤ (1 / 1000) * |ustar j - ustar (j + 2)|) ∧
    ((ustar j - hVal) + (ustar (j + 1) - hVal) + ((ustar (j + 1) - hVal) + (ustar (j + 2) - hVal)) ≥ 0) := by
  intro j hj hj1 hpj hgj hgj1
  have hpj1 : 0 < ustar (j + 1) := by nlinarith only [hj.2.2.2, hpj]
  have hpj2 : 0 < ustar (j + 2) := by
    have := hj1.2.2.2; rw [show j + 1 + 1 = j + 2 by omega] at this; nlinarith only [this, hpj1]
  set u := 1 / 2 - gap xstar j
  set v := 1 / 2 - gap xstar (j + 1)
  set s0 := ustar j - hVal
  set s1 := ustar (j + 1) - hVal
  set s2 := ustar (j + 2) - hVal
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hu1 : u ≤ 1 / 200 := by dsimp [u]; linarith [(abs_lt.mp hj.1).1]
  have hv1 : v ≤ 1 / 200 := by dsimp [v]; linarith [(abs_lt.mp hj1.1).1]
  have hs0 : |s0| ≤ 1 / 200 := by
    dsimp [s0]; have h := hj.2.1; rw [abs_of_pos hpj] at h; exact h.le
  have hs1 : |s1| ≤ 1 / 200 := by
    dsimp [s1]; have h := hj.2.2.1; rw [abs_of_pos hpj1] at h; exact h.le
  have hs2 : |s2| ≤ 1 / 200 := by
    dsimp [s2]; have h := hj1.2.2.1; rw [show j + 1 + 1 = j + 2 by omega, abs_of_pos hpj2] at h; exact h.le
  have he_le : |ustar j - ustar (j + 2)| ≤ 1 / 100 := by
    have : ustar j - ustar (j + 2) = s0 - s2 := by dsimp [s0, s2]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hsk : u + v ≤ (51 / 100) * (ustar j - ustar (j + 2)) ^ 2 := by
    have ha := hard_skip hhard_star j
    have h1 : 1 - (u + v) = gap xstar j + gap xstar (j + 1) := by dsimp [u, v]; ring
    have h2 : (u + v) ^ 2 ≤ (u + v) * (1 / 100) := by nlinarith only [hu0, hv0, hu1, hv1]
    nlinarith only [ha, h1, h2]
  have hadj0 : 0 ≤ s0 + s1 := by
    have ha := hard_adj hhard_star j
    have : 0 ≤ -u + u ^ 2 + 4 * hVal * (s0 + s1) + (s0 + s1) ^ 2 := by dsimp [u, s0, s1]; nlinarith only [ha, hVal_sq]
    by_contra hlt; push Not at hlt
    have hw : |s0 + s1| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
    nlinarith only [this, hlt, hw, abs_of_neg hlt, hu0, hu1, hVal_ge]
  have hadj1 : 0 ≤ s1 + s2 := by
    have ha := hard_adj hhard_star (j + 1); rw [show j + 1 + 1 = j + 2 by omega] at ha
    have : 0 ≤ -v + v ^ 2 + 4 * hVal * (s1 + s2) + (s1 + s2) ^ 2 := by dsimp [v, s1, s2]; nlinarith only [ha, hVal_sq]
    by_contra hlt; push Not at hlt
    have hw : |s1 + s2| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
    nlinarith only [this, hlt, hw, abs_of_neg hlt, hv0, hv1, hVal_ge]
  have hnu : nuR xstar ustar j ≤ (1 / 1000) * |ustar j - ustar (j + 2)| := by
    unfold nuR deficit share
    have hsh : 1 / 2 - 17 / 10 * (|ustar j| - |ustar (j + 1)|) ≤ 52 / 100 := by
      rw [abs_of_pos hpj, abs_of_pos hpj1]
      have := (abs_le.mp hs0).1; have := (abs_le.mp hs1).2; linarith
    have hdef : max (-edgeR xstar ustar j) 0 ≤ (3 / 8) * u := by
      refine max_le ?_ (by linarith)
      unfold edgeR; dsimp [u, s0, s1] at hadj0 ⊢
      nlinarith only [hVal_sq, hadj0, hVal_pos, sq_nonneg s0, sq_nonneg s1]
    have hdef_nn : 0 ≤ max (-edgeR xstar ustar j) 0 := le_max_right _ _
    have hu_le : u ≤ (51 / 100) * |ustar j - ustar (j + 2)| * (1 / 100) := by
      nlinarith only [hsk, hv0, he_le, sq_abs (ustar j - ustar (j + 2)), abs_nonneg (ustar j - ustar (j + 2))]
    calc (1 / 2 - 17 / 10 * (|ustar j| - |ustar (j + 1)|)) * max (-edgeR xstar ustar j) 0
        ≤ (52 / 100) * ((3 / 8) * u) := mul_le_mul hsh hdef hdef_nn (by norm_num)
      _ ≤ (1 / 1000) * |ustar j - ustar (j + 2)| := by linarith only [hu_le, abs_nonneg (ustar j - ustar (j + 2))]
  refine ⟨by linarith, by linarith, fun hneg => ⟨hadj0, ?_⟩, hadj1, hnu, by linarith⟩
  have her_eq : edgeR xstar ustar j = -(3 / 8) * u + hVal * (s0 + s1) + (s0 ^ 2 + s1 ^ 2) / 2 := by
    unfold edgeR; dsimp [u, s0, s1]; nlinarith only [hVal_sq]
  nlinarith only [her_eq, hneg, hadj0, hVal_ge, sq_nonneg s0, sq_nonneg s1]

private lemma ds_D_one_sided_pay {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar)
    (hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8)) : ∀ j : ℤ,
    isGoodD (1 / 200) xstar ustar j → 0 < ustar j →
    isGoodD (1 / 200) xstar ustar (j + 1) → 0 < ustar (j + 1) →
    isGoodD (1 / 200) xstar ustar (j + 2) → 0 < ustar (j + 2) →
    edgeR xstar ustar j ≤ 0 → gap xstar j < 1 / 2 → 1 / 2 ≤ gap xstar (j + 1) →
    (gap xstar j - 1 / 2) ^ 2 + (gap xstar (j + 1) - 1 / 2) ^ 2 +
      (ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2 ≤ 200000 * chargeC xstar ustar (j + 1) ∧
    (ustar (j + 2) - hVal) ^ 2 ≤ 500000 * chargeC xstar ustar (j + 1) ∧
    (¬(edgeR xstar ustar (j + 2) ≤ 0 ∧ gap xstar (j + 2) < 1 / 2) →
      (1 / 40) * (gap xstar (j + 1) - 1 / 2) ≤ chargeC xstar ustar (j + 1)) := by
  intro j hj hpj hj1 hpj1 hj2 hpj2 hneg hgj hgj1
  have hdef0 : ∀ i : ℤ, 0 < edgeR xstar ustar i → deficit xstar ustar i = 0 := fun i hi => by
    unfold deficit; exact max_eq_right (by linarith)
  have hQL := ds_D_two_sided_local hhard_star j hj hj1 hpj hgj hgj1
  set u := 1 / 2 - gap xstar j
  set v := gap xstar (j + 1) - 1 / 2
  set s := ustar j - ustar (j + 1)
  set t := ustar (j + 1) - ustar (j + 2)
  set s0 := ustar j - hVal
  set s1 := ustar (j + 1) - hVal
  set kc := (rr (gap xstar j) + rr (gap xstar (j + 1))) / (1 + v - u)
  set η1 := u + v - kc * (ustar j - ustar (j + 2))
  set QL := (1 / 100 : ℝ) * (s ^ 2 + t ^ 2) + (30 / 100) * |η1|
  have hQL_nn : 0 ≤ QL := by dsimp [QL]; positivity
  have hQL_ineq : QL / 8 ≤ (1 / 2) * edgeR xstar ustar (j + 1) +
      (23 / 80) * (gap xstar (j + 1) - 1 / 2) * (ustar (j + 1) - ustar (j + 2)) - nuR xstar ustar j := by
    have h8 : 8 * nuR xstar ustar j = 2 * share (ustar j) (ustar (j + 1)) * (-4 * edgeR xstar ustar j) := by
      unfold nuR deficit; rw [abs_of_pos hpj, abs_of_pos hpj1, max_eq_left (by linarith)]; ring
    have hv_eq : v = gap xstar (j + 1) - 1 / 2 := rfl
    have ht_eq : t = ustar (j + 1) - ustar (j + 2) := rfl
    rw [hv_eq, ht_eq] at hQL
    linarith only [hQL, h8]
  have hpos_j1 : 0 < edgeR xstar ustar (j + 1) := (neighbor_claim_lt hhard_star hcap_star j hneg hgj).1
  have hcharge_pair : QL / 8 ≤ chargeC xstar ustar (j + 1) ∧
      (¬(edgeR xstar ustar (j + 2) ≤ 0 ∧ gap xstar (j + 2) < 1 / 2) →
        (1 / 40) * (gap xstar (j + 1) - 1 / 2) ≤ chargeC xstar ustar (j + 1)) := by
    have hcc_eq : chargeC xstar ustar (j + 1) = edgeR xstar ustar (j + 1) - nuR xstar ustar j - nuL xstar ustar (j + 2) := by
      unfold chargeC
      rw [hdef0 (j + 1) hpos_j1, add_zero, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]
    rw [hcc_eq]
    by_cases hrt : edgeR xstar ustar (j + 2) ≤ 0 ∧ gap xstar (j + 2) < 1 / 2
    · refine ⟨?_, fun hno => (hno hrt).elim⟩
      have h1 := (neighbor_claim_rt hhard_star hcap_star (j + 2) hrt.1 hrt.2).2.1
        (by simpa [show j + 2 - 2 = j by omega] using And.intro hneg hgj)
      rw [show j + 2 - 1 = j + 1 by omega, abs_of_pos hpj2, abs_of_pos hpj1] at h1
      linarith only [hQL_ineq, h1]
    · have hnuL0 : nuL xstar ustar (j + 2) = 0 := by
        unfold nuL deficit
        have hge : 0 ≤ edgeR xstar ustar (j + 2) := by
          by_contra hlt; push Not at hlt
          have hg2 : gap xstar (j + 2) < 1 / 2 := by
            by_contra hge2; push Not at hge2
            have := edgeR_nonneg_of_gap_ge_half hge2 (fun _ => hard_adj hhard_star (j + 2))
            unfold edgeR at hlt; linarith
          exact hrt ⟨hlt.le, hg2⟩
        rw [max_eq_right (by linarith), mul_zero]
      rw [hnuL0, sub_zero]
      have hs1_b : |ustar (j + 1) - hVal| ≤ 1 / 200 := by
        have h := hj1.2.1; rw [abs_of_pos hpj1] at h; exact h.le
      have hs2_b : |ustar (j + 2) - hVal| ≤ 1 / 200 := by
        have h := hj2.2.1; rw [abs_of_pos hpj2] at h; exact h.le
      have ht_bd : ustar (j + 1) - ustar (j + 2) ≤ 1 / 100 := by
        have := (abs_sub (ustar (j + 1) - hVal) (ustar (j + 2) - hVal)).trans
          (show |ustar (j + 1) - hVal| + |ustar (j + 2) - hVal| ≤ 1 / 100 by linarith)
        rw [show ustar (j + 1) - hVal - (ustar (j + 2) - hVal) = ustar (j + 1) - ustar (j + 2) by ring] at this
        exact (abs_le.mp this).2
      have her := (ds_D_pos_er hhard_star (j + 1) hj1 hpj1 hgj1).1
      rw [show j + 1 + 1 = j + 2 by omega] at her
      have hmul : (gap xstar (j + 1) - 1 / 2) * (ustar (j + 1) - ustar (j + 2)) ≤
          (gap xstar (j + 1) - 1 / 2) * (1 / 100) :=
        mul_le_mul_of_nonneg_left ht_bd (by linarith)
      have hrem : (23 / 80 : ℝ) * (gap xstar (j + 1) - 1 / 2) * (ustar (j + 1) - ustar (j + 2)) +
          (1 / 40) * (gap xstar (j + 1) - 1 / 2) ≤ (1 / 2) * edgeR xstar ustar (j + 1) := by
        nlinarith only [her, hmul, hgj1, sq_nonneg (ustar (j + 1) - hVal), sq_nonneg (ustar (j + 2) - hVal)]
      exact ⟨by linarith only [hQL_ineq, hrem, hgj1], fun _ => by linarith only [hQL_ineq, hrem, hQL_nn]⟩
  have hcharge_lb : QL / 8 ≤ chargeC xstar ustar (j + 1) := hcharge_pair.1
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 / 200 := by dsimp [u]; linarith [(abs_lt.mp hj.1).1]
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 / 200 := by dsimp [v]; linarith [(abs_lt.mp hj1.1).2]
  have hs0_bd : |s0| ≤ 1 / 200 := by dsimp [s0]; have h := hj.2.1; rw [abs_of_pos hpj] at h; exact h.le
  have hs1_bd : |s1| ≤ 1 / 200 := by dsimp [s1]; have h := hj1.2.1; rw [abs_of_pos hpj1] at h; exact h.le
  have hs2_bd : |ustar (j + 2) - hVal| ≤ 1 / 200 := by
    have h := hj2.2.1; rw [abs_of_pos hpj2] at h; exact h.le
  have hkc_le : |kc| ≤ 2 := by
    have hg0_pos : 0 ≤ gap xstar j := by linarith [(abs_lt.mp hj.1).1]
    have hg0_le : gap xstar j ≤ 1 := by linarith
    have hg1_pos : 0 ≤ gap xstar (j + 1) := by linarith
    have hg1_le : gap xstar (j + 1) ≤ 1 := by linarith [(abs_lt.mp hj1.1).2]
    have hX2 : rr (gap xstar j) ^ 2 = 1 - gap xstar j ^ 2 := rr_sq (by rw [abs_of_nonneg hg0_pos]; exact hg0_le)
    have hY2 : rr (gap xstar (j + 1)) ^ 2 = 1 - gap xstar (j + 1) ^ 2 := rr_sq (by rw [abs_of_nonneg hg1_pos]; exact hg1_le)
    rw [abs_of_nonneg (div_nonneg (add_nonneg (rr_nonneg _) (rr_nonneg _)) (by linarith)), div_le_iff₀ (by linarith)]
    have hX_ub : rr (gap xstar j) ≤ 9 / 10 := by
      have hg0_lb : 49 / 100 ≤ gap xstar j := by dsimp [u] at hu1; linarith
      nlinarith only [hX2, rr_nonneg (gap xstar j), hg0_lb]
    have hY_ub : rr (gap xstar (j + 1)) ≤ 9 / 10 := by
      nlinarith only [hY2, rr_nonneg (gap xstar (j + 1)), hgj1]
    linarith only [hX_ub, hY_ub, hu1, hv0]
  have hst_bd : |s + t| ≤ 1 / 50 := by
    have : s + t = s0 - (ustar (j + 2) - hVal) := by dsimp [s, t, s0]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hη_le : |η1| ≤ 1 / 100 + 2 * (1 / 50) := by
    have : η1 = (u + v) - kc * (s + t) := by dsimp [η1, s, t]; ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (add_nonneg hu0 hv0)]; linarith)
      (by rw [abs_mul]; exact mul_le_mul hkc_le hst_bd (abs_nonneg _) (by norm_num)))
  have huv_sq : u ^ 2 + v ^ 2 ≤ |η1| + 16 * (s ^ 2 + t ^ 2) := by
    have huv : u + v ≤ |η1| + 2 * |s + t| := by
      have h1 : u + v = η1 + kc * (s + t) := by dsimp [η1, s, t]; ring
      have h2 : |kc * (s + t)| ≤ 2 * |s + t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkc_le (abs_nonneg _)
      linarith [le_abs_self η1, le_abs_self (kc * (s + t))]
    have h1 : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith only [hu0, hv0]
    have h2 : (u + v) ^ 2 ≤ 2 * |η1| ^ 2 + 8 * (s + t) ^ 2 := by
      nlinarith only [huv, hu0, hv0, sq_nonneg (|η1| - 2 * |s + t|), sq_abs η1, sq_abs (s + t), abs_nonneg η1, abs_nonneg (s + t)]
    have hη2 : 2 * |η1| ^ 2 ≤ |η1| := by nlinarith only [hη_le, abs_nonneg η1]
    nlinarith only [h1, h2, hη2, sq_nonneg (s - t)]
  have hss_lb : 0 ≤ s0 + s1 ∧ s0 + s1 ≤ u := by
    have her_eq : edgeR xstar ustar j = -(3 / 8) * u + hVal * (s0 + s1) + (s0 ^ 2 + s1 ^ 2) / 2 := by
      unfold edgeR; dsimp [u, s0, s1]; nlinarith only [hVal_sq]
    have hadj : 0 ≤ -u + u ^ 2 + 4 * hVal * (s0 + s1) + (s0 + s1) ^ 2 := by
      have ha := hard_adj hhard_star j; dsimp [u, s0, s1]; nlinarith only [ha, hVal_sq]
    have hlow : 0 ≤ s0 + s1 := by
      by_contra hlt; push Not at hlt
      have h1 : |s0 + s1| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
      nlinarith only [hadj, hlt, h1, abs_of_neg hlt, hu0, hu1, hVal_ge]
    exact ⟨hlow, by nlinarith only [her_eq, hneg, hlow, hVal_ge, sq_nonneg s0, sq_nonneg s1]⟩
  have hs01_sq : s0 ^ 2 + s1 ^ 2 ≤ u ^ 2 + s ^ 2 := by
    have hid : s0 ^ 2 + s1 ^ 2 = ((s0 + s1) ^ 2 + s ^ 2) / 2 := by dsimp [s, s0, s1]; ring
    have hsq : (s0 + s1) ^ 2 ≤ u ^ 2 := by nlinarith only [hss_lb.1, hss_lb.2]
    linarith only [hid, hsq, sq_nonneg s, sq_nonneg u]
  have hbd_QL : u ^ 2 + v ^ 2 + s0 ^ 2 + s1 ^ 2 ≤ 20000 * QL := by
    dsimp [QL]; nlinarith only [huv_sq, hs01_sq, sq_nonneg s, sq_nonneg t, abs_nonneg η1]
  have hfin : u ^ 2 + v ^ 2 + s0 ^ 2 + s1 ^ 2 ≤ 200000 * chargeC xstar ustar (j + 1) := by
    linarith only [hbd_QL, hcharge_lb, hQL_nn]
  have hfin' : (gap xstar j - 1 / 2) ^ 2 + (gap xstar (j + 1) - 1 / 2) ^ 2 +
      (ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2 ≤ 200000 * chargeC xstar ustar (j + 1) := by
    have hu_sq : (gap xstar j - 1 / 2) ^ 2 = u ^ 2 := by dsimp [u]; ring
    rw [hu_sq]; exact hfin
  have hs2_sq : (ustar (j + 2) - hVal) ^ 2 ≤ 500000 * chargeC xstar ustar (j + 1) := by
    have h1 : (ustar (j + 2) - hVal) ^ 2 ≤ 2 * s1 ^ 2 + 2 * t ^ 2 := by
      have : ustar (j + 2) - hVal = s1 - t := by dsimp [s1, t]; ring
      rw [this]; nlinarith only [sq_nonneg (s1 + t)]
    have ht_sq : t ^ 2 ≤ 800 * chargeC xstar ustar (j + 1) := by
      have : t ^ 2 ≤ 100 * QL := by dsimp [QL]; nlinarith only [sq_nonneg s, abs_nonneg η1]
      linarith only [this, hcharge_lb]
    nlinarith only [h1, hfin', ht_sq, sq_nonneg (gap xstar j - 1 / 2),
      sq_nonneg (gap xstar (j + 1) - 1 / 2), sq_nonneg (ustar j - hVal),
      show 0 ≤ chargeC xstar ustar (j + 1) from hcharge_lb.trans' (by linarith only [hQL_nn])]
  exact ⟨hfin', hs2_sq, hcharge_pair.2⟩

private lemma ds_D_rev_pay {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar)
    (hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8)) (m : ℤ)
    (hgm1 : isGoodD (1 / 200) xstar ustar (m - 1)) (_hpm1 : 0 < ustar (m - 1))
    (hgm : isGoodD (1 / 200) xstar ustar m) (hpm : 0 < ustar m)
    (hgm2 : isGoodD (1 / 200) xstar ustar (m + 1)) (hpm2 : 0 < ustar (m + 1))
    (hpm3 : 0 < ustar (m + 2))
    (hneg_r : edgeR xstar ustar (m + 1) ≤ 0) (hglt : gap xstar (m + 1) < 1 / 2)
    (hgge : 1 / 2 ≤ gap xstar m) :
    (gap xstar (m + 1) - 1 / 2) ^ 2 + (gap xstar m - 1 / 2) ^ 2 +
      (ustar (m + 2) - hVal) ^ 2 + (ustar (m + 1) - hVal) ^ 2 ≤ 200000 * chargeC xstar ustar m ∧
    (ustar m - hVal) ^ 2 ≤ 500000 * chargeC xstar ustar m ∧
    (¬(edgeR xstar ustar (m - 1) ≤ 0 ∧ gap xstar (m - 1) < 1 / 2) →
      (1 / 40) * (gap xstar m - 1 / 2) ≤ chargeC xstar ustar m) := by
  let xr : ℤ → ℝ := fun i => -xstar (0 - i)
  let ur : ℤ → ℝ := fun i => ustar (0 - i)
  have hhr : Hard xr ur := hard_rev hhard_star 0
  have hcr : ∀ i : ℤ, |ur i| ≤ Real.sqrt (3 / 8) := fun i => hcap_star (0 - i)
  have hgap_r : ∀ i : ℤ, gap xr i = gap xstar (-i - 1) := fun i => by
    unfold gap; dsimp [xr]; rw [show 0 - (i + 1) = -i - 1 by omega, show 0 - i = -i - 1 + 1 by omega]; ring
  have hER_r : ∀ i : ℤ, edgeR xr ur i = edgeR xstar ustar (-i - 1) := fun i => by
    unfold edgeR; rw [hgap_r]; dsimp [ur]
    rw [show 0 - i = -i - 1 + 1 by omega, show 0 - (i + 1) = -i - 1 by omega]; ring
  have hdef_r : ∀ i : ℤ, deficit xr ur i = deficit xstar ustar (-i - 1) := fun i => by
    unfold deficit; rw [hER_r]
  have hnuR_r : ∀ i : ℤ, nuR xr ur i = nuL xstar ustar (-i - 1) := fun i => by
    unfold nuR nuL; rw [hdef_r]; dsimp [ur]
    rw [show 0 - i = -i - 1 + 1 by omega, show 0 - (i + 1) = -i - 1 by omega]
  have hnuL_r : ∀ i : ℤ, nuL xr ur i = nuR xstar ustar (-i - 1) := fun i => by
    unfold nuL nuR; rw [hdef_r]; dsimp [ur]
    rw [show 0 - (i + 1) = -i - 1 by omega, show 0 - i = -i - 1 + 1 by omega]
  have hcc_r : ∀ i : ℤ, chargeC xr ur i = chargeC xstar ustar (-i - 1) := fun i => by
    unfold chargeC; rw [hER_r, hdef_r, hnuR_r, hnuL_r]
    rw [show -(i - 1) - 1 = -i - 1 + 1 by omega, show -(i + 1) - 1 = -i - 1 - 1 by omega]; ring
  have hgd_r : ∀ i : ℤ, isGoodD (1 / 200) xstar ustar (-i - 1) → isGoodD (1 / 200) xr ur i := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hi
    refine ⟨by rwa [hgap_r], ?_, ?_, ?_⟩
    · dsimp [ur]; rw [show 0 - i = -i - 1 + 1 by omega]; exact h3
    · dsimp [ur]; rw [show 0 - (i + 1) = -i - 1 by omega]; exact h2
    · dsimp [ur]; rw [show 0 - i = -i - 1 + 1 by omega, show 0 - (i + 1) = -i - 1 by omega]; linarith
  set jr : ℤ := -m - 2
  have hcall := ds_D_one_sided_pay hhr hcr jr
    (hgd_r jr (by rwa [show -jr - 1 = m + 1 by omega]))
    (by dsimp [ur]; rwa [show 0 - jr = m + 2 by omega])
    (hgd_r (jr + 1) (by rwa [show -(jr + 1) - 1 = m by omega]))
    (by dsimp [ur]; rwa [show 0 - (jr + 1) = m + 1 by omega])
    (hgd_r (jr + 2) (by rwa [show -(jr + 2) - 1 = m - 1 by omega]))
    (by dsimp [ur]; rwa [show 0 - (jr + 2) = m by omega])
    (by rw [hER_r, show -jr - 1 = m + 1 by omega]; exact hneg_r)
    (by rw [hgap_r, show -jr - 1 = m + 1 by omega]; exact hglt)
    (by rw [hgap_r, show -(jr + 1) - 1 = m by omega]; exact hgge)
  rw [hgap_r, hgap_r, hcc_r, hER_r, hgap_r] at hcall
  dsimp [ur] at hcall
  rw [show -jr - 1 = m + 1 by omega, show -(jr + 1) - 1 = m by omega,
      show -(jr + 2) - 1 = m - 1 by omega, show 0 - jr = m + 2 by omega,
      show 0 - (jr + 1) = m + 1 by omega, show 0 - (jr + 2) = m by omega] at hcall
  exact hcall

private lemma ds_D_short_pay {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar)
    (hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8)) (j : ℤ)
    (hwin_j : ∀ r : ℤ, j ≤ r → r ≤ j + 3 → isGoodD (1 / 200) xstar ustar r ∧ 0 < ustar r)
    (hneg : edgeR xstar ustar j ≤ 0) (hgj : gap xstar j < 1 / 2) :
    (gap xstar j - 1 / 2) ^ 2 + (gap xstar (j + 1) - 1 / 2) ^ 2 +
      (ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2 ≤
    200000 * chargeC xstar ustar (j + 1) := by
  have hnn : ∀ i, 0 ≤ chargeC xstar ustar i := chargeC_nonneg hhard_star hcap_star
  have hdef0 : ∀ i : ℤ, 0 < edgeR xstar ustar i → deficit xstar ustar i = 0 := fun i hi => by
    unfold deficit; exact max_eq_right (by linarith)
  have hgu : ∀ r : ℤ, isGoodD (1 / 200) xstar ustar r → 0 < ustar r → |ustar r - hVal| ≤ 1 / 200 :=
    fun r hr hpr => by have h := hr.2.1; rw [abs_of_pos hpr] at h; exact h.le
  have hj := hwin_j j (by omega) (by omega)
  have hj1 := hwin_j (j + 1) (by omega) (by omega)
  have hj2 := hwin_j (j + 2) (by omega) (by omega)
  by_cases hgj1 : 1 / 2 ≤ gap xstar (j + 1)
  · exact (ds_D_one_sided_pay hhard_star hcap_star j hj.1 hj.2 hj1.1 hj1.2 hj2.1 hj2.2 hneg hgj hgj1).1
  · push Not at hgj1
    obtain ⟨hu_sk, hv_sk, hss_j, hss_j1, hnuR_j, _⟩ := ds_D_short_pair hhard_star j hj.1 hj1.1 hj.2 hgj hgj1
    have hpos_j1 : 0 < edgeR xstar ustar (j + 1) := (neighbor_claim_lt hhard_star hcap_star j hneg hgj).1
    set u := 1 / 2 - gap xstar j
    set v := 1 / 2 - gap xstar (j + 1)
    set s0 := ustar j - hVal
    set s1 := ustar (j + 1) - hVal
    set s2 := ustar (j + 2) - hVal
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hs0_b : |s0| ≤ 1 / 200 := hgu j hj.1 hj.2
    have hs1_b : |s1| ≤ 1 / 200 := hgu (j + 1) hj1.1 hj1.2
    have hs2_b : |s2| ≤ 1 / 200 := hgu (j + 2) hj2.1 hj2.2
    have he_bd : |ustar j - ustar (j + 2)| ≤ 1 / 100 := by
      rw [show ustar j - ustar (j + 2) = s0 - s2 by dsimp [s0, s2]; ring]
      exact (abs_sub _ _).trans (by linarith)
    have hs01 := hss_j hneg
    have hu_bd : u ≤ (51 / 10000) * |ustar j - ustar (j + 2)| := by
      nlinarith only [hu_sk, he_bd, sq_abs (ustar j - ustar (j + 2)), abs_nonneg (ustar j - ustar (j + 2))]
    have hv_bd : v ≤ (51 / 10000) * |ustar j - ustar (j + 2)| := by
      nlinarith only [hv_sk, he_bd, sq_abs (ustar j - ustar (j + 2)), abs_nonneg (ustar j - ustar (j + 2))]
    have hrel1 : |ustar j - ustar (j + 2)| ≤ (s1 + s2) + (51 / 10000) * |ustar j - ustar (j + 2)| := by
      have hd : ustar j - ustar (j + 2) = (s0 + s1) - (s1 + s2) := by dsimp [s0, s1, s2]; ring
      exact abs_le.mpr ⟨by linarith only [hd, hs01.1, hu_bd, abs_nonneg (ustar j - ustar (j + 2))],
        by linarith only [hd, hs01.2, hss_j1, hu_bd]⟩
    have hsum_lb1 : (99 / 100) * |ustar j - ustar (j + 2)| ≤ s1 + s2 := by
      linarith only [hrel1, abs_nonneg (ustar j - ustar (j + 2))]
    have hnuL_bd : nuL xstar ustar (j + 2) ≤ (1 / 20) * (s1 + s2) := by
      by_cases hrt : edgeR xstar ustar (j + 2) ≤ 0 ∧ gap xstar (j + 2) < 1 / 2
      · have hj3 := hwin_j (j + 3) (by omega) (by omega)
        have hs3_b : |ustar (j + 3) - hVal| ≤ 1 / 200 := hgu (j + 3) hj3.1 hj3.2
        have hs12 : 0 ≤ s2 + (ustar (j + 3) - hVal) ∧ s2 + (ustar (j + 3) - hVal) ≤ 1 / 2 - gap xstar (j + 2) := by
          have ha := hard_adj hhard_star (j + 2); rw [show j + 2 + 1 = j + 3 by omega] at ha
          have h2u : 1 / 2 - gap xstar (j + 2) ≤ 1 / 200 := by linarith [(abs_lt.mp hj2.1.1).1]
          have hlow : 0 ≤ s2 + (ustar (j + 3) - hVal) := by
            by_contra hlt; push Not at hlt
            have h1 : |s2 + (ustar (j + 3) - hVal)| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
            nlinarith only [ha, hVal_sq, hlt, h1, abs_of_neg hlt, h2u, hrt.2, hVal_ge]
          have her2 : edgeR xstar ustar (j + 2) = -(3 / 8) * (1 / 2 - gap xstar (j + 2)) +
              hVal * (s2 + (ustar (j + 3) - hVal)) + (s2 ^ 2 + (ustar (j + 3) - hVal) ^ 2) / 2 := by
            unfold edgeR; rw [show j + 2 + 1 = j + 3 by omega]; dsimp [s2]; nlinarith only [hVal_sq]
          exact ⟨hlow, by nlinarith only [her2, hrt.1, hlow, hVal_ge, sq_nonneg s2, sq_nonneg (ustar (j + 3) - hVal)]⟩
        have hskip2 : (1 / 2 - gap xstar (j + 2)) ≤ (51 / 100) * (ustar (j + 1) - ustar (j + 3)) ^ 2 := by
          have ha := hard_skip hhard_star (j + 1); rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega] at ha
          have hsum2 : (1 / 2 - gap xstar (j + 1)) + (1 / 2 - gap xstar (j + 2)) ≤ 1 / 100 := by
            linarith [(abs_lt.mp hj1.1.1).1, (abs_lt.mp hj2.1.1).1]
          nlinarith only [ha, hsum2, hgj1, hrt.2]
        have he2 : |ustar (j + 1) - ustar (j + 3)| ≤ 1 / 100 := by
          rw [show ustar (j + 1) - ustar (j + 3) = s1 - (ustar (j + 3) - hVal) by dsimp [s1]; ring]
          exact (abs_sub _ _).trans (by linarith)
        have hv2 : (1 / 2 - gap xstar (j + 2)) ≤ (51 / 10000) * |ustar (j + 1) - ustar (j + 3)| := by
          nlinarith only [hskip2, he2, sq_abs (ustar (j + 1) - ustar (j + 3)), abs_nonneg (ustar (j + 1) - ustar (j + 3))]
        have hrel2 : (99 / 100) * |ustar (j + 1) - ustar (j + 3)| ≤ s1 + s2 := by
          have hd : ustar (j + 1) - ustar (j + 3) = (s1 + s2) - (s2 + (ustar (j + 3) - hVal)) := by dsimp [s1, s2]; ring
          have habs : |ustar (j + 1) - ustar (j + 3)| ≤ (s1 + s2) + (51 / 10000) * |ustar (j + 1) - ustar (j + 3)| :=
            abs_le.mpr ⟨by linarith only [hd, hs12.2, hv2, hss_j1],
              by linarith only [hd, hs12.1, hv2, abs_nonneg (ustar (j + 1) - ustar (j + 3))]⟩
          linarith only [habs, abs_nonneg (ustar (j + 1) - ustar (j + 3))]
        have hdef2 : deficit xstar ustar (j + 2) ≤ (3 / 8) * (1 / 2 - gap xstar (j + 2)) := by
          unfold deficit; refine max_le ?_ (by linarith [hrt.2])
          unfold edgeR; rw [show j + 2 + 1 = j + 3 by omega]
          nlinarith only [hVal_sq, hs12.1, hVal_pos, sq_nonneg s2, sq_nonneg (ustar (j + 3) - hVal)]
        have hsh2 : share |ustar (j + 2 + 1)| |ustar (j + 2)| ≤ 52 / 100 := by
          unfold share; rw [show j + 2 + 1 = j + 3 by omega, abs_of_pos hj3.2, abs_of_pos hj2.2]
          have := (abs_le.mp hs3_b).1; have := (abs_le.mp hs2_b).2; linarith
        unfold nuL
        calc share |ustar (j + 2 + 1)| |ustar (j + 2)| * deficit xstar ustar (j + 2)
            ≤ (52 / 100) * ((3 / 8) * (1 / 2 - gap xstar (j + 2))) := mul_le_mul hsh2 hdef2 (le_max_right _ _) (by norm_num)
          _ ≤ (1 / 1000) * |ustar (j + 1) - ustar (j + 3)| := by
              nlinarith only [hv2, abs_nonneg (ustar (j + 1) - ustar (j + 3))]
          _ ≤ (1 / 20) * (s1 + s2) := by linarith only [hrel2, abs_nonneg (ustar (j + 1) - ustar (j + 3))]
      · unfold nuL deficit
        have hge : 0 ≤ edgeR xstar ustar (j + 2) := by
          by_contra hlt; push Not at hlt
          have hg2 : gap xstar (j + 2) < 1 / 2 := by
            by_contra hge2; push Not at hge2
            have := edgeR_nonneg_of_gap_ge_half hge2 (fun _ => hard_adj hhard_star (j + 2))
            unfold edgeR at hlt; linarith
          exact hrt ⟨hlt.le, hg2⟩
        rw [max_eq_right (by linarith), mul_zero]; linarith only [hss_j1]
    have hcc_lb : (1 / 5 : ℝ) * (s1 + s2) + (1 / 2) * (s1 ^ 2 + s2 ^ 2) ≤ chargeC xstar ustar (j + 1) := by
      unfold chargeC; rw [hdef0 (j + 1) hpos_j1, add_zero, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]
      have her1 : edgeR xstar ustar (j + 1) = -(3 / 8) * v + hVal * (s1 + s2) + (s1 ^ 2 + s2 ^ 2) / 2 := by
        unfold edgeR; rw [show j + 1 + 1 = j + 2 by omega]; dsimp [v, s1, s2]; nlinarith only [hVal_sq]
      nlinarith only [her1, hv_bd, hnuR_j, hnuL_bd, hsum_lb1, hss_j1, hVal_ge, abs_nonneg (ustar j - ustar (j + 2))]
    have hbd_all : u ^ 2 + v ^ 2 + s0 ^ 2 + s1 ^ 2 ≤ 10 * ((1 / 5) * (s1 + s2) + (1 / 2) * (s1 ^ 2 + s2 ^ 2)) := by
      have hs0_eq : s0 = (s0 + s1) - s1 := by ring
      have hs0_sq : s0 ^ 2 ≤ 2 * u ^ 2 + 2 * s1 ^ 2 := by
        nlinarith only [hs0_eq, hs01.1, hs01.2, sq_nonneg ((s0 + s1) + s1)]
      have hu2 : u ^ 2 ≤ (1 / 100) * (s1 + s2) := by
        have : u ≤ 1 / 200 := by dsimp [u]; linarith [(abs_lt.mp hj.1.1).1]
        nlinarith only [this, hu0, hu_bd, hsum_lb1, abs_nonneg (ustar j - ustar (j + 2))]
      have hv2 : v ^ 2 ≤ (1 / 100) * (s1 + s2) := by
        have : v ≤ 1 / 200 := by dsimp [v]; linarith [(abs_lt.mp hj1.1.1).1]
        nlinarith only [this, hv0, hv_bd, hsum_lb1, abs_nonneg (ustar j - ustar (j + 2))]
      nlinarith only [hs0_sq, hu2, hv2, hss_j1, sq_nonneg s1, sq_nonneg s2]
    have hu_sq : (gap xstar j - 1 / 2) ^ 2 = u ^ 2 := by dsimp [u]; ring
    have hv_sq : (gap xstar (j + 1) - 1 / 2) ^ 2 = v ^ 2 := by dsimp [v]; ring
    rw [hu_sq, hv_sq]
    linarith only [hbd_all, hcc_lb, hnn (j + 1)]

private lemma ds_D_dev_short_both_pos {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar)
    (hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8)) (k : ℤ)
    (hk_w : isGoodD (1 / 200) xstar ustar k ∧ 0 < ustar k)
    (hk1_w : isGoodD (1 / 200) xstar ustar (k + 1) ∧ 0 < ustar (k + 1))
    (hk2_w : isGoodD (1 / 200) xstar ustar (k + 2) ∧ 0 < ustar (k + 2))
    (hk3_w : isGoodD (1 / 200) xstar ustar (k + 3) ∧ 0 < ustar (k + 3))
    (hneg_k : 0 < edgeR xstar ustar k) (hgk : gap xstar k < 1 / 2)
    (hgk1 : gap xstar (k + 1) < 1 / 2) (hneg1 : 0 < edgeR xstar ustar (k + 1))
    (hnuR0 : nuR xstar ustar (k - 1) = 0) :
    (1 / 2 - gap xstar k) ^ 2 + (ustar k - hVal) ^ 2 ≤
      1000000 * (chargeC xstar ustar (k - 1) + chargeC xstar ustar k +
        chargeC xstar ustar (k + 1) + chargeC xstar ustar (k + 2)) := by
  have hnn : ∀ j, 0 ≤ chargeC xstar ustar j := chargeC_nonneg hhard_star hcap_star
  have hdef0 : ∀ j : ℤ, 0 < edgeR xstar ustar j → deficit xstar ustar j = 0 := fun j hj => by
    unfold deficit; exact max_eq_right (by linarith)
  have hgu : ∀ r : ℤ, isGoodD (1 / 200) xstar ustar r → 0 < ustar r → |ustar r - hVal| ≤ 1 / 200 :=
    fun r hr hpr => by have h := hr.2.1; rw [abs_of_pos hpr] at h; exact h.le
  set u := 1 / 2 - gap xstar k
  set s0 := ustar k - hVal
  set s1 := ustar (k + 1) - hVal
  set s2 := ustar (k + 2) - hVal
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 1 / 200 := by dsimp [u]; linarith [(abs_lt.mp hk_w.1.1).1]
  have hs0_bd : |s0| ≤ 1 / 200 := hgu k hk_w.1 hk_w.2
  have hs1_bd : |s1| ≤ 1 / 200 := hgu (k + 1) hk1_w.1 hk1_w.2
  have hs2_bd : |s2| ≤ 1 / 200 := hgu (k + 2) hk2_w.1 hk2_w.2
  have hlow0 : 0 ≤ s0 + s1 := by
    have ha := hard_adj hhard_star k
    have hadj : 0 ≤ -u + u ^ 2 + 4 * hVal * (s0 + s1) + (s0 + s1) ^ 2 := by
      dsimp [u, s0, s1]; nlinarith only [ha, hVal_sq]
    by_contra hlt; push Not at hlt
    have hw : |s0 + s1| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
    have hsq1 : (s0 + s1) ^ 2 ≤ (1 / 100) * (-(s0 + s1)) := by
      rw [abs_of_neg hlt] at hw; nlinarith only [hw, hlt]
    nlinarith only [hadj, hlt, hsq1, hu0, hu_le, hVal_ge]
  obtain ⟨hu_sk, _, _, hss_j1, _, _⟩ := ds_D_short_pair hhard_star k hk_w.1 hk1_w.1 hk_w.2 hgk hgk1
  have hdiff_sq : (ustar k - ustar (k + 2)) ^ 2 ≤ 2 * s0 ^ 2 + 2 * s2 ^ 2 := by
    nlinarith only [show ustar k - ustar (k + 2) = s0 - s2 by dsimp [s0, s2]; ring, sq_nonneg (s0 + s2)]
  have hnuL1_0 : nuL xstar ustar (k + 1) = 0 := by unfold nuL; rw [hdef0 (k + 1) hneg1, mul_zero]
  have hnuRk_0 : nuR xstar ustar k = 0 := by unfold nuR; rw [hdef0 k hneg_k, mul_zero]
  have hcc0 : edgeR xstar ustar k ≤ chargeC xstar ustar k := by
    unfold chargeC; rw [hdef0 k hneg_k, add_zero, hnuR0, hnuL1_0]; linarith
  have hnuL2 : nuL xstar ustar (k + 2) ≤ (1 / 20) * (s1 + s2) := by
    by_cases hrt : edgeR xstar ustar (k + 2) ≤ 0 ∧ gap xstar (k + 2) < 1 / 2
    · have hs3 : |ustar (k + 3) - hVal| ≤ 1 / 200 := hgu (k + 3) hk3_w.1 hk3_w.2
      have hs23 : 0 ≤ s2 + (ustar (k + 3) - hVal) ∧ s2 + (ustar (k + 3) - hVal) ≤ 1 / 2 - gap xstar (k + 2) := by
        have ha := hard_adj hhard_star (k + 2); rw [show k + 2 + 1 = k + 3 by omega] at ha
        have h2u : 1 / 2 - gap xstar (k + 2) ≤ 1 / 200 := by linarith [(abs_lt.mp hk2_w.1.1).1]
        have hlow : 0 ≤ s2 + (ustar (k + 3) - hVal) := by
          by_contra hlt; push Not at hlt
          have h1 : |s2 + (ustar (k + 3) - hVal)| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
          nlinarith only [ha, hVal_sq, hlt, h1, abs_of_neg hlt, h2u, hrt.2, hVal_ge]
        have her2 : edgeR xstar ustar (k + 2) = -(3 / 8) * (1 / 2 - gap xstar (k + 2)) +
            hVal * (s2 + (ustar (k + 3) - hVal)) + (s2 ^ 2 + (ustar (k + 3) - hVal) ^ 2) / 2 := by
          unfold edgeR; rw [show k + 2 + 1 = k + 3 by omega]; dsimp [s2]; nlinarith only [hVal_sq]
        exact ⟨hlow, by nlinarith only [her2, hrt.1, hlow, hVal_ge, sq_nonneg s2, sq_nonneg (ustar (k + 3) - hVal)]⟩
      have hsk2 : (1 / 2 - gap xstar (k + 2)) ≤ (51 / 100) * (ustar (k + 1) - ustar (k + 3)) ^ 2 := by
        have ha := hard_skip hhard_star (k + 1); rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at ha
        have hsum2 : (1 / 2 - gap xstar (k + 1)) + (1 / 2 - gap xstar (k + 2)) ≤ 1 / 100 := by
          linarith [(abs_lt.mp hk1_w.1.1).1, (abs_lt.mp hk2_w.1.1).1]
        nlinarith only [ha, hsum2, hgk1, hrt.2]
      have he2 : |ustar (k + 1) - ustar (k + 3)| ≤ 1 / 100 := by
        rw [show ustar (k + 1) - ustar (k + 3) = s1 - (ustar (k + 3) - hVal) by dsimp [s1]; ring]
        exact (abs_sub _ _).trans (by linarith)
      have hv2 : (1 / 2 - gap xstar (k + 2)) ≤ (51 / 10000) * |ustar (k + 1) - ustar (k + 3)| := by
        nlinarith only [hsk2, he2, sq_abs (ustar (k + 1) - ustar (k + 3)), abs_nonneg (ustar (k + 1) - ustar (k + 3))]
      have hrel2 : (99 / 100) * |ustar (k + 1) - ustar (k + 3)| ≤ s1 + s2 := by
        have hd : ustar (k + 1) - ustar (k + 3) = (s1 + s2) - (s2 + (ustar (k + 3) - hVal)) := by dsimp [s1, s2]; ring
        have habs : |ustar (k + 1) - ustar (k + 3)| ≤ (s1 + s2) + (51 / 10000) * |ustar (k + 1) - ustar (k + 3)| :=
          abs_le.mpr ⟨by linarith only [hd, hs23.2, hv2, hss_j1],
            by linarith only [hd, hs23.1, hv2, abs_nonneg (ustar (k + 1) - ustar (k + 3))]⟩
        linarith only [habs, abs_nonneg (ustar (k + 1) - ustar (k + 3))]
      unfold nuL deficit share
      rw [show k + 2 + 1 = k + 3 by omega, abs_of_pos hk3_w.2, abs_of_pos hk2_w.2]
      have hsh : 1 / 2 - 17 / 10 * (ustar (k + 3) - ustar (k + 2)) ≤ 52 / 100 := by
        have := (abs_le.mp hs3).1; have := (abs_le.mp hs2_bd).2; linarith
      have hdef : max (-edgeR xstar ustar (k + 2)) 0 ≤ (3 / 8) * (1 / 2 - gap xstar (k + 2)) := by
        refine max_le ?_ (by linarith [hrt.2])
        unfold edgeR; rw [show k + 2 + 1 = k + 3 by omega]
        nlinarith only [hVal_sq, hs23.1, hVal_pos, sq_nonneg s2, sq_nonneg (ustar (k + 3) - hVal)]
      calc _ ≤ (52 / 100) * ((3 / 8) * (1 / 2 - gap xstar (k + 2))) := mul_le_mul hsh hdef (le_max_right _ _) (by norm_num)
        _ ≤ (1 / 1000) * |ustar (k + 1) - ustar (k + 3)| := by
            nlinarith only [hv2, abs_nonneg (ustar (k + 1) - ustar (k + 3))]
        _ ≤ (1 / 20) * (s1 + s2) := by linarith only [hrel2, abs_nonneg (ustar (k + 1) - ustar (k + 3))]
    · unfold nuL deficit
      have hge : 0 ≤ edgeR xstar ustar (k + 2) := by
        by_contra hlt; push Not at hlt
        have hg' : gap xstar (k + 2) < 1 / 2 := by
          by_contra hge'; push Not at hge'
          have := edgeR_nonneg_of_gap_ge_half hge' (fun _ => hard_adj hhard_star (k + 2))
          unfold edgeR at hlt; linarith
        exact hrt ⟨hlt.le, hg'⟩
      rw [max_eq_right (by linarith), mul_zero]; linarith only [hss_j1]
  have hcc1 : -(3 / 8) * (1 / 2 - gap xstar (k + 1)) + (s1 ^ 2 + s2 ^ 2) / 2 ≤ chargeC xstar ustar (k + 1) := by
    unfold chargeC; rw [hdef0 (k + 1) hneg1, add_zero, show k + 1 - 1 = k by omega, hnuRk_0, sub_zero,
      show k + 1 + 1 = k + 2 by omega]
    have her1 : edgeR xstar ustar (k + 1) = -(3 / 8) * (1 / 2 - gap xstar (k + 1)) + hVal * (s1 + s2) + (s1 ^ 2 + s2 ^ 2) / 2 := by
      unfold edgeR; rw [show k + 1 + 1 = k + 2 by omega]; dsimp [s1, s2]; nlinarith only [hVal_sq]
    nlinarith only [her1, hnuL2, hss_j1, hVal_ge]
  have her0 : -(3 / 8) * u + (s0 ^ 2 + s1 ^ 2) / 2 ≤ edgeR xstar ustar k := by
    unfold edgeR; dsimp [u, s0, s1]; nlinarith only [hVal_sq, hlow0, hVal_pos]
  have hsk : u + (1 / 2 - gap xstar (k + 1)) ≤ (51 / 100) * (ustar k - ustar (k + 2)) ^ 2 := by
    have ha := hard_skip hhard_star k
    have h1 : 1 - (u + (1 / 2 - gap xstar (k + 1))) = gap xstar k + gap xstar (k + 1) := by dsimp [u]; ring
    have hsum : u + (1 / 2 - gap xstar (k + 1)) ≤ 1 / 100 := by
      linarith [(abs_lt.mp hk_w.1.1).1, (abs_lt.mp hk1_w.1.1).1]
    rw [← h1] at ha
    nlinarith only [ha, hsum, hu0, hgk1]
  have hsum_cc : (1 / 10 : ℝ) * (s0 ^ 2 + s2 ^ 2) + s1 ^ 2 ≤ chargeC xstar ustar k + chargeC xstar ustar (k + 1) := by
    linarith only [hcc0, hcc1, her0, hsk, hdiff_sq, sq_nonneg s0, sq_nonneg s1, sq_nonneg s2]
  have hu_sq_bd : u ^ 2 ≤ 2 * (s0 ^ 2 + s2 ^ 2) := by
    have hu_le_e : u ≤ (51 / 100) * (ustar k - ustar (k + 2)) ^ 2 := hu_sk
    nlinarith only [hu_le_e, hu0, hu_le, hdiff_sq, sq_nonneg s0, sq_nonneg s2]
  linarith only [hsum_cc, hu_sq_bd, sq_nonneg s0, sq_nonneg s1, sq_nonneg s2,
    hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]

private lemma ds_D_dev_win {xstar ustar : ℤ → ℝ} (hhard_star : Hard xstar ustar)
    (hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8)) : ∀ k : ℤ,
    (∀ r : ℤ, k - 2 ≤ r → r ≤ k + 3 → isGoodD (1 / 200) xstar ustar r ∧ 0 < ustar r) →
    (gap xstar k - 1 / 2) ^ 2 + (ustar k - hVal) ^ 2 ≤
      1000000 * (chargeC xstar ustar (k - 1) + chargeC xstar ustar k +
        chargeC xstar ustar (k + 1) + chargeC xstar ustar (k + 2)) := by
  intro k hwin
  have hnn : ∀ j, 0 ≤ chargeC xstar ustar j := chargeC_nonneg hhard_star hcap_star
  have hdef0 : ∀ j : ℤ, 0 < edgeR xstar ustar j → deficit xstar ustar j = 0 := fun j hj => by
    unfold deficit; exact max_eq_right (by linarith)
  have hgu : ∀ r : ℤ, isGoodD (1 / 200) xstar ustar r → 0 < ustar r → |ustar r - hVal| ≤ 1 / 200 :=
    fun r hr hpr => by have h := hr.2.1; rw [abs_of_pos hpr] at h; exact h.le
  have hER_pos_of_ge : ∀ j : ℤ, isGoodD (1 / 200) xstar ustar j → 0 < ustar j →
      1 / 2 ≤ gap xstar j → edgeR xstar ustar j ≤ 0 →
      gap xstar j = 1 / 2 ∧ ustar j = hVal := fun j hj hpu hgj hneg => by
    have heq0 : edgeR xstar ustar j = 0 :=
      le_antisymm hneg (edgeR_nonneg_of_gap_ge_half hgj (fun _ => hard_adj hhard_star j))
    rcases edgeR_eq_zero_of_gap_ge_half hgj (hard_adj hhard_star j) heq0 with ⟨_, hu0, _⟩ | ⟨hg, hu, _, _⟩
    · exfalso; linarith
    · exact ⟨hg, by rwa [abs_of_pos hpu] at hu⟩
  have hshort_pay : ∀ j : ℤ, (j = k - 1 ∨ j = k) →
      edgeR xstar ustar j ≤ 0 → gap xstar j < 1 / 2 →
      (gap xstar j - 1 / 2) ^ 2 + (gap xstar (j + 1) - 1 / 2) ^ 2 +
        (ustar j - hVal) ^ 2 + (ustar (j + 1) - hVal) ^ 2 ≤
      200000 * chargeC xstar ustar (j + 1) := fun j hjk hneg hgj =>
    ds_D_short_pay hhard_star hcap_star j (fun r hr1 hr2 => hwin r (by omega) (by omega)) hneg hgj
  have hrev_pay := @ds_D_rev_pay xstar ustar hhard_star hcap_star
  -- Now combine the cases on `k`!
  by_cases hneg_k : edgeR xstar ustar k ≤ 0
  · by_cases hge : 1 / 2 ≤ gap xstar k
    · obtain ⟨hge_eq, hu_eq⟩ := hER_pos_of_ge k (hwin k (by omega) (by omega)).1 (hwin k (by omega) (by omega)).2 hge hneg_k
      rw [hge_eq, hu_eq]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact mul_nonneg (by norm_num) (by linarith only [hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)])
    · push Not at hge
      have hp := hshort_pay k (Or.inr rfl) hneg_k hge
      linarith only [hp, sq_nonneg (gap xstar (k + 1) - 1 / 2), sq_nonneg (ustar (k + 1) - hVal),
        hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
  · push Not at hneg_k
    by_cases hgk : 1 / 2 ≤ gap xstar k
    · by_cases hkm_s : edgeR xstar ustar (k - 1) ≤ 0 ∧ gap xstar (k - 1) < 1 / 2
      · have hp := hshort_pay (k - 1) (Or.inl rfl) hkm_s.1 hkm_s.2
        rw [show k - 1 + 1 = k by omega] at hp
        linarith only [hp, sq_nonneg (gap xstar (k - 1) - 1 / 2), sq_nonneg (ustar (k - 1) - hVal),
          hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
      · by_cases hrt : edgeR xstar ustar (k + 1) ≤ 0 ∧ gap xstar (k + 1) < 1 / 2
        · have hrp := hrev_pay k
            (hwin (k - 1) (by omega) (by omega)).1 (hwin (k - 1) (by omega) (by omega)).2
            (hwin k (by omega) (by omega)).1 (hwin k (by omega) (by omega)).2
            (hwin (k + 1) (by omega) (by omega)).1 (hwin (k + 1) (by omega) (by omega)).2
            (hwin (k + 2) (by omega) (by omega)).2 hrt.1 hrt.2 hgk
          linarith only [hrp.1, hrp.2.1, sq_nonneg (gap xstar (k + 1) - 1 / 2),
            sq_nonneg (ustar (k + 2) - hVal), sq_nonneg (ustar (k + 1) - hVal),
            hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
        · have hnuL0 : nuR xstar ustar (k - 1) = 0 := by
            unfold nuR deficit
            have hge : 0 ≤ edgeR xstar ustar (k - 1) := by
              by_contra hlt; push Not at hlt
              have hg' : gap xstar (k - 1) < 1 / 2 := by
                by_contra hge'; push Not at hge'
                have := edgeR_nonneg_of_gap_ge_half hge' (fun _ => hard_adj hhard_star (k - 1))
                unfold edgeR at hlt; linarith
              exact hkm_s ⟨hlt.le, hg'⟩
            rw [max_eq_right (by linarith), mul_zero]
          have hnuR0 : nuL xstar ustar (k + 1) = 0 := by
            unfold nuL deficit
            have hge : 0 ≤ edgeR xstar ustar (k + 1) := by
              by_contra hlt; push Not at hlt
              have hg' : gap xstar (k + 1) < 1 / 2 := by
                by_contra hge'; push Not at hge'
                have := edgeR_nonneg_of_gap_ge_half hge' (fun _ => hard_adj hhard_star (k + 1))
                unfold edgeR at hlt; linarith
              exact hrt ⟨hlt.le, hg'⟩
            rw [max_eq_right (by linarith), mul_zero]
          have her_k2 := (ds_D_pos_er hhard_star k (hwin k (by omega) (by omega)).1 (hwin k (by omega) (by omega)).2 hgk).2
          have hcc_k : edgeR xstar ustar k ≤ chargeC xstar ustar k := by
            unfold chargeC; rw [hdef0 k hneg_k, add_zero, hnuL0, hnuR0]; linarith
          linarith only [her_k2, hcc_k, sq_nonneg (ustar (k + 1) - hVal),
            hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
    · push Not at hgk
      by_cases hkm_s : edgeR xstar ustar (k - 1) ≤ 0 ∧ gap xstar (k - 1) < 1 / 2
      · have hp := hshort_pay (k - 1) (Or.inl rfl) hkm_s.1 hkm_s.2
        rw [show k - 1 + 1 = k by omega] at hp
        linarith only [hp, sq_nonneg (gap xstar (k - 1) - 1 / 2), sq_nonneg (ustar (k - 1) - hVal),
          hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
      · have hnuR0 : nuR xstar ustar (k - 1) = 0 := by
          unfold nuR deficit
          have hge : 0 ≤ edgeR xstar ustar (k - 1) := by
            by_contra hlt; push Not at hlt
            have hg' : gap xstar (k - 1) < 1 / 2 := by
              by_contra hge'; push Not at hge'
              have := edgeR_nonneg_of_gap_ge_half hge' (fun _ => hard_adj hhard_star (k - 1))
              unfold edgeR at hlt; linarith
            exact hkm_s ⟨hlt.le, hg'⟩
          rw [max_eq_right (by linarith), mul_zero]
        have hk_w := hwin k (by omega) (by omega)
        have hk1_w := hwin (k + 1) (by omega) (by omega)
        have hk2_w := hwin (k + 2) (by omega) (by omega)
        have hk3_w := hwin (k + 3) (by omega) (by omega)
        set u := 1 / 2 - gap xstar k
        set s0 := ustar k - hVal
        set s1 := ustar (k + 1) - hVal
        set s2 := ustar (k + 2) - hVal
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu_le : u ≤ 1 / 200 := by dsimp [u]; linarith [(abs_lt.mp hk_w.1.1).1]
        have hs0_bd : |s0| ≤ 1 / 200 := hgu k hk_w.1 hk_w.2
        have hs1_bd : |s1| ≤ 1 / 200 := hgu (k + 1) hk1_w.1 hk1_w.2
        have hs2_bd : |s2| ≤ 1 / 200 := hgu (k + 2) hk2_w.1 hk2_w.2
        have hlow0 : 0 ≤ s0 + s1 := by
          have ha := hard_adj hhard_star k
          have hadj : 0 ≤ -u + u ^ 2 + 4 * hVal * (s0 + s1) + (s0 + s1) ^ 2 := by
            dsimp [u, s0, s1]; nlinarith only [ha, hVal_sq]
          by_contra hlt; push Not at hlt
          have hw : |s0 + s1| ≤ 1 / 100 := (abs_add_le _ _).trans (by linarith)
          have hsq1 : (s0 + s1) ^ 2 ≤ (1 / 100) * (-(s0 + s1)) := by
            rw [abs_of_neg hlt] at hw; nlinarith only [hw, hlt]
          nlinarith only [hadj, hlt, hsq1, hu0, hu_le, hVal_ge]
        have hdiff_sq : (ustar k - ustar (k + 2)) ^ 2 ≤ 2 * s0 ^ 2 + 2 * s2 ^ 2 := by
          nlinarith only [show ustar k - ustar (k + 2) = s0 - s2 by dsimp [s0, s2]; ring, sq_nonneg (s0 + s2)]
        have hu_sq_eq : (gap xstar k - 1 / 2) ^ 2 = u ^ 2 := by dsimp [u]; ring
        by_cases hgk1 : 1 / 2 ≤ gap xstar (k + 1)
        · have hcc1_info : (1 / 40) * (gap xstar (k + 1) - 1 / 2) ≤ chargeC xstar ustar (k + 1) ∧
              s2 ^ 2 ≤ 200000 * chargeC xstar ustar (k + 1) := by
            by_cases hrt : edgeR xstar ustar (k + 2) ≤ 0 ∧ gap xstar (k + 2) < 1 / 2
            · have hrp := hrev_pay (k + 1)
                (by simpa [show k + 1 - 1 = k by omega] using hk_w.1)
                (by simpa [show k + 1 - 1 = k by omega] using hk_w.2)
                hk1_w.1 hk1_w.2
                (by simpa [show k + 1 + 1 = k + 2 by omega] using hk2_w.1)
                (by simpa [show k + 1 + 1 = k + 2 by omega] using hk2_w.2)
                (by simpa [show k + 1 + 2 = k + 3 by omega] using hk3_w.2)
                (by simpa [show k + 1 + 1 = k + 2 by omega] using hrt.1)
                (by simpa [show k + 1 + 1 = k + 2 by omega] using hrt.2) hgk1
              have hno : ¬(edgeR xstar ustar (k + 1 - 1) ≤ 0 ∧ gap xstar (k + 1 - 1) < 1 / 2) := by
                rw [show k + 1 - 1 = k by omega]; exact fun hc => hneg_k.not_ge hc.1
              have hbd1 : s2 ^ 2 ≤ 200000 * chargeC xstar ustar (k + 1) := by
                rw [show k + 1 + 1 = k + 2 by omega] at hrp
                linarith only [hrp.1, sq_nonneg (gap xstar (k + 2) - 1 / 2),
                  sq_nonneg (gap xstar (k + 1) - 1 / 2), sq_nonneg (ustar (k + 1 + 2) - hVal)]
              exact ⟨hrp.2.2 hno, hbd1⟩
            · have hnuRk : nuR xstar ustar k = 0 := by unfold nuR; rw [hdef0 k hneg_k, mul_zero]
              have hnuL0 : nuL xstar ustar (k + 2) = 0 := by
                unfold nuL deficit
                have hge : 0 ≤ edgeR xstar ustar (k + 2) := by
                  by_contra hlt; push Not at hlt
                  have hg' : gap xstar (k + 2) < 1 / 2 := by
                    by_contra hge'; push Not at hge'
                    have := edgeR_nonneg_of_gap_ge_half hge' (fun _ => hard_adj hhard_star (k + 2))
                    unfold edgeR at hlt; linarith
                  exact hrt ⟨hlt.le, hg'⟩
                rw [max_eq_right (by linarith), mul_zero]
              have her1 := (ds_D_pos_er hhard_star (k + 1) hk1_w.1 hk1_w.2 hgk1).1
              rw [show k + 1 + 1 = k + 2 by omega] at her1
              have hdef1 : 0 ≤ deficit xstar ustar (k + 1) := le_max_right _ _
              have hcc1 : edgeR xstar ustar (k + 1) ≤ chargeC xstar ustar (k + 1) := by
                unfold chargeC; rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega, hnuRk, hnuL0]; linarith
              exact ⟨by nlinarith only [her1, hcc1, hgk1, sq_nonneg s1, sq_nonneg s2],
                by nlinarith only [her1, hcc1, hgk1, sq_nonneg s1, hnn (k + 1)]⟩
          have hcc0 : edgeR xstar ustar k ≤ chargeC xstar ustar k := by
            unfold chargeC; rw [hdef0 k hneg_k, add_zero, hnuR0, sub_zero]
            have hnuL0 : nuL xstar ustar (k + 1) = 0 := by
              unfold nuL deficit
              have hge1 := edgeR_nonneg_of_gap_ge_half hgk1 (fun _ => hard_adj hhard_star (k + 1))
              rw [max_eq_right (by unfold edgeR; linarith), mul_zero]
            rw [hnuL0, sub_zero]
          have her0 : -(3 / 8) * u + (s0 ^ 2 + s1 ^ 2) / 2 ≤ edgeR xstar ustar k := by
            unfold edgeR; dsimp [u, s0, s1]; nlinarith only [hVal_sq, hlow0, hVal_pos]
          have hsk : u - (51 / 100) * (ustar k - ustar (k + 2)) ^ 2 ≤ gap xstar (k + 1) - 1 / 2 := by
            by_cases hvu : u ≤ gap xstar (k + 1) - 1 / 2
            · linarith only [hvu, sq_nonneg (ustar k - ustar (k + 2))]
            · push Not at hvu
              have ha := hard_skip hhard_star k
              have h1 : 1 - (u - (gap xstar (k + 1) - 1 / 2)) = gap xstar k + gap xstar (k + 1) := by dsimp [u]; ring
              have hsum : u - (gap xstar (k + 1) - 1 / 2) ≤ 1 / 100 := by linarith only [hu_le, hgk1]
              rw [← h1] at ha
              nlinarith only [ha, hsum, hvu]
          have hu_ub : u ≤ 40 * chargeC xstar ustar (k + 1) + (102 / 100) * s0 ^ 2 + 204000 * chargeC xstar ustar (k + 1) := by
            linarith only [hsk, hdiff_sq, hcc1_info.1, hcc1_info.2]
          have hs0_bd2 : s0 ^ 2 ≤ 9 * chargeC xstar ustar k + 700000 * chargeC xstar ustar (k + 1) := by
            have h1 : (1175 / 10000 : ℝ) * s0 ^ 2 ≤ chargeC xstar ustar k + (3 / 8) * (gap xstar (k + 1) - 1 / 2) +
                (3825 / 10000) * s2 ^ 2 := by
              nlinarith only [hcc0, her0, hsk, hdiff_sq, sq_nonneg s1]
            linarith only [h1, hcc1_info.1, hcc1_info.2, hnn k, hnn (k + 1)]
          have hu2_bd : u ^ 2 ≤ 1021 * chargeC xstar ustar (k + 1) + (1 / 100) * s0 ^ 2 := by
            nlinarith only [hu0, hu_le, hu_ub, hnn (k + 1), sq_nonneg s0]
          rw [hu_sq_eq]
          linarith only [hs0_bd2, hu2_bd, hnn (k - 1), hnn k, hnn (k + 1), hnn (k + 2)]
        · push Not at hgk1
          obtain ⟨hu_sk, hv_sk, _, hss_j1, _, _⟩ := ds_D_short_pair hhard_star k hk_w.1 hk1_w.1 hk_w.2 hgk hgk1
          have he_bd : |ustar k - ustar (k + 2)| ≤ 1 / 100 := by
            rw [show ustar k - ustar (k + 2) = s0 - s2 by dsimp [s0, s2]; ring]
            exact (abs_sub _ _).trans (by linarith)
          have hu2 : u ^ 2 ≤ (1 / 200) * u := by nlinarith only [hu0, hu_le]
          rw [hu_sq_eq]
          by_cases hneg1 : edgeR xstar ustar (k + 1) ≤ 0
          · -- `k + 1` is short negative; `nuL (k+1) ≤ (1/1000)*|s0 - s2| ≤ (1/20)*(s0 + s1)`!
            have hss1_ub : s1 + s2 ≤ 1 / 2 - gap xstar (k + 1) := by
              have h1 := hneg1; unfold edgeR at h1; rw [show k + 1 + 1 = k + 2 by omega] at h1
              nlinarith only [h1, hVal_sq, hVal_ge, hss_j1, sq_nonneg s1, sq_nonneg s2]
            have hv_bd : 1 / 2 - gap xstar (k + 1) ≤ (51 / 10000) * |ustar k - ustar (k + 2)| := by
              nlinarith only [hv_sk, he_bd, sq_abs (ustar k - ustar (k + 2)), abs_nonneg (ustar k - ustar (k + 2))]
            have hu_bd : u ≤ (51 / 10000) * |ustar k - ustar (k + 2)| := by
              change 1 / 2 - gap xstar k ≤ _
              nlinarith only [hu_sk, he_bd, sq_abs (ustar k - ustar (k + 2)), abs_nonneg (ustar k - ustar (k + 2))]
            have hrel1 : (99 / 100) * |ustar k - ustar (k + 2)| ≤ s0 + s1 := by
              have hd : ustar k - ustar (k + 2) = (s0 + s1) - (s1 + s2) := by dsimp [s0, s1, s2]; ring
              have habs : |ustar k - ustar (k + 2)| ≤ (s0 + s1) + (51 / 10000) * |ustar k - ustar (k + 2)| :=
                abs_le.mpr ⟨by linarith only [hd, hss1_ub, hv_bd, hlow0],
                  by linarith only [hd, hss_j1, hv_bd, abs_nonneg (ustar k - ustar (k + 2))]⟩
              linarith only [habs, abs_nonneg (ustar k - ustar (k + 2))]
            have hnuL1 : nuL xstar ustar (k + 1) ≤ (1 / 20) * (s0 + s1) := by
              unfold nuL deficit share
              rw [show k + 1 + 1 = k + 2 by omega, abs_of_pos hk2_w.2, abs_of_pos hk1_w.2]
              have hsh : 1 / 2 - 17 / 10 * (ustar (k + 2) - ustar (k + 1)) ≤ 52 / 100 := by
                have := (abs_le.mp hs2_bd).1; have := (abs_le.mp hs1_bd).2; linarith
              have hdef : max (-edgeR xstar ustar (k + 1)) 0 ≤ (3 / 8) * (1 / 2 - gap xstar (k + 1)) := by
                refine max_le ?_ (by linarith [hgk1])
                unfold edgeR; rw [show k + 1 + 1 = k + 2 by omega]
                nlinarith only [hVal_sq, hss_j1, hVal_pos, sq_nonneg s1, sq_nonneg s2]
              calc _ ≤ (52 / 100) * ((3 / 8) * (1 / 2 - gap xstar (k + 1))) := mul_le_mul hsh hdef (le_max_right _ _) (by norm_num)
                _ ≤ (1 / 1000) * |ustar k - ustar (k + 2)| := by
                    nlinarith only [hv_bd, abs_nonneg (ustar k - ustar (k + 2))]
                _ ≤ (1 / 20) * (s0 + s1) := by linarith only [hrel1, abs_nonneg (ustar k - ustar (k + 2))]
            have hcc0 : (1 / 5) * (s0 + s1) + (1 / 2) * (s0 ^ 2 + s1 ^ 2) ≤ chargeC xstar ustar k := by
              unfold chargeC; rw [hdef0 k hneg_k, add_zero, hnuR0, sub_zero]
              have her0 : edgeR xstar ustar k = -(3 / 8) * u + hVal * (s0 + s1) + (s0 ^ 2 + s1 ^ 2) / 2 := by
                unfold edgeR; dsimp [u, s0, s1]; nlinarith only [hVal_sq]
              nlinarith only [her0, hu_bd, hnuL1, hrel1, hlow0, hVal_ge, abs_nonneg (ustar k - ustar (k + 2))]
            have hu_sq : u ^ 2 ≤ (1 / 100) * (s0 + s1) := by
              nlinarith only [hu0, hu_le, hu_bd, hrel1, abs_nonneg (ustar k - ustar (k + 2))]
            nlinarith only [hcc0, hu_sq, hlow0, sq_nonneg s0, sq_nonneg s1, hnn (k - 1), hnn (k + 1), hnn (k + 2)]
          · push Not at hneg1
            exact ds_D_dev_short_both_pos hhard_star hcap_star k hk_w hk1_w hk2_w hk3_w hneg_k hgk hgk1 hneg1 hnuR0

/-! ### Sequential compactness of near-optimal DS chains -/

lemma ds_subseq_limit (x u : ℕ → ℤ → ℝ) (e : ℕ → ℝ)
    (hp : ∀ n, Price (x n) (u n) (e n))
    (ht : ∀ n, Tail (x n) (u n) (1 / 2) hVal 1 0)
    (hcap : ∀ n k, |u n k| ≤ Real.sqrt (3 / 8))
    (he : Tendsto e atTop (nhds sigma))
    (hx0 : ∀ n, x n 0 = 0)
    {L : ℕ} (hloc : ∀ n, ∃ j : ℤ, isBad (1 / 100) (x n) (u n) j ∧ |j| ≤ (L : ℤ)) :
    ∃ (φ : ℕ → ℕ) (xstar ustar : ℤ → ℝ),
      StrictMono φ ∧
      (∀ k : ℤ, Tendsto (fun n => x (φ n) k) atTop (nhds (xstar k)) ∧
        Tendsto (fun n => u (φ n) k) atTop (nhds (ustar k))) ∧
      Price xstar ustar sigma ∧ Tail xstar ustar (1 / 2) hVal 1 0 ∧
      (∀ k, |ustar k| ≤ Real.sqrt (3 / 8)) := by
  -- Pass to a tail where `e n ≤ sigma + 1` and `e n ≤ sigma + ε₁`.
  obtain ⟨B, ε₁, hε₁, hdiam⟩ := ds_bad_diam_bound
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp he (min ε₁ 1) (lt_min hε₁ one_pos)
  have hgap_ub : ∀ n k : ℤ, N0 ≤ n.toNat → True := fun _ _ _ => trivial
  have he_bd : ∀ n : ℕ, N0 ≤ n → e n ≤ sigma + min ε₁ 1 := fun n hn => by
    have := hN0 n hn; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hgap_le : ∀ n : ℕ, N0 ≤ n → ∀ k : ℤ, gap (x n) k ≤ 10 := fun n hn k => by
    have hsig1 : e n ≤ sigma + 1 := (he_bd n hn).trans (by linarith [min_le_right ε₁ 1])
    have hc_le : chargeC (x n) (u n) k ≤ e n := by
      have := sum_chargeC_le_price (hp n) (hcap n) (ht n)
        (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩) (L := k) (R := k + 1)
      simpa [sum_Ico_int_succ_top le_rfl] using this
    have hg := gap_le_of_chargeC_le (B := 3 / 2) (hp n).1 (hcap n) (hc_le.trans (hsig1.trans (by linarith [sigma_lt_042])))
    linarith
  have hx_bd : ∀ n : ℕ, N0 ≤ n → ∀ k : ℤ, |x n k| ≤ 10 * (k.natAbs : ℝ) := fun n hn k => by
    by_cases hk : 0 ≤ k
    · have h1 : x n k = ∑ i ∈ Finset.range k.toNat, gap (x n) (i : ℤ) := by
        have htele : ∀ m : ℕ, x n (m : ℤ) - x n 0 = ∑ i ∈ Finset.range m, gap (x n) (i : ℤ) := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← ih]; unfold gap; push_cast; ring
        have := htele k.toNat; rw [hx0 n, sub_zero, show (k.toNat : ℤ) = k by omega] at this; exact this
      rw [h1, abs_of_nonneg (show 0 ≤ ∑ i ∈ Finset.range k.toNat, gap (x n) (i : ℤ) from
        Finset.sum_nonneg fun i _ => (hp n).1.1 (i : ℤ))]
      calc ∑ i ∈ Finset.range k.toNat, gap (x n) (i : ℤ)
          ≤ ∑ _i ∈ Finset.range k.toNat, (10 : ℝ) := Finset.sum_le_sum fun i _ => hgap_le n hn (i : ℤ)
        _ = 10 * (k.natAbs : ℝ) := by simp [show k.toNat = k.natAbs by omega]; ring
    · push Not at hk
      have h1 : -x n k = ∑ i ∈ Finset.range (-k).toNat, gap (x n) (k + (i : ℤ)) := by
        have htele : ∀ m : ℕ, x n (k + (m : ℤ)) - x n k = ∑ i ∈ Finset.range m, gap (x n) (k + (i : ℤ)) := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← ih]; unfold gap; push_cast; rw [show k + ((m : ℤ) + 1) = k + (m : ℤ) + 1 by omega]; ring
        have := htele (-k).toNat; rw [show k + ((-k).toNat : ℤ) = 0 by omega, hx0 n, zero_sub] at this; exact this
      have hnn : 0 ≤ -x n k := by rw [h1]; exact Finset.sum_nonneg fun i _ => (hp n).1.1 _
      rw [abs_of_nonpos (by linarith), h1]
      calc ∑ i ∈ Finset.range (-k).toNat, gap (x n) (k + (i : ℤ))
          ≤ ∑ _i ∈ Finset.range (-k).toNat, (10 : ℝ) := Finset.sum_le_sum fun i _ => hgap_le n hn _
        _ = 10 * (k.natAbs : ℝ) := by simp [show (-k).toNat = k.natAbs by omega]; ring
  -- Extract pointwise convergent subsequence on `ℤ → ℝ × ℝ` via `IsCompact.tendsto_subseq`.
  let K : Set (ℤ → ℝ × ℝ) := Set.univ.pi fun k =>
    Set.Icc (-(10 * (k.natAbs : ℝ))) (10 * (k.natAbs : ℝ)) ×ˢ Set.Icc (-1) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun k => isCompact_Icc.prod isCompact_Icc
  let seq : ℕ → ℤ → ℝ × ℝ := fun n k => (x (n + N0) k, u (n + N0) k)
  have hmem : ∀ n, seq n ∈ K := fun n k _ => by
    refine ⟨abs_le.mp (hx_bd (n + N0) (by omega) k), abs_le.mp ((hcap (n + N0) k).trans ?_)⟩
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have : FirstCountableTopology (ℤ → ℝ × ℝ) := inferInstance
  obtain ⟨pstar, _, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq hmem
  let φ : ℕ → ℕ := fun n => ψ n + N0
  have hφ_mono : StrictMono φ := fun a b hab => by dsimp [φ]; have := hψ_mono hab; omega
  let xstar : ℤ → ℝ := fun k => (pstar k).1
  let ustar : ℤ → ℝ := fun k => (pstar k).2
  have hlim : ∀ k : ℤ, Tendsto (fun n => x (φ n) k) atTop (nhds (xstar k)) ∧
      Tendsto (fun n => u (φ n) k) atTop (nhds (ustar k)) := fun k => by
    have hk := (tendsto_pi_nhds.mp hψ_lim) k
    exact ⟨(continuous_fst.tendsto _).comp hk, (continuous_snd.tendsto _).comp hk⟩
  have hgap_lim : ∀ k : ℤ, Tendsto (fun n => gap (x (φ n)) k) atTop (nhds (gap xstar k)) := fun k =>
    (hlim (k + 1)).1.sub (hlim k).1
  have hER_lim : ∀ k : ℤ, Tendsto (fun n => edgeR (x (φ n)) (u (φ n)) k) atTop (nhds (edgeR xstar ustar k)) := fun k =>
    (tendsto_const_nhds.mul ((hgap_lim k).sub_const 1)).add
      ((((hlim k).2.pow 2).add ((hlim (k + 1)).2.pow 2)).div_const 2)
  have hC_lim : ∀ k : ℤ, Tendsto (fun n => chargeC (x (φ n)) (u (φ n)) k) atTop (nhds (chargeC xstar ustar k)) := by
    have hdef : ∀ j : ℤ, Tendsto (fun n => deficit (x (φ n)) (u (φ n)) j) atTop (nhds (deficit xstar ustar j)) := fun j =>
      ((hER_lim j).neg).max tendsto_const_nhds
    have hsh : ∀ j k : ℤ, Tendsto (fun n => share |u (φ n) j| |u (φ n) k|) atTop (nhds (share |ustar j| |ustar k|)) := fun j k =>
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ((hlim j).2.abs.sub (hlim k).2.abs))
    intro k
    exact (((hER_lim k).add (hdef k)).sub ((hsh (k - 1) (k - 1 + 1)).mul (hdef (k - 1)))).sub
      ((hsh (k + 1 + 1) (k + 1)).mul (hdef (k + 1)))
  have hcap_star : ∀ k : ℤ, |ustar k| ≤ Real.sqrt (3 / 8) := fun k =>
    le_of_tendsto (hlim k).2.abs (Eventually.of_forall fun n => hcap (φ n) k)
  have hhard_star : Hard xstar ustar :=
    ⟨fun k => ge_of_tendsto (hgap_lim k) (Eventually.of_forall fun n => (hp (φ n)).1.1 k),
     ⟨Real.sqrt (3 / 8), hcap_star⟩,
     fun i j hij => ge_of_tendsto
       ((((hlim i).1.sub (hlim j).1).pow 2).add
         ((((tendsto_const_nhds (x := (-1 : ℝ) ^ i)).mul (hlim i).2).sub
           ((tendsto_const_nhds (x := (-1 : ℝ) ^ j)).mul (hlim j).2)).pow 2))
       (Eventually.of_forall fun n => (hp (φ n)).1.2.2 i j hij)⟩
  -- Fatou on `chargeC`: every finite sum is `≤ sigma`!
  have hC_sum_le : ∀ A C : ℤ, ∑ k ∈ Finset.Ico A C, chargeC xstar ustar k ≤ sigma := fun A C => by
    have hsum_lim : Tendsto (fun n => ∑ k ∈ Finset.Ico A C, chargeC (x (φ n)) (u (φ n)) k)
        atTop (nhds (∑ k ∈ Finset.Ico A C, chargeC xstar ustar k)) := by
      classical
      exact Finset.induction_on (motive := fun s => Tendsto (fun n => ∑ k ∈ s, chargeC (x (φ n)) (u (φ n)) k)
          atTop (nhds (∑ k ∈ s, chargeC xstar ustar k))) (Finset.Ico A C)
        (by simpa only [Finset.sum_empty] using tendsto_const_nhds (x := (0 : ℝ)))
        (fun a s ha ih => by
          simpa only [Finset.sum_insert ha] using (hC_lim a).add ih)
    have hle_e : ∀ n, ∑ k ∈ Finset.Ico A C, chargeC (x (φ n)) (u (φ n)) k ≤ e (φ n) := fun n =>
      sum_chargeC_le_price (hp (φ n)) (hcap (φ n)) (ht (φ n))
        (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩)
    exact le_of_tendsto_of_tendsto hsum_lim (he.comp hφ_mono.tendsto_atTop) (Eventually.of_forall hle_e)
  -- Far-field rigidity passes to the limit: for every `δ ∈ (0, 1/100)`, eventually `isGoodS δ` / `isGoodD δ`!
  have hstar_far : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → ∃ N : ℕ,
      (∀ k : ℤ, (N : ℤ) < k → isGoodS δ xstar ustar k) ∧
      (∀ k : ℤ, k < -(N : ℤ) → isGoodD δ xstar ustar k ∧ 0 < ustar k) := by
    intro δ hδ0 hδ1
    obtain ⟨R, ε, hε0, hfar⟩ := ds_far_good (δ := δ / 2) (by linarith) (by linarith)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (he.comp hφ_mono.tendsto_atTop) ε hε0
    refine ⟨L + B + R + 1, fun k hk => ?_, fun k hk => ?_⟩
    · have hev : ∀ᶠ n in atTop, isGoodS (δ / 2) (x (φ n)) (u (φ n)) k := by
        filter_upwards [eventually_ge_atTop N1] with n hn
        have he_n : e (φ n) ≤ sigma + ε := by
          have := hN1 n hn; rw [Function.comp_apply, Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        have he1_n : e (φ n) ≤ sigma + ε₁ := (he_bd (φ n) (by dsimp [φ]; omega)).trans (by linarith [min_le_left ε₁ 1])
        obtain ⟨_, hd, _, _⟩ := hdiam (x (φ n)) (u (φ n)) (e (φ n)) (hp (φ n)) (ht (φ n)) (hcap (φ n)) he1_n
        obtain ⟨j0, hj0, hj0L⟩ := hloc (φ n)
        exact (hfar (x (φ n)) (u (φ n)) (e (φ n)) (hp (φ n)) (ht (φ n)) (hcap (φ n)) he_n).1 k fun j hj => by
          have hdist := hd j j0 hj hj0; have := (abs_le.mp hj0L).2; have := (abs_le.mp hdist).2; omega
      have h1 := le_of_tendsto ((hgap_lim k).sub_const 1).abs (hev.mono fun n h => h.1.le)
      have h2 := le_of_tendsto (hlim k).2.abs (hev.mono fun n h => h.2.1.le)
      have h3 := le_of_tendsto (hlim (k + 1)).2.abs (hev.mono fun n h => h.2.2.le)
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hev : ∀ᶠ n in atTop, isGoodD (δ / 2) (x (φ n)) (u (φ n)) k ∧ 0 < u (φ n) k := by
        filter_upwards [eventually_ge_atTop N1] with n hn
        have he_n : e (φ n) ≤ sigma + ε := by
          have := hN1 n hn; rw [Function.comp_apply, Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        have he1_n : e (φ n) ≤ sigma + ε₁ := (he_bd (φ n) (by dsimp [φ]; omega)).trans (by linarith [min_le_left ε₁ 1])
        obtain ⟨_, hd, _, _⟩ := hdiam (x (φ n)) (u (φ n)) (e (φ n)) (hp (φ n)) (ht (φ n)) (hcap (φ n)) he1_n
        obtain ⟨j0, hj0, hj0L⟩ := hloc (φ n)
        exact (hfar (x (φ n)) (u (φ n)) (e (φ n)) (hp (φ n)) (ht (φ n)) (hcap (φ n)) he_n).2 k fun j hj => by
          have hdist := hd j j0 hj hj0; have := (abs_le.mp hj0L).1; have := (abs_le.mp hdist).1; omega
      have h1 := le_of_tendsto ((hgap_lim k).sub_const (1 / 2)).abs (hev.mono fun n h => h.1.1.le)
      have h2 := le_of_tendsto ((hlim k).2.abs.sub_const hVal).abs (hev.mono fun n h => h.1.2.1.le)
      have h3 := le_of_tendsto ((hlim (k + 1)).2.abs.sub_const hVal).abs (hev.mono fun n h => h.1.2.2.1.le)
      have hpos_n : ∀ᶠ n in atTop, hVal - δ / 2 ≤ u (φ n) k := hev.mono fun n ⟨hD, hpu⟩ => by
        have := (abs_lt.mp hD.2.1).1; rw [abs_of_pos hpu] at this; linarith
      have hpk : hVal - δ / 2 ≤ ustar k := ge_of_tendsto (hlim k).2 hpos_n
      have hpos_n1 : ∀ᶠ n in atTop, hVal - δ / 2 ≤ u (φ n) (k + 1) := hev.mono fun n ⟨hD, hpu⟩ => by
        have hpu1 : 0 < u (φ n) (k + 1) := by nlinarith only [hD.2.2.2, hpu]
        have := (abs_lt.mp hD.2.2.1).1; rw [abs_of_pos hpu1] at this; linarith
      have hpk1 : hVal - δ / 2 ≤ ustar (k + 1) := ge_of_tendsto (hlim (k + 1)).2 hpos_n1
      have hupos : 0 < ustar k := by linarith [hVal_ge]
      have hupos1 : 0 < ustar (k + 1) := by linarith [hVal_ge]
      exact ⟨⟨by linarith, by linarith, by linarith, mul_pos hupos hupos1⟩, hupos⟩
  -- Pointwise tail convergence of `(xstar, ustar)`!
  have hstar_tendR : Tendsto (fun n : ℕ => gap xstar (n : ℤ)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => ustar (n : ℤ)) atTop (nhds 0) := by
    constructor <;> rw [Metric.tendsto_atTop] <;> intro ε hε
    · obtain ⟨N, hN, _⟩ := hstar_far (min (ε / 2) (1 / 200)) (lt_min (by linarith) (by norm_num)) (by linarith [min_le_right (ε / 2) (1 / 200)])
      refine ⟨N + 1, fun n hn => ?_⟩
      rw [Real.dist_eq]; exact (hN (n : ℤ) (by omega)).1.trans_le (by linarith [min_le_left (ε / 2) (1 / 200)])
    · obtain ⟨N, hN, _⟩ := hstar_far (min (ε / 2) (1 / 200)) (lt_min (by linarith) (by norm_num)) (by linarith [min_le_right (ε / 2) (1 / 200)])
      refine ⟨N + 1, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]; exact (hN (n : ℤ) (by omega)).2.1.trans_le (by linarith [min_le_left (ε / 2) (1 / 200)])
  have hstar_tendL : Tendsto (fun n : ℕ => gap xstar (-(n : ℤ) - 1)) atTop (nhds (1 / 2)) ∧
      Tendsto (fun n : ℕ => ustar (-(n : ℤ) - 1)) atTop (nhds hVal) := by
    constructor <;> rw [Metric.tendsto_atTop] <;> intro ε hε
    · obtain ⟨N, _, hN⟩ := hstar_far (min (ε / 2) (1 / 200)) (lt_min (by linarith) (by norm_num)) (by linarith [min_le_right (ε / 2) (1 / 200)])
      refine ⟨N + 1, fun n hn => ?_⟩
      rw [Real.dist_eq]; exact (hN (-(n : ℤ) - 1) (by omega)).1.1.trans_le (by linarith [min_le_left (ε / 2) (1 / 200)])
    · obtain ⟨N, _, hN⟩ := hstar_far (min (ε / 2) (1 / 200)) (lt_min (by linarith) (by norm_num)) (by linarith [min_le_right (ε / 2) (1 / 200)])
      refine ⟨N + 1, fun n hn => ?_⟩
      rw [Real.dist_eq]; have hthis := hN (-(n : ℤ) - 1) (by omega)
      have h2 := hthis.1.2.1; rw [abs_of_pos hthis.2] at h2
      exact h2.trans_le (by linarith [min_le_left (ε / 2) (1 / 200)])
  -- Actually prove `Tail xstar ustar (1/2) hVal 1 0` from `chargeC` running-sum bound `hC_sum_le`!
  -- First, on any `1/200`-good `S` edge surrounded by `1/200`-good `S` edges, `chargeC = edgeR ≥ (1/50)*((gap-1)^2 + u^2)`.
  have hS_dev : ∀ k : ℤ, isGoodS (1 / 200) xstar ustar (k - 1) → isGoodS (1 / 200) xstar ustar k →
      isGoodS (1 / 200) xstar ustar (k + 1) →
      (gap xstar k - 1) ^ 2 + ustar k ^ 2 ≤ 50 * chargeC xstar ustar k := by
    intro k hkm hk hkp
    have hS_er_nn : ∀ j : ℤ, isGoodS (1 / 200) xstar ustar j →
        (1 / 10 : ℝ) * (ustar j ^ 2 + ustar (j + 1) ^ 2) +
          (3 / 8) * (gap xstar j - rr (ustar j + ustar (j + 1))) ≤ edgeR xstar ustar j ∧
        0 ≤ edgeR xstar ustar j ∧
        rr (ustar j + ustar (j + 1)) ≤ gap xstar j := by
      intro j hj
      have habs : |ustar j + ustar (j + 1)| ≤ 1 / 100 :=
        (abs_add_le _ _).trans (by linarith [hj.2.1, hj.2.2])
      have hrr_ge : rr (ustar j + ustar (j + 1)) ≤ gap xstar j := by
        have ha := hard_adj hhard_star j
        rw [rr, ← Real.sqrt_sq (hhard_star.1 j)]; exact Real.sqrt_le_sqrt (by linarith)
      have hrr_lb : 1 - (51 / 100 : ℝ) * (ustar j + ustar (j + 1)) ^ 2 ≤ rr (ustar j + ustar (j + 1)) := by
        have hsq : (1 - (51 / 100 : ℝ) * (ustar j + ustar (j + 1)) ^ 2) ^ 2 ≤ 1 - (ustar j + ustar (j + 1)) ^ 2 := by
          have ht2 : (ustar j + ustar (j + 1)) ^ 2 ≤ 1 / 10000 := by
            nlinarith only [habs, sq_abs (ustar j + ustar (j + 1)), abs_nonneg (ustar j + ustar (j + 1))]
          nlinarith only [ht2, sq_nonneg (ustar j + ustar (j + 1))]
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by nlinarith only [habs, sq_abs (ustar j + ustar (j + 1)), abs_nonneg (ustar j + ustar (j + 1))])] at h1
      have hlb : (1 / 10 : ℝ) * (ustar j ^ 2 + ustar (j + 1) ^ 2) +
          (3 / 8) * (gap xstar j - rr (ustar j + ustar (j + 1))) ≤ edgeR xstar ustar j := by
        unfold edgeR; nlinarith only [hrr_lb, sq_nonneg (ustar j - ustar (j + 1))]
      exact ⟨hlb, by nlinarith only [hlb, hrr_ge, sq_nonneg (ustar j), sq_nonneg (ustar (j + 1))], hrr_ge⟩
    have hdef0 : ∀ j : ℤ, isGoodS (1 / 200) xstar ustar j → deficit xstar ustar j = 0 := fun j hj => by
      unfold deficit; exact max_eq_right (by linarith [(hS_er_nn j hj).2.1])
    have hcc_eq : chargeC xstar ustar k = edgeR xstar ustar k := by
      unfold chargeC nuR nuL; rw [hdef0 (k - 1) hkm, hdef0 k hk, hdef0 (k + 1) hkp]; ring
    obtain ⟨hlb, _, hrr_ge⟩ := hS_er_nn k hk
    have hsum_abs : |ustar k + ustar (k + 1)| ≤ 1 / 100 :=
      (abs_add_le _ _).trans (by linarith [hk.2.1, hk.2.2])
    have hrr_ub : 1 - rr (ustar k + ustar (k + 1)) ≤ (ustar k + ustar (k + 1)) ^ 2 := by
      have h1 := rr_sq (hsum_abs.trans (by norm_num))
      have h2 : 1 / 2 ≤ rr (ustar k + ustar (k + 1)) := by
        nlinarith only [h1, rr_nonneg (ustar k + ustar (k + 1)), hsum_abs, sq_abs (ustar k + ustar (k + 1)), abs_nonneg (ustar k + ustar (k + 1))]
      nlinarith only [h1, h2]
    have hgap_sq : (gap xstar k - 1) ^ 2 ≤
        2 * (gap xstar k - rr (ustar k + ustar (k + 1))) ^ 2 +
        2 * (1 - rr (ustar k + ustar (k + 1))) ^ 2 := by
      nlinarith only [sq_nonneg ((gap xstar k - rr (ustar k + ustar (k + 1))) + (1 - rr (ustar k + ustar (k + 1))))]
    have hgr_le : gap xstar k - rr (ustar k + ustar (k + 1)) ≤ 1 / 100 := by
      linarith [(abs_lt.mp hk.1).2, hrr_ub,
        show (ustar k + ustar (k + 1)) ^ 2 ≤ 1 / 10000 by
          nlinarith only [hsum_abs, sq_abs (ustar k + ustar (k + 1)), abs_nonneg (ustar k + ustar (k + 1))]]
    have h1r_sq : (1 - rr (ustar k + ustar (k + 1))) ^ 2 ≤ (ustar k + ustar (k + 1)) ^ 2 := by
      have h0 : 0 ≤ 1 - rr (ustar k + ustar (k + 1)) := by
        unfold rr; linarith [Real.sqrt_le_one.mpr (by linarith [sq_nonneg (ustar k + ustar (k + 1))] : 1 - (ustar k + ustar (k + 1)) ^ 2 ≤ 1)]
      nlinarith only [hrr_ub, h0, show (ustar k + ustar (k + 1)) ^ 2 ≤ 1 / 10000 by
        nlinarith only [hsum_abs, sq_abs (ustar k + ustar (k + 1)), abs_nonneg (ustar k + ustar (k + 1))]]
    rw [hcc_eq]
    have hg2 : (gap xstar k - 1) ^ 2 ≤
        2 * (1 / 100) * (gap xstar k - rr (ustar k + ustar (k + 1))) +
        4 * (ustar k ^ 2 + ustar (k + 1) ^ 2) := by
      nlinarith only [hgap_sq, hgr_le, hrr_ge, h1r_sq, sq_nonneg (ustar k - ustar (k + 1))]
    nlinarith only [hlb, hg2, sq_nonneg (ustar k), sq_nonneg (ustar (k + 1)), hrr_ge]
  -- On any `1/200`-good `D+` edge surrounded by `1/200`-good `D+` edges,
  -- `(gap - 1/2)^2 + (u - hVal)^2 ≤ 50000 * (chargeC (k-1) + chargeC k + chargeC (k+1))`!
  have hD_dev_win := ds_D_dev_win hhard_star hcap_star
  -- Conclude `Tail xstar ustar (1/2) hVal 1 0` from `hS_dev`, `hD_dev_win`, and `hC_sum_le`!
  have ht_star : Tail xstar ustar (1 / 2) hVal 1 0 := by
    obtain ⟨Nfar, hfarS, hfarD⟩ := hstar_far (1 / 200) (by norm_num) (by norm_num)
    constructor
    · rw [← summable_nat_add_iff (Nfar + 5)]
      refine summable_of_sum_range_le (c := 4000000 * sigma) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) fun m => ?_
      have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range m) => by
        set k : ℤ := -((n + (Nfar + 5) : ℕ) : ℤ) - 1
        exact hD_dev_win k fun r hr1 hr2 => hfarD r (by dsimp [k] at hr2; omega)
      have hsh : ∀ sh : ℤ, -1 ≤ sh → sh ≤ 2 →
          ∑ n ∈ Finset.range m, chargeC xstar ustar (-((n + (Nfar + 5) : ℕ) : ℤ) - 1 + sh) ≤ sigma := fun sh hs1 hs2 => by
        have hbij : ∑ n ∈ Finset.range m, chargeC xstar ustar (-((n + (Nfar + 5) : ℕ) : ℤ) - 1 + sh) =
            ∑ k ∈ Finset.Ico (-((m + Nfar + 5 : ℕ) : ℤ) + sh) (-((Nfar + 5 : ℕ) : ℤ) + sh), chargeC xstar ustar k :=
          Finset.sum_bij (fun n _ => -((n + (Nfar + 5) : ℕ) : ℤ) - 1 + sh)
            (fun n hn => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hn; omega))
            (fun _ _ _ _ h => by omega)
            (fun k hk => ⟨(-((Nfar + 5 : ℕ) : ℤ) + sh - 1 - k).toNat,
              Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega), by rw [Finset.mem_Ico] at hk; omega⟩)
            (fun _ _ => rfl)
        rw [hbij]; exact hC_sum_le _ _
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      have h0 := hsh (-1) le_rfl (by omega)
      have h1 := hsh 0 (by omega) (by omega)
      have h2 := hsh 1 (by omega) (by omega)
      have h3 := hsh 2 (by omega) le_rfl
      simp only [add_zero, show ∀ a : ℤ, a + (-1) = a - 1 by intro a; ring] at h0 h1 h2 h3
      rw [Finset.sum_add_distrib]
      linarith
    · rw [← summable_nat_add_iff (Nfar + 2)]
      refine summable_of_sum_range_le (c := 50 * sigma) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) fun m => ?_
      have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range m) => by
        set k : ℤ := ((n + (Nfar + 2) : ℕ) : ℤ)
        exact hS_dev k (hfarS (k - 1) (by dsimp [k]; omega)) (hfarS k (by dsimp [k]; omega)) (hfarS (k + 1) (by dsimp [k]; omega))
      simp only [← Finset.mul_sum] at hsum
      have hbij : ∑ n ∈ Finset.range m, chargeC xstar ustar ((n + (Nfar + 2) : ℕ) : ℤ) =
          ∑ k ∈ Finset.Ico ((Nfar + 2 : ℕ) : ℤ) ((m + Nfar + 2 : ℕ) : ℤ), chargeC xstar ustar k :=
        Finset.sum_bij (fun n _ => ((n + (Nfar + 2) : ℕ) : ℤ))
          (fun n hn => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hn; omega))
          (fun _ _ _ _ h => by omega)
          (fun k hk => ⟨(k - (Nfar + 2 : ℕ)).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
            by rw [Finset.mem_Ico] at hk; omega⟩)
          (fun _ _ => rfl)
      rw [hbij] at hsum
      simp only [sub_zero]
      linarith [hC_sum_le ((Nfar + 2 : ℕ) : ℤ) ((m + Nfar + 2 : ℕ) : ℤ)]
  -- Deduce `Price xstar ustar sigma` from monotone convergence of `∑ chargeC` + `chargeJ_tendsto_zero`!
  have hS_C_bdd : BddAbove (Set.range fun p : ℕ × ℕ => ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC xstar ustar k) :=
    ⟨sigma, by rintro _ ⟨p, rfl⟩; exact hC_sum_le _ _⟩
  have hmono_C : Monotone (fun p : ℕ × ℕ => ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC xstar ustar k) :=
    fun p q hpq => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (by have := hpq.1; omega) (by have := hpq.2; omega))
      fun k _ _ => chargeC_nonneg hhard_star hcap_star k
  set estar : ℝ := ⨆ p : ℕ × ℕ, ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC xstar ustar k
  have htend_C : Tendsto (fun p : ℕ × ℕ => ∑ k ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC xstar ustar k)
      atTop (nhds estar) := tendsto_atTop_ciSup hmono_C hS_C_bdd
  have hestar_le : estar ≤ sigma := ciSup_le fun p => hC_sum_le _ _
  obtain ⟨hjL, hjR⟩ := chargeJ_tendsto_zero hhard_star hcap_star ht_star
    (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩)
  have hJ1 : Tendsto (fun p : ℕ × ℕ => chargeJ xstar ustar ((p.2 : ℤ) - 1)) atTop (nhds 0) := by
    have hf : Tendsto (fun p : ℕ × ℕ => p.2 - 1) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact eventually_atTop.mpr ⟨(0, m + 1), fun p hp => by have := hp.2; omega⟩
    refine (hjR.comp hf).congr' ?_
    filter_upwards [eventually_ge_atTop (0, 1)] with p hp
    dsimp only [Function.comp_def]; congr 1; have := hp.2; omega
  have hJ0 : Tendsto (fun p : ℕ × ℕ => chargeJ xstar ustar (-(p.1 : ℤ) - 1)) atTop (nhds 0) :=
    hjL.comp (by rw [tendsto_atTop]; intro m; exact eventually_atTop.mpr ⟨(m, 0), fun p hp => hp.1⟩)
  have hp_estar : Price xstar ustar estar := by
    refine ⟨hhard_star, ?_⟩
    have hlim := (htend_C.sub hJ1).add hJ0
    simp only [sub_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0, 0)] with p _
    have := sum_chargeC_eq xstar ustar (by omega : -(p.1 : ℤ) ≤ (p.2 : ℤ)); linarith
  have hestar_ge : sigma ≤ estar := csInf_le ds_bddBelow ⟨xstar, ustar, hp_estar, ht_star⟩
  have hestar_eq : estar = sigma := le_antisymm hestar_le hestar_ge
  exact ⟨φ, xstar, ustar, hφ_mono, hlim, hestar_eq ▸ hp_estar, ht_star, hcap_star⟩

/-! ### `IsLeast ds sigma`, `(U15)`, and `run_lemma` -/

lemma ds_isLeast : IsLeast ds sigma := by
  refine ⟨?_, fun _ he => csInf_le ds_bddBelow he⟩
  have hseq : ∀ n : ℕ, ∃ x u e, Price x u e ∧ Tail x u (1 / 2) hVal 1 0 ∧
      (∀ k, |u k| ≤ Real.sqrt (3 / 8)) ∧ e < sigma + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨e, ⟨x, u, hp, ht⟩, hlt⟩ := exists_lt_of_csInf_lt ds_nonempty
      (show sigma < sigma + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    obtain ⟨x', u', e', d', hp', ht', hd', hcap', hle', _⟩ :=
      exists_cap_del hp ht (by rw [abs_of_pos hVal_pos, Real.lt_sqrt hVal_pos.le]; nlinarith [hVal_sq])
        (by rw [abs_zero]; positivity)
    have hd0 : d' = 0 := by simpa using hd'
    rw [hd0] at ht'
    exact ⟨x', u', e', hp', ht', hcap', hle'.trans_lt hlt⟩
  choose x0 u0 e0 hp0 ht0 hcap0 hlt0 using hseq
  have hbad_ex : ∀ n : ℕ, ∃ j : ℤ, isBad (1 / 100) (x0 n) (u0 n) j := fun n => by
    obtain ⟨j, _, _, h3, h4⟩ := exists_bad_edge_of_diff_tails (ht0 n)
      (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1 / 10)
    exact ⟨j, fun hS => by rcases h3 with h | h | h; linarith [hS.1]; linarith [hS.2.1]; linarith [hS.2.2],
      fun hD => by rcases h4 with h | h | h | h; linarith [hD.1]; linarith [hD.2.1]; linarith [hD.2.2.1]; linarith [hD.2.2.2]⟩
  choose j0 hj0 using hbad_ex
  let s : ℕ → ℤ := fun n => 2 * (j0 n / 2)
  let x : ℕ → ℤ → ℝ := fun n k => x0 n (k + s n) - x0 n (s n)
  let u : ℕ → ℤ → ℝ := fun n k => u0 n (k + s n)
  have hhe : ∀ n, Price (x n) (u n) (e0 n) := fun n => by
    simpa only [← sub_eq_add_neg] using price_hshift (price_ishift (hp0 n) (s n)) (-x0 n (s n))
  have hht : ∀ n, Tail (x n) (u n) (1 / 2) hVal 1 0 := fun n => by
    have h1 := tail_ishift (ht0 n) (s n)
    have hgap_eq : ∀ k : ℤ, gap (x n) k = gap (fun i => x0 n (i + s n)) k := fun k => by
      unfold gap; dsimp only [x]; ring
    exact ⟨h1.1.congr fun k => by rw [hgap_eq], h1.2.congr fun k => by rw [hgap_eq]⟩
  have hhc : ∀ n k, |u n k| ≤ Real.sqrt (3 / 8) := fun n k => hcap0 n (k + s n)
  have he_lim : Tendsto e0 atTop (nhds sigma) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add sigma)
      (fun n => csInf_le ds_bddBelow ⟨x0 n, u0 n, hp0 n, ht0 n⟩)
      (fun n => (hlt0 n).le)
  have hloc : ∀ n, ∃ j : ℤ, isBad (1 / 100) (x n) (u n) j ∧ |j| ≤ (1 : ℤ) := fun n => by
    refine ⟨j0 n - s n, ?_, abs_le.mpr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩⟩
    have hg_eq : gap (x n) (j0 n - s n) = gap (x0 n) (j0 n) := by
      unfold gap; dsimp [x]; rw [show j0 n - s n + 1 + s n = j0 n + 1 by omega, show j0 n - s n + s n = j0 n by omega]; ring
    have hu_eq : ∀ t : ℤ, u n (j0 n - s n + t) = u0 n (j0 n + t) := fun t => by
      dsimp [u]; congr 1; omega
    have h1 := hj0 n
    unfold isBad isGoodS isGoodD at h1 ⊢
    rw [hg_eq, show u n (j0 n - s n) = u0 n (j0 n) by simpa using hu_eq 0,
        show u n (j0 n - s n + 1) = u0 n (j0 n + 1) by exact hu_eq 1]
    exact h1
  obtain ⟨_, xstar, ustar, _, _, hp_star, ht_star, _⟩ :=
    ds_subseq_limit x u e0 hhe hht hhc he_lim (fun n => by dsimp [x]; ring) hloc
  exact ⟨xstar, ustar, hp_star, ht_star⟩

/-- `(U15)` uniform exit marker for `DS` chains with `∀ k, |u k| ≤ √(3/8)`. -/
lemma u15_exit_marker :
    ∃ (K : ℕ) (α ε₀ : ℝ), 0 < α ∧ 0 < ε₀ ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + ε₀ →
        ∀ j : ℤ, isBad (1 / 100) x u j →
          (∀ k : ℤ, j + (K : ℤ) ≤ k → |u k| ≤ δ₀ ∧ |gap x k - 1| ≤ 1 / 40) ∧
          α ≤ u (j + (K : ℤ)) := by
  obtain ⟨R, εR, hεR, hfar⟩ := ds_far_good (δ := 1 / 200) (by norm_num) (by norm_num)
  obtain ⟨B, ε₁, hε₁, hdiam⟩ := ds_bad_diam_bound
  set K : ℕ := R + B + 1
  -- Prove `∃ α > 0, ∃ ε₀ ∈ (0, min εR ε₁], ∀ ... α ≤ u (j + K)` by contradiction using `ds_subseq_limit` + `opt_u_pos`!
  have hex_alpha : ∃ (α ε₀ : ℝ), 0 < α ∧ 0 < ε₀ ∧ ε₀ ≤ min εR ε₁ ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + ε₀ →
        ∀ j : ℤ, isBad (1 / 100) x u j → α ≤ u (j + (K : ℤ)) := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ x u e j, Price x u e ∧ Tail x u (1 / 2) hVal 1 0 ∧
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) ∧ e ≤ sigma + min (min εR ε₁) (1 / ((n : ℝ) + 1)) ∧
        isBad (1 / 100) x u j ∧ u (j + (K : ℤ)) < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨x, u, e, hp, ht, hc, he, j, hj, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (min (min εR ε₁) (1 / ((n : ℝ) + 1))) (by positivity)
        (lt_min (lt_min hεR hε₁) (by positivity)) (min_le_left _ _)
      exact ⟨x, u, e, j, hp, ht, hc, he, hj, hlt⟩
    choose x0 u0 e0 j0 hp0 ht0 hcap0 he0 hj0 hlt0 using hseq
    let s : ℕ → ℤ := fun n => 2 * (j0 n / 2)
    let x : ℕ → ℤ → ℝ := fun n k => x0 n (k + s n) - x0 n (s n)
    let u : ℕ → ℤ → ℝ := fun n k => u0 n (k + s n)
    let r : ℕ → ℤ := fun n => j0 n - s n
    have hhe : ∀ n, Price (x n) (u n) (e0 n) := fun n => by
      simpa only [← sub_eq_add_neg] using price_hshift (price_ishift (hp0 n) (s n)) (-x0 n (s n))
    have hht : ∀ n, Tail (x n) (u n) (1 / 2) hVal 1 0 := fun n => by
      have h1 := tail_ishift (ht0 n) (s n)
      have hgap_eq : ∀ k : ℤ, gap (x n) k = gap (fun i => x0 n (i + s n)) k := fun k => by
        unfold gap; dsimp only [x]; ring
      exact ⟨h1.1.congr fun k => by rw [hgap_eq], h1.2.congr fun k => by rw [hgap_eq]⟩
    have he_lim : Tendsto e0 atTop (nhds sigma) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add sigma)
        (fun n => csInf_le ds_bddBelow ⟨x0 n, u0 n, hp0 n, ht0 n⟩)
        (fun n => (he0 n).trans (by
          have := min_le_right (min εR ε₁) (1 / ((n : ℝ) + 1))
          rw [one_div] at this ⊢; linarith))
    have hloc : ∀ n, ∃ j : ℤ, isBad (1 / 100) (x n) (u n) j ∧ |j| ≤ (1 : ℤ) := fun n => by
      refine ⟨r n, ?_, abs_le.mpr ⟨by dsimp [r, s]; omega, by dsimp [r, s]; omega⟩⟩
      have hg_eq : gap (x n) (r n) = gap (x0 n) (j0 n) := by
        unfold gap; dsimp [x, r]; rw [show j0 n - s n + 1 + s n = j0 n + 1 by omega, show j0 n - s n + s n = j0 n by omega]; ring
      unfold isBad isGoodS isGoodD at hj0 ⊢
      rw [hg_eq, show u n (r n) = u0 n (j0 n) by dsimp [u, r]; congr 1; omega,
          show u n (r n + 1) = u0 n (j0 n + 1) by dsimp [u, r]; congr 1; omega]
      exact hj0 n
    obtain ⟨φ, xstar, ustar, hφ, hlim, hp_star, ht_star, _⟩ :=
      ds_subseq_limit x u e0 hhe hht (fun n k => hcap0 n (k + s n)) he_lim (fun n => by dsimp [x]; ring) hloc
    -- Pigeonhole on `r (φ n) ∈ {0, 1}`!
    obtain ⟨r0, _, hfreq⟩ : ∃ r0 : ℤ, (r0 = 0 ∨ r0 = 1) ∧ ∀ N : ℕ, ∃ n ≥ N, r (φ n) = r0 := by
      by_cases h0 : ∀ N : ℕ, ∃ n ≥ N, r (φ n) = 0
      · exact ⟨0, Or.inl rfl, h0⟩
      · push Not at h0; obtain ⟨N0, hN0⟩ := h0
        exact ⟨1, Or.inr rfl, fun N => ⟨max N N0, le_max_left _ _, by
          have := hN0 (max N N0) (le_max_right _ _)
          have hbd : r (φ (max N N0)) = 0 ∨ r (φ (max N N0)) = 1 := by dsimp [r, s]; omega
          exact hbd.resolve_left this⟩⟩
    have hu_le0 : ustar (r0 + (K : ℤ)) ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hlim (r0 + (K : ℤ))).2 (ustar (r0 + (K : ℤ)) / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (ustar (r0 + (K : ℤ)) / 2) (by linarith)
      obtain ⟨n, hn, hrn⟩ := hfreq (max N1 N2)
      have h1 := hN1 n (le_trans (le_max_left _ _) hn)
      have h2 := hN2 (φ n) (le_trans (le_trans (le_max_right _ _) hn) (hφ.id_le n))
      rw [Real.dist_eq] at h1 h2; simp only [sub_zero] at h2
      have hlt := hlt0 (φ n)
      have heq : u (φ n) (r0 + (K : ℤ)) = u0 (φ n) (j0 (φ n) + (K : ℤ)) := by
        dsimp [u]; rw [← hrn]; congr 1; dsimp [r]; omega
      rw [heq] at h1
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    exact absurd (opt_u_pos hp_star ht_star (r0 + (K : ℤ))) (not_lt.mpr hu_le0)
  obtain ⟨α, ε₀, hα, hε₀, hε_le, hbd⟩ := hex_alpha
  refine ⟨K, α, ε₀, hα, hε₀, fun x u e hp ht hcap he j hj => ?_⟩
  have hεR' : e ≤ sigma + εR := he.trans (by linarith [hε_le.trans (min_le_left εR ε₁)])
  have hε₁' : e ≤ sigma + ε₁ := he.trans (by linarith [hε_le.trans (min_le_right εR ε₁)])
  refine ⟨fun k hk => ?_, hbd x u e hp ht hcap he j hj⟩
  have hSk := (hfar x u e hp ht hcap hεR').1 k fun j' hj' => by
    have hd := (hdiam x u e hp ht hcap hε₁').2.1 j' j hj' hj
    have := (abs_le.mp hd).2; dsimp [K] at hk; omega
  exact ⟨hSk.2.1.le.trans (by unfold δ₀; norm_num), hSk.1.le.trans (by norm_num)⟩

end GeoHardJunction




