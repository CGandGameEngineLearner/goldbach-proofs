import Mathlib
import Conjectures.TriangleLogSaving.Nf01.Aux1

noncomputable section

namespace Nf01Proof

open Finset Filter MeasureTheory Set
open scoped Classical

/-! ### Section 4: Block partition and equidistribution -/

def blkPt (L_int R_int W j : ℕ) : ℕ :=
  if j < (R_int - L_int) / W then L_int + j * W else R_int

lemma blkPt_zero {L_int R_int W : ℕ} (hN : 0 < (R_int - L_int) / W) :
    blkPt L_int R_int W 0 = L_int := by
  simp [blkPt, hN]

lemma blkPt_end (L_int R_int W : ℕ) :
    blkPt L_int R_int W ((R_int - L_int) / W) = R_int := by
  simp [blkPt]

lemma blkPt_step_bounds {L_int R_int W j : ℕ} (hW : 0 < W)
    (hj : j < (R_int - L_int) / W) :
    W ≤ blkPt L_int R_int W (j + 1) - blkPt L_int R_int W j ∧
    blkPt L_int R_int W (j + 1) - blkPt L_int R_int W j ≤ 2 * W := by
  set N := (R_int - L_int) / W
  have hptj : blkPt L_int R_int W j = L_int + j * W := by simp [blkPt, N, hj]
  rw [hptj]
  by_cases hj1 : j + 1 < N
  · have hptj1 : blkPt L_int R_int W (j + 1) = L_int + (j + 1) * W := by simp [blkPt, N, hj1]
    rw [hptj1]
    have hdiff : L_int + (j + 1) * W - (L_int + j * W) = W := by
      rw [add_mul, one_mul]; omega
    omega
  · have hj_eq : j + 1 = N := by omega
    have hptj1 : blkPt L_int R_int W (j + 1) = R_int := by simp [blkPt, N, hj_eq]
    rw [hptj1]
    have hLR : L_int < R_int := by
      by_contra h
      have h0 : R_int - L_int = 0 := by omega
      simp [N, h0] at hj
    have hdiv := Nat.div_add_mod (R_int - L_int) W
    have hmod := Nat.mod_lt (R_int - L_int) hW
    have hNW : N * W ≤ R_int - L_int := Nat.div_mul_le_self (R_int - L_int) W
    have hNW_ub : R_int - L_int < (N + 1) * W := by
      rw [add_mul, one_mul]
      have : N * W + (R_int - L_int) % W = R_int - L_int := by
        rw [mul_comm]; exact hdiv
      omega
    have hle1 : L_int + j * W + W ≤ R_int := by
      have h1 : (j + 1) * W = N * W := by rw [hj_eq]
      rw [add_mul, one_mul] at h1
      omega
    have hle2 : R_int ≤ L_int + j * W + 2 * W := by
      have h1 : (j + 2) * W = (N + 1) * W := by rw [← hj_eq]
      rw [add_mul] at h1
      omega
    omega

lemma blkPt_strictMono {L_int R_int W : ℕ} (hW : 0 < W) :
    StrictMonoOn (blkPt L_int R_int W) (Set.Iic ((R_int - L_int) / W)) := by
  intro i hi j hj hij
  simp only [Set.mem_Iic] at hi hj
  have hstep : ∀ k < (R_int - L_int) / W, blkPt L_int R_int W k < blkPt L_int R_int W (k + 1) := by
    intro k hk
    have hb := (blkPt_step_bounds hW hk).1
    omega
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; exact hstep i (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hstep m (by omega))

lemma blkPt_mono {L_int R_int W : ℕ} (hW : 0 < W) {i j : ℕ}
    (hj : j ≤ (R_int - L_int) / W) (hij : i ≤ j) :
    blkPt L_int R_int W i ≤ blkPt L_int R_int W j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (blkPt_strictMono hW (Set.mem_Iic.mpr (hij.trans hj)) (Set.mem_Iic.mpr hj) hlt).le

lemma biUnion_blk_eq_Ico {L_int R_int W : ℕ} (hW : 0 < W) (hLR : W ≤ R_int - L_int) :
    (Finset.range ((R_int - L_int) / W)).biUnion
      (fun j => Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))) =
      Finset.Ico L_int R_int := by
  set N := (R_int - L_int) / W
  have hNpos : 0 < N := Nat.div_pos hLR hW
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, hq1, hq2⟩
    have h1 : L_int ≤ blkPt L_int R_int W j := by
      conv_lhs => rw [← blkPt_zero hNpos]
      exact blkPt_mono (L_int := L_int) (R_int := R_int) hW (by dsimp [N] at hj; omega) (Nat.zero_le j)
    have h2 : blkPt L_int R_int W (j + 1) ≤ R_int := by
      conv_rhs => rw [← blkPt_end L_int R_int W]
      exact blkPt_mono (L_int := L_int) (R_int := R_int) hW le_rfl (by dsimp [N] at hj; omega)
    omega
  · rintro ⟨hq1, hq2⟩
    let j := min ((q - L_int) / W) (N - 1)
    refine ⟨j, by omega, ?_, ?_⟩
    · have hjN : j < N := by omega
      rw [show blkPt L_int R_int W j = L_int + j * W by simp [blkPt, N, hjN]]
      have hmul : j * W ≤ (q - L_int) / W * W := Nat.mul_le_mul_right W (min_le_left _ _)
      have hdiv := Nat.div_mul_le_self (q - L_int) W
      omega
    · by_cases hlt : (q - L_int) / W < N - 1
      · have hj_eq : j = (q - L_int) / W := min_eq_left (by omega)
        have hj1 : j + 1 < N := by omega
        rw [show blkPt L_int R_int W (j + 1) = L_int + (j + 1) * W by simp [blkPt, N, hj1], hj_eq]
        have hdiv := Nat.div_add_mod (q - L_int) W
        have hmod := Nat.mod_lt (q - L_int) hW
        rw [add_mul, one_mul, mul_comm ((q - L_int) / W) W]
        omega
      · have hj_eq : j = N - 1 := min_eq_right (by omega)
        have hj1 : j + 1 = N := by omega
        rw [show blkPt L_int R_int W (j + 1) = R_int by simp [blkPt, N, hj1]]
        exact hq2

lemma blk_pairwiseDisjoint {L_int R_int W : ℕ} (hW : 0 < W) :
    Set.PairwiseDisjoint (Finset.range ((R_int - L_int) / W) : Set ℕ)
      (fun j => Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))) := by
  intro i hi j hj hne
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro q h1 h2
  rw [Finset.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blkPt_mono hW (by omega : j ≤ (R_int - L_int) / W) (by omega : i + 1 ≤ j)
    omega
  · have := blkPt_mono hW (by omega : i ≤ (R_int - L_int) / W) (by omega : j + 1 ≤ i)
    omega

lemma card_touch_sdiff_all_le_four {N : ℕ} {pt : ℕ → ℕ}
    (hmono : StrictMonoOn pt (Set.Iic N)) (l t : ℝ) :
    ((Finset.range N).filter (fun j =>
      ((pt j : ℝ) ≤ t ∧ l ≤ (pt (j + 1) : ℝ)) ∧
      ¬ (l < (pt j : ℝ) ∧ (pt (j + 1) : ℝ) < t))).card ≤ 4 := by
  have hsub : (Finset.range N).filter (fun j =>
      ((pt j : ℝ) ≤ t ∧ l ≤ (pt (j + 1) : ℝ)) ∧
      ¬ (l < (pt j : ℝ) ∧ (pt (j + 1) : ℝ) < t)) ⊆
    ((Finset.range N).filter (fun j => (pt j : ℝ) ≤ l ∧ l ≤ (pt (j + 1) : ℝ))) ∪
    ((Finset.range N).filter (fun j => (pt j : ℝ) ≤ t ∧ t ≤ (pt (j + 1) : ℝ))) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
    rcases not_and_or.mp hj.2.2 with h1 | h2
    · exact Or.inl ⟨hj.1, le_of_not_gt h1, hj.2.1.2⟩
    · exact Or.inr ⟨hj.1, hj.2.1.1, le_of_not_gt h2⟩
  have hpt_at_most_two : ∀ x : ℝ,
      ((Finset.range N).filter (fun j => (pt j : ℝ) ≤ x ∧ x ≤ (pt (j + 1) : ℝ))).card ≤ 2 := by
    intro x
    set S := (Finset.range N).filter (fun j => (pt j : ℝ) ≤ x ∧ x ≤ (pt (j + 1) : ℝ))
    by_cases hne : S.Nonempty
    · let j₀ := S.min' hne
      have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
      have hSsub : S ⊆ {j₀, j₀ + 1} := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton]
        have hge : j₀ ≤ j := Finset.min'_le S j hj
        by_contra hnot
        push_neg at hnot
        have hjge2 : j₀ + 1 < j := by omega
        simp only [S, Finset.mem_filter, Finset.mem_range] at hj hj₀
        have hlt := hmono (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hjge2
        have hltR : (pt (j₀ + 1) : ℝ) < (pt j : ℝ) := by exact_mod_cast hlt
        linarith
      exact (Finset.card_le_card hSsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  calc _ ≤ (((Finset.range N).filter (fun j => (pt j : ℝ) ≤ l ∧ l ≤ (pt (j + 1) : ℝ))) ∪
            ((Finset.range N).filter (fun j => (pt j : ℝ) ≤ t ∧ t ≤ (pt (j + 1) : ℝ)))).card :=
          Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add (hpt_at_most_two l) (hpt_at_most_two t)
    _ = 4 := rfl

lemma equidistribution_of_block_targets
    {X D L_int R_int W : ℕ} {L lo hi : ℝ} {Q : Finset ℕ}
    (hD : 1 ≤ D) (hW : 0 < W) (hLR : W ≤ R_int - L_int)
    (hlo_eq : (L_int : ℝ) = lo) (hlo2 : 2 ≤ lo) (hhi_lt : hi < (R_int : ℝ))
    (hL_pos : 0 < L) (hlog_lo : L / 2 ≤ Real.log lo)
    (hQ_sub : Q ⊆ Finset.Ico L_int R_int)
    (hQ_cop : ∀ q ∈ Q, q.Coprime (Nat.lcmUpto D))
    (hQ_cell : ∀ j < (R_int - L_int) / W, ∀ a ∈ Finset.range (Nat.lcmUpto D),
      a.Coprime (Nat.lcmUpto D) →
      ((Q ∩ Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))).filter
        (fun q => q % Nat.lcmUpto D = a)).card =
        ⌊(∫ y in (L_int : ℝ)..(blkPt L_int R_int W (j + 1) : ℝ), 1 / Real.log y) /
          ((Nat.lcmUpto D).totient : ℝ)⌋₊ -
        ⌊(∫ y in (L_int : ℝ)..(blkPt L_int R_int W j : ℝ), 1 / Real.log y) /
          ((Nat.lcmUpto D).totient : ℝ)⌋₊)
    (herr_dom : (16 * (W : ℝ)) / L + 5 * ((Nat.lcmUpto D : ℕ) : ℝ) ≤ Real.sqrt X * L ^ 2) :
    ∀ d ∈ Finset.Icc 1 D, ∀ a < d,
      ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
        let V := Q.filter fun q => q % d = a ∧
          (l < (q : ℝ) ∨ (e = true ∧ l = q)) ∧ ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))
        let main := if Nat.Coprime a d then (∫ y in l..t, 1 / Real.log y) / (Nat.totient d : ℝ) else 0
        |(V.card : ℝ) - main| ≤ Real.sqrt X * L ^ 2 := by
  set M := Nat.lcmUpto D
  set N := (R_int - L_int) / W
  set pt := blkPt L_int R_int W
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  have hphiM_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hNpos : 0 < N := Nat.div_pos hLR hW
  have hpt0 : pt 0 = L_int := blkPt_zero hNpos
  have hptN : pt N = R_int := blkPt_end L_int R_int W
  have hstrict : StrictMonoOn pt (Set.Iic N) := blkPt_strictMono hW
  let T_cum : ℕ → ℕ := fun j =>
    ⌊(∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ)⌋₊
  have hT_mono : ∀ i j, i ≤ j → j ≤ N → T_cum i ≤ T_cum j := by
    intro i j hij hjN
    apply Nat.floor_mono
    refine div_le_div_of_nonneg_right ?_ hphiM_pos.le
    have hL_le_i : (L_int : ℝ) ≤ (pt i : ℝ) := by
      have h0 : L_int ≤ pt i := by
        rw [← hpt0]
        exact blkPt_mono hW (hij.trans hjN) (Nat.zero_le i)
      exact_mod_cast h0
    have hi_le_j : (pt i : ℝ) ≤ (pt j : ℝ) := by
      exact_mod_cast blkPt_mono hW hjN hij
    have h1 := intervalIntegrable_one_div_log (by linarith : 1 < (L_int : ℝ)) hL_le_i
    have h2 := intervalIntegrable_one_div_log (by linarith : 1 < (pt i : ℝ)) hi_le_j
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    linarith [integral_one_div_log_nonneg (by linarith : 1 < (pt i : ℝ)) hi_le_j]
  intro d hd a ha l t hlo_l hlt ht_hi e f
  dsimp only
  set V := Q.filter fun q => q % d = a ∧
    (l < (q : ℝ) ∨ (e = true ∧ l = q)) ∧ ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))
  have hdM : d ∣ M := dvd_lcmUpto_of_mem_Icc hd
  by_cases hcop : Nat.Coprime a d
  · rw [if_pos hcop]
    have hd_pos : 0 < d := by rw [Finset.mem_Icc] at hd; omega
    have hphid_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    let F := (Finset.range M).filter (fun a' => a'.Coprime M ∧ a' % d = a)
    have hFcard : (F.card : ℝ) = (M.totient : ℝ) / (d.totient : ℝ) := by
      have hnat := card_coprime_fiber hMpos hdM ha hcop
      have hcast : (F.card : ℝ) * (d.totient : ℝ) = (M.totient : ℝ) := by exact_mod_cast hnat
      exact eq_div_of_mul_eq hphid_pos.ne' hcast
    have hF_le_M : (F.card : ℝ) ≤ (M : ℝ) := by
      have : F.card ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact_mod_cast this
    -- Count of Q in Blk j with q % d = a equals F.card * (T_cum (j+1) - T_cum j)
    let blkCnt : ℕ → ℕ := fun j =>
      ((Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % d = a)).card
    have hblkCnt_eq : ∀ j < N, blkCnt j = F.card * (T_cum (j + 1) - T_cum j) := by
      intro j hj
      have hpart : (Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % d = a) =
          F.biUnion (fun a' =>
            (Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a')) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_biUnion, F, Finset.mem_range, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hqQ, hqB⟩, hqd⟩
          refine ⟨q % M, ⟨Nat.mod_lt q hMpos, ?_, ?_⟩, ⟨hqQ, hqB⟩, rfl⟩
          · exact (coprime_mod_left_iff.mpr (hQ_cop q hqQ))
          · rw [Nat.mod_mod_of_dvd q hdM, hqd]
        · rintro ⟨a', ⟨_, _, ha'd⟩, ⟨hqQ, hqB⟩, hqM⟩
          refine ⟨⟨hqQ, hqB⟩, ?_⟩
          rw [← Nat.mod_mod_of_dvd q hdM, hqM, ha'd]
      have hdisjF : Set.PairwiseDisjoint (F : Set ℕ)
          (fun a' => (Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a')) := by
        intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      dsimp only [blkCnt]
      rw [hpart, Finset.card_biUnion hdisjF]
      have heach : ∀ a' ∈ F,
          ((Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a')).card =
          T_cum (j + 1) - T_cum j := by
        intro a' ha'
        simp only [F, Finset.mem_filter] at ha'
        exact hQ_cell j hj a' ha'.1 ha'.2.1
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    have hblkCnt_ub : ∀ j < N, (blkCnt j : ℝ) ≤ 4 * (W : ℝ) / L + (F.card : ℝ) := by
      intro j hj
      rw [hblkCnt_eq j hj, Nat.cast_mul, Nat.cast_sub (hT_mono j (j + 1) (Nat.le_succ j) hj)]
      have hL_le_j : (L_int : ℝ) ≤ (pt j : ℝ) := by
        have h0 : L_int ≤ pt j := by
          rw [← hpt0]
          exact blkPt_mono (L_int := L_int) (R_int := R_int) hW (by dsimp [N] at hj; omega) (Nat.zero_le j)
        exact_mod_cast h0
      have hj_le_j1 : (pt j : ℝ) ≤ (pt (j + 1) : ℝ) := by
        exact_mod_cast blkPt_mono hW hj (Nat.le_succ j)
      have hI_diff : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) -
          (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) =
          ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y := by
        have h1 := intervalIntegrable_one_div_log (by linarith : 1 < (L_int : ℝ)) hL_le_j
        have h2 := intervalIntegrable_one_div_log (by linarith : 1 < (pt j : ℝ)) hj_le_j1
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hI_le : ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y ≤ 4 * (W : ℝ) / L := by
        have h1 := integral_one_div_log_le (by linarith : 1 < (pt j : ℝ)) hj_le_j1
        have hstep : (pt (j + 1) : ℝ) - (pt j : ℝ) ≤ 2 * (W : ℝ) := by
          have hb := (blkPt_step_bounds hW hj).2
          have hle : pt j ≤ pt (j + 1) := blkPt_mono hW hj (Nat.le_succ j)
          rw [← Nat.cast_sub hle]
          exact_mod_cast hb
        have hlog_ge : L / 2 ≤ Real.log (pt j : ℝ) :=
          hlog_lo.trans (Real.log_le_log (by linarith) (hlo_eq ▸ hL_le_j))
        calc ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y
            ≤ ((pt (j + 1) : ℝ) - (pt j : ℝ)) / Real.log (pt j : ℝ) := h1
          _ ≤ (2 * (W : ℝ)) / (L / 2) := by
              refine div_le_div₀ (by positivity) hstep (by positivity) hlog_ge
          _ = 4 * (W : ℝ) / L := by ring
      have hfl1 : (T_cum (j + 1) : ℝ) ≤
          (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) :=
        Nat.floor_le (div_nonneg (integral_one_div_log_nonneg (by linarith) (hL_le_j.trans hj_le_j1))
          hphiM_pos.le)
      have hfl2 : (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ) - 1 <
          (T_cum j : ℝ) := Nat.sub_one_lt_floor _
      have hdiff_le : (T_cum (j + 1) : ℝ) - (T_cum j : ℝ) ≤
          (4 * (W : ℝ) / L) / (M.totient : ℝ) + 1 := by
        have : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) -
            (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ) =
            (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) := by
          rw [← sub_div, hI_diff]
        have hdiv_le : (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) ≤
            (4 * (W : ℝ) / L) / (M.totient : ℝ) :=
          div_le_div_of_nonneg_right hI_le hphiM_pos.le
        linarith
      have hFmul : (F.card : ℝ) * ((4 * (W : ℝ) / L) / (M.totient : ℝ) + 1) ≤
          4 * (W : ℝ) / L + (F.card : ℝ) := by
        rw [mul_add, mul_one, hFcard]
        have h1 : (M.totient : ℝ) / (d.totient : ℝ) * ((4 * (W : ℝ) / L) / (M.totient : ℝ)) =
            (4 * (W : ℝ) / L) / (d.totient : ℝ) := by
          field_simp [hphiM_pos.ne', hphid_pos.ne']
        rw [h1]
        have hd1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
        have hdiv1 : (4 * (W : ℝ) / L) / (d.totient : ℝ) ≤ 4 * (W : ℝ) / L :=
          div_le_self (by positivity) hd1
        linarith
      exact (mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)).trans hFmul
    -- Partition V across blocks S_all and S_touch
    let S_all := (Finset.range N).filter (fun j => l < (pt j : ℝ) ∧ (pt (j + 1) : ℝ) < t)
    let S_touch := (Finset.range N).filter (fun j => (pt j : ℝ) ≤ t ∧ l ≤ (pt (j + 1) : ℝ))
    have hSsub : S_all ⊆ S_touch := by
      intro j hj
      simp only [S_all, S_touch, Finset.mem_filter] at hj ⊢
      have hj_le : (pt j : ℝ) ≤ (pt (j + 1) : ℝ) := by
        exact_mod_cast blkPt_mono hW (Finset.mem_range.mp hj.1) (Nat.le_succ j)
      exact ⟨hj.1, by linarith, by linarith⟩
    have hV_ge : ∑ j ∈ S_all, blkCnt j ≤ V.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
        simp only [S_all, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at hj hqj
        simp only [V, Finset.mem_filter]
        refine ⟨hqj.1.1, hqj.2, Or.inl ?_, Or.inl ?_⟩
        · have : (pt j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqj.1.2.1
          linarith
        · have : (q : ℝ) < (pt (j + 1) : ℝ) := by exact_mod_cast hqj.1.2.2
          linarith
      · intro i hi j hj hne
        have hd_ij := blk_pairwiseDisjoint hW
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) hne
        exact hd_ij.mono
          (Finset.filter_subset _ _ |>.trans Finset.inter_subset_right)
          (Finset.filter_subset _ _ |>.trans Finset.inter_subset_right)
    have hV_le : V.card ≤ ∑ j ∈ S_touch, blkCnt j := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro q hq
        simp only [V, Finset.mem_filter] at hq
        have hqIco : q ∈ Finset.Ico L_int R_int := hQ_sub hq.1
        rw [← biUnion_blk_eq_Ico hW hLR, Finset.mem_biUnion] at hqIco
        rcases hqIco with ⟨j, hj, hqB⟩
        rw [Finset.mem_biUnion]
        refine ⟨j, ?_, ?_⟩
        · simp only [S_touch, Finset.mem_filter]
          rw [Finset.mem_Ico] at hqB
          have hq_ge : l ≤ (q : ℝ) := by
            rcases hq.2.2.1 with h1 | ⟨_, h2⟩ <;> linarith
          have hq_le : (q : ℝ) ≤ t := by
            rcases hq.2.2.2 with h1 | ⟨_, h2⟩ <;> linarith
          have hb1 : (pt j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqB.1
          have hb2 : (q : ℝ) < (pt (j + 1) : ℝ) := by exact_mod_cast hqB.2
          exact ⟨hj, by linarith, by linarith⟩
        · simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨⟨hq.1, hqB⟩, hq.2.1⟩
      · intro i hi j hj hne
        have hd_ij := blk_pairwiseDisjoint hW
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) hne
        exact hd_ij.mono
          (Finset.filter_subset _ _ |>.trans Finset.inter_subset_right)
          (Finset.filter_subset _ _ |>.trans Finset.inter_subset_right)
    have hsdiff_card : (S_touch \ S_all).card ≤ 4 := by
      have heq : S_touch \ S_all = (Finset.range N).filter (fun j =>
          ((pt j : ℝ) ≤ t ∧ l ≤ (pt (j + 1) : ℝ)) ∧
          ¬ (l < (pt j : ℝ) ∧ (pt (j + 1) : ℝ) < t)) := by
        ext j; simp only [S_touch, S_all, Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [heq]
      exact card_touch_sdiff_all_le_four hstrict l t
    have hsdiff_sum : (∑ j ∈ S_touch \ S_all, (blkCnt j : ℝ)) ≤
        16 * (W : ℝ) / L + 4 * (M : ℝ) := by
      calc ∑ j ∈ S_touch \ S_all, (blkCnt j : ℝ)
          ≤ ∑ _j ∈ S_touch \ S_all, (4 * (W : ℝ) / L + (M : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
            exact (hblkCnt_ub j hjN).trans (by linarith)
        _ = ((S_touch \ S_all).card : ℝ) * (4 * (W : ℝ) / L + (M : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (4 * (W : ℝ) / L + (M : ℝ)) := by
            have h4 : ((S_touch \ S_all).card : ℝ) ≤ 4 := by exact_mod_cast hsdiff_card
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 16 * (W : ℝ) / L + 4 * (M : ℝ) := by ring
    by_cases hne : S_all.Nonempty
    · let j₁ := S_all.min' hne
      let j₂ := S_all.max' hne + 1
      have hj₁_mem : j₁ ∈ S_all := Finset.min'_mem S_all hne
      have hj₂m_mem : S_all.max' hne ∈ S_all := Finset.max'_mem S_all hne
      have hj₁_lt_j₂ : j₁ < j₂ := by
        have := Finset.min'_le S_all _ hj₂m_mem
        omega
      have hj₂_le_N : j₂ ≤ N := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂m_mem).1
        omega
      have hSall_eq : S_all = Finset.Ico j₁ j₂ := by
        ext j
        simp only [Finset.mem_Ico]
        constructor
        · intro hj
          exact ⟨Finset.min'_le S_all j hj, Nat.lt_succ_of_le (Finset.le_max' S_all j hj)⟩
        · rintro ⟨h1, h2⟩
          have hjN : j < N := by omega
          simp only [S_all, Finset.mem_filter, Finset.mem_range] at hj₁_mem hj₂m_mem ⊢
          refine ⟨hjN, ?_, ?_⟩
          · have : (pt j₁ : ℝ) ≤ (pt j : ℝ) := by exact_mod_cast blkPt_mono hW (by omega) h1
            linarith
          · have : (pt (j + 1) : ℝ) ≤ (pt j₂ : ℝ) := by exact_mod_cast blkPt_mono hW hj₂_le_N h2
            linarith
      -- Telescope sum over S_all = Ico j₁ j₂
      have hsum_tel : (∑ j ∈ S_all, (blkCnt j : ℝ)) =
          (F.card : ℝ) * ((T_cum j₂ : ℝ) - (T_cum j₁ : ℝ)) := by
        rw [hSall_eq]
        have hstep : ∀ j ∈ Finset.Ico j₁ j₂,
            (blkCnt j : ℝ) = (F.card : ℝ) * ((T_cum (j + 1) : ℝ) - (T_cum j : ℝ)) := by
          intro j hj
          have hjN : j < N := by rw [Finset.mem_Ico] at hj; omega
          rw [hblkCnt_eq j hjN, Nat.cast_mul, Nat.cast_sub (hT_mono j (j + 1) (Nat.le_succ j) hjN)]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
          sum_Ico_sub_self (fun j => (T_cum j : ℝ)) hj₁_lt_j₂.le]
      -- Compare telescoped sum with integral over [pt j₁, pt j₂]
      have hL_le_j₁ : (L_int : ℝ) ≤ (pt j₁ : ℝ) := by
        have h0 : L_int ≤ pt j₁ := by
          rw [← hpt0]
          exact blkPt_mono (L_int := L_int) (R_int := R_int) hW (by dsimp [N] at hj₂_le_N; omega) (Nat.zero_le j₁)
        exact_mod_cast h0
      have hj₁_le_j₂R : (pt j₁ : ℝ) ≤ (pt j₂ : ℝ) := by
        exact_mod_cast blkPt_mono hW hj₂_le_N hj₁_lt_j₂.le
      have hI_j₁j₂ : (∫ y in (L_int : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) -
          (∫ y in (L_int : ℝ)..(pt j₁ : ℝ), 1 / Real.log y) =
          ∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y := by
        have h1 := intervalIntegrable_one_div_log (by linarith : 1 < (L_int : ℝ)) hL_le_j₁
        have h2 := intervalIntegrable_one_div_log (by linarith : 1 < (pt j₁ : ℝ)) hj₁_le_j₂R
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have htel_err : |(∑ j ∈ S_all, (blkCnt j : ℝ)) -
          (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (d.totient : ℝ)| ≤ (M : ℝ) := by
        rw [hsum_tel]
        have hfl2_le := Nat.floor_le (div_nonneg
          (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) (hL_le_j₁.trans hj₁_le_j₂R))
          hphiM_pos.le)
        have hfl2_gt := Nat.sub_one_lt_floor
          ((∫ y in (L_int : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (M.totient : ℝ))
        have hfl1_le := Nat.floor_le (div_nonneg
          (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) hL_le_j₁)
          hphiM_pos.le)
        have hfl1_gt := Nat.sub_one_lt_floor
          ((∫ y in (L_int : ℝ)..(pt j₁ : ℝ), 1 / Real.log y) / (M.totient : ℝ))
        have hdiff_abs : |((T_cum j₂ : ℝ) - (T_cum j₁ : ℝ)) -
            (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (M.totient : ℝ)| ≤ 1 := by
          rw [← hI_j₁j₂, sub_div, abs_le]
          constructor <;> linarith
        have hmain_eq : (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (d.totient : ℝ) =
            (F.card : ℝ) * ((∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (M.totient : ℝ)) := by
          rw [hFcard]; field_simp [hphiM_pos.ne', hphid_pos.ne']
        rw [hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (F.card : ℝ) * _ ≤ (F.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiff_abs (Nat.cast_nonneg _)
          _ = (F.card : ℝ) := mul_one _
          _ ≤ (M : ℝ) := hF_le_M
      -- Compare integral over [l, t] with integral over [pt j₁, pt j₂]
      have hl_lt_j₁ : l < (pt j₁ : ℝ) := (Finset.mem_filter.mp hj₁_mem).2.1
      have hj₂_lt_t : (pt j₂ : ℝ) < t := (Finset.mem_filter.mp hj₂m_mem).2.2
      have hj₁_sub_l : (pt j₁ : ℝ) - l ≤ 2 * (W : ℝ) := by
        by_cases hj₁0 : j₁ = 0
        · rw [hj₁0, hpt0, hlo_eq] at hl_lt_j₁
          linarith
        · have hj₁m_lt : j₁ - 1 < N := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem).1; omega
          have hj₁m_not : j₁ - 1 ∉ S_all := fun h => by
            have := Finset.min'_le S_all (j₁ - 1) h; omega
          have hpt_le_l : (pt (j₁ - 1) : ℝ) ≤ l := by
            simp only [S_all, Finset.mem_filter, Finset.mem_range] at hj₁m_not
            have h1 : (pt ((j₁ - 1) + 1) : ℝ) < t := by
              rw [Nat.sub_add_cancel (by omega)]; exact hj₁_le_j₂R.trans_lt hj₂_lt_t
            by_contra hgt
            push_neg at hgt
            exact hj₁m_not ⟨hj₁m_lt, hgt, h1⟩
          have hstep := (blkPt_step_bounds hW hj₁m_lt).2
          have hsub_eq : (j₁ - 1) + 1 = j₁ := by omega
          rw [hsub_eq] at hstep
          have hle : pt (j₁ - 1) ≤ pt j₁ := blkPt_mono hW (by omega) (by omega)
          have hstepR : (pt j₁ : ℝ) - (pt (j₁ - 1) : ℝ) ≤ 2 * (W : ℝ) := by
            rw [← Nat.cast_sub hle]; exact_mod_cast hstep
          linarith
      have ht_sub_j₂ : t - (pt j₂ : ℝ) ≤ 2 * (W : ℝ) := by
        by_cases hj₂N : j₂ = N
        · rw [hj₂N, hptN] at hj₂_lt_t
          linarith
        · have hj₂_ltN : j₂ < N := by omega
          have hj₂_not : j₂ ∉ S_all := fun h => by
            have := Finset.le_max' S_all j₂ h; omega
          have ht_le_pt : t ≤ (pt (j₂ + 1) : ℝ) := by
            simp only [S_all, Finset.mem_filter, Finset.mem_range] at hj₂_not
            have h1 : l < (pt j₂ : ℝ) := hl_lt_j₁.trans_le hj₁_le_j₂R
            by_contra hgt
            push_neg at hgt
            exact hj₂_not ⟨hj₂_ltN, h1, hgt⟩
          have hstep := (blkPt_step_bounds hW hj₂_ltN).2
          have hle : pt j₂ ≤ pt (j₂ + 1) := blkPt_mono hW hj₂_ltN (Nat.le_succ j₂)
          have hstepR : (pt (j₂ + 1) : ℝ) - (pt j₂ : ℝ) ≤ 2 * (W : ℝ) := by
            rw [← Nat.cast_sub hle]; exact_mod_cast hstep
          linarith
      have hint_diff :
          0 ≤ (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) -
              (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (d.totient : ℝ) ∧
          (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) -
              (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) / (d.totient : ℝ) ≤
              8 * (W : ℝ) / L := by
        have h1 := intervalIntegrable_one_div_log (by linarith) hl_lt_j₁.le
        have h2 := intervalIntegrable_one_div_log (by linarith) hj₁_le_j₂R
        have h3 := intervalIntegrable_one_div_log (by linarith) hj₂_lt_t.le
        have hsplit : (∫ y in l..t, 1 / Real.log y) - (∫ y in (pt j₁ : ℝ)..(pt j₂ : ℝ), 1 / Real.log y) =
            (∫ y in l..(pt j₁ : ℝ), 1 / Real.log y) + (∫ y in (pt j₂ : ℝ)..t, 1 / Real.log y) := by
          have ha1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
          have ha2 := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_one_div_log (by linarith) (hl_lt_j₁.le.trans hj₁_le_j₂R)) h3
          linarith
        rw [← sub_div, hsplit]
        have ha_nn := integral_one_div_log_nonneg (by linarith) hl_lt_j₁.le
        have hb_nn := integral_one_div_log_nonneg (by linarith) hj₂_lt_t.le
        refine ⟨div_nonneg (by linarith) hphid_pos.le, ?_⟩
        have hlogl : L / 2 ≤ Real.log l := hlog_lo.trans (Real.log_le_log (by linarith) hlo_l)
        have hlogj₂ : L / 2 ≤ Real.log (pt j₂ : ℝ) :=
          hlog_lo.trans (Real.log_le_log (by linarith) (hlo_l.trans (hl_lt_j₁.le.trans hj₁_le_j₂R)))
        have hIa : ∫ y in l..(pt j₁ : ℝ), 1 / Real.log y ≤ 4 * (W : ℝ) / L := by
          calc _ ≤ ((pt j₁ : ℝ) - l) / Real.log l := integral_one_div_log_le (by linarith) hl_lt_j₁.le
            _ ≤ (2 * (W : ℝ)) / (L / 2) := div_le_div₀ (by positivity) hj₁_sub_l (by positivity) hlogl
            _ = 4 * (W : ℝ) / L := by ring
        have hIb : ∫ y in (pt j₂ : ℝ)..t, 1 / Real.log y ≤ 4 * (W : ℝ) / L := by
          calc _ ≤ (t - (pt j₂ : ℝ)) / Real.log (pt j₂ : ℝ) :=
                integral_one_div_log_le (by linarith) hj₂_lt_t.le
            _ ≤ (2 * (W : ℝ)) / (L / 2) := div_le_div₀ (by positivity) ht_sub_j₂ (by positivity) hlogj₂
            _ = 4 * (W : ℝ) / L := by ring
        have hd1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
        calc ((∫ y in l..(pt j₁ : ℝ), 1 / Real.log y) + (∫ y in (pt j₂ : ℝ)..t, 1 / Real.log y)) /
              (d.totient : ℝ)
            ≤ (∫ y in l..(pt j₁ : ℝ), 1 / Real.log y) + (∫ y in (pt j₂ : ℝ)..t, 1 / Real.log y) :=
              div_le_self (by linarith) hd1
          _ ≤ 8 * (W : ℝ) / L := by
              have h8 : 4 * (W : ℝ) / L + 4 * (W : ℝ) / L = 8 * (W : ℝ) / L := by ring
              linarith only [hIa, hIb, h8]
      -- Combine all bounds
      have hV_diff : 0 ≤ (V.card : ℝ) - ∑ j ∈ S_all, (blkCnt j : ℝ) ∧
          (V.card : ℝ) - ∑ j ∈ S_all, (blkCnt j : ℝ) ≤ 16 * (W : ℝ) / L + 4 * (M : ℝ) := by
        have hgeR : ∑ j ∈ S_all, (blkCnt j : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV_ge
        have hleR : (V.card : ℝ) ≤ ∑ j ∈ S_touch, (blkCnt j : ℝ) := by exact_mod_cast hV_le
        have hsum_split : ∑ j ∈ S_touch, (blkCnt j : ℝ) =
            (∑ j ∈ S_all, (blkCnt j : ℝ)) + ∑ j ∈ S_touch \ S_all, (blkCnt j : ℝ) := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hSsub]
        exact ⟨by linarith only [hgeR], by linarith only [hleR, hsum_split, hsdiff_sum]⟩
      have htel_abs := abs_le.mp htel_err
      have hWL_nn : (0 : ℝ) ≤ (W : ℝ) / L := by positivity
      have h8 : 8 * (W : ℝ) / L = 8 * ((W : ℝ) / L) := by ring
      have h16 : 16 * (W : ℝ) / L = 16 * ((W : ℝ) / L) := by ring
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      rw [abs_le]
      constructor
      · linarith only [hV_diff.1, htel_abs.1, hint_diff.2, herr_dom, h8, h16, hWL_nn, hM_nn]
      · linarith only [hV_diff.2, htel_abs.2, hint_diff.1, herr_dom, h16, hWL_nn, hM_nn]
    · -- S_all = ∅
      have hSall_empty : S_all = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hV_ub : (V.card : ℝ) ≤ 16 * (W : ℝ) / L + 4 * (M : ℝ) := by
        have hleR : (V.card : ℝ) ≤ ∑ j ∈ S_touch, (blkCnt j : ℝ) := by exact_mod_cast hV_le
        rw [hSall_empty, Finset.sdiff_empty] at hsdiff_sum
        exact hleR.trans hsdiff_sum
      -- Also t - l ≤ 6 * W
      have ht_sub_l : t - l ≤ 6 * (W : ℝ) := by
        have hl_in : ∃ jl < N, (pt jl : ℝ) ≤ l ∧ l < (pt (jl + 1) : ℝ) := by
          have hl_fl : ⌊l⌋₊ ∈ Finset.Ico L_int R_int := by
            rw [Finset.mem_Ico]
            refine ⟨Nat.le_floor (by linarith), (Nat.floor_lt (by linarith)).mpr (by linarith)⟩
          rw [← biUnion_blk_eq_Ico hW hLR, Finset.mem_biUnion] at hl_fl
          rcases hl_fl with ⟨jl, hjl, hmem⟩
          rw [Finset.mem_range] at hjl
          rw [Finset.mem_Ico] at hmem
          refine ⟨jl, hjl, ?_, ?_⟩
          · exact le_trans (by exact_mod_cast hmem.1) (Nat.floor_le (by linarith))
          · exact lt_of_lt_of_le (Nat.lt_floor_add_one l) (by exact_mod_cast hmem.2)
        have ht_in : ∃ jt < N, (pt jt : ℝ) ≤ t ∧ t < (pt (jt + 1) : ℝ) := by
          have ht_fl : ⌊t⌋₊ ∈ Finset.Ico L_int R_int := by
            rw [Finset.mem_Ico]
            refine ⟨Nat.le_floor (by linarith), (Nat.floor_lt (by linarith)).mpr (by linarith)⟩
          rw [← biUnion_blk_eq_Ico hW hLR, Finset.mem_biUnion] at ht_fl
          rcases ht_fl with ⟨jt, hjt, hmem⟩
          rw [Finset.mem_range] at hjt
          rw [Finset.mem_Ico] at hmem
          refine ⟨jt, hjt, ?_, ?_⟩
          · exact le_trans (by exact_mod_cast hmem.1) (Nat.floor_le (by linarith))
          · exact lt_of_lt_of_le (Nat.lt_floor_add_one t) (by exact_mod_cast hmem.2)
        rcases hl_in with ⟨jl, hjl, hl1, hl2⟩
        rcases ht_in with ⟨jt, hjt, ht1, ht2⟩
        have hjt_le : jt ≤ jl + 2 := by
          by_contra hgt
          push_neg at hgt
          have hmem : jl + 1 ∈ S_all := by
            simp only [S_all, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, hl2, ?_⟩
            have hlt_pt := hstrict (Set.mem_Iic.mpr (by omega : jl + 2 ≤ N))
              (Set.mem_Iic.mpr (by omega : jt ≤ N)) (by omega : jl + 2 < jt)
            have hltR : (pt (jl + 2) : ℝ) < (pt jt : ℝ) := by exact_mod_cast hlt_pt
            linarith
          rw [hSall_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hdiff_pt : (pt (jt + 1) : ℝ) - (pt jl : ℝ) ≤ 6 * (W : ℝ) := by
          have hstep : ∀ k < N, (pt (k + 1) : ℝ) - (pt k : ℝ) ≤ 2 * (W : ℝ) := by
            intro k hk
            have hb := (blkPt_step_bounds hW hk).2
            have hle := blkPt_mono hW hk (Nat.le_succ k)
            rw [← Nat.cast_sub hle]; exact_mod_cast hb
          by_cases h0 : jt ≤ jl
          · have hle : (pt (jt + 1) : ℝ) ≤ (pt (jl + 1) : ℝ) := by
              exact_mod_cast blkPt_mono hW hjl (by omega)
            linarith [hstep jl hjl]
          · by_cases h1 : jt = jl + 1
            · rw [h1]
              linarith [hstep jl hjl, hstep (jl + 1) (by omega)]
            · have h2 : jt = jl + 2 := by omega
              rw [h2]
              linarith [hstep jl hjl, hstep (jl + 1) (by omega), hstep (jl + 2) (by omega)]
        linarith
      have hmain_nn : 0 ≤ (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) :=
        div_nonneg (integral_one_div_log_nonneg (by linarith only [hlo2, hlo_l]) hlt) hphid_pos.le
      have hmain_ub : (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) ≤ 12 * (W : ℝ) / L := by
        have hlogl : L / 2 ≤ Real.log l :=
          hlog_lo.trans (Real.log_le_log (by linarith only [hlo2]) hlo_l)
        have hd1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
        calc (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ)
            ≤ ∫ y in l..t, 1 / Real.log y :=
              div_le_self (integral_one_div_log_nonneg (by linarith only [hlo2, hlo_l]) hlt) hd1
          _ ≤ (t - l) / Real.log l := integral_one_div_log_le (by linarith only [hlo2, hlo_l]) hlt
          _ ≤ (6 * (W : ℝ)) / (L / 2) := div_le_div₀ (by positivity) ht_sub_l (by positivity) hlogl
          _ = 12 * (W : ℝ) / L := by ring
      have hWL_nn : (0 : ℝ) ≤ (W : ℝ) / L := by positivity
      have h12 : 12 * (W : ℝ) / L = 12 * ((W : ℝ) / L) := by ring
      have h16 : 16 * (W : ℝ) / L = 16 * ((W : ℝ) / L) := by ring
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hV_nn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg V.card
      rw [abs_le]
      constructor
      · linarith only [hV_nn, hmain_ub, herr_dom, h12, h16, hWL_nn, hM_nn]
      · linarith only [hV_ub, hmain_nn, herr_dom, h16, hWL_nn, hM_nn]
  · -- ¬ Coprime a d: V is empty and main = 0
    simp only [hcop, ite_false]
    have hV_empty : V = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      simp only [V, Finset.mem_filter] at hq
      have hcop_qM := hQ_cop q hq.1
      have hcop_qd : q.Coprime d := Nat.Coprime.coprime_dvd_right hdM hcop_qM
      have hcop_ad : a.Coprime d := by
        rw [← hq.2.1]
        exact coprime_mod_left_iff.mpr hcop_qd
      exact hcop hcop_ad
    rw [hV_empty, Finset.card_empty, Nat.cast_zero, sub_self, abs_zero]
    positivity

/-! ### Section 5: Prime pool, semiprime pool, and per-cell capping -/

def primePool (n M : ℕ) (I_sig A_good : Finset ℕ) : Finset ℕ :=
  I_sig.filter fun q => q % M ∈ A_good ∧ Nat.Prime (n - q)

def semiPool (n M : ℕ) (I_sig A_good : Finset ℕ) (α β : ℝ) : Finset ℕ :=
  I_sig.filter fun q =>
    q % M ∈ A_good ∧
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧
      α * Real.log n < Real.log p₁ ∧ Real.log p₁ ≤ β * Real.log n ∧
      n - q = p₁ * p₂

lemma zmod_sub_val_coprime {M n a : ℕ} (hM : 0 < M)
    (hu : IsUnit ((n : ZMod M) - (a : ZMod M))) :
    (((n : ZMod M) - (a : ZMod M)).val).Coprime M := by
  haveI : NeZero M := ⟨hM.ne'⟩
  refine (ZMod.isUnit_iff_coprime _ M).mp ?_
  simpa only [ZMod.natCast_zmod_val] using hu

lemma primePool_lower {X n D q_lo q_hi : ℕ} {L C_sw c_sw : ℝ}
    (hD : 5 ≤ D) (h2n : 2 ∣ n) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
    (hX : 200 ≤ X) (hqlo : q_lo = X / 2 + 3) (hqhi : q_hi = 3 * X / 4 - 3)
    (hL_pos : 0 < L) (hL_ge_logn : Real.log n ≤ 2 * L)
    (hM_log : ((Nat.lcmUpto D : ℕ) : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ))
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (herr : 2 * C_sw * ((Nat.lcmUpto D).totient : ℝ) * L *
      Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40) :
    (3 / (80 * (D : ℝ))) * (X : ℝ) / L ≤
      ((primePool n (Nat.lcmUpto D) (Finset.Icc q_lo q_hi)
        (goodSet (Nat.lcmUpto D) n)).card : ℝ) := by
  set M := Nat.lcmUpto D
  set A := goodSet M n
  set I_sig := Finset.Icc q_lo q_hi
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hlo_le_hi : q_lo ≤ q_hi := by omega
  have hhi_lt_n : q_hi < n := by omega
  have hp1_ge : 2 ≤ n - q_hi := by omega
  have hp1_le_p2 : n - q_hi ≤ n - q_lo := by omega
  have hp_diff : (X : ℝ) / 5 ≤ ((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ) := by
    have hnat : X / 5 ≤ (n - q_lo) - (n - q_hi) := by omega
    have h1 : ((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ) = (((n - q_lo) - (n - q_hi) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp1_le_p2]
    rw [h1]
    have h2 : (X : ℝ) / 5 ≤ ((X / 5 : ℕ) : ℝ) + 1 := by
      have := Nat.div_add_mod X 5
      have := Nat.mod_lt X (by norm_num : 0 < 5)
      have hcast : (5 : ℝ) * ((X / 5 : ℕ) : ℝ) + ((X % 5 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast ‹_›
      have hmodR : ((X % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast ‹X % 5 < 5›
      linarith
    have hnat2 : X / 5 + 1 ≤ (n - q_lo) - (n - q_hi) := by omega
    have hcast2 : ((X / 5 : ℕ) : ℝ) + 1 ≤ (((n - q_lo) - (n - q_hi) : ℕ) : ℝ) := by exact_mod_cast hnat2
    linarith
  have hpart : (primePool n M I_sig A).card =
      ∑ a ∈ A, ((primePool n M I_sig A).filter (fun q => q % M = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter, primePool]
      constructor
      · intro hq; exact ⟨q % M, hq.2.1, hq, rfl⟩
      · rintro ⟨a, _, hq, _⟩; exact hq
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have heach : ∀ a ∈ A,
      (X : ℝ) / (20 * (M.totient : ℝ) * L) ≤
        (((primePool n M I_sig A).filter (fun q => q % M = a)).card : ℝ) := by
    intro a ha
    have ha_mem := ha
    simp only [A, goodSet, Finset.mem_filter, Finset.mem_range] at ha_mem
    let b : ℕ := ((n : ZMod M) - (a : ZMod M)).val
    have hb_cop : b.Coprime M := zmod_sub_val_coprime hMpos ha_mem.2.2
    let S_p := (Finset.Ioc (n - q_hi) (n - q_lo)).filter (fun p => p.Prime ∧ p ≡ b [MOD M])
    have hinj : Set.InjOn (fun p => n - p) (S_p : Set ℕ) := by
      intro p₁ h1 p₂ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, S_p, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      omega
    have hsub : S_p.image (fun p => n - p) ⊆ (primePool n M I_sig A).filter (fun q => q % M = a) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [S_p, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hpn : p ≤ n := by omega
      have hnp_sub : n - (n - p) = p := Nat.sub_sub_self hpn
      have hmod_a : (n - p) % M = a := by
        have hz : ((n - p : ℕ) : ZMod M) = (a : ZMod M) := by
          rw [Nat.cast_sub hpn]
          have hpz : (p : ZMod M) = (b : ZMod M) := (ZMod.natCast_eq_natCast_iff p b M).mpr hp.2.2
          rw [hpz, show (b : ZMod M) = (n : ZMod M) - (a : ZMod M) from ZMod.natCast_zmod_val _]
          ring
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_mem.1] at hval
        exact hval
      simp only [Finset.mem_filter, primePool, I_sig, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, hmod_a ▸ ha, by rw [hnp_sub]; exact hp.2.1⟩, hmod_a⟩
    have hcard_ge : (S_p.card : ℝ) ≤
        (((primePool n M I_sig A).filter (fun q => q % M = a)).card : ℝ) := by
      have : S_p.card ≤ ((primePool n M I_sig A).filter (fun q => q % M = a)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      exact_mod_cast this
    refine le_trans ?_ hcard_ge
    set x₁ : ℝ := ((n - q_hi : ℕ) : ℝ)
    set x₂ : ℝ := ((n - q_lo : ℕ) : ℝ)
    have hx₁2 : 2 ≤ x₁ := by dsimp only [x₁]; exact_mod_cast hp1_ge
    have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; exact_mod_cast hp1_le_p2
    have hSp_eq : (S_p.card : ℝ) = lixiangPiAP x₂ M b - lixiangPiAP x₁ M b := by
      rw [← card_primes_Ioc_modEq_eq_lixiang hx₁₂ M b]
      simp [S_p, x₁, x₂]
    rw [hSp_eq]
    have hM_log2 : (M : ℝ) ≤ Real.log x₂ ^ (12 : ℝ) := by
      refine hM_log.trans ?_
      exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hx₁₂) (by norm_num)
    have hsw1 := hsw x₁ M b hx₁2 hMpos hM_log hb_cop
    have hsw2 := hsw x₂ M b (hx₁2.trans hx₁₂) hMpos hM_log2 hb_cop
    have hli : (X : ℝ) / (10 * L) ≤ lixiangLogIntegral x₂ - lixiangLogIntegral x₁ := by
      rw [logIntegral_sub_eq hx₁2 hx₁₂]
      have hx₂_le_n : x₂ ≤ (n : ℝ) := by dsimp only [x₂]; exact_mod_cast (by omega : n - q_lo ≤ n)
      have hlogx₂ : Real.log x₂ ≤ 2 * L :=
        (Real.log_le_log (by linarith) hx₂_le_n).trans hL_ge_logn
      calc (X : ℝ) / (10 * L)
          = ((X : ℝ) / 5) / (2 * L) := by ring
        _ ≤ (x₂ - x₁) / Real.log x₂ :=
            div_le_div₀ (by positivity) hp_diff (Real.log_pos (by linarith)) hlogx₂
        _ ≤ ∫ y in x₁..x₂, 1 / Real.log y :=
            integral_one_div_log_ge (lt_of_lt_of_le one_lt_two hx₁2) hx₁₂
    have hmain_ge : (X : ℝ) / (10 * (M.totient : ℝ) * L) ≤
        lixiangLogIntegral x₂ / (M.totient : ℝ) - lixiangLogIntegral x₁ / (M.totient : ℝ) := by
      rw [← sub_div, le_div_iff₀ hphi_pos]
      have h1 : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (M.totient : ℝ) = (X : ℝ) / (10 * L) := by
        field_simp [hphi_pos.ne']
      rw [h1]
      exact hli
    have hx₂_le_X : x₂ ≤ (X : ℝ) := by dsimp only [x₂]; exact_mod_cast (by omega : n - q_lo ≤ X)
    have hrt_le : Real.sqrt (Real.log x₁) ≤ Real.sqrt (Real.log x₂) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx₁₂)
    have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
        Real.exp (-c_sw * Real.sqrt (Real.log x₁)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have herr_tot : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
        C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
        (X : ℝ) / (20 * (M.totient : ℝ) * L) := by
      have h1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
          C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
          2 * C_sw * (X : ℝ) * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) := by
        have hx₁_le_X : x₁ ≤ (X : ℝ) := hx₁₂.trans hx₂_le_X
        have hterm1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
            C_sw * (X : ℝ) * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) := by
          gcongr
        have hterm2 : C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
            C_sw * (X : ℝ) * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) := by
          gcongr
        linarith
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      calc 2 * C_sw * (X : ℝ) * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) *
            (20 * (M.totient : ℝ) * L)
          = 20 * (X : ℝ) * (2 * C_sw * (M.totient : ℝ) * L *
            Real.exp (-c_sw * Real.sqrt (Real.log x₁))) := by ring
        _ ≤ 20 * (X : ℝ) * (1 / 40) := by
            exact mul_le_mul_of_nonneg_left herr (by positivity)
        _ ≤ (X : ℝ) := by linarith
    have ha1 := (abs_le.mp hsw1).2
    have ha2 := (abs_le.mp hsw2).1
    have h20 : (X : ℝ) / (10 * (M.totient : ℝ) * L) = 2 * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) := by ring
    linarith only [ha1, ha2, hmain_ge, herr_tot, h20]
  have hsum : ((A.card : ℝ)) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) ≤
      ((primePool n M I_sig A).card : ℝ) := by
    rw [hpart, Nat.cast_sum]
    calc (A.card : ℝ) * ((X : ℝ) / (20 * (M.totient : ℝ) * L))
        = ∑ _a ∈ A, ((X : ℝ) / (20 * (M.totient : ℝ) * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A, (((primePool n M I_sig A).filter (fun q => q % M = a)).card : ℝ) :=
          Finset.sum_le_sum heach
  have hA_ge := card_goodSet_lcmUpto_ge hD h2n
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  calc (3 / (80 * (D : ℝ))) * (X : ℝ) / L
      ≤ (3 / (40 * (D : ℝ))) * (X : ℝ) / L := by
        rw [mul_div_assoc, mul_div_assoc]
        have h3 : 3 / (80 * (D : ℝ)) ≤ 3 / (40 * (D : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ((3 / (2 * (D : ℝ))) * (M.totient : ℝ)) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) := by
        field_simp [hDpos.ne', hphi_pos.ne', hL_pos.ne']
        ring
    _ ≤ (A.card : ℝ) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) :=
        mul_le_mul_of_nonneg_right hA_ge (by positivity)
    _ ≤ ((primePool n M I_sig A).card : ℝ) := hsum

lemma primePool_block_upper {n D u v W a : ℕ} {I_sig A_good : Finset ℕ} {L : ℝ}
    (hL_pos : 0 < L) (hW : 0 < W) (huv1 : W ≤ v - u) (huv2 : v - u ≤ 2 * W)
    (hvn : v ≤ n) (ha : a < Nat.lcmUpto D)
    (hbt_arg : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((Nat.lcmUpto D : ℕ) : ℝ)) :
    (((primePool n (Nat.lcmUpto D) I_sig A_good ∩ Finset.Ico u v).filter
      (fun q => q % Nat.lcmUpto D = a)).card : ℝ) ≤
      12500 * (W : ℝ) / (((Nat.lcmUpto D).totient : ℝ) * L) := by
  set M := Nat.lcmUpto D
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  haveI : NeZero M := ⟨hMpos.ne'⟩
  let b : ℕ := ((n : ZMod M) - (a : ZMod M)).val
  let S_cell := (primePool n M I_sig A_good ∩ Finset.Ico u v).filter (fun q => q % M = a)
  let S_p := (Finset.Ioc (n - v) (n - u)).filter (fun p => p.Prime ∧ p ≡ b [MOD M])
  have hinj : Set.InjOn (fun q => n - q) (S_cell : Set ℕ) := by
    intro q₁ h1 q₂ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, S_cell, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at h1 h2
    have hq1 : q₁ < v := h1.1.2.2
    have hq2 : q₂ < v := h2.1.2.2
    omega
  have hsub : S_cell.image (fun q => n - q) ⊆ S_p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [S_cell, primePool, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at hq
    simp only [S_p, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, hq.1.1.2.2, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub (by omega : q ≤ n)]
    have hqz : (q : ZMod M) = (a : ZMod M) := by
      rw [← zmod_natCast_mod q M, hq.2]
    rw [hqz, show (b : ZMod M) = (n : ZMod M) - (a : ZMod M) from ZMod.natCast_zmod_val _]
  have hcard_le : (S_cell.card : ℝ) ≤ (S_p.card : ℝ) := by
    have : S_cell.card ≤ S_p.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    exact_mod_cast this
  refine hcard_le.trans ?_
  set x : ℝ := ((n - v : ℕ) : ℝ)
  set y : ℝ := ((v - u : ℕ) : ℝ)
  have hxy : x + y = ((n - u : ℕ) : ℝ) := by
    have : (n - v) + (v - u) = n - u := by omega
    dsimp only [x, y]
    exact_mod_cast this
  have hSp_eq : (S_p.card : ℝ) = btPiAP (x + y) M b - btPiAP x M b := by
    rw [← card_primes_Ioc_modEq_eq_bt (le_add_of_nonneg_right (by dsimp only [y]; positivity)) M b, hxy]
    simp [S_p, x]
  rw [hSp_eq]
  have hy_ge_W : (W : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast huv1
  have hy_le_2W : y ≤ 2 * (W : ℝ) := by dsimp only [y]; exact_mod_cast huv2
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hexp_gt1 : 1 < Real.exp (1 / 100 * L) := Real.one_lt_exp_iff.mpr (by positivity)
  have hdiv_ge : Real.exp (1 / 100 * L) ≤ y / (M : ℝ) :=
    hbt_arg.trans (div_le_div_of_nonneg_right hy_ge_W hM_posR.le)
  have hMy : (M : ℝ) < y := (one_lt_div hM_posR).mp (hexp_gt1.trans_le hdiv_ge)
  have hbt := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
    (x := x) (y := y) (q := M) (a := b) (by dsimp only [x]; positivity) hMpos hMy
  refine hbt.trans ?_
  have hlog_ge : 1 / 100 * L ≤ Real.log (y / (M : ℝ)) := by
    rw [← Real.log_exp (1 / 100 * L)]
    exact Real.log_le_log (Real.exp_pos _) hdiv_ge
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  calc 2 * y / ((M.totient : ℝ) * Real.log (y / (M : ℝ)))
      ≤ 2 * (2 * (W : ℝ)) / ((M.totient : ℝ) * (1 / 100 * L)) := by
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hlog_ge hphi_pos.le
    _ = 400 * (W : ℝ) / ((M.totient : ℝ) * L) := by ring
    _ ≤ 12500 * (W : ℝ) / ((M.totient : ℝ) * L) := by
        rw [mul_div_assoc, mul_div_assoc]
        have : (0 : ℝ) ≤ (W : ℝ) / ((M.totient : ℝ) * L) := by positivity
        nlinarith

lemma semiPool_lower {X n D q_lo q_hi : ℕ} {L α β C_sw c_sw : ℝ}
    (hD : 5 ≤ D) (h2n : 2 ∣ n) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
    (hX : 200 ≤ X) (hqlo : q_lo = X / 2 + 3) (hqhi : q_hi = 3 * X / 4 - 3)
    (hα : 34 / 100 ≤ α) (hαβ : α < β) (hβ : β ≤ 48 / 100)
    (hL_pos : 0 < L) (hL_ge_logn : Real.log n ≤ 2 * L)
    (hD_lt_p1 : (D : ℝ) < (n : ℝ) ^ α)
    (hp2_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β)
    (hx1_ge_2 : 2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β)
    (hM_log : ((Nat.lcmUpto D : ℕ) : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β) ^ (12 : ℝ))
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (herr : 2 * C_sw * ((Nat.lcmUpto D).totient : ℝ) * L *
      Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) ≤ 1 / 40)
    (hSband : (β - α) / 8 ≤
      ∑ p ∈ (Finset.Icc 2 n).filter
        (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
        (1 / (p : ℝ))) :
    (3 * (β - α) / 640) * (X : ℝ) / (L * (D : ℝ)) ≤
      ((semiPool n (Nat.lcmUpto D) (Finset.Icc q_lo q_hi)
        (goodSet (Nat.lcmUpto D) n) α β).card : ℝ) := by
  set M := Nat.lcmUpto D
  set A := goodSet M n
  set I_sig := Finset.Icc q_lo q_hi
  set P_band := (Finset.Icc 2 n).filter
    (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n)
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_diff : (X : ℝ) / 5 ≤ ((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ) := by
    have hnat : X / 5 + 1 ≤ (n - q_lo) - (n - q_hi) := by omega
    have h1 : ((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ) = (((n - q_lo) - (n - q_hi) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : n - q_hi ≤ n - q_lo)]
    rw [h1]
    have h2 : (X : ℝ) / 5 ≤ ((X / 5 : ℕ) : ℝ) + 1 := by
      have hdiv := Nat.div_add_mod X 5
      have hmod := Nat.mod_lt X (by norm_num : 0 < 5)
      have hcast : (5 : ℝ) * ((X / 5 : ℕ) : ℝ) + ((X % 5 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((X % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast hmod
      linarith
    have hcast2 : ((X / 5 : ℕ) : ℝ) + 1 ≤ (((n - q_lo) - (n - q_hi) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hp1_bounds : ∀ p₁ ∈ P_band,
      (n : ℝ) ^ α < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (n : ℝ) ^ β ∧ p₁.Coprime M := by
    intro p₁ hp₁
    simp only [P_band, Finset.mem_filter, Finset.mem_Icc] at hp₁
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.2.1.pos
    have hgt : (n : ℝ) ^ α < (p₁ : ℝ) := by
      rw [← Real.log_lt_log_iff (by positivity) hp1_pos, Real.log_rpow hn_pos]
      exact hp₁.2.2.1
    have hle : (p₁ : ℝ) ≤ (n : ℝ) ^ β := by
      rw [← Real.log_le_log_iff hp1_pos (by positivity), Real.log_rpow hn_pos]
      exact hp₁.2.2.2
    have hD_lt : D < p₁ := by exact_mod_cast (hD_lt_p1.trans hgt)
    have hcop : p₁.Coprime M := by
      rw [hp₁.2.1.coprime_iff_not_dvd]
      intro hdvd
      have hmem : p₁ ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁.2.1, hdvd, hMpos.ne'⟩
      rw [Nat.primeFactors_lcmUpto] at hmem
      have := Nat.le_of_mem_primesLE hmem
      omega
    exact ⟨hgt, hle, hcop⟩
  -- For each (a, p₁) ∈ A ×ˢ P_band, build disjoint sets of q = n - p₁ * p₂
  let cell : ℕ × ℕ → Finset ℕ := fun ap =>
    let a := ap.1
    let p₁ := ap.2
    if h : p₁.Coprime M then
      let u1 := ((ZMod.isUnit_iff_coprime p₁ M).mpr h).unit
      let b : ℕ := ((((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M))).val
      let Sp := (Finset.Ioc ⌊((n - q_hi : ℕ) : ℝ) / (p₁ : ℝ)⌋₊
        ⌊((n - q_lo : ℕ) : ℝ) / (p₁ : ℝ)⌋₊).filter (fun p₂ => p₂.Prime ∧ p₂ ≡ b [MOD M])
      Sp.image (fun p₂ => n - p₁ * p₂)
    else ∅
  have hsub : (A ×ˢ P_band).biUnion cell ⊆ semiPool n M I_sig A α β := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨⟨a, p₁⟩, hap, hq_cell⟩
    rw [Finset.mem_product] at hap
    have hp1b := hp1_bounds p₁ hap.2
    have hcop_p1 : p₁.Coprime M := hp1b.2.2
    dsimp only [cell] at hq_cell
    rw [dif_pos hcop_p1] at hq_cell
    rcases Finset.mem_image.mp hq_cell with ⟨p₂, hp₂, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp₂
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) ^ α := by positivity
      linarith [hp1b.1]
    have hprod_gt : ((n - q_hi : ℕ) : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) := by
      have hlt := (Nat.floor_lt (by positivity)).mp hp₂.1.1
      have := (div_lt_iff₀ hp1_pos).mp hlt
      linarith
    have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) := by
      have hle : (p₂ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) / (p₁ : ℝ) :=
        le_trans (by exact_mod_cast hp₂.1.2) (Nat.floor_le (by positivity))
      have := (le_div_iff₀ hp1_pos).mp hle
      linarith
    have hprod_gtN : n - q_hi < p₁ * p₂ := by exact_mod_cast hprod_gt
    have hprod_leN : p₁ * p₂ ≤ n - q_lo := by exact_mod_cast hprod_le
    have hprod_le_n : p₁ * p₂ ≤ n := by omega
    have hsub_eq : n - (n - p₁ * p₂) = p₁ * p₂ := Nat.sub_sub_self hprod_le_n
    have ha_mem := hap.1
    simp only [A, goodSet, Finset.mem_filter, Finset.mem_range] at ha_mem
    have hmod_a : (n - p₁ * p₂) % M = a := by
      have hz : ((n - p₁ * p₂ : ℕ) : ZMod M) = (a : ZMod M) := by
        rw [Nat.cast_sub hprod_le_n, Nat.cast_mul]
        set u1 := ((ZMod.isUnit_iff_coprime p₁ M).mpr hcop_p1).unit
        have hp2z : (p₂ : ZMod M) = (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M)) := by
          have h1 := (ZMod.natCast_eq_natCast_iff p₂ _ M).mpr hp₂.2.2
          rw [h1, ZMod.natCast_zmod_val]
        rw [hp2z, ← mul_assoc]
        have hu1_mul : (p₁ : ZMod M) * (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 := by
          have : (p₁ : ZMod M) = (u1 : ZMod M) := (IsUnit.unit_spec _).symm
          rw [this]
          exact Units.mul_inv u1
        rw [hu1_mul, one_mul]
        ring
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_mem.1] at hval
      exact hval
    have hp1_mem := hap.2
    simp only [P_band, Finset.mem_filter, Finset.mem_Icc] at hp1_mem
    simp only [semiPool, Finset.mem_filter, I_sig, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, hmod_a ▸ hap.1, p₁, p₂, hp1_mem.2.1, hp₂.2.1,
      hp1_mem.2.2.1, hp1_mem.2.2.2, hsub_eq⟩
  have hdisj : Set.PairwiseDisjoint ((A ×ˢ P_band : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) cell := by
    rintro ⟨a₁, p₁⟩ h1 ⟨a₂, p₂⟩ h2 hne
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hp1b := hp1_bounds p₁ h1.2
    have hp2b := hp1_bounds p₂ h2.2
    dsimp only [cell] at hq1 hq2
    rw [dif_pos hp1b.2.2] at hq1
    rw [dif_pos hp2b.2.2] at hq2
    rcases Finset.mem_image.mp hq1 with ⟨r₁, hr₁, hq_eq1⟩
    rcases Finset.mem_image.mp hq2 with ⟨r₂, hr₂, hq_eq2⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hr₁ hr₂
    have ha1_mem := h1.1; simp only [A, goodSet, Finset.mem_filter, Finset.mem_range] at ha1_mem
    have ha2_mem := h2.1; simp only [A, goodSet, Finset.mem_filter, Finset.mem_range] at ha2_mem
    have hprod1_le : p₁ * r₁ ≤ n - q_lo := by
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith [hp1b.1, Real.rpow_pos_of_pos hn_pos α]
      have hle : (r₁ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) / (p₁ : ℝ) :=
        le_trans (by exact_mod_cast hr₁.1.2) (Nat.floor_le (by positivity))
      have hmul : (p₁ : ℝ) * (r₁ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) := by linarith [(le_div_iff₀ hp1_pos).mp hle]
      exact_mod_cast hmul
    have hprod2_le : p₂ * r₂ ≤ n - q_lo := by
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by linarith [hp2b.1, Real.rpow_pos_of_pos hn_pos α]
      have hle : (r₂ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) / (p₂ : ℝ) :=
        le_trans (by exact_mod_cast hr₂.1.2) (Nat.floor_le (by positivity))
      have hmul : (p₂ : ℝ) * (r₂ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) := by linarith [(le_div_iff₀ hp2_pos).mp hle]
      exact_mod_cast hmul
    -- First show p₁ = p₂ because r₂ > √n ≥ p₁
    have hpeq : p₁ * r₁ = p₂ * r₂ := by omega
    have hp1_pr : p₁.Prime := (Finset.mem_filter.mp h1.2).2.1
    have hp2_pr : p₂.Prime := (Finset.mem_filter.mp h2.2).2.1
    have hp1_dvd : p₁ ∣ p₂ * r₂ := ⟨r₁, hpeq.symm⟩
    have hr2_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (r₂ : ℝ) := by
      have hlt := (Nat.floor_lt (by positivity)).mp hr₂.1.1
      have hdiv_ge : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β ≤ ((n - q_hi : ℕ) : ℝ) / (p₂ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hp2_pr.pos) hp2b.2.1
      linarith
    have hp1_le_sqrt : (p₁ : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hp1b.2.1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
    have hp1_ne_r2 : p₁ ≠ r₂ := by
      intro heq; subst heq; linarith
    have hp1_eq_p2 : p₁ = p₂ := by
      rcases hp1_pr.dvd_mul.mp hp1_dvd with hd1 | hd2
      · exact (Nat.prime_dvd_prime_iff_eq hp1_pr hp2_pr).mp hd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp1_pr hr₂.2.1).mp hd2) hp1_ne_r2
    -- Also show a₁ = a₂ since q % M = a₁ and q % M = a₂
    have ha_eq : a₁ = a₂ := by
      have hmod1 : q % M = a₁ := by
        rw [← hq_eq1]
        have hz : ((n - p₁ * r₁ : ℕ) : ZMod M) = (a₁ : ZMod M) := by
          rw [Nat.cast_sub (by omega : p₁ * r₁ ≤ n), Nat.cast_mul]
          set u1 := ((ZMod.isUnit_iff_coprime p₁ M).mpr hp1b.2.2).unit
          have hr1z : (r₁ : ZMod M) = (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a₁ : ZMod M)) := by
            rw [(ZMod.natCast_eq_natCast_iff r₁ _ M).mpr hr₁.2.2, ZMod.natCast_zmod_val]
          rw [hr1z, ← mul_assoc, show (p₁ : ZMod M) * (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 by
            rw [show (p₁ : ZMod M) = (u1 : ZMod M) from (IsUnit.unit_spec _).symm]; exact Units.mul_inv u1,
            one_mul]
          ring
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha1_mem.1] at hval
        exact hval
      have hmod2 : q % M = a₂ := by
        rw [← hq_eq2]
        have hz : ((n - p₂ * r₂ : ℕ) : ZMod M) = (a₂ : ZMod M) := by
          rw [Nat.cast_sub (by omega : p₂ * r₂ ≤ n), Nat.cast_mul]
          set u2 := ((ZMod.isUnit_iff_coprime p₂ M).mpr hp2b.2.2).unit
          have hr2z : (r₂ : ZMod M) = (((u2⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a₂ : ZMod M)) := by
            rw [(ZMod.natCast_eq_natCast_iff r₂ _ M).mpr hr₂.2.2, ZMod.natCast_zmod_val]
          rw [hr2z, ← mul_assoc, show (p₂ : ZMod M) * (((u2⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 by
            rw [show (p₂ : ZMod M) = (u2 : ZMod M) from (IsUnit.unit_spec _).symm]; exact Units.mul_inv u2,
            one_mul]
          ring
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha2_mem.1] at hval
        exact hval
      exact hmod1.symm.trans hmod2
    exact hne (Prod.ext ha_eq hp1_eq_p2)
  have hcell_ge : ∀ ap ∈ A ×ˢ P_band,
      (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (ap.2 : ℝ)) ≤ ((cell ap).card : ℝ) := by
    rintro ⟨a, p₁⟩ hap
    rw [Finset.mem_product] at hap
    have hp1b := hp1_bounds p₁ hap.2
    have hp1_pr : p₁.Prime := (Finset.mem_filter.mp hap.2).2.1
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
    dsimp only [cell]
    rw [dif_pos hp1b.2.2]
    set u1 := ((ZMod.isUnit_iff_coprime p₁ M).mpr hp1b.2.2).unit
    set b : ℕ := ((((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M))).val
    set x₁ : ℝ := ((n - q_hi : ℕ) : ℝ) / (p₁ : ℝ)
    set x₂ : ℝ := ((n - q_lo : ℕ) : ℝ) / (p₁ : ℝ)
    set Sp := (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter (fun p₂ => p₂.Prime ∧ p₂ ≡ b [MOD M])
    have hinj_p2 : Set.InjOn (fun p₂ => n - p₁ * p₂) (Sp : Set ℕ) := by
      intro r₁ h1 r₂ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Sp, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      have hle1 : p₁ * r₁ ≤ n - q_lo := by
        have : (r₁ : ℝ) ≤ x₂ := le_trans (by exact_mod_cast h1.1.2) (Nat.floor_le (by positivity))
        dsimp only [x₂] at this
        have hmul : (p₁ : ℝ) * (r₁ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) := by linarith [(le_div_iff₀ hp1_pos).mp this]
        exact_mod_cast hmul
      have hle2 : p₁ * r₂ ≤ n - q_lo := by
        have : (r₂ : ℝ) ≤ x₂ := le_trans (by exact_mod_cast h2.1.2) (Nat.floor_le (by positivity))
        dsimp only [x₂] at this
        have hmul : (p₁ : ℝ) * (r₂ : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) := by linarith [(le_div_iff₀ hp1_pos).mp this]
        exact_mod_cast hmul
      have hmul_eq : p₁ * r₁ = p₁ * r₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hp1_pr.pos hmul_eq
    rw [Finset.card_image_of_injOn hinj_p2]
    have hx₁_ge : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β ≤ x₁ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp1_pos hp1b.2.1
    have hx₁2 : 2 ≤ x₁ := hx1_ge_2.trans hx₁_ge
    have hx₁₂ : x₁ ≤ x₂ := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n - q_hi ≤ n - q_lo)) hp1_pos.le
    have hSp_eq : (Sp.card : ℝ) = lixiangPiAP x₂ M b - lixiangPiAP x₁ M b :=
      card_primes_Ioc_modEq_eq_lixiang hx₁₂ M b
    rw [hSp_eq]
    have hb_cop : b.Coprime M := by
      have ha_mem := hap.1
      simp only [A, goodSet, Finset.mem_filter] at ha_mem
      have hu_prod : IsUnit ((((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M))) :=
        (Units.isUnit (u1⁻¹)).mul ha_mem.2.2
      refine (ZMod.isUnit_iff_coprime b M).mp ?_
      simpa only [b, ZMod.natCast_zmod_val] using hu_prod
    have hM_log1 : (M : ℝ) ≤ Real.log x₁ ^ (12 : ℝ) :=
      hM_log.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hx₁_ge) (by norm_num))
    have hM_log2 : (M : ℝ) ≤ Real.log x₂ ^ (12 : ℝ) :=
      hM_log1.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hx₁₂) (by norm_num))
    have hsw1 := hsw x₁ M b hx₁2 hMpos hM_log1 hb_cop
    have hsw2 := hsw x₂ M b (hx₁2.trans hx₁₂) hMpos hM_log2 hb_cop
    have hx₂_le_X : x₂ ≤ (X : ℝ) / (p₁ : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n - q_lo ≤ X)) hp1_pos.le
    have hlogx₂ : Real.log x₂ ≤ 2 * L := by
      have hx₂_le_n : x₂ ≤ (n : ℝ) := by
        have h1 : x₂ ≤ ((n - q_lo : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp1_pr.one_lt.le)
        exact h1.trans (by exact_mod_cast (by omega : n - q_lo ≤ n))
      exact (Real.log_le_log (by linarith) hx₂_le_n).trans hL_ge_logn
    have hli : ((X : ℝ) / (10 * L)) * (1 / (p₁ : ℝ)) ≤ lixiangLogIntegral x₂ - lixiangLogIntegral x₁ := by
      rw [logIntegral_sub_eq hx₁2 hx₁₂]
      have hdiff_eq : x₂ - x₁ = (((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ)) / (p₁ : ℝ) := by
        dsimp [x₁, x₂]; ring
      have hdiff_ge : ((X : ℝ) / 5) / (p₁ : ℝ) ≤ x₂ - x₁ := by
        rw [hdiff_eq]
        exact div_le_div_of_nonneg_right hp_diff hp1_pos.le
      calc ((X : ℝ) / (10 * L)) * (1 / (p₁ : ℝ))
          = (((X : ℝ) / 5) / (p₁ : ℝ)) / (2 * L) := by ring
        _ ≤ (x₂ - x₁) / Real.log x₂ :=
            div_le_div₀ (by positivity) hdiff_ge (Real.log_pos (by linarith)) hlogx₂
        _ ≤ ∫ y in x₁..x₂, 1 / Real.log y :=
            integral_one_div_log_ge (lt_of_lt_of_le one_lt_two hx₁2) hx₁₂
    have hmain_ge : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) ≤
        lixiangLogIntegral x₂ / (M.totient : ℝ) - lixiangLogIntegral x₁ / (M.totient : ℝ) := by
      rw [← sub_div, le_div_iff₀ hphi_pos]
      have h1 : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) * (M.totient : ℝ) =
          ((X : ℝ) / (10 * L)) * (1 / (p₁ : ℝ)) := by
        field_simp [hphi_pos.ne']
      rw [h1]
      exact hli
    have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
        Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [hx1_ge_2]) hx₁_ge))
        (by linarith only [hc_sw]))
    have hexp2 : Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
        Real.exp (-c_sw * Real.sqrt (Real.log x₁)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [hx₁2]) hx₁₂))
        (by linarith only [hc_sw]))
    have herr_tot : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
        C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
        (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) := by
      have h1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
          C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
          2 * C_sw * ((X : ℝ) / (p₁ : ℝ)) *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) := by
        have ht1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
            C_sw * ((X : ℝ) / (p₁ : ℝ)) *
              Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) := by
          have := hexp2.trans hexp1
          gcongr
        have ht2 : C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
            C_sw * ((X : ℝ) / (p₁ : ℝ)) *
              Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) := by
          have := hx₁₂.trans hx₂_le_X
          gcongr
        linarith only [ht1, ht2]
      refine h1.trans ?_
      rw [show (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) =
          ((X : ℝ) / (p₁ : ℝ)) / (20 * (M.totient : ℝ) * L) by ring,
        le_div_iff₀ (by positivity)]
      calc 2 * C_sw * ((X : ℝ) / (p₁ : ℝ)) *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) *
            (20 * (M.totient : ℝ) * L)
          = 20 * ((X : ℝ) / (p₁ : ℝ)) * (2 * C_sw * (M.totient : ℝ) * L *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β)))) := by ring
        _ ≤ 20 * ((X : ℝ) / (p₁ : ℝ)) * (1 / 40) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
        _ ≤ (X : ℝ) / (p₁ : ℝ) := by linarith only [show (0 : ℝ) ≤ (X : ℝ) / (p₁ : ℝ) by positivity]
    have ha1 := (abs_le.mp hsw1).2
    have ha2 := (abs_le.mp hsw2).1
    have h20 : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) =
        2 * ((X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ))) := by ring
    linarith only [ha1, ha2, hmain_ge, herr_tot, h20]
  have hcard_union : (∑ ap ∈ A ×ˢ P_band, ((cell ap).card : ℝ)) ≤
      ((semiPool n M I_sig A α β).card : ℝ) := by
    have hnat : ((A ×ˢ P_band).biUnion cell).card ≤ (semiPool n M I_sig A α β).card :=
      Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hnat
    exact_mod_cast hnat
  have hsum_ge : (A.card : ℝ) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) *
      (∑ p₁ ∈ P_band, (1 / (p₁ : ℝ))) ≤
      ∑ ap ∈ A ×ˢ P_band, ((cell ap).card : ℝ) := by
    calc (A.card : ℝ) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) *
          (∑ p₁ ∈ P_band, (1 / (p₁ : ℝ)))
        = ∑ _a ∈ A, ∑ p₁ ∈ P_band, ((X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (p₁ : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ ap ∈ A ×ˢ P_band, ((X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (ap.2 : ℝ))) := by
          rw [Finset.sum_product]
      _ ≤ ∑ ap ∈ A ×ˢ P_band, ((cell ap).card : ℝ) := Finset.sum_le_sum hcell_ge
  have hA_ge := card_goodSet_lcmUpto_ge hD h2n
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  calc (3 * (β - α) / 640) * (X : ℝ) / (L * (D : ℝ))
      ≤ (3 * (β - α) / 320) * (X : ℝ) / (L * (D : ℝ)) := by
        have : (0 : ℝ) ≤ (β - α) * (X : ℝ) / (L * (D : ℝ)) := by
          have : 0 ≤ β - α := sub_nonneg.mpr hαβ.le
          positivity
        have h1 : (3 * (β - α) / 640) * (X : ℝ) / (L * (D : ℝ)) =
            (3 / 640) * ((β - α) * (X : ℝ) / (L * (D : ℝ))) := by ring
        have h2 : (3 * (β - α) / 320) * (X : ℝ) / (L * (D : ℝ)) =
            (3 / 320) * ((β - α) * (X : ℝ) / (L * (D : ℝ))) := by ring
        rw [h1, h2]; nlinarith
    _ = ((3 / (2 * (D : ℝ))) * (M.totient : ℝ)) *
          ((X : ℝ) / (20 * (M.totient : ℝ) * L)) * ((β - α) / 8) := by
        field_simp [hDpos.ne', hphi_pos.ne', hL_pos.ne']
        ring
    _ ≤ (A.card : ℝ) * ((X : ℝ) / (20 * (M.totient : ℝ) * L)) *
          (∑ p₁ ∈ P_band, (1 / (p₁ : ℝ))) := by
        refine mul_le_mul ?_ hSband (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hA_ge (by positivity)
    _ ≤ ((semiPool n M I_sig A α β).card : ℝ) := hsum_ge.trans hcard_union

lemma semiPool_block_upper {n D u v W a : ℕ} {I_sig A_good : Finset ℕ} {L α β : ℝ}
    (hn : 4 ≤ n) (hL_pos : 0 < L) (hW : 0 < W) (huv1 : W ≤ v - u) (huv2 : v - u ≤ 2 * W)
    (hvn : v ≤ n) (ha : a < Nat.lcmUpto D)
    (hα : 34 / 100 ≤ α) (hαβ : α < β) (hβ : β ≤ 48 / 100)
    (hD_lt_p1 : (D : ℝ) < (n : ℝ) ^ α)
    (hbt_arg : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ β * ((Nat.lcmUpto D : ℕ) : ℝ)))
    (hSband_le : ∑ p ∈ (Finset.Icc 2 n).filter
        (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
        (1 / (p : ℝ)) ≤ 25) :
    (((semiPool n (Nat.lcmUpto D) I_sig A_good α β ∩ Finset.Ico u v).filter
      (fun q => q % Nat.lcmUpto D = a)).card : ℝ) ≤
      12500 * (W : ℝ) / (((Nat.lcmUpto D).totient : ℝ) * L) := by
  set M := Nat.lcmUpto D
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set P_band := (Finset.Icc 2 n).filter
    (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n)
  set S_cell := (semiPool n M I_sig A_good α β ∩ Finset.Ico u v).filter (fun q => q % M = a)
  let slice : ℕ → Finset ℕ := fun p₁ =>
    S_cell.filter (fun q => ∃ p₂, p₂.Prime ∧ n - q = p₁ * p₂)
  have hcov : S_cell ⊆ P_band.biUnion slice := by
    intro q hq
    have hq_mem := hq
    simp only [S_cell, semiPool, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at hq_mem
    rcases hq_mem.1.1.2.2 with ⟨p₁, p₂, hp1, hp2, hlog1, hlog2, hprod⟩
    rw [Finset.mem_biUnion]
    refine ⟨p₁, ?_, ?_⟩
    · simp only [P_band, Finset.mem_filter, Finset.mem_Icc]
      have hp1_le_n : p₁ ≤ n := by
        have : p₁ ≤ p₁ * p₂ := Nat.le_mul_of_pos_right p₁ hp2.pos
        omega
      exact ⟨⟨hp1.two_le, hp1_le_n⟩, hp1, hlog1, hlog2⟩
    · exact Finset.mem_filter.mpr ⟨hq, p₂, hp2, hprod⟩
  have hslice_le : ∀ p₁ ∈ P_band,
      ((slice p₁).card : ℝ) ≤ 500 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) := by
    intro p₁ hp₁
    simp only [P_band, Finset.mem_filter, Finset.mem_Icc] at hp₁
    have hp1_pr : p₁.Prime := hp₁.2.1
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
    have hp1_gt : (n : ℝ) ^ α < (p₁ : ℝ) := by
      rw [← Real.log_lt_log_iff (by positivity) hp1_pos, Real.log_rpow hn_pos]
      exact hp₁.2.2.1
    have hp1_le : (p₁ : ℝ) ≤ (n : ℝ) ^ β := by
      rw [← Real.log_le_log_iff hp1_pos (by positivity), Real.log_rpow hn_pos]
      exact hp₁.2.2.2
    have hcop_p1 : p₁.Coprime M := by
      have hD_lt : D < p₁ := by exact_mod_cast (hD_lt_p1.trans hp1_gt)
      rw [hp1_pr.coprime_iff_not_dvd]
      intro hdvd
      have hmem : p₁ ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1_pr, hdvd, hMpos.ne'⟩
      rw [Nat.primeFactors_lcmUpto] at hmem
      have := Nat.le_of_mem_primesLE hmem
      omega
    set u1 := ((ZMod.isUnit_iff_coprime p₁ M).mpr hcop_p1).unit
    set b : ℕ := ((((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M))).val
    set x : ℝ := ((n - v : ℕ) : ℝ) / (p₁ : ℝ)
    set y : ℝ := ((v - u : ℕ) : ℝ) / (p₁ : ℝ)
    have hxy : x + y = ((n - u : ℕ) : ℝ) / (p₁ : ℝ) := by
      have : ((n - v : ℕ) : ℝ) + ((v - u : ℕ) : ℝ) = ((n - u : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n - v) + (v - u) = n - u)
      dsimp [x, y]; rw [← add_div, this]
    let Sp := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p₂ => p₂.Prime ∧ p₂ ≡ b [MOD M])
    have hinj : Set.InjOn (fun q => (n - q) / p₁) (slice p₁ : Set ℕ) := by
      intro q₁ h1 q₂ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, slice, S_cell, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at h1 h2
      rcases h1.2 with ⟨r₁, _, hprod1⟩
      rcases h2.2 with ⟨r₂, _, hprod2⟩
      rw [hprod1, hprod2, Nat.mul_div_cancel_left _ hp1_pr.pos,
        Nat.mul_div_cancel_left _ hp1_pr.pos] at heq
      subst heq
      omega
    have hsub_sp : (slice p₁).image (fun q => (n - q) / p₁) ⊆ Sp := by
      intro p₂ hp₂
      rcases Finset.mem_image.mp hp₂ with ⟨q, hq, rfl⟩
      simp only [slice, S_cell, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at hq
      rcases hq.2 with ⟨r, hr_pr, hprod⟩
      rw [hprod, Nat.mul_div_cancel_left _ hp1_pr.pos]
      simp only [Sp, Finset.mem_filter, Finset.mem_Ioc]
      have hgt_r : x < (r : ℝ) := by
        rw [div_lt_iff₀ hp1_pos]
        have : n - v < p₁ * r := by omega
        have hcast : ((n - v : ℕ) : ℝ) < (p₁ : ℝ) * (r : ℝ) := by exact_mod_cast this
        linarith
      have hle_r : (r : ℝ) ≤ x + y := by
        rw [hxy, le_div_iff₀ hp1_pos]
        have : p₁ * r ≤ n - u := by omega
        have hcast : (p₁ : ℝ) * (r : ℝ) ≤ ((n - u : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      refine ⟨⟨(Nat.floor_lt (by positivity)).mpr hgt_r, Nat.le_floor hle_r⟩, hr_pr, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      have hqz : (q : ZMod M) = (a : ZMod M) := by rw [← zmod_natCast_mod q M, hq.1.2]
      have hprodz : (p₁ : ZMod M) * (r : ZMod M) = (n : ZMod M) - (a : ZMod M) := by
        have h1 : ((n - q : ℕ) : ZMod M) = ((p₁ * r : ℕ) : ZMod M) := by rw [hprod]
        rw [Nat.cast_sub (by omega : q ≤ n), hqz, Nat.cast_mul] at h1
        exact h1.symm
      rw [show (b : ZMod M) = (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((n : ZMod M) - (a : ZMod M)) from ZMod.natCast_zmod_val _,
        ← hprodz, ← mul_assoc]
      have hu1_mul : (((u1⁻¹ : (ZMod M)ˣ) : ZMod M)) * (p₁ : ZMod M) = 1 := by
        rw [show (p₁ : ZMod M) = (u1 : ZMod M) from (IsUnit.unit_spec _).symm]
        exact Units.inv_mul u1
      rw [hu1_mul, one_mul]
    have hcard_le : ((slice p₁).card : ℝ) ≤ (Sp.card : ℝ) := by
      have : (slice p₁).card ≤ Sp.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub_sp
      exact_mod_cast this
    refine hcard_le.trans ?_
    rw [show (Sp.card : ℝ) = btPiAP (x + y) M b - btPiAP x M b from
      card_primes_Ioc_modEq_eq_bt (le_add_of_nonneg_right (by dsimp only [y]; positivity)) M b]
    have hy_ge : (W : ℝ) / (n : ℝ) ^ β ≤ y := by
      dsimp [y]
      calc (W : ℝ) / (n : ℝ) ^ β
          ≤ ((v - u : ℕ) : ℝ) / (n : ℝ) ^ β := div_le_div_of_nonneg_right (by exact_mod_cast huv1) (by positivity)
        _ ≤ ((v - u : ℕ) : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp1_pos hp1_le
    have hy_div_M : Real.exp (1 / 100 * L) ≤ y / (M : ℝ) := by
      refine hbt_arg.trans ?_
      calc (W : ℝ) / ((n : ℝ) ^ β * (M : ℝ))
          = ((W : ℝ) / (n : ℝ) ^ β) / (M : ℝ) := by ring
        _ ≤ y / (M : ℝ) := div_le_div_of_nonneg_right hy_ge hM_posR.le
    have hMy : (M : ℝ) < y :=
      (one_lt_div hM_posR).mp ((Real.one_lt_exp_iff.mpr (by positivity)).trans_le hy_div_M)
    have hbt := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
      (x := x) (y := y) (q := M) (a := b) (by dsimp only [x]; positivity) hMpos hMy
    refine hbt.trans ?_
    have hlog_ge : 1 / 100 * L ≤ Real.log (y / (M : ℝ)) := by
      rw [← Real.log_exp (1 / 100 * L)]
      exact Real.log_le_log (Real.exp_pos _) hy_div_M
    have hy_le : y ≤ 2 * (W : ℝ) / (p₁ : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast huv2) hp1_pos.le
    calc 2 * y / ((M.totient : ℝ) * Real.log (y / (M : ℝ)))
        ≤ 2 * (2 * (W : ℝ) / (p₁ : ℝ)) / ((M.totient : ℝ) * (1 / 100 * L)) := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hlog_ge hphi_pos.le
      _ = 400 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) := by ring
      _ ≤ 500 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) := by
          have h1 : 400 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) =
              400 * ((W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ))) := by ring
          have h2 : 500 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) =
              500 * ((W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ))) := by ring
          rw [h1, h2]
          have : (0 : ℝ) ≤ (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ)) := by positivity
          nlinarith
  calc (S_cell.card : ℝ)
      ≤ ((P_band.biUnion slice).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ (∑ p₁ ∈ P_band, ((slice p₁).card : ℝ)) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p₁ ∈ P_band, (500 * (W : ℝ) / ((M.totient : ℝ) * L) * (1 / (p₁ : ℝ))) :=
        Finset.sum_le_sum hslice_le
    _ = (500 * (W : ℝ) / ((M.totient : ℝ) * L)) * ∑ p₁ ∈ P_band, (1 / (p₁ : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (500 * (W : ℝ) / ((M.totient : ℝ) * L)) * 25 :=
        mul_le_mul_of_nonneg_left hSband_le (by positivity)
    _ = 12500 * (W : ℝ) / ((M.totient : ℝ) * L) := by ring

lemma exists_capped_pool {L_int R_int W M K : ℕ} {P : Finset ℕ} {cap : ℕ → ℕ}
    (hW : 0 < W) (hLR : W ≤ R_int - L_int) (hM : 0 < M) (hK : 1 ≤ K)
    (hP_sub : P ⊆ Finset.Ico L_int R_int)
    (hcell_le : ∀ j < (R_int - L_int) / W, ∀ a < M,
      ((P ∩ Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))).filter
        (fun q => q % M = a)).card ≤ K * cap j) :
    ∃ P' ⊆ P,
      (∀ j < (R_int - L_int) / W, ∀ a < M,
        ((P' ∩ Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))).filter
          (fun q => q % M = a)).card ≤ cap j) ∧
      P.card ≤ K * P'.card := by
  set N := (R_int - L_int) / W
  set pt := blkPt L_int R_int W
  let cell : ℕ × ℕ → Finset ℕ := fun ja =>
    (P ∩ Finset.Ico (pt ja.1) (pt (ja.1 + 1))).filter (fun q => q % M = ja.2)
  have hchoose : ∀ ja : ℕ × ℕ, ∃ S ⊆ cell ja, S.card = min (cell ja).card (cap ja.1) :=
    fun ja => Finset.exists_subset_card_eq (min_le_left _ _)
  choose subCell hsubCell_sub hsubCell_card using hchoose
  let idx := Finset.range N ×ˢ Finset.range M
  let P' := idx.biUnion subCell
  have hdisj_cell : Set.PairwiseDisjoint (idx : Set (ℕ × ℕ)) cell := by
    rintro ⟨j₁, a₁⟩ h1 ⟨j₂, a₂⟩ h2 hne
    simp only [idx, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [cell, Finset.mem_filter, Finset.mem_inter] at hq1 hq2
    by_cases hj : j₁ = j₂
    · subst hj
      exact hne (Prod.ext rfl (hq1.2.symm.trans hq2.2))
    · have hbd := blk_pairwiseDisjoint hW
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h1.1))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h2.1)) hj
      exact Finset.disjoint_left.mp hbd hq1.1.2 hq2.1.2
  have hdisj_sub : Set.PairwiseDisjoint (idx : Set (ℕ × ℕ)) subCell :=
    fun x hx y hy hne => (hdisj_cell hx hy hne).mono (hsubCell_sub x) (hsubCell_sub y)
  have hP_eq : P = idx.biUnion cell := by
    ext q
    simp only [idx, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, cell,
      Finset.mem_filter, Finset.mem_inter]
    constructor
    · intro hq
      have hqIco := hP_sub hq
      rw [← biUnion_blk_eq_Ico hW hLR, Finset.mem_biUnion] at hqIco
      rcases hqIco with ⟨j, hj, hqB⟩
      exact ⟨(j, q % M), ⟨Finset.mem_range.mp hj, Nat.mod_lt q hM⟩, ⟨hq, hqB⟩, rfl⟩
    · rintro ⟨_, _, ⟨hq, _⟩, _⟩
      exact hq
  have hP'_sub : P' ⊆ P := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨ja, _, hq_s⟩
    have hq_c := hsubCell_sub ja hq_s
    simp only [cell, Finset.mem_filter, Finset.mem_inter] at hq_c
    exact hq_c.1.1
  refine ⟨P', hP'_sub, ?_, ?_⟩
  · intro j hj a ha
    have hsub_eq : (P' ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) ⊆
        subCell (j, a) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_inter, P', Finset.mem_biUnion] at hq
      rcases hq.1.1 with ⟨⟨j', a'⟩, hja', hq_s⟩
      have hq_c := hsubCell_sub (j', a') hq_s
      simp only [cell, Finset.mem_filter, Finset.mem_inter] at hq_c
      have hj_eq : j' = j := by
        by_contra hne
        have hbd := blk_pairwiseDisjoint hW
          (Finset.mem_coe.mpr (Finset.mem_product.mp hja').1)
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hne
        exact Finset.disjoint_left.mp hbd hq_c.1.2 hq.1.2
      have ha_eq : a' = a := hq_c.2.symm.trans hq.2
      subst hj_eq; subst ha_eq
      exact hq_s
    calc ((P' ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card
        ≤ (subCell (j, a)).card := Finset.card_le_card hsub_eq
      _ = min (cell (j, a)).card (cap j) := hsubCell_card (j, a)
      _ ≤ cap j := min_le_right _ _
  · rw [hP_eq, Finset.card_biUnion hdisj_cell, Finset.card_biUnion hdisj_sub, Finset.mul_sum]
    refine Finset.sum_le_sum fun ja hja => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hja
    rw [hsubCell_card ja]
    exact le_mul_min_of_le_mul hK (hcell_le ja.1 hja.1 ja.2 hja.2)


end Nf01Proof
