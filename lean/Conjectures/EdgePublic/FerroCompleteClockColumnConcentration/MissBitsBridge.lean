import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockSlices

noncomputable section
namespace FCCC.MB

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS
open scoped Classical Topology

private lemma rev_div_eq {K D m : ℕ} (hK : 0 < K) (hm : m < K * D) :
    (K * D - (m + 1)) / K = D - 1 - m / K := by
  have hd : K * (m / K) + Nat.mod m K = m := Nat.div_add_mod m K
  have hrm : Nat.mod m K < K := Nat.mod_lt m hK
  have hqlt : m / K < D := Nat.div_lt_of_lt_mul hm
  have hsum : K * (D - 1 - m / K) + (K - 1 - Nat.mod m K) + (m + 1) = K * D := by
    have hq_le : m / K ≤ D - 1 := Nat.le_sub_one_of_lt hqlt
    have hD1 : 1 ≤ D := Nat.pos_of_ne_zero fun h => by simp [h] at hm
    have h1 : K * (D - 1 - m / K) + K * (m / K) + K = K * D := by
      rw [← mul_add, Nat.sub_add_cancel hq_le, ← mul_add_one, Nat.sub_add_cancel hD1]
    have h2 : K * (m / K) + Nat.mod m K = m := hd
    have h3 : K - 1 - Nat.mod m K + Nat.mod m K + 1 = K := by omega
    linarith
  have hsub : K * D - (m + 1) = K * (D - 1 - m / K) + (K - 1 - Nat.mod m K) := by omega
  have hrem_lt : K - 1 - Nat.mod m K < K := by omega
  rw [hsub, Nat.mul_add_div hK, Nat.div_eq_of_lt hrem_lt, add_zero]

private lemma missClockW_iff_sliceW {l D K : ℕ} (hK : 0 < K) (hD : 0 < D)
    (U : Fin D → Finset EI') (x : X' l) (w : W' l) :
    (∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge x e ∉ (sliceW D w j).2) ↔
    (∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
      FCCC.DSP.shiftEdge x e ∉ (sliceW (K * D) w i).2) := by
  have hKD : 0 < K * D := Nat.mul_pos hK hD
  constructor
  · intro h i e he hmem
    let j : Fin D := ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩
    apply h j e he
    simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty] at hmem ⊢
    obtain ⟨t, ht, ht1, ht2⟩ := hmem
    refine ⟨t, ht, ?_, ?_⟩
    · have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hKDp : (0 : ℝ) < ((K * D : ℕ) : ℝ) := Nat.cast_pos.mpr hKD
      have h1 : (j.val : ℝ) * (K : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.div_mul_le_self i.val K
      have h2 : (j.val : ℝ) / (D : ℝ) ≤ (i.val : ℝ) / ((K * D : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hDp hKDp]; push_cast; nlinarith
      exact h2.trans ht1
    · have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hKDp : (0 : ℝ) < ((K * D : ℕ) : ℝ) := Nat.cast_pos.mpr hKD
      have h1 : i.val + 1 ≤ (j.val + 1) * K := by
        have := Nat.div_add_mod i.val K
        have := Nat.mod_lt i.val hK
        dsimp [j]; nlinarith
      have h2 : ((i.val + 1 : ℕ) : ℝ) / ((K * D : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ hKDp hDp]
        have h1' : ((i.val + 1 : ℕ) : ℝ) ≤ (((j.val + 1) * K : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1' ⊢; nlinarith
      exact lt_of_lt_of_le ht2 h2
  · intro h j e he hmem
    simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty] at hmem
    obtain ⟨t, ht, ht1, ht2⟩ := hmem
    have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hKDp : (0 : ℝ) < ((K * D : ℕ) : ℝ) := Nat.cast_pos.mpr hKD
    have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg j.val) hDp.le) ht1
    have hfl : ⌊t * ((K * D : ℕ) : ℝ)⌋₊ < K * D := by
      have hj2 : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
        rw [div_le_one hDp]; exact_mod_cast j.isLt
      have htlt : t < 1 := lt_of_lt_of_le ht2 hj2
      exact (Nat.floor_lt (mul_nonneg ht0 hKDp.le)).mpr (by nlinarith)
    let i : Fin (K * D) := ⟨⌊t * ((K * D : ℕ) : ℝ)⌋₊, hfl⟩
    have hi1 : (i.val : ℝ) / ((K * D : ℕ) : ℝ) ≤ t := by
      rw [div_le_iff₀ hKDp]; exact Nat.floor_le (mul_nonneg ht0 hKDp.le)
    have hi2 : t < ((i.val + 1 : ℕ) : ℝ) / ((K * D : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hKDp]
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * ((K * D : ℕ) : ℝ))
    have hdiv : i.val / K = j.val := by
      have hlo : j.val * K ≤ i.val := Nat.le_floor (by
        calc ((j.val * K : ℕ) : ℝ) = (j.val : ℝ) * (K : ℝ) := by push_cast; ring
          _ = ((j.val : ℝ) / (D : ℝ)) * ((K * D : ℕ) : ℝ) := by push_cast; field_simp [hDp.ne']
          _ ≤ t * ((K * D : ℕ) : ℝ) := mul_le_mul_of_nonneg_right ht1 hKDp.le)
      have hhi : i.val < (j.val + 1) * K := (Nat.floor_lt (mul_nonneg ht0 hKDp.le)).mpr (by
        calc t * ((K * D : ℕ) : ℝ)
            < (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) * ((K * D : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right ht2 hKDp
          _ = (((j.val + 1) * K : ℕ) : ℝ) := by push_cast; field_simp [hDp.ne'])
      have hhi' : i.val < K * (j.val + 1) := by linarith
      have h1 : j.val ≤ i.val / K := (Nat.le_div_iff_mul_le hK).mpr hlo
      have h2 : i.val / K < j.val + 1 := Nat.div_lt_of_lt_mul hhi'
      omega
    refine h i e (by rw [show (⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin D) = j from Fin.ext hdiv]; exact he) ?_
    simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty]
    exact ⟨t, ht, hi1, hi2⟩

private lemma missBits_eq_slice_rev {l D K : ℕ} (hK : 0 < K) (hD : 0 < D)
    (U : Fin D → Finset EI') (x : X' l) (q : Fin (K * D) → W l) :
    let hlen : K * D - 1 + 1 = K * D := Nat.sub_add_cancel (Nat.mul_pos hK hD)
    let eIdx : FTOD.FixedClock.T (K * D - 1) ≃ Fin (K * D) := finCongr hlen
    (if ∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
        FCCC.DSP.shiftEdge x e ∉ (q i.rev).2 then (1 : ℝ) else 0) =
    FCCC.DSP.missBits hK hD (fun r => U (Fin.rev r)) x
      (FTOD.FLC.mask (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q)) := by
  intro hlen eIdx
  dsimp [FCCC.DSP.missBits, FTOD.FLC.mask]
  have hiff : (∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
        FCCC.DSP.shiftEdge x e ∉ (q i.rev).2) ↔
      (∀ j : FTOD.FixedClock.T (K * D - 1),
        ∀ e ∈ U (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩),
          decide (FCCC.DSP.shiftEdge x e ∈ (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q j).2) = false) := by
    constructor
    · intro h j e he
      simp only [decide_eq_false_iff_not]
      have hj : j.val < K * D := lt_of_lt_of_eq j.isLt hlen
      have hi : (eIdx j).rev.val / K = (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul hj⟩).val := by
        change (K * D - (j.val + 1)) / K = D - (j.val / K + 1)
        rw [rev_div_eq hK hj]; omega
      have hhe : e ∈ U ⟨(eIdx j).rev.val / K, Nat.div_lt_of_lt_mul (eIdx j).rev.isLt⟩ := by
        rwa [show (⟨(eIdx j).rev.val / K, Nat.div_lt_of_lt_mul (eIdx j).rev.isLt⟩ : Fin D) =
          Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul hj⟩ from Fin.ext hi]
      have hq := h (eIdx j).rev e hhe
      rw [Fin.rev_rev] at hq
      simpa only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm] using hq
    · intro h i e he
      let j : FTOD.FixedClock.T (K * D - 1) := eIdx.symm i.rev
      have hdiv : (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩).val = i.val / K := by
        have h1 : j.val / K = D - 1 - i.val / K := rev_div_eq hK i.isLt
        have hqlt : i.val / K < D := Nat.div_lt_of_lt_mul i.isLt
        change D - (j.val / K + 1) = i.val / K
        rw [h1]
        have : D - 1 - i.val / K + 1 + i.val / K = D := by
          have := Nat.sub_add_cancel (show i.val / K ≤ D - 1 from Nat.le_sub_one_of_lt hqlt)
          have := Nat.sub_add_cancel (show 1 ≤ D from hD)
          omega
        exact Nat.sub_eq_of_eq_add (by omega : D = i.val / K + (D - 1 - i.val / K + 1))
      have hhe : e ∈ U (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩) := by
        rwa [show Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩ =
          ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩ from Fin.ext hdiv]
      have hq := h j e hhe
      simp only [decide_eq_false_iff_not, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm] at hq
      change FCCC.DSP.shiftEdge x e ∉ (q (eIdx (eIdx.symm i.rev))).2 at hq
      rwa [Equiv.apply_symm_apply] at hq
  by_cases hp : ∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
      FCCC.DSP.shiftEdge x e ∉ (q i.rev).2
  · rw [ite_eq_left hp]; symm; exact ite_eq_left (hiff.mp hp)
  · rw [ite_eq_right hp]; symm; exact ite_eq_right (fun h => hp (hiff.mpr h))

/-- Full-volume exponential tail for `missClockW U` at zero magnetic field `(β, 0)`. -/
theorem missClockW_tail {D : ℕ} (hD : 0 < D) (U : Fin D → Finset EI')
    {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ l ≥ N, ∀ a : X' l → ℝ, (∀ x, |a x| ≤ 1) →
        av' l β 0 (fun w =>
          if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
          then 1 else 0) ≤ Real.exp (-c * (V' l : ℝ)) := by
  obtain ⟨K, hK, c, N, hc, htail⟩ := FCCC.DSP.missBits_tail hD (fun r => U (Fin.rev r)) hβ hε
  refine ⟨c, N, hc, fun l hl a ha => ?_⟩
  have hKD : 0 < K * D := Nat.mul_pos hK hD
  have hlen : K * D - 1 + 1 = K * D := Nat.sub_add_cancel hKD
  let eIdx : FTOD.FixedClock.T (K * D - 1) ≃ Fin (K * D) := finCongr hlen
  have hZ : raw' l β 0 (fun _ => 1) = FTOD.part l β 0 := by
    have := raw'_slices_eq_net l (K * D) hKD hβ.le 0 (fun _ => 1)
    rw [this]
    refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => W l) eIdx.symm) _ _ fun q => ?_).trans
      (by simpa only [FTOD.part, FTOD.total] using FTOD.FLC.sum_law (D := K * D - 1) (l := l) β (FTOD.weight 0))
    have hdt : β / (2 * ((K * D : ℕ) : ℝ)) = FTOD.FLC.dt β (K * D - 1) := by
      dsimp [FTOD.FLC.dt]
      rw [show ((K * D - 1 : ℕ) : ℝ) + 1 = ((K * D : ℕ) : ℝ) by exact_mod_cast hlen]; ring
    have hlaw : (∏ j : Fin (K * D), ker l (β / (2 * ((K * D : ℕ) : ℝ))) (q j)) =
        FTOD.FLC.law β (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
      rw [hdt]; dsimp [FTOD.FLC.law]; rw [← eIdx.prod_comp]
      refine Finset.prod_congr rfl fun i _ => by simp [Equiv.piCongrLeft_apply_eq_cast]
    have hnet : FTOD.Clock.joined (fun j => (q j).1) =
        FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
      dsimp [FTOD.FixedClock.net, FTOD.Clock.joined]; congr 1; apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp [List.getElem_finRange, Equiv.piCongrLeft_apply_eq_cast, eIdx]
    rw [hlaw, hnet, mul_one]
  let p0 : ℝ := (∑ p : FTOD.FixedClock.Path l (K * D - 1),
    FTOD.FLC.law β p * FTOD.weight 0 (FTOD.FixedClock.net p) *
      FCCC.DSP.missBits hK hD (fun r => U (Fin.rev r)) 0 (FTOD.FLC.mask p)) / FTOD.part l β 0
  have hp0 : av' l β 0 (missClockW U 0) = p0 := by
    dsimp [av', p0]; rw [raw'_missBits_eq hK hD U 0 β hβ.le, hZ]
  let G (q : Fin (K * D) → W l) : ℝ :=
    if ε * (V' l : ℝ) < |∑ x : X' l, a x *
      ((if ∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
          FCCC.DSP.shiftEdge x e ∉ (q i).2 then (1 : ℝ) else 0) - p0)|
    then 1 else 0
  have hG_eq (w : W' l) :
      (if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
        then (1 : ℝ) else 0) = G (sliceW (K * D) w) := by
    rw [hp0]; dsimp [G, missClockW]
    refine if_congr (Iff.of_eq (by
      congr 2; refine Finset.sum_congr rfl fun x _ => congrArg (a x * ·) (congrArg (· - p0) ?_)
      exact if_congr (missClockW_iff_sliceW hK hD U x w) rfl rfl)) rfl rfl
  have hnum : raw' l β 0 (fun w =>
      if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
      then 1 else 0) =
      ∑ p : FTOD.FixedClock.Path l (K * D - 1),
        FTOD.FLC.law β p * FTOD.weight 0 (FTOD.FixedClock.net p) *
          FTOD.FixedClock.Final.flag (ε * (FTOD.V l : ℝ))
            |∑ x : FTOD.X l, a x * (FCCC.DSP.missBits hK hD (fun r => U (Fin.rev r)) x (FTOD.FLC.mask p) - p0)| := by
    rw [show (fun w => if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
          then (1 : ℝ) else 0) = fun w => G (sliceW (K * D) w) from funext hG_eq,
        raw'_slices_eq_net l (K * D) hKD hβ.le 0 G]
    refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => W l) eIdx.symm) _ _ fun q => ?_
    have hdt : β / (2 * ((K * D : ℕ) : ℝ)) = FTOD.FLC.dt β (K * D - 1) := by
      dsimp [FTOD.FLC.dt]
      rw [show ((K * D - 1 : ℕ) : ℝ) + 1 = ((K * D : ℕ) : ℝ) by exact_mod_cast hlen]; ring
    have hlaw : (∏ j : Fin (K * D), ker l (β / (2 * ((K * D : ℕ) : ℝ))) (q j)) =
        FTOD.FLC.law β (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
      rw [hdt]; dsimp [FTOD.FLC.law]; rw [← eIdx.prod_comp]
      refine Finset.prod_congr rfl fun i _ => by simp [Equiv.piCongrLeft_apply_eq_cast]
    have hnet : FTOD.Clock.joined (fun j => (q j).1) =
        FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
      dsimp [FTOD.FixedClock.net, FTOD.Clock.joined]; congr 1; apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp [List.getElem_finRange, Equiv.piCongrLeft_apply_eq_cast, eIdx]
    rw [hlaw, hnet]; congr 1
    dsimp [G, FTOD.FixedClock.Final.flag]
    refine if_congr (Iff.of_eq (by
      congr 2; refine Finset.sum_congr rfl fun x _ => congrArg (a x * ·) (congrArg (· - p0) ?_)
      exact missBits_eq_slice_rev hK hD U x q)) rfl rfl
  rw [show av' l β 0 (fun w =>
      if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
      then (1 : ℝ) else 0) =
    raw' l β 0 (fun w =>
      if ε * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW U x w - av' l β 0 (missClockW U 0))|
      then (1 : ℝ) else 0) / raw' l β 0 (fun _ => 1) from rfl, hnum, hZ]
  exact htail l hl a ha

end FCCC.MB
end
