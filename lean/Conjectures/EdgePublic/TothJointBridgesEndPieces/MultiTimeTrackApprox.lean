import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeEngine

/-!
# Multi-Time Path-Space Discrete Torus Coupling (§16.5)

Couples BOTH the truncated continuous-time real cylinder probability `P_real(S_trunc)` and the
denominator-cancelled shifted reference probability `P_ref'(S_trunc)` simultaneously to the
exact LHS of `PathTraceCylinder.abs_realPath_sub_refPath_le` on the discrete layered torus
`Tor d L`, for any fixed finite query set `Q : Finset ℚ`, finite truncated outcome set `S_trunc`,
and arbitrary tolerance `ε > 0`.
-/

namespace TothJBE

open scoped Matrix Classical
open MeasureTheory

noncomputable section

/-! ## Section 1: Discrete Step Index `discStepIdx` and Branch Alignment -/

/-- Exact discrete step index in `[0, (j i + 1) * (2 * d * N)]` matching all three piecewise
branches of the continuous-time reference path measure `ρ j ω`. -/
def discStepIdx (β h : ℝ) (d N r_h : ℕ) {r : ℕ} (j : Fin r → ℕ) (i : Fin r) (q : ℚ) : ℕ :=
  let time := ((j i : ℝ) + 1) * β
  let t := max 0 (min time (q : ℝ))
  if t ≤ h then 2 * d * min r_h (Nat.floor (t * (N : ℝ) / β))
  else if time - h ≤ t then
    (j i + 1) * (2 * d * N) - 2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β))
  else
    let k := Nat.floor (t / β)
    let r_tf := min (N - 1) (Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β))
    2 * d * (k * N + r_tf)

lemma phase_eq_rat_of_mid {β h : ℝ} (hh : 0 < h) {ji : ℕ} {q : ℚ}
    (h1 : ¬ max 0 (min (((ji : ℝ) + 1) * β) (q : ℝ)) ≤ h)
    (h2 : ¬ ((ji : ℝ) + 1) * β - h ≤ max 0 (min (((ji : ℝ) + 1) * β) (q : ℝ))) :
    max 0 (min (((ji : ℝ) + 1) * β) (q : ℝ)) = (q : ℝ) := by
  have hgt : h < max 0 (min (((ji : ℝ) + 1) * β) (q : ℝ)) := lt_of_not_ge h1
  have hlt : max 0 (min (((ji : ℝ) + 1) * β) (q : ℝ)) < ((ji : ℝ) + 1) * β - h := lt_of_not_ge h2
  have hpos : 0 < min (((ji : ℝ) + 1) * β) (q : ℝ) := by
    by_contra hle; push Not at hle
    rw [max_eq_left hle] at hgt; linarith
  rw [max_eq_right hpos.le] at hlt ⊢
  have hq_lt : (q : ℝ) < ((ji : ℝ) + 1) * β := by
    rcases le_or_gt (((ji : ℝ) + 1) * β) (q : ℝ) with hge | hq
    · rw [min_eq_left hge] at hlt; linarith
    · exact hq
  exact min_eq_right hq_lt.le

lemma discStepIdx_mid_props {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    {d N r_h r : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hr_eq : r_h = Nat.floor (h * (N : ℝ) / β)) (h4rh : 4 * r_h ≤ N)
    (j : Fin r → ℕ) (i : Fin r) (q : ℚ)
    (h1 : ¬ max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ)) ≤ h)
    (h2 : ¬ ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ)))
    (hN_gap : β / (max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ)) - h) < (N : ℝ)) :
    let t := max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ))
    let k := Nat.floor (t / β)
    let r_tf := min (N - 1) (Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β))
    k ≤ j i ∧
    r_tf = Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β) ∧
    r_tf < N ∧
    r_h < k * N + r_tf ∧
    k * N + r_tf < (j i + 1) * N - r_h ∧
    discStepIdx β h d N r_h j i q = 2 * d * (k * N + r_tf) ∧
    |(((k * N + r_tf - r_h : ℕ) : ℝ) * (β / (N : ℝ))) - (t - h)| ≤ β / (N : ℝ) := by
  intro t k r_tf
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht_gt : h < t := lt_of_not_ge h1
  have ht_lt : t < ((j i : ℝ) + 1) * β - h := lt_of_not_ge h2
  have ht_pos : 0 < t := lt_trans hh ht_gt
  have hdiv_lt : t / β < ((j i + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hβ]; push_cast; linarith
  have hk_lt : k < j i + 1 := (Nat.floor_lt (by positivity)).mpr hdiv_lt
  have hk_le : k ≤ j i := by omega
  have htf_nn : 0 ≤ t - (k : ℝ) * β := by
    have hfl : (k : ℝ) ≤ t / β := Nat.floor_le (by positivity)
    have := (le_div_iff₀ hβ).mp hfl; linarith
  have htf_lt : t - (k : ℝ) * β < β := by
    have hfl : t / β < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have := (div_lt_iff₀ hβ).mp hfl; linarith
  have hrtf_ltN : Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β) < N := by
    refine (Nat.floor_lt (by positivity)).mpr ?_
    rw [div_lt_iff₀ hβ]; nlinarith
  have hrtf_eq : r_tf = Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β) :=
    min_eq_right (by omega)
  have hrtf_lt : r_tf < N := by omega
  -- Approximation of `t` by `(k * N + r_tf) * (β / N)`
  have hkn_le : ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) ≤ t := by
    have hfl : (r_tf : ℝ) ≤ (t - (k : ℝ) * β) * (N : ℝ) / β := by
      rw [hrtf_eq]; exact Nat.floor_le (by positivity)
    have h1' : (r_tf : ℝ) * (β / (N : ℝ)) ≤ t - (k : ℝ) * β := by
      calc (r_tf : ℝ) * (β / (N : ℝ))
          ≤ ((t - (k : ℝ) * β) * (N : ℝ) / β) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = t - (k : ℝ) * β := by field_simp [hβ.ne', hNpos.ne']
    have hrew : ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) =
        (k : ℝ) * β + (r_tf : ℝ) * (β / (N : ℝ)) := by
      push_cast; field_simp [hNpos.ne']
    linarith
  have hkn_gt : t - β / (N : ℝ) < ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) := by
    have hfl : (t - (k : ℝ) * β) * (N : ℝ) / β < (r_tf : ℝ) + 1 := by
      rw [hrtf_eq]; exact Nat.lt_floor_add_one _
    have h1' : t - (k : ℝ) * β - β / (N : ℝ) < (r_tf : ℝ) * (β / (N : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right hfl (show 0 < β / (N : ℝ) by positivity)
      have hl : ((t - (k : ℝ) * β) * (N : ℝ) / β) * (β / (N : ℝ)) = t - (k : ℝ) * β := by
        field_simp [hβ.ne', hNpos.ne']
      linarith
    have hrew : ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) =
        (k : ℝ) * β + (r_tf : ℝ) * (β / (N : ℝ)) := by
      push_cast; field_simp [hNpos.ne']
    linarith
  have hrh_le_h : (r_h : ℝ) * (β / (N : ℝ)) ≤ h := by
    have hfl : (r_h : ℝ) ≤ h * (N : ℝ) / β := by rw [hr_eq]; exact Nat.floor_le (by positivity)
    calc (r_h : ℝ) * (β / (N : ℝ))
        ≤ (h * (N : ℝ) / β) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = h := by field_simp [hβ.ne', hNpos.ne']
  have hrh_gt_h : h - β / (N : ℝ) < (r_h : ℝ) * (β / (N : ℝ)) := by
    have hfl : h * (N : ℝ) / β < (r_h : ℝ) + 1 := by rw [hr_eq]; exact Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl (show 0 < β / (N : ℝ) by positivity)
    have hl : (h * (N : ℝ) / β) * (β / (N : ℝ)) = h := by field_simp [hβ.ne', hNpos.ne']
    linarith
  have hgap_lt : β / (N : ℝ) < t - h := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ (show 0 < t - h by linarith)).mp hN_gap
    linarith
  have hrh_lt_kn : r_h < k * N + r_tf := by
    have hR : (r_h : ℝ) * (β / (N : ℝ)) < ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) := by linarith
    have hR' : (r_h : ℝ) < ((k * N + r_tf : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right hR (by positivity)
    exact_mod_cast hR'
  have hkn_lt_hi : k * N + r_tf < (j i + 1) * N - r_h := by
    have hleN : r_h ≤ (j i + 1) * N := (show r_h ≤ N by omega).trans (Nat.le_mul_of_pos_left N (Nat.succ_pos _))
    have hrew : (((j i + 1) * N - r_h : ℕ) : ℝ) * (β / (N : ℝ)) =
        ((j i : ℝ) + 1) * β - (r_h : ℝ) * (β / (N : ℝ)) := by
      rw [Nat.cast_sub hleN]; push_cast; field_simp [hNpos.ne']
    have hR : ((k * N + r_tf : ℕ) : ℝ) * (β / (N : ℝ)) <
        (((j i + 1) * N - r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by linarith
    have hR' : ((k * N + r_tf : ℕ) : ℝ) < (((j i + 1) * N - r_h : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right hR (by positivity)
    exact_mod_cast hR'
  have hidx_eq : discStepIdx β h d N r_h j i q = 2 * d * (k * N + r_tf) := by
    unfold discStepIdx
    simp only [h1, h2, ite_false]
    rfl
  have habs_le : |(((k * N + r_tf - r_h : ℕ) : ℝ) * (β / (N : ℝ))) - (t - h)| ≤ β / (N : ℝ) := by
    rw [Nat.cast_sub hrh_lt_kn.le, sub_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hk_le, hrtf_eq, hrtf_lt, hrh_lt_kn, hkn_lt_hi, hidx_eq, habs_le⟩

/-! ## Section 2: Discrete Reference Factor & Product Expansion -/

def refDiscFactor {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β h : ℝ) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (z : Fin r → ↥Q → Fin d → ℤ) (i : Fin r)
    (ωL ωR : EdgeCfg d L N hd) : ℝ :=
  let time := ((j i : ℝ) + 1) * β
  let okL : Prop := ∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h →
    seqWalk hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
      (2 * d * min r_h (Nat.floor (max 0 (min time (q.1 : ℝ)) * (N : ℝ) / β)))
      (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)
  let okR : Prop := ∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
    time - h ≤ max 0 (min time (q.1 : ℝ)) →
    seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
      (2 * d * min r_h (Nat.floor ((time - max 0 (min time (q.1 : ℝ))) * (N : ℝ) / β)))
      (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)
  (if okL ∧ okR then (1 : ℝ) else 0) *
    ∑ bits : Fin (midLen d N r_h (j i + 1)) → Bool,
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
            (midLen d N r_h (j i + 1)) le_rfl =
          vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (b i)) ∧
         (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
           ¬ time - h ≤ max 0 (min time (q.1 : ℝ)) →
           ∃ hk : discStepIdx β h d N r_h j i q.1 - 2 * d * r_h ≤ midLen d N r_h (j i + 1),
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
               (discStepIdx β h d N r_h j i q.1 - 2 * d * r_h) hk = redT (L := L) (z i q)) then
        singleMidMass β N bits
      else 0

lemma refDiscFactor_nonneg {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β h : ℝ} (hβ : 0 < β) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (z : Fin r → ↥Q → Fin d → ℤ) (i : Fin r)
    (ωL ωR : EdgeCfg d L N hd) :
    0 ≤ refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωL ωR := by
  unfold refDiscFactor
  refine mul_nonneg (by split_ifs <;> norm_num) ?_
  apply Finset.sum_nonneg; intro bits _
  split_ifs
  · exact singleMidMass_nonneg hβ hN bits
  · exact le_rfl

lemma refDiscFactor_le_one {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β h : ℝ} (hβ : 0 < β) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (z : Fin r → ↥Q → Fin d → ℤ) (i : Fin r)
    (ωL ωR : EdgeCfg d L N hd) :
    refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωL ωR ≤ 1 := by
  dsimp only [refDiscFactor]
  have hsum_le : (∑ bits : Fin (midLen d N r_h (j i + 1)) → Bool,
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
            (midLen d N r_h (j i + 1)) le_rfl =
          vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (b i)) ∧
         (∀ q : ↥Q, ¬ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
           ¬ ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) →
           ∃ hk : discStepIdx β h d N r_h j i q.1 - 2 * d * r_h ≤ midLen d N r_h (j i + 1),
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
               (discStepIdx β h d N r_h j i q.1 - 2 * d * r_h) hk = redT (L := L) (z i q)) then
        singleMidMass β N bits
      else 0) ≤ 1 := by
    rw [← sum_singleMidMass_eq_one (β := β) (N := N) (K := midLen d N r_h (j i + 1))]
    apply Finset.sum_le_sum; intro bits _
    split_ifs
    · exact le_rfl
    · exact singleMidMass_nonneg hβ hN bits
  have hsum_nn : 0 ≤ ∑ bits : Fin (midLen d N r_h (j i + 1)) → Bool,
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
            (midLen d N r_h (j i + 1)) le_rfl =
          vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (b i)) ∧
         (∀ q : ↥Q, ¬ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
           ¬ ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) →
           ∃ hk : discStepIdx β h d N r_h j i q.1 - 2 * d * r_h ≤ midLen d N r_h (j i + 1),
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a i))) bits
               (discStepIdx β h d N r_h j i q.1 - 2 * d * r_h) hk = redT (L := L) (z i q)) then
        singleMidMass β N bits
      else 0 := Finset.sum_nonneg fun bits _ => by
    split_ifs; exact singleMidMass_nonneg hβ hN bits; exact le_rfl
  split_ifs
  · simpa using hsum_le
  · simp

lemma refDiscFactor_depends_L {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β h : ℝ) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (z : Fin r → ↥Q → Fin d → ℤ) (i : Fin r)
    {ω₁ ω₂ ωR : EdgeCfg d L N hd}
    (hag : ∀ e : EdgeSw d L N hd, roundOf e.1.1 < r_h → ω₁ e = ω₂ e) :
    refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ω₁ ωR =
      refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ω₂ ωR := by
  have hwalk : ∀ (k : ℕ) (hk : k ≤ 2 * d * r_h),
      seqWalk hL hd ω₁ (fwdEndSeq hd hN r_h) (redT (L := L) (a i)) k hk =
      seqWalk hL hd ω₂ (fwdEndSeq hd hN r_h) (redT (L := L) (a i)) k hk := by
    have htouched := seqTouchedSw_agree hL hd (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
      (ω₁ := ω₁) (ω₂ := ω₂) fun e he => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        apply hag
        rw [edgeSwOf_layer]; unfold roundOf
        rw [fwdEndSeq_val hd hN (r_h := r_h) (by omega)]
        exact Nat.div_lt_of_lt_mul (by have := t.isLt; linarith)
    exact htouched.1
  have hu : uEnd hL hd hN r_h ω₁ (redT (L := L) (a i)) =
      uEnd hL hd hN r_h ω₂ (redT (L := L) (a i)) := hwalk (2 * d * r_h) le_rfl
  unfold refDiscFactor
  simp_rw [hwalk, hu]

lemma refDiscFactor_depends_R {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β h : ℝ) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (z : Fin r → ↥Q → Fin d → ℤ) (i : Fin r)
    {ωL ω₁ ω₂ : EdgeCfg d L N hd}
    (hag : ∀ e : EdgeSw d L N hd, N - r_h ≤ roundOf e.1.1 → ω₁ e = ω₂ e) :
    refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωL ω₁ =
      refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωL ω₂ := by
  have hwalk : ∀ (k : ℕ) (hk : k ≤ 2 * d * r_h),
      seqWalk hL hd ω₁ (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i)) k hk =
      seqWalk hL hd ω₂ (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i)) k hk := by
    have htouched := seqTouchedSw_agree hL hd (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
      (ω₁ := ω₁) (ω₂ := ω₂) fun e he => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        apply hag
        rw [edgeSwOf_layer]; unfold roundOf
        rw [bwdEndSeq_val hd hN hr1 (by omega)]
        exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * d)).mpr (by
          have := t.isLt; rw [mul_comm]
          have : 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * N := by
            have hsub := Nat.sub_add_cancel (show r_h ≤ N by omega)
            calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
              _ = 2 * d * N := by rw [hsub]
          omega)
    exact htouched.1
  have hv : vEnd hL hd hN r_h hr1 (by omega) ω₁ (redT (L := L) (b i)) =
      vEnd hL hd hN r_h hr1 (by omega) ω₂ (redT (L := L) (b i)) := hwalk (2 * d * r_h) le_rfl
  unfold refDiscFactor
  simp_rw [hwalk, hv]

lemma abs_prod_sub_prod_le_fin' {n : ℕ} (f g : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    |∏ i : Fin n, f i - ∏ i : Fin n, g i| ≤ ∑ i : Fin n, |f i - g i| := by
  have hgen : ∀ (s : Finset (Fin n)), |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
      rw [hsplit]
      have hpf : |∏ i ∈ s, f i| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hf i).1)]
        exact Finset.prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)
      have h1 : |(f a - g a) * ∏ i ∈ s, f i| ≤ |f a - g a| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hpf
      have h2 : |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
        rw [abs_mul, abs_of_nonneg (hg a).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg a).2).trans ih
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact hgen Finset.univ

/-! ## Comparison on arbitrary time intervals

The one-dimensional factorization and telescoping below are local versions of
the private arguments in `RWApproxCoupling`. For short intervals we bound the
wrap probability by the first moment of the total Poisson jump count.
-/

namespace ShortInterval

/-- 1D matching partner on `ZMod L`. -/
private def mate1D {L : ℕ} (par : ℕ) (a : ZMod L) : ZMod L :=
  if a.val % 2 = par then a + 1 else a - 1

/-- 1D single-matching transition matrix on `ZMod L`. -/
private def step1D {L : ℕ} (par : ℕ) (p : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun b a => if b = a then 1 - p else if b = mate1D par a then p else 0

/-- 1D single-round (`par = 0` then `par = 1`) transition matrix on `ZMod L`. -/
private def P1D {L : ℕ} [NeZero L] (p : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  step1D 1 p * step1D 0 p

/-- Wrapped continuous-time 1D heat kernel matrix on `ZMod L`. -/
private def W1D (L : ℕ) (t : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun b a => ∑' z : ℤ, if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0

/-- Tensor product of `d` 1D matrices on `Tor d L = Fin d → ZMod L`. -/
private def tensorMat {d L : ℕ} (F : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => ∏ i : Fin d, F i (y i) (x i)

private lemma tensorMat_one {d L : ℕ} :
    tensorMat (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) = 1 := by
  ext y x
  simp only [tensorMat, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i : Fin d, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma tensorMat_mul {d L : ℕ} [NeZero L]
    (F G : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    tensorMat F * tensorMat G = tensorMat (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tensorMat]
  have h1 : ∀ z : Tor d L, (∏ i : Fin d, F i (y i) (z i)) * (∏ i : Fin d, G i (z i) (x i)) =
      ∏ i : Fin d, F i (y i) (z i) * G i (z i) (x i) := fun z => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i c => F i (y i) c * G i c (x i))).symm

private lemma rwLayerMat_eq_tensorMat {d L N : ℕ} [NeZero L] (hd : 0 < d)
    (β : ℝ) (s : Fin (numLayers d N)) :
    rwLayerMat (L := L) hd β s =
      tensorMat (Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ))
        (mdir (layerM hd s)) (step1D (mpar (layerM hd s)) (pEdge β N))) := by
  ext y x
  set m := layerM hd s with hm_def
  set j := mdir m
  set par := mpar m
  simp only [rwLayerMat, tensorMat]
  rw [← hm_def]
  by_cases hoff : ∀ i : Fin d, i ≠ j → y i = x i
  · have hprod : (∏ i : Fin d,
        Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) i (y i) (x i)) =
        step1D par (pEdge β N) (y j) (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have her : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) i (y i) (x i) = 1 := by
        apply Finset.prod_eq_one; intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [Function.update_of_ne hne, hoff i hne]
      rw [her, mul_one, Function.update_self]
    rw [hprod]
    have hyx : y = x ↔ y j = x j := by
      constructor
      · intro h; rw [h]
      · intro hj; funext i; by_cases hi : i = j
        · subst hi; exact hj
        · exact hoff i hi
    have hym : y = mate m x ↔ y j = mate1D par (x j) := by
      have hm_eq : mate m x = Function.update x j (mate1D par (x j)) := by
        funext i; unfold mate isAnchor stepT prevT mate1D
        by_cases hpar : (x j).val % 2 = par <;> simp [j, par, hpar]
      rw [hm_eq]
      constructor
      · intro h; have := congrFun h j; simpa using this
      · intro hj; funext i; by_cases hi : i = j
        · subst hi; simpa using hj
        · simp [Function.update_of_ne hi, hoff i hi]
    unfold step1D
    by_cases h1 : y = x
    · simp [h1]
    · simp only [h1, mt hyx.mpr h1, ite_false]
      by_cases h2 : y = mate m x
      · have hm2 := hym.mp h2; simp only [hm2, ite_true]; simp only [h2, ite_true]
      · simp only [mt hym.mpr h2, ite_false]; simp only [h2, ite_false]
  · push Not at hoff
    obtain ⟨i, hij, hne⟩ := hoff
    have hprod0 : (∏ k : Fin d,
        Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) k (y k) (x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.update_of_ne hij, hne])
    rw [hprod0]
    have hyx : y ≠ x := fun h => hne (congrFun h i)
    have hym : y ≠ mate m x := by
      intro h
      have hi := congrFun h i
      unfold mate stepT prevT at hi
      split_ifs at hi <;> simp [j, Function.update_of_ne hij] at hi <;> exact hne hi
    simp [hyx, hym]

private lemma rwSegMat_one_round_eq_tensorMat {d L N : ℕ} [NeZero L] (hd : 0 < d)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0) :
    rwSegMat (L := L) hd β s₀ (2 * d) = tensorMat (fun _ : Fin d => P1D (L := L) (pEdge β N)) := by
  have hpref : ∀ r : ℕ, r ≤ d →
      rwSegMat (L := L) hd β s₀ (2 * r) =
        tensorMat (fun i : Fin d => if i.val < r then P1D (L := L) (pEdge β N) else 1) := by
    intro r hr
    induction r with
    | zero =>
      simp only [rwSegMat, Nat.not_lt_zero, ite_false]
      exact tensorMat_one.symm
    | succ r ih =>
      have hr_lt : r < d := by omega
      have hstep : rwSegMat (L := L) hd β s₀ (2 * (r + 1)) =
          rwLayerMat hd β (cycLayer s₀ (2 * r + 1)) *
          (rwLayerMat hd β (cycLayer s₀ (2 * r)) * rwSegMat hd β s₀ (2 * r)) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        simp only [rwSegMat]
      rw [hstep, ih (by omega), rwLayerMat_eq_tensorMat, rwLayerMat_eq_tensorMat,
        tensorMat_mul, tensorMat_mul]
      have hmod_div : ∀ k : ℕ, k < 2 * d →
          (cycLayer s₀ k).val % (2 * d) = k := by
        intro k hk
        dsimp only [cycLayer]
        have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
        rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      have hM0 : mdir (layerM hd (cycLayer s₀ (2 * r))) = ⟨r, hr_lt⟩ ∧
          mpar (layerM hd (cycLayer s₀ (2 * r))) = 0 := by
        have hv := hmod_div (2 * r) (by omega)
        constructor
        · ext; simp only [mdir, layerM, hv]; omega
        · simp only [mpar, layerM, hv]; omega
      have hM1 : mdir (layerM hd (cycLayer s₀ (2 * r + 1))) = ⟨r, hr_lt⟩ ∧
          mpar (layerM hd (cycLayer s₀ (2 * r + 1))) = 1 := by
        have hv := hmod_div (2 * r + 1) (by omega)
        constructor
        · ext; simp only [mdir, layerM, hv]; omega
        · simp only [mpar, layerM, hv]; omega
      rw [hM0.1, hM0.2, hM1.1, hM1.2]
      congr 1; funext i
      by_cases hi : i = ⟨r, hr_lt⟩
      · subst hi
        simp only [Function.update_self, Nat.lt_irrefl, ite_false, lt_add_iff_pos_right, zero_lt_one,
          ite_true, Matrix.mul_one, P1D]
      · have hval_ne : i.val ≠ r := fun h => hi (Fin.ext h)
        have hiff : i.val < r ↔ i.val < r + 1 := by omega
        simp only [Function.update_of_ne hi, Matrix.one_mul, hiff]
  have hfull := hpref d le_rfl
  convert hfull using 2; funext i; simp [i.isLt]

private lemma rwSegMat_rounds_eq_tensorMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0) (M : ℕ) :
    rwSegMat (L := L) hd β s₀ (2 * d * M) =
      tensorMat (fun _ : Fin d => (P1D (L := L) (pEdge β N)) ^ M) := by
  induction M with
  | zero =>
    simp only [Nat.mul_zero, rwSegMat, pow_zero]
    exact tensorMat_one.symm
  | succ M ih =>
    have hsplit : 2 * d * (M + 1) = 2 * d * M + 2 * d := by ring
    rw [hsplit, ← rwSegMat_add hL hd hN β s₀ (2 * d * M) (2 * d), ih]
    have hcyc_mod : (cycLayer s₀ (2 * d * M)).val % (2 * d) = 0 := by
      dsimp only [cycLayer]
      have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
      rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, Nat.mul_mod_right, zero_add, Nat.zero_mod]
    rw [rwSegMat_one_round_eq_tensorMat hd β _ hcyc_mod, tensorMat_mul]
    congr 1; funext i; rw [pow_succ']

private lemma step1D_stoch {L : ℕ} [NeZero L] (hL : Even L) (par : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b a : ZMod L, 0 ≤ step1D par p b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, step1D par p b a = 1) := by
  have hne : ∀ a : ZMod L, mate1D par a ≠ a := by
    intro a heq
    have hmod := congrArg (fun x : ZMod L => x.val % 2) heq
    unfold mate1D at hmod
    split_ifs at hmod
    · rw [zmod_add_one_val_mod_two hL] at hmod; omega
    · rw [zmod_sub_one_val_mod_two hL] at hmod; omega
  refine ⟨fun b a => by unfold step1D; split_ifs <;> linarith, fun a => ?_⟩
  have hrew : ∀ b : ZMod L, step1D par p b a =
      (if b = a then 1 - p else 0) + (if b = mate1D par a then p else 0) := by
    intro b; unfold step1D
    by_cases h1 : b = a
    · subst h1; simp [(hne b).symm]
    · simp [h1]
  simp_rw [hrew, Finset.sum_add_distrib]; simp

private lemma P1D_stoch {L : ℕ} [NeZero L] (hL : Even L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b a : ZMod L, 0 ≤ P1D (L := L) p b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, P1D (L := L) p b a = 1) := by
  have h0 := step1D_stoch hL 0 hp0 hp1
  have h1 := step1D_stoch hL 1 hp0 hp1
  refine ⟨fun b a => Finset.sum_nonneg (fun c _ => mul_nonneg (h1.1 b c) (h0.1 c a)), fun a => ?_⟩
  simp only [P1D, Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ c : ZMod L, ∑ b : ZMod L, step1D 1 p b c * step1D 0 p c a
      = ∑ c : ZMod L, (∑ b : ZMod L, step1D 1 p b c) * step1D 0 p c a := by
        apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
    _ = ∑ c : ZMod L, 1 * step1D 0 p c a := by
        apply Finset.sum_congr rfl; intro c _; rw [h1.2 c]
    _ = 1 := by simp only [one_mul]; exact h0.2 a

private lemma W1D_stoch {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    (∀ b a : ZMod L, 0 ≤ W1D L t b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, W1D L t b a = 1) := by
  have hq_nn : ∀ z : ℤ, 0 ≤ TothHeatLine.q t z.natAbs := fun z => TothHeatLine.q_nonneg ht _
  have hq_sum : Summable (fun z : ℤ => TothHeatLine.q t z.natAbs) := summable_q_int ht
  refine ⟨fun b a => tsum_nonneg (fun z => by split_ifs; exact hq_nn z; exact le_rfl), fun a => ?_⟩
  have hsub : ∀ b : ZMod L, Summable (fun z : ℤ => if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0) :=
    fun b => hq_sum.of_nonneg_of_le (fun z => by split_ifs; exact hq_nn z; exact le_rfl)
      (fun z => by split_ifs; exact le_rfl; exact hq_nn z)
  unfold W1D
  rw [← Summable.tsum_finsetSum (fun b _ => hsub b)]
  have hpt : ∀ z : ℤ, (∑ b : ZMod L, if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0) =
      TothHeatLine.q t z.natAbs := by
    intro z
    have hiff : ∀ b : ZMod L, ((z : ZMod L) = b - a) ↔ b = (z : ZMod L) + a := by
      intro b; constructor <;> intro h <;> linear_combination -h
    simp_rw [hiff]; simp
  simp_rw [hpt]
  exact tsum_q_int ht

private def qZ (t : ℝ) (z : ℤ) : ℝ := TothHeatLine.q t z.natAbs

private def qZIf (L : ℕ) (t : ℝ) (d : ZMod L) (z : ℤ) : ℝ :=
  if (z : ZMod L) = d then TothHeatLine.q t z.natAbs else 0

private lemma summable_qZ_prod {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) :=
  (summable_q_int ht₂).mul_of_nonneg (summable_q_int ht₁)
    (fun _ => TothHeatLine.q_nonneg ht₂ _) (fun _ => TothHeatLine.q_nonneg ht₁ _)

private lemma W1D_mul_step1 {L : ℕ} [NeZero L] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (b a : ZMod L) :
    (W1D L t₂ * W1D L t₁) b a =
      ∑' p : ℤ × ℤ, if ((p.1 + p.2 : ℤ) : ZMod L) = b - a then qZ t₂ p.1 * qZ t₁ p.2 else 0 := by
  simp only [Matrix.mul_apply, W1D]
  have hs1 : Summable (qZ t₁) := summable_q_int ht₁
  have hs2 : Summable (qZ t₂) := summable_q_int ht₂
  have hq1_nn : ∀ z : ℤ, 0 ≤ qZ t₁ z := fun z => TothHeatLine.q_nonneg ht₁ _
  have hq2_nn : ∀ z : ℤ, 0 ≤ qZ t₂ z := fun z => TothHeatLine.q_nonneg ht₂ _
  have hprod : Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) := summable_qZ_prod ht₁ ht₂
  have hterm : ∀ c : ZMod L,
      (∑' z₂ : ℤ, qZIf L t₂ (b - c) z₂) * (∑' z₁ : ℤ, qZIf L t₁ (c - a) z₁) =
      ∑' p : ℤ × ℤ, if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0 := by
    intro c
    have hA : Summable (qZIf L t₂ (b - c)) :=
      hs2.of_nonneg_of_le (fun _ => by unfold qZIf; split_ifs; exact hq2_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact le_rfl; exact hq2_nn _)
    have hB : Summable (qZIf L t₁ (c - a)) :=
      hs1.of_nonneg_of_le (fun _ => by unfold qZIf; split_ifs; exact hq1_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact le_rfl; exact hq1_nn _)
    have hAB : Summable (fun p : ℤ × ℤ => qZIf L t₂ (b - c) p.1 * qZIf L t₁ (c - a) p.2) :=
      hA.mul_of_nonneg hB (fun _ => by unfold qZIf; split_ifs; exact hq2_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact hq1_nn _; exact le_rfl)
    rw [hA.tsum_mul_tsum hB hAB]
    apply tsum_congr; intro p; unfold qZIf qZ
    by_cases h1 : (p.1 : ZMod L) = b - c <;> by_cases h2 : (p.2 : ZMod L) = c - a <;> simp [h1, h2]
  have hterm' : ∀ c : ZMod L,
      (∑' z₂ : ℤ, if (z₂ : ZMod L) = b - c then TothHeatLine.q t₂ z₂.natAbs else 0) *
      (∑' z₁ : ℤ, if (z₁ : ZMod L) = c - a then TothHeatLine.q t₁ z₁.natAbs else 0) =
      ∑' p : ℤ × ℤ, if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0 := hterm
  simp_rw [hterm']
  have hc_sum : ∀ c : ZMod L, Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0) := fun c =>
    hprod.of_nonneg_of_le (fun _ => by split_ifs; exact mul_nonneg (hq2_nn _) (hq1_nn _); exact le_rfl)
      (fun _ => by split_ifs; exact le_rfl; exact mul_nonneg (hq2_nn _) (hq1_nn _))
  rw [← Summable.tsum_finsetSum (fun c _ => hc_sum c)]
  apply tsum_congr; intro p
  by_cases hsum : ((p.1 + p.2 : ℤ) : ZMod L) = b - a
  · simp only [hsum, ite_true]
    have huniq : ∀ c : ZMod L, ((p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a) ↔ c = (p.2 : ZMod L) + a := by
      intro c; push_cast at hsum
      constructor
      · rintro ⟨_, h2⟩; linear_combination -h2
      · intro hc; subst hc; exact ⟨by linear_combination hsum, by ring⟩
    simp_rw [huniq]; simp
  · simp only [hsum, ite_false]
    apply Finset.sum_eq_zero; intro c _
    have hnot : ¬ ((p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a) := by
      rintro ⟨h1, h2⟩; apply hsum; push_cast; linear_combination h1 + h2
    simp [hnot]

private lemma W1D_mul {L : ℕ} [NeZero L] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    W1D L t₂ * W1D L t₁ = W1D L (t₁ + t₂) := by
  ext b a
  rw [W1D_mul_step1 ht₁ ht₂ b a]
  unfold W1D
  have hprod : Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) := summable_qZ_prod ht₁ ht₂
  have hsub_prod : Summable (fun p : ℤ × ℤ =>
      if ((p.1 + p.2 : ℤ) : ZMod L) = b - a then qZ t₂ p.1 * qZ t₁ p.2 else 0) :=
    hprod.of_nonneg_of_le
      (fun _ => by split_ifs; exact mul_nonneg (TothHeatLine.q_nonneg ht₂ _) (TothHeatLine.q_nonneg ht₁ _); exact le_rfl)
      (fun _ => by split_ifs; exact le_rfl; exact mul_nonneg (TothHeatLine.q_nonneg ht₂ _) (TothHeatLine.q_nonneg ht₁ _))
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := fun p => by ext <;> [ring; rfl]
      right_inv := fun q => by ext <;> [ring; rfl] }
  have he_sum : Summable (fun q : ℤ × ℤ =>
      if (q.1 : ZMod L) = b - a then qZ t₂ (q.1 - q.2) * qZ t₁ q.2 else 0) :=
    ((Equiv.summable_iff e.symm).mpr hsub_prod).congr (fun q => by dsimp only [e]; simp)
  rw [← e.symm.tsum_eq]
  have hrew : (fun q : ℤ × ℤ =>
      if (((e.symm q).1 + (e.symm q).2 : ℤ) : ZMod L) = b - a then
        qZ t₂ (e.symm q).1 * qZ t₁ (e.symm q).2 else 0) =
      (fun q : ℤ × ℤ =>
        if (q.1 : ZMod L) = b - a then qZ t₂ (q.1 - q.2) * qZ t₁ q.2 else 0) := by
    funext q; dsimp only [e]; simp
  rw [hrew, he_sum.tsum_prod' (fun m => he_sum.comp_injective (i := fun k : ℤ => (m, k))
    (fun _ _ h => congrArg Prod.snd h))]
  apply tsum_congr; intro m
  by_cases hm : (m : ZMod L) = b - a
  · simp only [hm, ite_true]
    rw [← q_conv ht₁ ht₂ m]
    apply tsum_congr; intro k; unfold qZ; ring
  · simp [hm]

private lemma W1D_pow {L : ℕ} [NeZero L] {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) :
    (W1D L δ) ^ M = W1D L ((M : ℝ) * δ) := by
  induction M with
  | zero =>
    ext b a; simp only [pow_zero, Nat.cast_zero, zero_mul, Matrix.one_apply, W1D]
    have hq0 : ∀ z : ℤ, TothHeatLine.q 0 z.natAbs = if z = 0 then 1 else 0 := by
      intro z; unfold TothHeatLine.q
      by_cases hz : z = 0
      · subst hz; simp only [Int.natAbs_zero, mul_zero, Real.exp_zero, one_mul, ite_true]
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; simp [hk]
      · simp only [hz, ite_false, mul_zero, Real.exp_zero, one_mul]
        have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
        have hz0 : ∀ k : ℕ, (0 : ℝ) ^ (2 * k + z.natAbs) / ((k.factorial : ℝ) * ((k + z.natAbs).factorial : ℝ)) = 0 :=
          fun k => by simp [zero_pow (by omega : 2 * k + z.natAbs ≠ 0)]
        simp_rw [hz0]; exact tsum_zero
    simp_rw [hq0]
    by_cases hba : b = a
    · subst hba; simp only [ite_true]
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro z hz; simp [hz]
    · simp only [hba, ite_false]
      have hz0 : ∀ z : ℤ, (if (z : ZMod L) = b - a then (if z = 0 then (1 : ℝ) else 0) else 0) = 0 := by
        intro z; by_cases hz : z = 0
        · subst hz; simp [(sub_ne_zero.mpr hba).symm]
        · simp [hz]
      simp_rw [hz0]; exact tsum_zero.symm
  | succ M ih =>
    rw [pow_succ', ih, W1D_mul (by positivity) hδ]
    congr 1; push_cast; ring

private lemma q_ge_zero_term {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.exp (-2 * t) * t ^ m / (m.factorial : ℝ) ≤ TothHeatLine.q t m := by
  unfold TothHeatLine.q
  have hsum : Summable (fun k : ℕ => t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) := by
    have hpair : Summable (fun p : ℕ × ℕ => poissonW t p.1 * poissonW t p.2) :=
      (summable_poissonW t).mul_of_nonneg (summable_poissonW t) (poissonW_nonneg ht) (poissonW_nonneg ht)
    have h1 : Summable (fun k : ℕ => poissonW t (k + m) * poissonW t k) :=
      hpair.comp_injective (i := fun k : ℕ => (k + m, k)) (fun _ _ h => congrArg Prod.snd h)
    refine (h1.mul_left (Real.exp (2 * t))).congr (fun k => ?_)
    unfold poissonW
    have hexp : Real.exp (2 * t) * (Real.exp (-t) * Real.exp (-t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero; ring
    have hpow : t ^ (2 * k + m) = t ^ (k + m) * t ^ k := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc Real.exp (2 * t) * ((Real.exp (-t) * t ^ (k + m) / ((k + m).factorial : ℝ)) *
            (Real.exp (-t) * t ^ k / (k.factorial : ℝ)))
        = (Real.exp (2 * t) * (Real.exp (-t) * Real.exp (-t))) *
            (t ^ (k + m) * t ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) := by ring
      _ = t ^ (k + m) * t ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by rw [hexp, one_mul]
  have h0 : t ^ m / (m.factorial : ℝ) ≤
      ∑' k : ℕ, t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
    have hle := hsum.le_tsum 0 (fun k _ => by positivity)
    simpa using hle
  calc Real.exp (-2 * t) * t ^ m / (m.factorial : ℝ)
      = Real.exp (-2 * t) * (t ^ m / (m.factorial : ℝ)) := by ring
    _ ≤ Real.exp (-2 * t) * ∑' k : ℕ, t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le

private lemma P1D_sub_W1D_l1_le {L : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) (a : ZMod L) :
    let δ : ℝ := β / (N : ℝ)
    ∑ b : ZMod L, |P1D (L := L) (pEdge β N) b a - W1D L δ b a| ≤ 8 * δ ^ 2 := by
  intro δ
  have hδpos : 0 < δ := div_pos hβ (Nat.cast_pos.mpr hN)
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  have hP := P1D_stoch hL hp0 hp1
  have hW := W1D_stoch (L := L) hδpos.le
  have htv : ∑ b : ZMod L, |P1D (L := L) (pEdge β N) b a - W1D L δ b a| =
      2 * (1 - ∑ b : ZMod L, min (P1D (L := L) (pEdge β N) b a) (W1D L δ b a)) := by
    have hpt : ∀ x y : ℝ, |x - y| = x + y - 2 * min x y := by
      intro x y; rcases le_total x y with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2 a, hW.2 a]
    ring
  rw [htv]
  have h1ne0 : (1 : ZMod L) ≠ 0 := by
    intro h
    have hv : ((1 : ℕ) : ZMod L).val = 1 % L := ZMod.val_natCast L 1
    simp only [Nat.cast_one, h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; omega
  have h2ne0 : (2 : ZMod L) ≠ 0 := by
    intro h
    have hv : ((2 : ℕ) : ZMod L).val = 2 % L := ZMod.val_natCast L 2
    simp only [Nat.cast_ofNat, h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv; omega
  have hd1 : a ≠ a + 1 := fun h => h1ne0 (by linear_combination -h)
  have hd2 : a ≠ a - 1 := fun h => h1ne0 (by linear_combination h)
  have hd3 : a + 1 ≠ a - 1 := fun h => h2ne0 (by linear_combination h)
  have h3sub : ({a, a + 1, a - 1} : Finset (ZMod L)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : min (P1D (L := L) (pEdge β N) a a) (W1D L δ a a) +
      min (P1D (L := L) (pEdge β N) (a + 1) a) (W1D L δ (a + 1) a) +
      min (P1D (L := L) (pEdge β N) (a - 1) a) (W1D L δ (a - 1) a) ≤
      ∑ b : ZMod L, min (P1D (L := L) (pEdge β N) b a) (W1D L δ b a) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg h3sub
      (fun b _ _ => le_min (hP.1 b a) (hW.1 b a))
    rw [Finset.sum_insert (by simp [hd1, hd2]), Finset.sum_insert (by simp [hd3]),
        Finset.sum_singleton] at hsub
    linarith only [hsub]
  have h1mp : 1 - pEdge β N = Real.exp (-δ) := by
    unfold pEdge; dsimp only [δ]; rw [neg_div]; ring
  have hpmp : δ * Real.exp (-2 * δ) ≤ pEdge β N * (1 - pEdge β N) := by
    rw [h1mp]
    have h1 : δ * Real.exp (-δ) ≤ 1 - Real.exp (-δ) := by
      have h2 := Real.add_one_le_exp δ
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-δ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      linarith
    have h4 : pEdge β N = 1 - Real.exp (-δ) := by unfold pEdge; dsimp only [δ]; rw [neg_div]
    rw [h4]
    calc δ * Real.exp (-2 * δ)
        = (δ * Real.exp (-δ)) * Real.exp (-δ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 - Real.exp (-δ)) * Real.exp (-δ) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hP_ge : ∀ b c : ZMod L, step1D 1 (pEdge β N) b c * step1D 0 (pEdge β N) c a ≤
      P1D (L := L) (pEdge β N) b a := by
    intro b c; unfold P1D; rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun x : ZMod L => step1D 1 (pEdge β N) b x * step1D 0 (pEdge β N) x a)
      (fun x _ => mul_nonneg ((step1D_stoch hL 1 hp0 hp1).1 b x) ((step1D_stoch hL 0 hp0 hp1).1 x a))
      (Finset.mem_univ c)
  have hPa : Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) a a := by
    have h := hP_ge a a
    unfold step1D at h; simp only [ite_true] at h
    rw [h1mp, ← Real.exp_add, show -δ + -δ = -2 * δ by ring] at h
    exact h
  have hPp : δ * Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) (a + 1) a := by
    by_cases hpar : a.val % 2 = 0
    · have h := hP_ge (a + 1) (a + 1)
      have hm0 : mate1D 0 a = a + 1 := by unfold mate1D; simp [hpar]
      unfold step1D at h; simp only [ite_true, hd1.symm, ite_false, hm0] at h
      linarith only [h, hpmp]
    · have h := hP_ge (a + 1) a
      have hm1 : mate1D 1 a = a + 1 := by
        unfold mate1D; have := Nat.mod_two_eq_zero_or_one a.val; simp [show a.val % 2 = 1 by omega]
      unfold step1D at h; simp only [ite_true, hd1.symm, ite_false, hm1] at h
      linarith only [h, hpmp]
  have hPm : δ * Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) (a - 1) a := by
    by_cases hpar : a.val % 2 = 0
    · have h := hP_ge (a - 1) a
      have hm1 : mate1D 1 a = a - 1 := by unfold mate1D; simp [show a.val % 2 ≠ 1 by omega]
      unfold step1D at h; simp only [ite_true, hd2.symm, ite_false, hm1] at h
      linarith only [h, hpmp]
    · have h := hP_ge (a - 1) (a - 1)
      have hm0 : mate1D 0 a = a - 1 := by unfold mate1D; simp [hpar]
      unfold step1D at h; simp only [ite_true, hd2.symm, ite_false, hm0] at h
      linarith only [h, hpmp]
  have hW_ge : ∀ (b : ZMod L) (z₀ : ℤ), (z₀ : ZMod L) = b - a →
      TothHeatLine.q δ z₀.natAbs ≤ W1D L δ b a := by
    intro b z₀ hz₀; unfold W1D
    have hsum : Summable (fun z : ℤ => if (z : ZMod L) = b - a then TothHeatLine.q δ z.natAbs else 0) :=
      (summable_q_int hδpos.le).of_nonneg_of_le
        (fun _ => by split_ifs; exact TothHeatLine.q_nonneg hδpos.le _; exact le_rfl)
        (fun _ => by split_ifs; exact le_rfl; exact TothHeatLine.q_nonneg hδpos.le _)
    have hle := hsum.le_tsum z₀ (fun _ _ => by split_ifs; exact TothHeatLine.q_nonneg hδpos.le _; exact le_rfl)
    simpa [hz₀] using hle
  have hWa : Real.exp (-2 * δ) ≤ W1D L δ a a := by
    have h1 := q_ge_zero_term hδpos.le 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1.trans (hW_ge a 0 (by simp))
  have hWp : δ * Real.exp (-2 * δ) ≤ W1D L δ (a + 1) a := by
    have h1 := q_ge_zero_term hδpos.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    exact (by linarith only [h1] : δ * Real.exp (-2 * δ) ≤ TothHeatLine.q δ 1).trans
      (hW_ge (a + 1) 1 (by simp))
  have hWm : δ * Real.exp (-2 * δ) ≤ W1D L δ (a - 1) a := by
    have h1 := q_ge_zero_term hδpos.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have hna : (-1 : ℤ).natAbs = 1 := rfl
    exact (by rw [hna]; linarith only [h1] : δ * Real.exp (-2 * δ) ≤ TothHeatLine.q δ (-1 : ℤ).natAbs).trans
      (hW_ge (a - 1) (-1) (by simp))
  have h3min : 1 - 4 * δ ^ 2 ≤
      min (P1D (L := L) (pEdge β N) a a) (W1D L δ a a) +
      min (P1D (L := L) (pEdge β N) (a + 1) a) (W1D L δ (a + 1) a) +
      min (P1D (L := L) (pEdge β N) (a - 1) a) (W1D L δ (a - 1) a) := by
    have h1 := le_min hPa hWa
    have h2 := le_min hPp hWp
    have h3 := le_min hPm hWm
    have hexp_ge : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ 1 + 2 * δ by linarith)
    nlinarith only [h1, h2, h3, hmul]
  linarith only [hsum_ge, h3min]

private lemma P1D_pow_sub_W1D_l1_le {L : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) (M : ℕ) (a : ZMod L) :
    let δ : ℝ := β / (N : ℝ)
    ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b a - W1D L ((M : ℝ) * δ) b a| ≤
      8 * (M : ℝ) * δ ^ 2 := by
  intro δ
  have hδpos : 0 < δ := div_pos hβ (Nat.cast_pos.mpr hN)
  have hP := P1D_stoch hL (pEdge_pos hβ hN).le (pEdge_lt_one (β := β) (N := N)).le
  rw [← W1D_pow hδpos.le M]
  induction M generalizing a with
  | zero => simp
  | succ M ih =>
    have hsplit : (P1D (L := L) (pEdge β N)) ^ (M + 1) - (W1D L δ) ^ (M + 1) =
        P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M) +
        (P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M := by
      simp only [pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    have hW_M := W1D_stoch (L := L) (show 0 ≤ (M : ℝ) * δ by positivity)
    rw [← W1D_pow hδpos.le M] at hW_M
    have hpt : ∀ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ (M + 1)) b a - ((W1D L δ) ^ (M + 1)) b a| ≤
        |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a| +
        |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a| := by
      intro b
      have heq := congrFun (congrFun hsplit b) a
      simp only [Matrix.sub_apply, Matrix.add_apply] at heq
      rw [heq]; exact abs_add_le _ _
    have hpart1 : ∑ b : ZMod L, |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a| ≤
        8 * (M : ℝ) * δ ^ 2 := by
      calc ∑ b : ZMod L, |∑ c : ZMod L, P1D (L := L) (pEdge β N) b c *
              (((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a)|
          ≤ ∑ b : ZMod L, ∑ c : ZMod L, P1D (L := L) (pEdge β N) b c *
              |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            apply Finset.sum_le_sum; intro b _
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => by
              rw [abs_mul, abs_of_nonneg (hP.1 b c)]))
        _ = ∑ c : ZMod L, (∑ b : ZMod L, P1D (L := L) (pEdge β N) b c) *
              |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
        _ = ∑ c : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            apply Finset.sum_congr rfl; intro c _; rw [hP.2 c, one_mul]
        _ ≤ 8 * (M : ℝ) * δ ^ 2 := ih a
    have hpart2 : ∑ b : ZMod L, |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a| ≤ 8 * δ ^ 2 := by
      calc ∑ b : ZMod L, |∑ c : ZMod L, (P1D (L := L) (pEdge β N) b c - W1D L δ b c) *
              (((W1D L δ) ^ M) c a)|
          ≤ ∑ b : ZMod L, ∑ c : ZMod L, |P1D (L := L) (pEdge β N) b c - W1D L δ b c| *
              (((W1D L δ) ^ M) c a) := by
            apply Finset.sum_le_sum; intro b _
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => by
              rw [abs_mul, abs_of_nonneg (hW_M.1 c a)]))
        _ = ∑ c : ZMod L, (∑ b : ZMod L, |P1D (L := L) (pEdge β N) b c - W1D L δ b c|) *
              (((W1D L δ) ^ M) c a) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
        _ ≤ ∑ c : ZMod L, (8 * δ ^ 2) * (((W1D L δ) ^ M) c a) :=
            Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (P1D_sub_W1D_l1_le hL hL4 hβ hN c) (hW_M.1 c a))
        _ = 8 * δ ^ 2 := by rw [← Finset.mul_sum, hW_M.2 a, mul_one]
    calc ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ (M + 1)) b a - ((W1D L δ) ^ (M + 1)) b a|
        ≤ (∑ b : ZMod L, |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a|) +
          (∑ b : ZMod L, |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a|) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun b _ => hpt b)
      _ ≤ 8 * (M : ℝ) * δ ^ 2 + 8 * δ ^ 2 := add_le_add hpart1 hpart2
      _ = 8 * ((M + 1 : ℕ) : ℝ) * δ ^ 2 := by push_cast; ring

/-- General fiber-sum identity for summable functions. -/
private lemma tsum_fiber_eq {α β : Type*} [DecidableEq β] (f : α → β) (g : α → ℝ) (hg : Summable g) :
    (∑' b : β, ∑' a : α, if f a = b then g a else 0) = ∑' a : α, g a := by
  let e := Equiv.sigmaFiberEquiv f
  have hsig : Summable (fun x : Σ b : β, {a : α // f a = b} => g x.2.1) :=
    (Equiv.summable_iff e).mpr hg
  have hfib : ∀ b : β, Summable (fun c : {a : α // f a = b} => g c.1) := fun b =>
    hsig.comp_injective (sigma_mk_injective (i := b))
  have hrew : ∀ b : β, (∑' a : α, if f a = b then g a else 0) =
      ∑' c : {a : α // f a = b}, g c.1 := by
    intro b
    have hsub := tsum_subtype {a : α | f a = b} g
    change (∑' a : α, if f a = b then g a else 0) = ∑' c : ↑{a : α | f a = b}, g c.1
    rw [hsub]
    apply tsum_congr; intro a
    by_cases h : f a = b <;> simp [Set.indicator, h]
  simp_rw [hrew]
  rw [← Summable.tsum_sigma' hfib hsig]
  exact e.tsum_eq g

/-- General fiber summability for summable functions. -/
private lemma summable_fiber_tsum {α β : Type*} [DecidableEq β] (f : α → β) (g : α → ℝ) (hg : Summable g) :
    Summable (fun b : β => ∑' a : α, if f a = b then g a else 0) := by
  let e := Equiv.sigmaFiberEquiv f
  have hsig : Summable (fun x : Σ b : β, {a : α // f a = b} => g x.2.1) :=
    (Equiv.summable_iff e).mpr hg
  refine hsig.sigma.congr (fun b => ?_)
  have hsub := tsum_subtype {a : α | f a = b} g
  change (∑' c : ↑{a : α | f a = b}, g c.1) = ∑' a : α, if f a = b then g a else 0
  rw [hsub]
  apply tsum_congr; intro a
  by_cases h : f a = b <;> simp [Set.indicator, h]

private lemma q_moment {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun z : ℤ => (z.natAbs : ℝ) * TothHeatLine.q t z.natAbs) ∧
    (∑' z : ℤ, (z.natAbs : ℝ) * TothHeatLine.q t z.natAbs) ≤ 2 * t := by
  let w := poissonW t
  let m : ℕ → ℝ := fun n => (n : ℝ) * w n
  have hw := summable_poissonW t
  have hw0 := poissonW_nonneg ht
  have hm0 : ∀ n, 0 ≤ m n := fun n => mul_nonneg (Nat.cast_nonneg _) (hw0 n)
  have hshift (n : ℕ) : m (n+1) = t * poissonW t n := by
    simp only [m, w, poissonW, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp <;> ring
  have hm : Summable m := (summable_nat_add_iff 1).mp
    ((hw.mul_left t).congr fun n => (hshift n).symm)
  have hm_sum : (∑' n, m n) = t := by
    rw [hm.tsum_eq_zero_add]
    simp_rw [hshift]
    rw [tsum_mul_left, tsum_poissonW]
    simp [m]
  let f : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - p.2
  let g : ℕ × ℕ → ℝ := fun p => ((f p).natAbs : ℝ) * (w p.1 * w p.2)
  have hs1 := hm.mul_of_nonneg hw hm0 hw0
  have hs2 := hw.mul_of_nonneg hm hw0 hm0
  have hle : ∀ p : ℕ × ℕ, g p ≤ m p.1 * poissonW t p.2 + poissonW t p.1 * m p.2 := by
    intro p
    have hn : ((f p).natAbs : ℝ) ≤ (p.1 : ℝ) + p.2 := by
      exact_mod_cast (show (f p).natAbs ≤ p.1 + p.2 by dsimp [f]; omega)
    refine (mul_le_mul_of_nonneg_right hn (mul_nonneg (hw0 p.1) (hw0 p.2))).trans_eq ?_
    dsimp only [m, w]; ring
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun p => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw0 _) (hw0 _))) hle (hs1.add hs2)
  have heq : (fun z : ℤ => (z.natAbs : ℝ) * TothHeatLine.q t z.natAbs) =
      fun z => ∑' p, if f p = z then g p else 0 := by
    funext z
    rw [q_eq_tsum_pair ht, ← tsum_mul_left]
    apply tsum_congr; intro p
    change _ * (if f p = z then w p.1 * w p.2 else 0) = _
    by_cases hz : f p = z <;> simp [g, hz]
  rw [heq]
  refine ⟨summable_fiber_tsum f g hg, ?_⟩
  rw [tsum_fiber_eq f g hg]
  refine (hg.tsum_le_tsum hle (hs1.add hs2)).trans_eq ?_
  rw [hs1.tsum_add hs2, ← hm.tsum_mul_tsum hw hs1, ← hw.tsum_mul_tsum hm hs2,
      hm_sum, tsum_poissonW]
  ring

/-- Wrapping can affect the mass at a central site only after displacement at least L/2. -/
private lemma W1D_sub_q_short {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t)
    (z₀ : ℤ) (hz₀ : 2 * z₀.natAbs ≤ L) :
    |W1D L t (z₀ : ZMod L) 0 - TothHeatLine.q t z₀.natAbs| ≤ 4 * t / (L : ℝ) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : 0 < (L : ℝ) := by positivity
  let q := fun z : ℤ => TothHeatLine.q t z.natAbs
  let a := fun z : ℤ => if (z : ZMod L) = (z₀ : ZMod L) then q z else 0
  let b := fun z : ℤ => if z = z₀ then q z else 0
  have hq (z : ℤ) : 0 ≤ q z := TothHeatLine.q_nonneg ht _
  have ha (z : ℤ) : 0 ≤ a z := by unfold a; split <;> [exact hq _; exact le_rfl]
  have hb (z : ℤ) : 0 ≤ b z := by unfold b; split <;> [exact hq _; exact le_rfl]
  have has : Summable a := Summable.of_nonneg_of_le ha
    (fun z => by unfold a; split <;> [exact le_rfl; exact hq z]) (summable_q_int ht)
  have hbs : Summable b := Summable.of_nonneg_of_le hb
    (fun z => by unfold b; split <;> [exact le_rfl; exact hq z]) (summable_q_int ht)
  have hbeq : (∑' z, b z) = q z₀ := by simp [b]
  have heq : W1D L t (z₀ : ZMod L) 0 = ∑' z, a z := by simp only [W1D, sub_zero]; rfl
  have hlow := has.le_tsum z₀ (fun z _ => ha z)
  have hlow' : q z₀ ≤ ∑' z, a z := by simpa [a] using hlow
  obtain ⟨hs, hsum⟩ := q_moment ht
  have hbound (z : ℤ) : (a z - b z) * (L : ℝ) ≤ 2 * ((z.natAbs : ℝ) * q z) := by
    have hnn := hq z
    by_cases hzz : z = z₀
    · subst z; simp [a, b]; positivity
    by_cases hc : (z : ZMod L) = (z₀ : ZMod L)
    · have hnat : L ≤ 2 * z.natAbs := by
        obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
        rcases lt_trichotomy k 0 with hn|hn|hn
        · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg L)
          omega
        · subst k; simp at hk; omega
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg L)
          omega
      simp only [a, b, hc, hzz, ite_true, ite_false, sub_zero]
      have hn : (L : ℝ) ≤ 2 * (z.natAbs : ℝ) := by exact_mod_cast hnat
      exact (mul_le_mul_of_nonneg_left hn hnn).trans_eq (by ring)
    · simp only [a, b, hc, hzz, ite_false, sub_zero, zero_mul]
      positivity
  rw [heq, abs_of_nonneg (sub_nonneg.mpr hlow'), le_div_iff₀ hL', ← hbeq,
      ← has.tsum_sub hbs, ← tsum_mul_right]
  refine (((has.sub hbs).mul_right (L : ℝ)).tsum_le_tsum hbound (hs.mul_left 2)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Uniform approximation of `rwSegMat s₀ (2*d*M)` to `TothGreen.kernel (M * β / N)` on `Tor d L`. -/
theorem rwSegMat_approx_kernel_any {d L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ)
    (x y : Fin d → ℤ) (hxy : ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L) :
    |rwSegMat (L := L) hd β s₀ (2 * d * M) (redT (L := L) y) (redT (L := L) x) -
      TothGreen.kernel ((M : ℝ) * (β / (N : ℝ))) (fun i => y i - x i)| ≤
      (d : ℝ) * (8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 +
        4 * ((M : ℝ) * (β / (N : ℝ))) / (L : ℝ)) := by
  let δ : ℝ := β / (N : ℝ)
  let t : ℝ := (M : ℝ) * δ
  have ht : 0 ≤ t := by dsimp only [t, δ]; positivity
  rw [rwSegMat_rounds_eq_tensorMat hL hd hN β s₀ hs₀ M]
  unfold tensorMat TothGreen.kernel
  have hP := P1D_stoch hL (pEdge_pos hβ hN).le (pEdge_lt_one (β := β) (N := N)).le
  have hPpow_stoch : ∀ k : ℕ, (∀ b a : ZMod L, 0 ≤ ((P1D (L := L) (pEdge β N)) ^ k) b a) ∧
      (∀ a : ZMod L, ∑ b : ZMod L, ((P1D (L := L) (pEdge β N)) ^ k) b a = 1) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun b a => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun a => by simp [Matrix.one_apply]⟩
    | succ k ih =>
      refine ⟨fun b a => by
        rw [pow_succ']; exact Finset.sum_nonneg (fun c _ => mul_nonneg (hP.1 b c) (ih.1 c a)),
      fun a => by
        rw [pow_succ']; simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ c : ZMod L, ∑ b : ZMod L, P1D (L := L) (pEdge β N) b c * ((P1D (L := L) (pEdge β N)) ^ k) c a
            = ∑ c : ZMod L, (∑ b : ZMod L, P1D (L := L) (pEdge β N) b c) * ((P1D (L := L) (pEdge β N)) ^ k) c a := by
              apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
          _ = ∑ c : ZMod L, 1 * ((P1D (L := L) (pEdge β N)) ^ k) c a := by
              apply Finset.sum_congr rfl; intro c _; rw [hP.2 c]
          _ = 1 := by simp only [one_mul]; exact ih.2 a⟩
  have hPpow_le1 : ∀ b a : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b a| ≤ 1 := by
    intro b a
    rw [abs_of_nonneg ((hPpow_stoch M).1 b a)]
    calc ((P1D (L := L) (pEdge β N)) ^ M) b a
        ≤ ∑ c : ZMod L, ((P1D (L := L) (pEdge β N)) ^ M) c a :=
          Finset.single_le_sum (f := fun c => ((P1D (L := L) (pEdge β N)) ^ M) c a)
            (fun c _ => (hPpow_stoch M).1 c a) (Finset.mem_univ b)
      _ = 1 := (hPpow_stoch M).2 a
  have hq_le1 : ∀ m : ℕ, |TothHeatLine.q t m| ≤ 1 := by
    intro m
    rw [abs_of_nonneg (TothHeatLine.q_nonneg ht m), ← tsum_q_int ht]
    simpa using (summable_q_int ht).le_tsum (m : ℤ) (fun n _ => TothHeatLine.q_nonneg ht _)
  have hW_trans : ∀ (b a : ZMod L), W1D L t b a = W1D L t (b - a) 0 := by
    intro b a; unfold W1D; simp only [sub_zero]
  have herr_i : ∀ i : Fin d,
      |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
        TothHeatLine.q t (y i - x i).natAbs| ≤
        (8 * (M : ℝ) * δ ^ 2 + 4 * t / (L : ℝ)) * 1 := by
    intro i; rw [mul_one]
    have h1 : |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
        W1D L t (redT (L := L) y i) (redT (L := L) x i)| ≤ 8 * (M : ℝ) * δ ^ 2 := by
      calc |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
              W1D L t (redT (L := L) y i) (redT (L := L) x i)|
          ≤ ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b (redT (L := L) x i) - W1D L t b (redT (L := L) x i)| :=
            Finset.single_le_sum (f := fun b => |((P1D (L := L) (pEdge β N)) ^ M) b (redT (L := L) x i) - W1D L t b (redT (L := L) x i)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ (redT (L := L) y i))
        _ ≤ 8 * (M : ℝ) * δ ^ 2 := P1D_pow_sub_W1D_l1_le hL hL4 hβ hN M (redT (L := L) x i)
    have h2 : |W1D L t (redT (L := L) y i) (redT (L := L) x i) - TothHeatLine.q t (y i - x i).natAbs| ≤
        4 * t / (L : ℝ) := by
      rw [hW_trans]; dsimp only [redT]; rw [← Int.cast_sub]
      exact W1D_sub_q_short ht (y i - x i) (hxy i)
    have htri := abs_sub_le
      (((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i))
      (W1D L t (redT (L := L) y i) (redT (L := L) x i))
      (TothHeatLine.q t (y i - x i).natAbs)
    linarith only [htri, h1, h2]
  have hpe := TothGreen.product_error Finset.univ
    (f := fun i : Fin d => ((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i))
    (g := fun i : Fin d => TothHeatLine.q t (y i - x i).natAbs)
    (a := 1)
    (c := 8 * (M : ℝ) * δ ^ 2 + 4 * t / (L : ℝ))
    zero_le_one (by positivity)
    (fun i => hPpow_le1 _ _) (fun i => hq_le1 _) herr_i
  simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at hpe
  exact hpe

end ShortInterval

set_option maxHeartbeats 1250000 in
/-- Per-track comparison between the continuous-time middle-walk probability and `refDiscFactor`
at any good configuration `ω ∉ Bad`. -/
theorem ref_single_track_approx {d L N r : ℕ} [NeZero L]
    (hL : Even L) (hL4 : 4 ≤ L) (hd : 0 < d) (hN : 0 < N)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (h4h : 4 * h ≤ β)
    {r_h N_ent R_all : ℕ} (hr1 : 1 ≤ r_h) (hr_eq : r_h = Nat.floor (h * (N : ℝ) / β))
    (h4rh : 4 * r_h ≤ N) (h4R_lt_L : 4 * R_all < L)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N_p : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (N_p dir t))
    (hN0 : ∀ dir ξ, N_p dir 0 ξ = 0)
    (hNmono : ∀ dir ξ, Monotone (fun t => N_p dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a' b' : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ t, 0 ≤ a' t ∧ a' t < b' t) →
      (∀ t₁ t₂, t₁ ≠ t₂ → e t₁ = e t₂ → b' t₁ ≤ a' t₂ ∨ b' t₂ ≤ a' t₁) →
      (ν {ξ | ∀ t, N_p (e t) (b' t) ξ - N_p (e t) (a' t) ξ = k t}).toReal =
        ∏ t, Real.exp (-(b' t - a' t)) * (b' t - a' t) ^ k t / (Nat.factorial (k t) : ℝ))
    (a b : Fin r → Fin d → ℤ) (Q : Finset ℚ)
    (j : Fin r → ℕ) (i : Fin r) (hji_le : j i + 1 ≤ N_ent)
    (z : Fin r → ↥Q → Fin d → ℤ) (hz_cube : ∀ q : ↥Q, z i q ∈ cubeZ (0 : Fin d → ℤ) R_all)
    (xL xR : Fin d → ℤ)
    (hxL_cube : xL ∈ cubeZ (0 : Fin d → ℤ) R_all)
    (hxR_cube : xR ∈ cubeZ (0 : Fin d → ℤ) R_all)
    (endL : ↥Q → Fin d → ℤ) (endR : ↥Q → Fin d → ℤ)
    (ωe : EdgeCfg d L N hd)
    (huL : redT (L := L) xL = uEnd hL hd hN r_h ωe (redT (L := L) (a i)))
    (hvR : redT (L := L) xR = vEnd hL hd hN r_h hr1 (by omega) ωe (redT (L := L) (b i)))
    (hendL_cube : ∀ q : ↥Q, max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
      endL q ∈ cubeZ (0 : Fin d → ℤ) R_all ∧
      redT (L := L) (endL q) = seqWalk hL hd ωe (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
        (2 * d * min r_h (Nat.floor (max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) * (N : ℝ) / β)))
        (Nat.mul_le_mul_left _ (min_le_left _ _)))
    (hendR_cube : ∀ q : ↥Q, ¬ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
      ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) →
      endR q ∈ cubeZ (0 : Fin d → ℤ) R_all ∧
      redT (L := L) (endR q) = seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
        (2 * d * min r_h (Nat.floor ((((j i : ℝ) + 1) * β - max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ))) * (N : ℝ) / β)))
        (Nat.mul_le_mul_left _ (min_le_left _ _)))
    (hN_gap_h : ∀ q : ↥Q, ¬ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
      ¬ ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) →
      β / (max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) - h) < (N : ℝ))
    (hN_gap_qq : ∀ q₁ q₂ : ↥Q, q₁.1 < q₂.1 → β / ((q₂.1 : ℝ) - (q₁.1 : ℝ)) < (N : ℝ)) :
    let rw := fun (x : Fin d → ℤ) ξ t' k => x k + (N_p (k, true) t' ξ : ℤ) - (N_p (k, false) t' ξ : ℤ)
    let time := ((j i : ℝ) + 1) * β
    |(ν {ξ | rw xL ξ (time - 2 * h) = xR ∧ ∀ q : ↥Q,
        (let t := max 0 (min time (q.1 : ℝ))
         if t ≤ h then endL q else if time - h ≤ t then endR q else rw xL ξ (t - h)) = z i q}).toReal -
      refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωe ωe| ≤
      ((Q.card : ℝ) + 1) * (d : ℝ) *
        (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ))) := by
  intro rw time
  have h2R_lt_L : 2 * R_all < L := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  -- Equivalence of continuous and discrete end-piece checks via `redT_inj_on_cubeZ`
  have hokL_iff : (∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h → endL q = z i q) ↔
      (∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h →
        seqWalk hL hd ωe (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
          (2 * d * min r_h (Nat.floor (max 0 (min time (q.1 : ℝ)) * (N : ℝ) / β)))
          (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)) := by
    constructor
    · intro hq q ht; rw [← (hendL_cube q ht).2, hq q ht]
    · intro hq q ht
      have ⟨hc, hr⟩ := hendL_cube q ht
      exact redT_inj_on_cubeZ h2R_lt_L hc (hz_cube q) (hr.trans (hq q ht))
  have hokR_iff : (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
        time - h ≤ max 0 (min time (q.1 : ℝ)) → endR q = z i q) ↔
      (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
        time - h ≤ max 0 (min time (q.1 : ℝ)) →
        seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
          (2 * d * min r_h (Nat.floor ((time - max 0 (min time (q.1 : ℝ))) * (N : ℝ) / β)))
          (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)) := by
    constructor
    · intro hq q h1 h2; rw [← (hendR_cube q h1 h2).2, hq q h1 h2]
    · intro hq q h1 h2
      have ⟨hc, hr⟩ := hendR_cube q h1 h2
      exact redT_inj_on_cubeZ h2R_lt_L hc (hz_cube q) (hr.trans (hq q h1 h2))
  by_cases hend_ok : (∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h → endL q = z i q) ∧
      (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
        time - h ≤ max 0 (min time (q.1 : ℝ)) → endR q = z i q)
  · -- Both end-piece checks succeed! Now compare the middle-walk probabilities.
    have hend_disc : (∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h →
          seqWalk hL hd ωe (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
            (2 * d * min r_h (Nat.floor (max 0 (min time (q.1 : ℝ)) * (N : ℝ) / β)))
            (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)) ∧
        (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
          time - h ≤ max 0 (min time (q.1 : ℝ)) →
          seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
            (2 * d * min r_h (Nat.floor ((time - max 0 (min time (q.1 : ℝ))) * (N : ℝ) / β)))
            (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)) :=
      ⟨hokL_iff.mp hend_ok.1, hokR_iff.mp hend_ok.2⟩
    -- Sort the middle query set `Q_M`
    let Q_M : Finset ℚ := Q.filter fun q =>
      ¬ max 0 (min time (q : ℝ)) ≤ h ∧ ¬ time - h ≤ max 0 (min time (q : ℝ))
    let K : ℕ := Q_M.card
    let eQ : Fin K ≃o ↥Q_M := Q_M.orderIsoOfFin rfl
    have hQM_sub : ∀ k : Fin K, (eQ k).1 ∈ Q := fun k => (Finset.mem_filter.mp (eQ k).2).1
    have hQM_h1 : ∀ k : Fin K, ¬ max 0 (min time ((eQ k).1 : ℝ)) ≤ h :=
      fun k => (Finset.mem_filter.mp (eQ k).2).2.1
    have hQM_h2 : ∀ k : Fin K, ¬ time - h ≤ max 0 (min time ((eQ k).1 : ℝ)) :=
      fun k => (Finset.mem_filter.mp (eQ k).2).2.2
    have hQM_eq : ∀ k : Fin K, max 0 (min time ((eQ k).1 : ℝ)) = ((eQ k).1 : ℝ) :=
      fun k => phase_eq_rat_of_mid hh (hQM_h1 k) (hQM_h2 k)
    -- Build strictly increasing times `s : Fin (K + 2) → ℝ` and target vertices `w : Fin (K + 2) → X`
    let s : Fin (K + 2) → ℝ := fun idx =>
      if h0 : idx.val = 0 then 0
      else if hlast : idx.val = K + 1 then time - 2 * h
      else ((eQ ⟨idx.val - 1, by omega⟩).1 : ℝ) - h
    let w : Fin (K + 2) → (Fin d → ℤ) := fun idx =>
      if h0 : idx.val = 0 then xL
      else if hlast : idx.val = K + 1 then xR
      else z i ⟨(eQ ⟨idx.val - 1, by omega⟩).1, hQM_sub ⟨idx.val - 1, by omega⟩⟩
    have hs0 : s 0 = 0 := by simp [s]
    have hs_strict : StrictMono s := by
      intro idx₁ idx₂ hlt
      have hmid_pos : 0 < time - 2 * h := by
        have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j i)]
        dsimp only [time]; linarith only [hh, h4h, mul_le_mul_of_nonneg_right this hβ.le]
      dsimp only [s]
      by_cases h10 : idx₁.val = 0
      · rw [dif_pos h10]
        have h20 : idx₂.val ≠ 0 := by omega
        rw [dif_neg h20]
        split_ifs with h2last
        · exact hmid_pos
        · have hgt := lt_of_not_ge (hQM_h1 ⟨idx₂.val - 1, by omega⟩)
          rw [hQM_eq] at hgt; linarith
      · rw [dif_neg h10]
        have h1last : idx₁.val ≠ K + 1 := by omega
        have h20 : idx₂.val ≠ 0 := by omega
        rw [dif_neg h1last, dif_neg h20]
        split_ifs with h2last
        · have hlt' := lt_of_not_ge (hQM_h2 ⟨idx₁.val - 1, by omega⟩)
          rw [hQM_eq] at hlt'; linarith
        · have hfin_lt : (⟨idx₁.val - 1, by omega⟩ : Fin K) < ⟨idx₂.val - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          have hq_lt : (eQ ⟨idx₁.val - 1, by omega⟩).1 < (eQ ⟨idx₂.val - 1, by omega⟩).1 :=
            eQ.strictMono hfin_lt
          have hR_lt : ((eQ ⟨idx₁.val - 1, by omega⟩).1 : ℝ) < ((eQ ⟨idx₂.val - 1, by omega⟩).1 : ℝ) := by
            exact_mod_cast hq_lt
          linarith
    -- Continuous probability equals product of `TothGreen.kernel`
    have hcont_eq : (ν {ξ | rw xL ξ (time - 2 * h) = xR ∧ ∀ q : ↥Q,
          (let t := max 0 (min time (q.1 : ℝ))
           if t ≤ h then endL q else if time - h ≤ t then endR q else rw xL ξ (t - h)) = z i q}).toReal =
        ∏ k : Fin (K + 1), TothGreen.kernel (s k.succ - s k.castSucc)
          (fun dir => w k.succ dir - w k.castSucc dir) := by
      have hset : {ξ | rw xL ξ (time - 2 * h) = xR ∧ ∀ q : ↥Q,
            (let t := max 0 (min time (q.1 : ℝ))
             if t ≤ h then endL q else if time - h ≤ t then endR q else rw xL ξ (t - h)) = z i q} =
          {ξ | ∀ k : Fin (K + 1), rw (w 0) ξ (s k.succ) = w k.succ} := by
        ext ξ; simp only [Set.mem_setOf_eq]
        have hw0 : w 0 = xL := by simp [w]
        rw [hw0]
        constructor
        · rintro ⟨hend, hall⟩ k
          by_cases hlast : k.val = K
          · have hs_l : s k.succ = time - 2 * h := by
              dsimp only [s]; rw [dif_neg (by simp), dif_pos (by simp [hlast])]
            have hw_l : w k.succ = xR := by
              dsimp only [w]; rw [dif_neg (by simp), dif_pos (by simp [hlast])]
            rw [hs_l, hw_l]; exact hend
          · have hk_lt : k.val < K := by omega
            have hs_m : s k.succ = ((eQ ⟨k.val, hk_lt⟩).1 : ℝ) - h := by
              dsimp only [s]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
            have hw_m : w k.succ = z i ⟨(eQ ⟨k.val, hk_lt⟩).1, hQM_sub ⟨k.val, hk_lt⟩⟩ := by
              dsimp only [w]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
            rw [hs_m, hw_m]
            have hq := hall ⟨(eQ ⟨k.val, hk_lt⟩).1, hQM_sub ⟨k.val, hk_lt⟩⟩
            dsimp only at hq
            rw [if_neg (hQM_h1 ⟨k.val, hk_lt⟩), if_neg (hQM_h2 ⟨k.val, hk_lt⟩),
              hQM_eq ⟨k.val, hk_lt⟩] at hq
            exact hq
        · intro hall
          refine ⟨?_, ?_⟩
          · have hlast := hall ⟨K, Nat.lt_succ_self K⟩
            have hs_l : s (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).succ = time - 2 * h := by
              dsimp only [s]; rw [dif_neg (by simp), dif_pos (by simp)]
            have hw_l : w (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).succ = xR := by
              dsimp only [w]; rw [dif_neg (by simp), dif_pos (by simp)]
            rw [hs_l, hw_l] at hlast; exact hlast
          · intro q
            split_ifs with h1 h2
            · exact hend_ok.1 q h1
            · exact hend_ok.2 q h1 h2
            · have hqM : q.1 ∈ Q_M := Finset.mem_filter.mpr ⟨q.2, h1, h2⟩
              let k0 : Fin K := eQ.symm ⟨q.1, hqM⟩
              have hk0_eq : (eQ k0).1 = q.1 := by simp [k0]
              have hk := hall ⟨k0.val, by omega⟩
              have hs_m : s (⟨k0.val, by omega⟩ : Fin (K + 1)).succ = ((eQ k0).1 : ℝ) - h := by
                dsimp only [s]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
              have hw_m : w (⟨k0.val, by omega⟩ : Fin (K + 1)).succ = z i ⟨(eQ k0).1, hQM_sub k0⟩ := by
                dsimp only [w]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
              rw [hs_m, hw_m] at hk
              have hq_sub : (⟨(eQ k0).1, hQM_sub k0⟩ : ↥Q) = q := Subtype.ext hk0_eq
              rw [hq_sub, hk0_eq] at hk
              rw [phase_eq_rat_of_mid hh h1 h2]; exact hk
      rw [hset]
      exact rw_multitime_prob_eq_prod_kernel (K := K + 1) Ξ ν N_p hNm hN0 hNmono hNlaw s hs0 hs_strict w
    -- Build discrete round counts `M_idx : Fin (K + 2) → ℕ` and step counts `m_idx = 2 * d * M_idx`
    let M_tot : ℕ := (j i + 1) * N - 2 * r_h
    have hmidLen_eq : midLen d N r_h (j i + 1) = 2 * d * M_tot :=
      midLen_eq_rounds (Nat.succ_pos _) (by omega)
    let M_idx : Fin (K + 2) → ℕ := fun idx =>
      if h0 : idx.val = 0 then 0
      else if hlast : idx.val = K + 1 then M_tot
      else
        let qk : ℚ := (eQ ⟨idx.val - 1, by omega⟩).1
        let t := max 0 (min time (qk : ℝ))
        let k := Nat.floor (t / β)
        let r_tf := min (N - 1) (Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β))
        k * N + r_tf - r_h
    have hM_mid_props : ∀ k : Fin K,
        let qk : ℚ := (eQ k).1
        let props := discStepIdx_mid_props hβ hh hd hN hr_eq h4rh j i qk
          (hQM_h1 k) (hQM_h2 k) (hN_gap_h ⟨qk, hQM_sub k⟩ (hQM_h1 k) (hQM_h2 k))
        0 < M_idx ⟨k.val + 1, by omega⟩ ∧
        M_idx ⟨k.val + 1, by omega⟩ < M_tot ∧
        2 * d * M_idx ⟨k.val + 1, by omega⟩ = discStepIdx β h d N r_h j i qk - 2 * d * r_h ∧
        |(M_idx ⟨k.val + 1, by omega⟩ : ℝ) * (β / (N : ℝ)) - (((eQ k).1 : ℝ) - h)| ≤ β / (N : ℝ) := by
      intro k qk
      have hp := discStepIdx_mid_props hβ hh hd hN hr_eq h4rh j i qk
        (hQM_h1 k) (hQM_h2 k) (hN_gap_h ⟨qk, hQM_sub k⟩ (hQM_h1 k) (hQM_h2 k))
      have hMval : M_idx ⟨k.val + 1, by omega⟩ =
          Nat.floor (max 0 (min time (qk : ℝ)) / β) * N +
          min (N - 1) (Nat.floor ((max 0 (min time (qk : ℝ)) -
            (Nat.floor (max 0 (min time (qk : ℝ)) / β) : ℝ) * β) * (N : ℝ) / β)) - r_h := by
        dsimp only [M_idx]
        rw [dif_neg (by omega), dif_neg (by omega)]
        rfl
      rw [hMval]
      refine ⟨Nat.sub_pos_of_lt hp.2.2.2.1, ?_, ?_, ?_⟩
      · have h2rh : 2 * r_h ≤ (j i + 1) * N := (show 2 * r_h ≤ N by omega).trans (Nat.le_mul_of_pos_left N (Nat.succ_pos _))
        have hlow := hp.2.2.2.1
        have hhigh := hp.2.2.2.2.1
        dsimp only [M_tot, time]; omega
      · rw [hp.2.2.2.2.2.1, ← Nat.mul_sub_left_distrib]
      · have hphase : max 0 (min (((j i : ℝ) + 1) * β) (qk : ℝ)) = ((eQ k).1 : ℝ) := hQM_eq k
        simpa only [time, hphase] using hp.2.2.2.2.2.2
    have hM_mono : Monotone M_idx := by
      intro idx₁ idx₂ hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · by_cases h10 : idx₁.val = 0
        · dsimp only [M_idx]; rw [dif_pos h10]; exact Nat.zero_le _
        · by_cases h2last : idx₂.val = K + 1
          · have h1last : idx₁.val ≠ K + 1 := by omega
            have hp1 := hM_mid_props ⟨idx₁.val - 1, by omega⟩
            have hidx1 : (⟨(idx₁.val - 1) + 1, by omega⟩ : Fin (K + 2)) = idx₁ := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h10))
            rw [hidx1] at hp1
            have hM2 : M_idx idx₂ = M_tot := by dsimp only [M_idx]; rw [dif_neg (by omega), dif_pos h2last]
            rw [hM2]; exact hp1.2.1.le
          · have h1last : idx₁.val ≠ K + 1 := by omega
            have h20 : idx₂.val ≠ 0 := by omega
            let k₁ : Fin K := ⟨idx₁.val - 1, by omega⟩
            let k₂ : Fin K := ⟨idx₂.val - 1, by omega⟩
            have hk12 : k₁ < k₂ := by simp only [Fin.lt_def, k₁, k₂]; omega
            have hq_lt : (eQ k₁).1 < (eQ k₂).1 := eQ.strictMono hk12
            have hgap := hN_gap_qq ⟨(eQ k₁).1, hQM_sub k₁⟩ ⟨(eQ k₂).1, hQM_sub k₂⟩ hq_lt
            have hp1 := hM_mid_props k₁
            have hp2 := hM_mid_props k₂
            have hidx1 : (⟨k₁.val + 1, by omega⟩ : Fin (K + 2)) = idx₁ := Fin.ext (by dsimp [k₁]; omega)
            have hidx2 : (⟨k₂.val + 1, by omega⟩ : Fin (K + 2)) = idx₂ := Fin.ext (by dsimp [k₂]; omega)
            rw [hidx1] at hp1; rw [hidx2] at hp2
            -- Compare `M_idx idx₁ * (β/N)` vs `M_idx idx₂ * (β/N)`
            have h1_le : (M_idx idx₁ : ℝ) * (β / (N : ℝ)) ≤ ((eQ k₁).1 : ℝ) - h + β / (N : ℝ) := by
              have := (abs_le.mp hp1.2.2.2).2; linarith
            have h2_ge : ((eQ k₂).1 : ℝ) - h - β / (N : ℝ) ≤ (M_idx idx₂ : ℝ) * (β / (N : ℝ)) := by
              have := (abs_le.mp hp2.2.2.2).1; linarith
            -- Wait: `M_idx idx₁ * (β/N) ≤ t₁ - r_h * (β/N) < t₂ - β/N - r_h*(β/N) < M_idx idx₂ * (β/N)`!
            -- Directly use `hkn_le` and `hkn_gt`!
            have hdt_gt : β / (N : ℝ) < ((eQ k₂).1 : ℝ) - ((eQ k₁).1 : ℝ) := by
              rw [div_lt_iff₀ hNpos]
              have hpos_d : 0 < ((eQ k₂).1 : ℝ) - ((eQ k₁).1 : ℝ) := by
                have : ((eQ k₁).1 : ℝ) < ((eQ k₂).1 : ℝ) := by exact_mod_cast hq_lt
                linarith
              have := (div_lt_iff₀ hpos_d).mp hgap; linarith
            -- Note: `(M_idx k₁ + r_h) * (β/N) ≤ (eQ k₁) < (eQ k₂) - β/N < (M_idx k₂ + r_h) * (β/N)`!
            have hfl_upper : ∀ k : Fin K,
                ((M_idx ⟨k.val + 1, by omega⟩ + r_h : ℕ) : ℝ) * (β / (N : ℝ)) ≤ ((eQ k).1 : ℝ) := by
              intro k
              have hp := discStepIdx_mid_props hβ hh hd hN hr_eq h4rh j i (eQ k).1
                (hQM_h1 k) (hQM_h2 k) (hN_gap_h ⟨(eQ k).1, hQM_sub k⟩ (hQM_h1 k) (hQM_h2 k))
              have hMv : M_idx ⟨k.val + 1, by omega⟩ + r_h =
                  Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) * N +
                  min (N - 1) (Nat.floor ((max 0 (min time ((eQ k).1 : ℝ)) -
                    (Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) : ℝ) * β) * (N : ℝ) / β)) := by
                have hMdef : M_idx ⟨k.val + 1, by omega⟩ =
                    Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) * N +
                    min (N - 1) (Nat.floor ((max 0 (min time ((eQ k).1 : ℝ)) -
                      (Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) : ℝ) * β) * (N : ℝ) / β)) - r_h := by
                  dsimp only [M_idx]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
                rw [hMdef]; exact Nat.sub_add_cancel hp.2.2.2.1.le
              rw [hMv]
              have htf_nn : 0 ≤ ((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β := by
                have hfl := Nat.floor_le (show 0 ≤ ((eQ k).1 : ℝ) / β by
                  have hgt := lt_of_not_ge (hQM_h1 k); rw [hQM_eq k] at hgt; exact div_nonneg (hh.trans hgt).le hβ.le)
                have := (le_div_iff₀ hβ).mp hfl; linarith
              rw [hp.2.1, hQM_eq k]
              have hfl2 := Nat.floor_le (show 0 ≤ (((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β by positivity)
              have hmul := mul_le_mul_of_nonneg_right hfl2 (show 0 ≤ β / (N : ℝ) by positivity)
              have hsimp : ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) * (β / (N : ℝ)) =
                  ((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β := by field_simp [hβ.ne', hNpos.ne']
              push_cast
              have hrew : ((Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * (N : ℝ) +
                  (Nat.floor ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) : ℝ)) * (β / (N : ℝ)) =
                  (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β +
                  (Nat.floor ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) : ℝ) * (β / (N : ℝ)) := by
                field_simp [hNpos.ne']
              linarith
            have hfl_lower : ∀ k : Fin K,
                ((eQ k).1 : ℝ) - β / (N : ℝ) < ((M_idx ⟨k.val + 1, by omega⟩ + r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by
              intro k
              have hp := discStepIdx_mid_props hβ hh hd hN hr_eq h4rh j i (eQ k).1
                (hQM_h1 k) (hQM_h2 k) (hN_gap_h ⟨(eQ k).1, hQM_sub k⟩ (hQM_h1 k) (hQM_h2 k))
              have hMv : M_idx ⟨k.val + 1, by omega⟩ + r_h =
                  Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) * N +
                  min (N - 1) (Nat.floor ((max 0 (min time ((eQ k).1 : ℝ)) -
                    (Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) : ℝ) * β) * (N : ℝ) / β)) := by
                have hMdef : M_idx ⟨k.val + 1, by omega⟩ =
                    Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) * N +
                    min (N - 1) (Nat.floor ((max 0 (min time ((eQ k).1 : ℝ)) -
                      (Nat.floor (max 0 (min time ((eQ k).1 : ℝ)) / β) : ℝ) * β) * (N : ℝ) / β)) - r_h := by
                  dsimp only [M_idx]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
                rw [hMdef]; exact Nat.sub_add_cancel hp.2.2.2.1.le
              rw [hMv, hp.2.1, hQM_eq k]
              have hfl2 := Nat.lt_floor_add_one ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β)
              have hmul := mul_lt_mul_of_pos_right hfl2 (show 0 < β / (N : ℝ) by positivity)
              have hsimp : ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) * (β / (N : ℝ)) =
                  ((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β := by field_simp [hβ.ne', hNpos.ne']
              push_cast
              have hrew : ((Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * (N : ℝ) +
                  (Nat.floor ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) : ℝ)) * (β / (N : ℝ)) =
                  (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β +
                  (Nat.floor ((((eQ k).1 : ℝ) - (Nat.floor (((eQ k).1 : ℝ) / β) : ℝ) * β) * (N : ℝ) / β) : ℝ) * (β / (N : ℝ)) := by
                field_simp [hNpos.ne']
              linarith
            have hu1 := hfl_upper k₁; rw [hidx1] at hu1
            have hl2 := hfl_lower k₂; rw [hidx2] at hl2
            have hRlt : ((M_idx idx₁ + r_h : ℕ) : ℝ) * (β / (N : ℝ)) <
                ((M_idx idx₂ + r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by linarith
            have hNlt : M_idx idx₁ + r_h < M_idx idx₂ + r_h := by
              exact_mod_cast lt_of_mul_lt_mul_right hRlt (by positivity)
            omega
    let m_idx : Fin (K + 2) → ℕ := fun idx => 2 * d * M_idx idx
    have hm0 : m_idx 0 = 0 := by simp [m_idx, M_idx]
    have hm_mono : Monotone m_idx := fun a₁ a₂ hle => Nat.mul_le_mul_left (2 * d) (hM_mono hle)
    have hm_last : m_idx (Fin.last (K + 1)) = midLen d N r_h (j i + 1) := by
      dsimp only [m_idx, M_idx]; rw [dif_neg (by simp), dif_pos (by simp)]; exact hmidLen_eq.symm
    -- Discrete sum equals product of `rwSegMat`
    have hdisc_eq : refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωe ωe =
        ∏ k : Fin (K + 1), rwSegMat (L := L) hd β (midLayer hd hN r_h (m_idx k.castSucc))
          (m_idx k.succ - m_idx k.castSucc) (redT (L := L) (w k.succ)) (redT (L := L) (w k.castSucc)) := by
      dsimp only [refDiscFactor]
      rw [if_pos hend_disc, one_mul, ← huL, ← hvR]
      have hfact := sum_singleMidMass_multitime_eq_prod_rwSegMat hL hd hN β r_h m_idx hm0 hm_mono
        (fun idx => redT (L := L) (w idx))
      have hw0 : w 0 = xL := by simp [w]
      rw [hw0] at hfact
      rw [← hfact]
      -- Match sum index `Fin (midLen ...)` with `Fin (m_idx (Fin.last (K + 1)))`
      have heq_sum : ∀ (M₁ M₂ : ℕ) (hM : M₁ = M₂)
          (P₁ : (Fin M₁ → Bool) → Prop) (P₂ : (Fin M₂ → Bool) → Prop)
          (d₁ : ∀ b, Decidable (P₁ b)) (d₂ : ∀ b, Decidable (P₂ b)),
          (∀ (b₁ : Fin M₁ → Bool) (b₂ : Fin M₂ → Bool),
            (∀ t : Fin M₁, b₁ t = b₂ ⟨t.val, hM ▸ t.isLt⟩) → (P₁ b₁ ↔ P₂ b₂)) →
          (∑ b : Fin M₁ → Bool, @ite ℝ (P₁ b) (d₁ b) (singleMidMass β N b) 0) =
          (∑ b : Fin M₂ → Bool, @ite ℝ (P₂ b) (d₂ b) (singleMidMass β N b) 0) := by
        rintro M₁ _ rfl P₁ P₂ d₁ d₂ hiff
        apply Finset.sum_congr rfl; intro b _
        by_cases h : P₁ b
        · rw [ite_eq_left h, ite_eq_left ((hiff b b (fun _ => rfl)).mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt (hiff b b (fun _ => rfl)).mpr h)]
      refine heq_sum (midLen d N r_h (j i + 1)) (m_idx (Fin.last (K + 1))) hm_last.symm _ _ _ _ ?_
      intro b₁ b₂ hbb
      have hwalk_eq : ∀ (k : ℕ) (hk₁ : k ≤ midLen d N r_h (j i + 1)) (hk₂ : k ≤ m_idx (Fin.last (K + 1))),
          midWalk hL hd hN r_h (redT (L := L) xL) b₁ k hk₁ =
          midWalk hL hd hN r_h (redT (L := L) xL) b₂ k hk₂ := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro hk₁ hk₂
          rw [midWalk, midWalk, ih (by omega) (by omega)]
          have hbit : b₁ ⟨k, by omega⟩ = b₂ ⟨k, by omega⟩ := hbb ⟨k, by omega⟩
          rw [hbit]
      constructor
      · rintro ⟨hend, hmid⟩ k
        by_cases hlast : k.val = K
        · have hk_eq : k.succ = Fin.last (K + 1) := Fin.ext (by simp [hlast])
          have hw_l : w k.succ = xR := by
            dsimp only [w]; rw [dif_neg (by simp), dif_pos (by simp [hlast])]
          rw [hw_l, ← hwalk_eq (m_idx k.succ) ((hm_mono (Fin.le_last k.succ)).trans_eq hm_last) (hm_mono (Fin.le_last _))]
          have hm_l : m_idx k.succ = midLen d N r_h (j i + 1) := by rw [hk_eq, hm_last]
          have : ∀ (k' : ℕ) (hk' : k' ≤ midLen d N r_h (j i + 1)), k' = midLen d N r_h (j i + 1) →
              midWalk hL hd hN r_h (redT (L := L) xL) b₁ k' hk' = redT (L := L) xR := by
            rintro _ _ rfl; exact hend
          exact this (m_idx k.succ) ((hm_mono (Fin.le_last k.succ)).trans_eq hm_last) hm_l
        · have hk_lt : k.val < K := by omega
          let k0 : Fin K := ⟨k.val, hk_lt⟩
          have hp := hM_mid_props k0
          have hq := hmid ⟨(eQ k0).1, hQM_sub k0⟩ (hQM_h1 k0) (hQM_h2 k0)
          obtain ⟨hk_le, hq_eq⟩ := hq
          have hw_m : w k.succ = z i ⟨(eQ k0).1, hQM_sub k0⟩ := by
            dsimp only [w]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
          have hm_m : m_idx k.succ = discStepIdx β h d N r_h j i (eQ k0).1 - 2 * d * r_h :=
            hp.2.2.1
          rw [hw_m, ← hwalk_eq (m_idx k.succ) ((hm_mono (Fin.le_last k.succ)).trans_eq hm_last) (hm_mono (Fin.le_last _))]
          have : ∀ (k' : ℕ) (hk' : k' ≤ midLen d N r_h (j i + 1)),
              k' = discStepIdx β h d N r_h j i (eQ k0).1 - 2 * d * r_h →
              midWalk hL hd hN r_h (redT (L := L) xL) b₁ k' hk' = redT (L := L) (z i ⟨(eQ k0).1, hQM_sub k0⟩) := by
            rintro _ _ rfl; exact hq_eq
          exact this (m_idx k.succ) ((hm_mono (Fin.le_last k.succ)).trans_eq hm_last) hm_m
      · intro hall
        refine ⟨?_, ?_⟩
        · have hlast := hall ⟨K, Nat.lt_succ_self K⟩
          have hw_l : w (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).succ = xR := by
            dsimp only [w]; rw [dif_neg (by simp), dif_pos (by simp)]
          rw [hw_l] at hlast
          rw [hwalk_eq (midLen d N r_h (j i + 1)) le_rfl hm_last.ge]
          have : ∀ (k' : ℕ) (hk' : k' ≤ m_idx (Fin.last (K + 1))),
              k' = m_idx (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).succ →
              midWalk hL hd hN r_h (redT (L := L) xL) b₂ k' hk' = redT (L := L) xR := by
            rintro _ _ rfl; exact hlast
          exact this (midLen d N r_h (j i + 1)) hm_last.ge (by
            have : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).succ = Fin.last (K + 1) := Fin.ext (by simp)
            rw [this, hm_last])
        · intro q h1 h2
          have hqM : q.1 ∈ Q_M := Finset.mem_filter.mpr ⟨q.2, h1, h2⟩
          let k0 : Fin K := eQ.symm ⟨q.1, hqM⟩
          have hk0_eq : (eQ k0).1 = q.1 := by simp [k0]
          have hp := hM_mid_props k0
          have hm_m : m_idx (⟨k0.val, by omega⟩ : Fin (K + 1)).succ =
              discStepIdx β h d N r_h j i q.1 - 2 * d * r_h := by
            rw [← hk0_eq]; exact hp.2.2.1
          have hk_le : discStepIdx β h d N r_h j i q.1 - 2 * d * r_h ≤ midLen d N r_h (j i + 1) := by
            rw [← hm_m, ← hm_last]; exact hm_mono (Fin.le_last _)
          refine ⟨hk_le, ?_⟩
          have hk := hall ⟨k0.val, by omega⟩
          have hw_m : w (⟨k0.val, by omega⟩ : Fin (K + 1)).succ = z i q := by
            have h1' : w (⟨k0.val, by omega⟩ : Fin (K + 1)).succ = z i ⟨(eQ k0).1, hQM_sub k0⟩ := by
              dsimp only [w]; rw [dif_neg (by simp), dif_neg (by simp; omega)]; rfl
            rw [h1']; exact congrArg (z i) (Subtype.ext hk0_eq)
          rw [hw_m] at hk
          rw [hwalk_eq _ hk_le (hm_last.symm ▸ hk_le)]
          have : ∀ (k' : ℕ) (hk' : k' ≤ m_idx (Fin.last (K + 1))),
              k' = m_idx (⟨k0.val, Nat.lt_succ_of_lt k0.isLt⟩ : Fin (K + 1)).succ →
              midWalk hL hd hN r_h (redT (L := L) xL) b₂ k' hk' = redT (L := L) (z i q) := by
            rintro _ _ rfl; exact hk
          exact this _ (hm_last.symm ▸ hk_le) hm_m.symm
    -- Now compare the two products of `K + 1` factors!
    rw [hcont_eq, hdisc_eq]
    have htele := abs_prod_sub_prod_le_fin'
      (fun k : Fin (K + 1) => TothGreen.kernel (s k.succ - s k.castSucc)
        (fun dir => w k.succ dir - w k.castSucc dir))
      (fun k : Fin (K + 1) => rwSegMat (L := L) hd β (midLayer hd hN r_h (m_idx k.castSucc))
        (m_idx k.succ - m_idx k.castSucc) (redT (L := L) (w k.succ)) (redT (L := L) (w k.castSucc)))
      (fun k => ⟨kernel_nonneg (sub_pos.mpr (hs_strict (Fin.castSucc_lt_succ (i := k)))).le _,
        kernel_le_one (sub_pos.mpr (hs_strict (Fin.castSucc_lt_succ (i := k)))).le _⟩)
      (fun k => ⟨rwSegMat_nonneg hd hN hβ _ _ _ _, rwSegMat_le_one hL hd hN hβ _ _ _ _⟩)
    refine htele.trans ?_
    have hw_cube : ∀ idx : Fin (K + 2), w idx ∈ cubeZ (0 : Fin d → ℤ) R_all := by
      intro idx; dsimp only [w]
      split_ifs
      · exact hxL_cube
      · exact hxR_cube
      · exact hz_cube _
    have hM_approx_s : ∀ idx : Fin (K + 2),
        |(M_idx idx : ℝ) * (β / (N : ℝ)) - s idx| ≤ 2 * (β / (N : ℝ)) := by
      intro idx
      by_cases h0 : idx.val = 0
      · simp only [M_idx, s, dif_pos h0, Nat.cast_zero, zero_mul, sub_zero, abs_zero]; positivity
      · by_cases hlast : idx.val = K + 1
        · have hMval : M_idx idx = M_tot := by dsimp only [M_idx]; rw [dif_neg h0, dif_pos hlast]
          have hsval : s idx = time - 2 * h := by dsimp only [s]; rw [dif_neg h0, dif_pos hlast]
          rw [hMval, hsval]
          have h2rh : 2 * r_h ≤ (j i + 1) * N := (show 2 * r_h ≤ N by omega).trans (Nat.le_mul_of_pos_left N (Nat.succ_pos _))
          have hrew : (M_tot : ℝ) * (β / (N : ℝ)) = time - 2 * ((r_h : ℝ) * (β / (N : ℝ))) := by
            dsimp only [M_tot, time]; rw [Nat.cast_sub h2rh]; push_cast; field_simp [hNpos.ne']
          rw [hrew]
          have hrh_le : (r_h : ℝ) * (β / (N : ℝ)) ≤ h := by
            have hfl : (r_h : ℝ) ≤ h * (N : ℝ) / β := by rw [hr_eq]; exact Nat.floor_le (by positivity)
            calc (r_h : ℝ) * (β / (N : ℝ)) ≤ (h * (N : ℝ) / β) * (β / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hfl (by positivity)
              _ = h := by field_simp [hβ.ne', hNpos.ne']
          have hrh_ge : h - β / (N : ℝ) ≤ (r_h : ℝ) * (β / (N : ℝ)) := by
            have hfl : h * (N : ℝ) / β < (r_h : ℝ) + 1 := by rw [hr_eq]; exact Nat.lt_floor_add_one _
            have hmul := mul_lt_mul_of_pos_right hfl (show 0 < β / (N : ℝ) by positivity)
            have hl : (h * (N : ℝ) / β) * (β / (N : ℝ)) = h := by field_simp [hβ.ne', hNpos.ne']
            linarith
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · let k0 : Fin K := ⟨idx.val - 1, by omega⟩
          have hidx_eq : (⟨k0.val + 1, by omega⟩ : Fin (K + 2)) = idx := Fin.ext (by dsimp [k0]; omega)
          have hp := hM_mid_props k0
          rw [hidx_eq] at hp
          have hsval : s idx = ((eQ k0).1 : ℝ) - h := by
            dsimp only [s]; rw [dif_neg h0, dif_neg hlast]
          rw [hsval]
          exact hp.2.2.2.trans (by linarith [show 0 ≤ β / (N : ℝ) by positivity])
    have hper_k : ∀ k : Fin (K + 1),
        |TothGreen.kernel (s k.succ - s k.castSucc) (fun dir => w k.succ dir - w k.castSucc dir) -
          rwSegMat (L := L) hd β (midLayer hd hN r_h (m_idx k.castSucc))
            (m_idx k.succ - m_idx k.castSucc) (redT (L := L) (w k.succ)) (redT (L := L) (w k.castSucc))| ≤
        (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ))) := by
      intro k
      let ΔM : ℕ := M_idx k.succ - M_idx k.castSucc
      have hdm_eq : m_idx k.succ - m_idx k.castSucc = 2 * d * ΔM := by
        dsimp only [m_idx, ΔM]; rw [Nat.mul_sub_left_distrib]
      have hs0_mod : (midLayer hd hN r_h (m_idx k.castSucc)).val % (2 * d) = 0 := by
        unfold midLayer
        dsimp only [m_idx, numLayers]
        have hmul_sum : 2 * d * r_h + 2 * d * M_idx k.castSucc = 2 * d * (r_h + M_idx k.castSucc) := by ring
        rw [hmul_sum, Nat.mul_mod_mul_left, Nat.mul_mod_right]
      have hxy : ∀ dir : Fin d, 2 * (w k.succ dir - w k.castSucc dir).natAbs ≤ L := by
        intro dir
        have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (hw_cube k.succ) dir
        have ⟨h3, h4⟩ := mem_cubeZ_zero_iff.mp (hw_cube k.castSucc) dir
        omega
      rw [hdm_eq]
      have happrox := ShortInterval.rwSegMat_approx_kernel_any hL hL4 hd hN hβ
        (midLayer hd hN r_h (m_idx k.castSucc)) hs0_mod ΔM (w k.castSucc) (w k.succ) hxy
      have hΔM_le : ΔM ≤ N_ent * N := by
        have hle_tot : M_idx k.succ ≤ M_tot := by
          have := hM_mono (Fin.le_last k.succ)
          have hlast_eq : M_idx (Fin.last (K + 1)) = M_tot := by
            dsimp only [M_idx]; rw [dif_neg (by simp), dif_pos (by simp)]
          rwa [hlast_eq] at this
        calc ΔM ≤ M_idx k.succ := Nat.sub_le _ _
          _ ≤ M_tot := hle_tot
          _ ≤ (j i + 1) * N := Nat.sub_le _ _
          _ ≤ N_ent * N := Nat.mul_le_mul_right N hji_le
      have htΔ_le : (ΔM : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
        have hR : (ΔM : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast hΔM_le
        calc (ΔM : ℝ) * (β / (N : ℝ))
            ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
      have hdt_nn : 0 ≤ s k.succ - s k.castSucc :=
        (sub_pos.mpr (hs_strict (Fin.castSucc_lt_succ (i := k)))).le
      have hlip := abs_kernel_sub_kernel_time_le hdt_nn (by positivity : 0 ≤ (ΔM : ℝ) * (β / (N : ℝ)))
        (fun dir => w k.succ dir - w k.castSucc dir)
      have hdt_diff : |(ΔM : ℝ) * (β / (N : ℝ)) - (s k.succ - s k.castSucc)| ≤ 3 * (β / (N : ℝ)) := by
        have hle_M : M_idx k.castSucc ≤ M_idx k.succ := hM_mono (Fin.castSucc_le_succ k)
        have hsub : (ΔM : ℝ) * (β / (N : ℝ)) - (s k.succ - s k.castSucc) =
            ((M_idx k.succ : ℝ) * (β / (N : ℝ)) - s k.succ) -
            ((M_idx k.castSucc : ℝ) * (β / (N : ℝ)) - s k.castSucc) := by
          dsimp only [ΔM]; rw [Nat.cast_sub hle_M]; ring
        rw [hsub]
        -- Tighter: `k.castSucc` is NEVER `K + 1`, so its error is `≤ β / N`!
        have herr_c : |(M_idx k.castSucc : ℝ) * (β / (N : ℝ)) - s k.castSucc| ≤ β / (N : ℝ) := by
          by_cases h0 : k.castSucc.val = 0
          · simp only [M_idx, s, dif_pos h0, Nat.cast_zero, zero_mul, sub_zero, abs_zero]; positivity
          · have hnotlast : k.castSucc.val ≠ K + 1 := by simp; omega
            let k0 : Fin K := ⟨k.castSucc.val - 1, by simp; omega⟩
            have hidx_eq : (⟨k0.val + 1, by omega⟩ : Fin (K + 2)) = k.castSucc :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
            have hp := hM_mid_props k0
            rw [hidx_eq] at hp
            have hsval : s k.castSucc = ((eQ k0).1 : ℝ) - h := by
              dsimp only [s]; rw [dif_neg h0, dif_neg hnotlast]
            rw [hsval]; exact hp.2.2.2
        have herr_s := hM_approx_s k.succ
        exact (abs_sub _ _).trans (by linarith)
      have htri := abs_sub_le
        (TothGreen.kernel (s k.succ - s k.castSucc) (fun dir => w k.succ dir - w k.castSucc dir))
        (TothGreen.kernel ((ΔM : ℝ) * (β / (N : ℝ))) (fun dir => w k.succ dir - w k.castSucc dir))
        (rwSegMat (L := L) hd β (midLayer hd hN r_h (m_idx k.castSucc)) (2 * d * ΔM)
          (redT (L := L) (w k.succ)) (redT (L := L) (w k.castSucc)))
      rw [abs_sub_comm (TothGreen.kernel ((ΔM : ℝ) * (β / (N : ℝ))) _) (rwSegMat _ _ _ _ _ _)] at htri
      rw [abs_sub_comm (TothGreen.kernel ((ΔM : ℝ) * (β / (N : ℝ))) _) _] at hlip
      have hmul1 : (ΔM : ℝ) * (β / (N : ℝ)) ^ 2 ≤ (N_ent : ℝ) * β * (β / (N : ℝ)) := by
        have : (ΔM : ℝ) * (β / (N : ℝ)) ^ 2 = ((ΔM : ℝ) * (β / (N : ℝ))) * (β / (N : ℝ)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right htΔ_le (by positivity)
      have hmul2 : 4 * ((ΔM : ℝ) * (β / (N : ℝ))) / (L : ℝ) ≤ 4 * ((N_ent : ℝ) * β) / (L : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htΔ_le (by norm_num)) hLpos.le
      have h2d : 2 * (d : ℝ) * |(ΔM : ℝ) * (β / (N : ℝ)) - (s k.succ - s k.castSucc)| ≤
          (d : ℝ) * (6 * (β / (N : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hdt_diff (show 0 ≤ 2 * (d : ℝ) by positivity)
        linarith
      have happrox' : |rwSegMat (L := L) hd β (midLayer hd hN r_h (m_idx k.castSucc)) (2 * d * ΔM)
            (redT (L := L) (w k.succ)) (redT (L := L) (w k.castSucc)) -
          TothGreen.kernel ((ΔM : ℝ) * (β / (N : ℝ))) (fun dir => w k.succ dir - w k.castSucc dir)| ≤
          (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ)) :=
        happrox.trans (mul_le_mul_of_nonneg_left (by linarith only [hmul1, hmul2]) (Nat.cast_nonneg d))
      linarith only [htri, hlip, h2d, happrox']
    have hK_le : (K : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le Q _
    calc ∑ k : Fin (K + 1), _
        ≤ ∑ _ : Fin (K + 1), (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
            4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ))) :=
          Finset.sum_le_sum fun k _ => hper_k k
      _ = ((K : ℝ) + 1) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
            4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ)))) := by simp
      _ ≤ ((Q.card : ℝ) + 1) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
            4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · -- End-piece check fails on BOTH continuous and discrete sides: both equal `0`!
    have hcont0 : {ξ | rw xL ξ (time - 2 * h) = xR ∧ ∀ q : ↥Q,
        (let t := max 0 (min time (q.1 : ℝ))
         if t ≤ h then endL q else if time - h ≤ t then endR q else rw xL ξ (t - h)) = z i q} = ∅ := by
      ext ξ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hall⟩
      apply hend_ok
      refine ⟨fun q h1 => ?_, fun q h1 h2 => ?_⟩
      · have hq := hall q; rw [if_pos h1] at hq; exact hq
      · have hq := hall q; rw [if_neg h1, if_pos h2] at hq; exact hq
    have hdisc0 : refDiscFactor hL hd hN β h r_h hr1 h4rh a b Q j z i ωe ωe = 0 := by
      dsimp only [refDiscFactor]
      have hnot : ¬ ((∀ q : ↥Q, max 0 (min time (q.1 : ℝ)) ≤ h →
            seqWalk hL hd ωe (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
              (2 * d * min r_h (Nat.floor (max 0 (min time (q.1 : ℝ)) * (N : ℝ) / β)))
              (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)) ∧
          (∀ q : ↥Q, ¬ max 0 (min time (q.1 : ℝ)) ≤ h →
            time - h ≤ max 0 (min time (q.1 : ℝ)) →
            seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (b i))
              (2 * d * min r_h (Nat.floor ((time - max 0 (min time (q.1 : ℝ))) * (N : ℝ) / β)))
              (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q))) :=
        fun h => hend_ok ⟨hokL_iff.mpr h.1, hokR_iff.mpr h.2⟩
      rw [if_neg hnot, zero_mul]
    rw [hcont0, hdisc0, measure_empty, ENNReal.toReal_zero, sub_zero, abs_zero]
    positivity


end
end TothJBE
