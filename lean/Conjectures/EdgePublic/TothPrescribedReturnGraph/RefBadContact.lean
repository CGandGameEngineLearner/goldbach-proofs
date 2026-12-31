import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoParticleNash
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefWalkBounds
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleBase
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleHitQ
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleSelf
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefPairCase1L
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefPairCase3R

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 3: Full `BadPair` Bound at Fixed `j` -/

set_option maxHeartbeats 1800000 in
/-- Bound on `MatchEnd ∧ ∃ a₁ ≠ a₂, ∃ t₁ t₂, midSw a₁ t₁ = midSw a₂ t₂` at fixed `j ∈ lapTuples A₀ N_ent`. -/
lemma refBad_pair_at_j {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β C_2p : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hh4 : 4 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    (hφ_inj : Set.InjOn φ₀ (A₀ : Set (Tor d L)))
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (h2p_all : ∀ {x₁ x₂ : Tor d L} (_hne : x₁ ≠ x₂) (v : Tor d L),
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωL => uEnd hL hd hN r_h ωL x₁ - uEnd hL hd hN r_h ωL x₂ = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) ∧
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωR => vEnd hL hd hN r_h hr1 hrN ωR x₁ -
                   vEnd hL hd hN r_h hr1 hrN ωR x₂ = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2))) :
    let s : ℝ := (d : ℝ) / 2
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (a₁ a₂ : ↥A₀), a₁ ≠ a₂ ∧
              ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    ((m : ℝ) ^ 2 * 5 * (d : ℝ) * C_tr ^ m * ((3 : ℝ) ^ d * C_s ^ 3 + (12 : ℝ) ^ d * C_2p * C_s ^ 2)) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) := by
  intro s C_tr C_s h
  have hβpos : 0 < β := by linarith
  have hC2p_nn : 0 ≤ C_2p := by
    have h0 := (h2p_all (x₁ := 0) (x₂ := fun _ => (1 : ZMod L)) (fun heq => by
      have hv := congrFun heq ⟨0, hd⟩
      have h10 : (0 : ZMod L) ≠ (1 : ZMod L) := by
        intro h1; have := congrArg ZMod.val h1
        rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this; omega
      exact h10 hv) 0).1
    have hnn : 0 ≤ C_2p * h ^ (-s) := (edgeProb_nonneg hβpos hN _).trans h0
    have hp : 0 < h ^ (-s) := Real.rpow_pos_of_pos (by dsimp only [h]; positivity) _
    exact nonneg_of_mul_nonneg_left hnn hp
  let C_0 : ℝ := (3 : ℝ) ^ d * C_s ^ 3 + (12 : ℝ) ^ d * C_2p * C_s ^ 2
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; positivity
  -- Union bound over distinct pairs `(a₁, a₂) : ↥A₀ × ↥A₀`:
  have hunion_pair : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (a₁ a₂ : ↥A₀), a₁ ≠ a₂ ∧
              ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ∑ a₁ : ↥A₀, ∑ a₂ : ↥A₀, if a₁ ≠ a₂ then
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 else 0 := by
    have hnn_term : ∀ (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j),
        0 ≤ edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B := fun ωL ωR B =>
      mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
        (midBitMass_nonneg hβpos hN _ _ _ _)
    have hrew : ∀ (a₁ a₂ : ↥A₀),
        (if a₁ ≠ a₂ then
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
                ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                    midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 else 0) =
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if a₁ ≠ a₂ ∧ MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 := by
      intro a₁ a₂; by_cases hne : a₁ ≠ a₂ <;> simp [hne]
    simp_rw [hrew]
    conv_rhs =>
      arg 2; ext a₁; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωL _
    conv_rhs =>
      arg 2; ext a₁; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωR _
    conv_rhs =>
      arg 2; ext a₁; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro B _
    split_ifs with h
    · obtain ⟨hm, a₁, a₂, hne, t₁, t₂, heq⟩ := h
      have h2 := Finset.single_le_sum (f := fun a₂' : ↥A₀ =>
        if a₁ ≠ a₂' ∧ MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂'))),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂'.1) (B a₂') t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => by split_ifs; exact hnn_term ωL ωR B; exact le_rfl) (Finset.mem_univ a₂)
      rw [ite_eq_left (And.intro hne (And.intro hm
        (show ∃ t₁ t₂, midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
          midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ from ⟨t₁, t₂, heq⟩)))] at h2
      have h1 := Finset.single_le_sum (f := fun a₁' : ↥A₀ => ∑ a₂' : ↥A₀,
        if a₁' ≠ a₂' ∧ MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (t₁ : Fin (midLen d N r_h (j a₁'))) (t₂ : Fin (midLen d N r_h (j a₂'))),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁'.1) (B a₁') t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂'.1) (B a₂') t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn_term ωL ωR B; exact le_rfl))
        (Finset.mem_univ a₁)
      exact h2.trans h1
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs; exact hnn_term ωL ωR B; exact le_rfl))
  -- Per-pair `(a₁ ≠ a₂)` bound:
  have hper_pair : ∀ (a₁ a₂ : ↥A₀),
      (if a₁ ≠ a₂ then
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂ then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 else 0) ≤
      (5 * (d : ℝ) * C_tr ^ m * C_0) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) := by
    intro a₁ a₂
    by_cases hne : a₁ ≠ a₂
    · rw [ite_eq_left hne]
      have hja1 := (mem_lapTuples.mp hj).1 a₁
      have hja2 := (mem_lapTuples.mp hj).1 a₂
      have hne_val : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
      have hne_φ : φ₀ a₁.1 ≠ φ₀ a₂.1 := fun h => hne_val (hφ_inj a₁.2 a₂.2 h)
      have hpeel := refBadMass_two_track_le hd3 hd hL hL4 hN hNent1 (by linarith only [hβ16]) h2βN hL_tail herr hr1 hrN h4rh
        hAm φ₀ hj hne (fun ωL _ b₁ b₂ =>
          ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
            midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁ =
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂)
      -- Bound the peeled 2-track sum by summing over `(q₁ < j a₁, q₂ < j a₂)` and first contact in `[s_lo, s_hi)`:
      have h2track : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                   midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                   (∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁ =
                       midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂) then
                  singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
          (5 * (d : ℝ) * C_0) * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) *
            ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) := by
        -- For each `(q₁ < j a₁, q₂ < j a₂)`, define overlap `[s_lo, s_hi)` and bound the contact mass:
        let sLo : Fin (j a₁) → Fin (j a₂) → ℕ := fun q₁ q₂ =>
          if q₁.val = 0 ∨ q₂.val = 0 then 2 * d * r_h else 0
        let sHi : Fin (j a₁) → Fin (j a₂) → ℕ := fun q₁ q₂ =>
          if q₁.val + 1 = j a₁ ∨ q₂.val + 1 = j a₂ then numLayers d N - 2 * d * r_h else numLayers d N
        have hsLo_lt : ∀ q₁ q₂, sLo q₁ q₂ < sHi q₁ q₂ := by
          intro q₁ q₂; dsimp only [sLo, sHi]; unfold numLayers
          have h4 : 2 * (2 * d * r_h) < 2 * d * N :=
            by nlinarith only [Nat.mul_lt_mul_of_pos_left (show 2 * r_h < N by omega) hd]
          split_ifs <;> omega
        have ht_in : ∀ (q₁ : Fin (j a₁)) (q₂ : Fin (j a₂)) (lay : ℕ),
            sLo q₁ q₂ ≤ lay → lay < sHi q₁ q₂ →
            q₁.val * numLayers d N + lay - 2 * d * r_h ≤ midLen d N r_h (j a₁) ∧
            q₂.val * numLayers d N + lay - 2 * d * r_h ≤ midLen d N r_h (j a₂) := by
          intro q₁ q₂ lay hlo hhi
          dsimp only [sLo, sHi] at hlo hhi
          have h4 : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith
          constructor
          · unfold midLen numLayers; unfold numLayers at hhi
            have hmul : q₁.val * (2 * d * N) + 2 * d * N ≤ j a₁ * (2 * d * N) := by
              simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) q₁.isLt
            by_cases hlast : q₁.val + 1 = j a₁ ∨ q₂.val + 1 = j a₂
            · simp only [hlast, ite_true] at hhi; omega
            · simp only [hlast, ite_false] at hhi
              have hq1_lt : q₁.val + 2 ≤ j a₁ := by omega
              have hmul2 : q₁.val * (2 * d * N) + 2 * (2 * d * N) ≤ j a₁ * (2 * d * N) := by
                simpa [add_mul] using Nat.mul_le_mul_right (2 * d * N) hq1_lt
              omega
          · unfold midLen numLayers; unfold numLayers at hhi
            have hmul : q₂.val * (2 * d * N) + 2 * d * N ≤ j a₂ * (2 * d * N) := by
              simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) q₂.isLt
            by_cases hlast : q₁.val + 1 = j a₁ ∨ q₂.val + 1 = j a₂
            · simp only [hlast, ite_true] at hhi; omega
            · simp only [hlast, ite_false] at hhi
              have hq2_lt : q₂.val + 2 ≤ j a₂ := by omega
              have hmul2 : q₂.val * (2 * d * N) + 2 * (2 * d * N) ≤ j a₂ * (2 * d * N) := by
                simpa [add_mul] using Nat.mul_le_mul_right (2 * d * N) hq2_lt
              omega
        -- Pointwise inclusion of `∃ t₁ t₂, midSw = midSw` into `∃ q₁ q₂, ∃ lay ∈ [sLo, sHi), ∃ mode, ...`:
        have hdecomp : ∀ (ωL : EdgeCfg d L N hd)
            (b₁ : Fin (midLen d N r_h (j a₁)) → Bool) (b₂ : Fin (midLen d N r_h (j a₂)) → Bool),
            (∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂) →
            ∃ (q₁ : Fin (j a₁)) (q₂ : Fin (j a₂)),
              (rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                  (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                  (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1) ∨
              ∃ (lay : Fin (numLayers d N)) (hlo : sLo q₁ q₂ < lay.val) (hhi : lay.val < sHi q₁ q₂) (m : Fin 2),
                modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                  (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                  (ht_in q₁ q₂ lay.val (le_of_lt hlo) hhi).1 (ht_in q₁ q₂ lay.val (le_of_lt hlo) hhi).2
                  (if m = 0 then 1 else 2) b₁ b₂ ∧
                rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                    (q₁.val * numLayers d N + lay.val - 2 * d * r_h) (ht_in q₁ q₂ lay.val (le_of_lt hlo) hhi).1)
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                    (q₂.val * numLayers d N + lay.val - 2 * d * r_h) (ht_in q₁ q₂ lay.val (le_of_lt hlo) hhi).2) ≤ 1 := by
          intro ωL b₁ b₂ ⟨t₁, t₂, heq⟩
          obtain ⟨hlay, hrho⟩ := edgeSwOf_eq_imp hL hd heq
          let S := numLayers d N
          let Sh := 2 * d * r_h
          have hS_pos : 0 < S := numLayers_pos hd hN
          have hmod_eq : (Sh + t₁.val) % S = (Sh + t₂.val) % S := by
            have := congrArg Fin.val hlay; simpa only [midLayer, S, Sh] using this
          let lay0 := (Sh + t₁.val) % S
          let q₁v := (Sh + t₁.val) / S
          let q₂v := (Sh + t₂.val) / S
          have hdiv1 : S * q₁v + lay0 = Sh + t₁.val := Nat.div_add_mod (Sh + t₁.val) S
          have hdiv2 : S * q₂v + lay0 = Sh + t₂.val := by
            dsimp only [lay0]; rw [hmod_eq]; exact Nat.div_add_mod (Sh + t₂.val) S
          have hq1_lt : q₁v < j a₁ := by
            apply (Nat.div_lt_iff_lt_mul hS_pos).mpr
            have : t₁.val < j a₁ * S - 2 * Sh := t₁.isLt
            omega
          have hq2_lt : q₂v < j a₂ := by
            apply (Nat.div_lt_iff_lt_mul hS_pos).mpr
            have : t₂.val < j a₂ * S - 2 * Sh := t₂.isLt
            omega
          let q₁ : Fin (j a₁) := ⟨q₁v, hq1_lt⟩
          let q₂ : Fin (j a₂) := ⟨q₂v, hq2_lt⟩
          have hlay0_lo : sLo q₁ q₂ ≤ lay0 := by
            dsimp only [sLo, q₁, q₂]; split_ifs with h0
            · rcases h0 with h1 | h2
              · rw [h1, mul_zero, zero_add] at hdiv1; omega
              · rw [h2, mul_zero, zero_add] at hdiv2; omega
            · exact Nat.zero_le _
          have hlay0_hi : lay0 < sHi q₁ q₂ := by
            dsimp only [sHi, q₁, q₂]; split_ifs with hlast
            · rcases hlast with h1 | h2
              · have ht1_lt : t₁.val < j a₁ * S - 2 * Sh := t₁.isLt
                have hmul : S * q₁v + S = j a₁ * S := by rw [← h1]; ring
                omega
              · have ht2_lt : t₂.val < j a₂ * S - 2 * Sh := t₂.isLt
                have hmul : S * q₂v + S = j a₂ * S := by rw [← h2]; ring
                omega
            · exact Nat.mod_lt _ hS_pos
          have ht1_eq : q₁v * S + lay0 - Sh = t₁.val := by
            have : q₁v * S = S * q₁v := mul_comm _ _; omega
          have ht2_eq : q₂v * S + lay0 - Sh = t₂.val := by
            have : q₂v * S = S * q₂v := mul_comm _ _; omega
          -- Take minimum `off` with `sLo + off < sHi` and `rhoT ≤ 1`:
          have hex : ∃ off : ℕ, ∃ hoff : sLo q₁ q₂ + off < sHi q₁ q₂,
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                  (q₁.val * numLayers d N + (sLo q₁ q₂ + off) - 2 * d * r_h)
                  (ht_in q₁ q₂ _ (Nat.le_add_right _ _) hoff).1)
                (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                  (q₂.val * numLayers d N + (sLo q₁ q₂ + off) - 2 * d * r_h)
                  (ht_in q₁ q₂ _ (Nat.le_add_right _ _) hoff).2) ≤ 1 := by
            have hoff : sLo q₁ q₂ + (lay0 - sLo q₁ q₂) < sHi q₁ q₂ := by omega
            refine ⟨lay0 - sLo q₁ q₂, hoff, ?_⟩
            have hw1 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                (q₁.val * numLayers d N + (sLo q₁ q₂ + (lay0 - sLo q₁ q₂)) - 2 * d * r_h) (ht_in q₁ q₂ _ (Nat.le_add_right _ _) hoff).1 =
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁.val (le_of_lt t₁.isLt) := by
              have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ midLen d N r_h (j a₁)) (h2 : m₂ ≤ midLen d N r_h (j a₁)),
                  m₁ = m₂ → midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ m₁ h1 =
                    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ m₂ h2 := by
                rintro _ _ _ _ rfl; rfl
              exact haux _ _ _ _ (by dsimp only [q₁]; rw [Nat.add_sub_of_le hlay0_lo]; exact ht1_eq)
            have hw2 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                (q₂.val * numLayers d N + (sLo q₁ q₂ + (lay0 - sLo q₁ q₂)) - 2 * d * r_h) (ht_in q₁ q₂ _ (Nat.le_add_right _ _) hoff).2 =
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂.val (le_of_lt t₂.isLt) := by
              have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ midLen d N r_h (j a₂)) (h2 : m₂ ≤ midLen d N r_h (j a₂)),
                  m₁ = m₂ → midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ m₁ h1 =
                    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ m₂ h2 := by
                rintro _ _ _ _ rfl; rfl
              exact haux _ _ _ _ (by dsimp only [q₂]; rw [Nat.add_sub_of_le hlay0_lo]; exact ht2_eq)
            rw [hw1, hw2]; exact hrho
          have hspec := Nat.find_spec hex
          generalize hoff0_def : Nat.find hex = off0 at hspec
          obtain ⟨hoff0_lt, hoff0_rho⟩ := hspec
          refine ⟨q₁, q₂, ?_⟩
          cases off0 with
          | zero =>
            left; simpa only [Nat.add_zero] using hoff0_rho
          | succ off' =>
            right
            let lay1 := sLo q₁ q₂ + (off' + 1)
            have hlay1_ltS : lay1 < numLayers d N := by
              have : sHi q₁ q₂ ≤ numLayers d N := by dsimp only [sHi]; split_ifs <;> omega
              omega
            have hlo1 : sLo q₁ q₂ < lay1 := by omega
            have hhi1 : lay1 < sHi q₁ q₂ := hoff0_lt
            have ht1_ge1 : 1 ≤ q₁.val * numLayers d N + lay1 - 2 * d * r_h := by
              have : 2 * d * r_h ≤ q₁.val * numLayers d N + sLo q₁ q₂ := by
                dsimp only [sLo]; split_ifs with h0
                · omega
                · have hq1_pos : 1 ≤ q₁.val := by omega
                  have : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; nlinarith
                  exact this.trans (Nat.le_mul_of_pos_left _ hq1_pos)
              omega
            have ht2_ge1 : 1 ≤ q₂.val * numLayers d N + lay1 - 2 * d * r_h := by
              have : 2 * d * r_h ≤ q₂.val * numLayers d N + sLo q₁ q₂ := by
                dsimp only [sLo]; split_ifs with h0
                · omega
                · have hq2_pos : 1 ≤ q₂.val := by omega
                  have : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; nlinarith
                  exact this.trans (Nat.le_mul_of_pos_left _ hq2_pos)
              omega
            have ht1_step : q₁.val * numLayers d N + lay1 - 2 * d * r_h =
                (q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) + 1 := by
              have : 2 * d * r_h ≤ q₁.val * numLayers d N + (sLo q₁ q₂ + off') := by
                dsimp only [sLo]; split_ifs with h0
                · omega
                · have hq1_pos : 1 ≤ q₁.val := by omega
                  have : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; nlinarith
                  exact this.trans ((Nat.le_mul_of_pos_left _ hq1_pos).trans (Nat.le_add_right _ _))
              dsimp only [lay1]; omega
            have ht2_step : q₂.val * numLayers d N + lay1 - 2 * d * r_h =
                (q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) + 1 := by
              have : 2 * d * r_h ≤ q₂.val * numLayers d N + (sLo q₁ q₂ + off') := by
                dsimp only [sLo]; split_ifs with h0
                · omega
                · have hq2_pos : 1 ≤ q₂.val := by omega
                  have : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; nlinarith
                  exact this.trans ((Nat.le_mul_of_pos_left _ hq2_pos).trans (Nat.le_add_right _ _))
              dsimp only [lay1]; omega
            have hnot_prev : ¬ (rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                (q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h)
                (ht_in q₁ q₂ _ (Nat.le_add_right _ _) (by omega)).1)
              (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                (q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h)
                (ht_in q₁ q₂ _ (Nat.le_add_right _ _) (by omega)).2) ≤ 1) := by
              intro hprev
              have hle : Nat.find hex ≤ off' := Nat.find_min' hex ⟨by omega, hprev⟩
              rw [hoff0_def] at hle; omega
            have hrho1 : rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                (q₁.val * numLayers d N + lay1 - 2 * d * r_h) (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).1)
              (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                (q₂.val * numLayers d N + lay1 - 2 * d * r_h) (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).2) ≤ 1 :=
              hoff0_rho
            by_cases hb1 : b₁ ⟨q₁.val * numLayers d N + lay1 - 2 * d * r_h - 1, by
                have := (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).1; omega⟩ = true
            · refine ⟨⟨lay1, hlay1_ltS⟩, hlo1, hhi1, 0, ?_, hrho1⟩
              simp only [ite_true, modeBitPred]
              have h10 : (1 : Fin 3) ≠ 0 := by decide
              simp only [h10, ite_false]
              exact ⟨ht1_ge1, hb1⟩
            · have hb2 : b₂ ⟨q₂.val * numLayers d N + lay1 - 2 * d * r_h - 1, by
                  have := (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).2; omega⟩ = true := by
                by_contra hbf
                have h1f : b₁ ⟨q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h, by
                    have := (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).1; omega⟩ = false := by
                  have := Bool.eq_false_iff.mpr hb1
                  convert this using 2; apply Fin.ext; dsimp only; omega
                have h2f : b₂ ⟨q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h, by
                    have := (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).2; omega⟩ = false := by
                  have := Bool.eq_false_iff.mpr hbf
                  convert this using 2; apply Fin.ext; dsimp only; omega
                have hprev_le := ht_in q₁ q₂ (sLo q₁ q₂ + off') (Nat.le_add_right _ _) (by omega)
                have hw1 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                    (q₁.val * numLayers d N + lay1 - 2 * d * r_h) (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).1 =
                    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                      (q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) hprev_le.1 := by
                  have haux : ∀ (m : ℕ) (hm : m ≤ midLen d N r_h (j a₁)),
                      m = (q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) + 1 →
                      midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ m hm =
                        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                          (q₁.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) hprev_le.1 := by
                    rintro _ _ rfl; simp [midWalk, h1f]
                  exact haux _ _ ht1_step
                have hw2 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                    (q₂.val * numLayers d N + lay1 - 2 * d * r_h) (ht_in q₁ q₂ lay1 (le_of_lt hlo1) hhi1).2 =
                    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                      (q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) hprev_le.2 := by
                  have haux : ∀ (m : ℕ) (hm : m ≤ midLen d N r_h (j a₂)),
                      m = (q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) + 1 →
                      midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ m hm =
                        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                          (q₂.val * numLayers d N + (sLo q₁ q₂ + off') - 2 * d * r_h) hprev_le.2 := by
                    rintro _ _ rfl; simp [midWalk, h2f]
                  exact haux _ _ ht2_step
                apply hnot_prev; rw [← hw1, ← hw2]; exact hrho1
              refine ⟨⟨lay1, hlay1_ltS⟩, hlo1, hhi1, 1, ?_, hrho1⟩
              have h10' : (1 : Fin 2) ≠ 0 := by decide
              simp only [h10', ite_false, modeBitPred]
              have h20 : (2 : Fin 3) ≠ 0 := by decide
              have h21 : (2 : Fin 3) ≠ 1 := by decide
              simp only [h20, h21, ite_false]
              exact ⟨ht2_ge1, hb2⟩
        -- Sum the union bound over `(q₁, q₂)` and `lay ∈ Fin (numLayers d N)`:
        let M0 : Fin (j a₁) → Fin (j a₂) → ℝ := fun q₁ q₂ =>
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                   midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                   modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                     (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                     (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                   rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                       (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                     (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                       (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                  singleMidMass β N b₁ * singleMidMass β N b₂ else 0
        let M1 : Fin (j a₁) → Fin (j a₂) → Fin (numLayers d N) → Fin 2 → ℝ := fun q₁ q₂ lay m =>
          if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
            ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
              edgeMass β ωL * edgeMass β ωR *
                ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                  if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                       (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                       (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                       (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                       (if m = 0 then 1 else 2) b₁ b₂ ∧
                     rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                         (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                       (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                         (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0
          else 0
        have hle_M : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
              edgeMass β ωL * edgeMass β ωR *
                ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                  if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     (∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                       midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁ =
                         midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂) then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
            ∑ q₁ : Fin (j a₁), ∑ q₂ : Fin (j a₂),
              (M0 q₁ q₂ + ∑ lay : Fin (numLayers d N), ∑ m : Fin 2, M1 q₁ q₂ lay m) := by
          -- Rewrite RHS by pulling `∑ ωL, ∑ ωR, edgeMass * edgeMass * ∑ b₁, ∑ b₂` outside:
          have hRHS_eq : (∑ q₁ : Fin (j a₁), ∑ q₂ : Fin (j a₂),
                (M0 q₁ q₂ + ∑ lay : Fin (numLayers d N), ∑ m : Fin 2, M1 q₁ q₂ lay m)) =
              ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
                edgeMass β ωL * edgeMass β ωR *
                  ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                    ∑ q₁ : Fin (j a₁), ∑ q₂ : Fin (j a₂),
                      ((if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                           modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                             (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                             (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                               (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                             (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                               (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) +
                       ∑ lay : Fin (numLayers d N), ∑ m : Fin 2,
                        if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                             modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                               (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                               (if m = 0 then 1 else 2) b₁ b₂ ∧
                             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                                 (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                               (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                                 (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                            singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                        else 0) := by
            have hM1_rew : ∀ q₁ q₂ lay m, M1 q₁ q₂ lay m =
                ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
                  edgeMass β ωL * edgeMass β ωR *
                    ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                      if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                           modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                             (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                             (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                             (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                             (if m = 0 then 1 else 2) b₁ b₂ ∧
                           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                               (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                             (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                               (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                          singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                      else 0 := by
              intro q₁ q₂ lay m; dsimp only [M1]
              by_cases hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ <;> simp [hok]
            simp_rw [hM1_rew, M0]
            have hinner_add : ∀ (q₁ : Fin (j a₁)) (q₂ : Fin (j a₂)),
                (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
                  edgeMass β ωL * edgeMass β ωR *
                    ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                         midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                         modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                           (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                           (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                         rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                             (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                           (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                             (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                        singleMidMass β N b₁ * singleMidMass β N b₂ else 0) +
                (∑ lay : Fin (numLayers d N), ∑ m : Fin 2,
                  ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
                    edgeMass β ωL * edgeMass β ωR *
                      ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                        if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                             modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                               (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                               (if m = 0 then 1 else 2) b₁ b₂ ∧
                             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                                 (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                               (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                                 (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                            singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                        else 0) =
                ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
                  edgeMass β ωL * edgeMass β ωR *
                    ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                      ((if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                           modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                             (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                             (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                               (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                             (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                               (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) +
                       ∑ lay : Fin (numLayers d N), ∑ m : Fin 2,
                        if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                             modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                               (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                               (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                               (if m = 0 then 1 else 2) b₁ b₂ ∧
                             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                                 (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                               (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                                 (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                                 (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                            singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                        else 0) := by
              intro q₁ q₂
              simp_rw [sum_swap_outer (ι := Fin 2) β, sum_swap_outer (ι := Fin (numLayers d N)) β]
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ωL _
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ωR _
              rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
              apply Finset.sum_congr rfl; intro b₁ _; rw [← Finset.sum_add_distrib]
            simp_rw [hinner_add, sum_swap_outer (ι := Fin (j a₂)) β, sum_swap_outer (ι := Fin (j a₁)) β]
          rw [hRHS_eq]
          apply Finset.sum_le_sum; intro ωL _; apply Finset.sum_le_sum; intro ωR _
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
          apply Finset.sum_le_sum; intro b₁ _; apply Finset.sum_le_sum; intro b₂ _
          have hnn := mul_nonneg (singleMidMass_nonneg hβpos hN b₁) (singleMidMass_nonneg hβpos hN b₂)
          have hterm_nn : ∀ (q₁ : Fin (j a₁)) (q₂ : Fin (j a₂)), 0 ≤
              (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                   midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                   modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                     (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                     (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                   rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                       (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                     (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                       (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                  singleMidMass β N b₁ * singleMidMass β N b₂ else 0) +
               ∑ lay : Fin (numLayers d N), ∑ m : Fin 2,
                if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                  if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                       (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                       (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                       (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                       (if m = 0 then 1 else 2) b₁ b₂ ∧
                     rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                         (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                       (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                         (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                else 0 := fun q₁ q₂ => add_nonneg (by split_ifs; exact hnn; exact le_rfl)
              (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                split_ifs <;> first | exact hnn | exact le_rfl)))
          split_ifs with h1
          · obtain ⟨hm1, hm2, hcol⟩ := h1
            obtain ⟨q₁, q₂, hcase⟩ := hdecomp ωL b₁ b₂ hcol
            have hq_le : singleMidMass β N b₁ * singleMidMass β N b₂ ≤
                (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                     rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                         (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                       (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                         (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0) +
                 ∑ lay : Fin (numLayers d N), ∑ m : Fin 2,
                  if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                       midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                       modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                         (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                         (if m = 0 then 1 else 2) b₁ b₂ ∧
                       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                           (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                         (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                           (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                      singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                  else 0 := by
              rcases hcase with h0 | ⟨lay, hlo, hhi, m, hmb, hrho⟩
              · have h0_eq : (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                     rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                         (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                       (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                         (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
                    singleMidMass β N b₁ * singleMidMass β N b₂ := by
                  simp [hm1, hm2, modeBitPred, h0]
                rw [h0_eq]
                exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                  split_ifs <;> first | exact hnn | exact le_rfl)))
              · have hm_le := Finset.single_le_sum (f := fun m' : Fin 2 =>
                  if hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂ then
                    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                       midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                       modeBitPred (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                         (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1
                         (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2
                         (if m' = 0 then 1 else 2) b₁ b₂ ∧
                       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                           (q₁.val * numLayers d N + lay.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).1)
                         (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                           (q₂.val * numLayers d N + lay.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                      singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                  else 0)
                  (fun _ _ => by split_ifs <;> first | exact hnn | exact le_rfl) (Finset.mem_univ m)
                have hlay_le := Finset.single_le_sum (f := fun lay' : Fin (numLayers d N) => ∑ m' : Fin 2,
                  if hok : sLo q₁ q₂ < lay'.val ∧ lay'.val < sHi q₁ q₂ then
                    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                       midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                       modeBitPred (q₁.val * numLayers d N + lay'.val - 2 * d * r_h)
                         (q₂.val * numLayers d N + lay'.val - 2 * d * r_h)
                         (ht_in q₁ q₂ lay'.val (le_of_lt hok.1) hok.2).1
                         (ht_in q₁ q₂ lay'.val (le_of_lt hok.1) hok.2).2
                         (if m' = 0 then 1 else 2) b₁ b₂ ∧
                       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                           (q₁.val * numLayers d N + lay'.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay'.val (le_of_lt hok.1) hok.2).1)
                         (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                           (q₂.val * numLayers d N + lay'.val - 2 * d * r_h)
                           (ht_in q₁ q₂ lay'.val (le_of_lt hok.1) hok.2).2) ≤ 1 then
                      singleMidMass β N b₁ * singleMidMass β N b₂ else 0
                  else 0)
                  (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> first | exact hnn | exact le_rfl))
                  (Finset.mem_univ lay)
                conv_lhs at hm_le =>
                  simp only [hlo, hhi, and_self, dite_true, hm1, hm2, hmb, hrho, ite_true]
                have h0_nn : 0 ≤ if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     modeBitPred (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h)
                       (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1 (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2 0 b₁ b₂ ∧
                     rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                         (q₁.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).1)
                       (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                         (q₂.val * numLayers d N + sLo q₁ q₂ - 2 * d * r_h) (ht_in q₁ q₂ _ le_rfl (hsLo_lt q₁ q₂)).2) ≤ 1 then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0 := by split_ifs; exact hnn; exact le_rfl
                exact (hm_le.trans hlay_le).trans (le_add_of_nonneg_left h0_nn)
            have hq2 := Finset.single_le_sum (fun q₂' _ => hterm_nn q₁ q₂') (Finset.mem_univ q₂)
            have hq1 := Finset.single_le_sum (fun q₁' _ =>
              Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (j a₂)))) (fun q₂' _ => hterm_nn q₁' q₂'))
              (Finset.mem_univ q₁)
            exact hq_le.trans (hq2.trans hq1)
          · exact Finset.sum_nonneg (fun q₁ _ => Finset.sum_nonneg (fun q₂ _ => hterm_nn q₁ q₂))
        -- Bound `M0` and `M1` using `pair_layer_all_cases`:
        have hM0_bd : ∀ q₁ q₂, M0 q₁ q₂ ≤
            C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
          intro q₁ q₂
          have hres := pair_layer_all_cases hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh hh4
            hja1.1 hja1.2 hja2.1 hja2.2 q₁.isLt q₂.isLt le_rfl (hsLo_lt q₁ q₂) 0 a₁.1 a₂.1 (φ₀ a₁.1) (φ₀ a₂.1)
            (fun v => (h2p_all hne_val v).1) (fun v => (h2p_all hne_φ v).2)
          refine hres.trans_eq ?_
          change modeWeight β N 0 * C_0 * ((j a₁ : ℝ) * β) ^ (-s) *
            ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) = _
          rw [show modeWeight β N 0 = 1 from by simp [modeWeight], one_mul]
        have hM1_bd : ∀ q₁ q₂ lay m, M1 q₁ q₂ lay m ≤
            pEdge β N * C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
          intro q₁ q₂ lay m
          dsimp only [M1]
          by_cases hok : sLo q₁ q₂ < lay.val ∧ lay.val < sHi q₁ q₂
          · rw [dite_eq_left hok]
            have hres := pair_layer_all_cases hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh hh4
              hja1.1 hja1.2 hja2.1 hja2.2 q₁.isLt q₂.isLt (le_of_lt hok.1) hok.2
              (if m = 0 then 1 else 2) a₁.1 a₂.1 (φ₀ a₁.1) (φ₀ a₂.1)
              (fun v => (h2p_all hne_val v).1) (fun v => (h2p_all hne_φ v).2)
            refine hres.trans_eq ?_
            change modeWeight β N (if m = 0 then 1 else 2) * C_0 * ((j a₁ : ℝ) * β) ^ (-s) *
              ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) = _
            have hmw : modeWeight β N (if m = 0 then 1 else 2) = pEdge β N := by
              fin_cases m <;> simp [modeWeight]
            rw [hmw]
          · rw [dite_eq_right hok]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le hC0_nn)
              (by positivity)) (by positivity)) (by positivity)
        have hper_q : ∀ q₁ q₂,
            M0 q₁ q₂ + ∑ lay : Fin (numLayers d N), ∑ m : Fin 2, M1 q₁ q₂ lay m ≤
            (5 * (d : ℝ) * β) * C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
          intro q₁ q₂
          have hsum1 : (∑ lay : Fin (numLayers d N), ∑ m : Fin 2, M1 q₁ q₂ lay m) ≤
              (4 * (d : ℝ) * β) * C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
            refine (Finset.sum_le_sum (fun lay _ => Finset.sum_le_sum (fun m _ => hM1_bd q₁ q₂ lay m))).trans ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            have hSp : ((numLayers d N : ℕ) : ℝ) * (2 * pEdge β N) ≤ 4 * (d : ℝ) * β := by
              unfold numLayers
              have hp : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
              have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2))
                (Nat.cast_nonneg (2 * d * N))
              refine h1.trans_eq ?_
              have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hNne] <;> ring
            have hmul := mul_le_mul_of_nonneg_right hSp
              (show 0 ≤ C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) by positivity)
            linarith only [hmul]
          have hcomb := add_le_add (hM0_bd q₁ q₂) hsum1
          have h1le : (1 : ℝ) ≤ (d : ℝ) * β := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
            nlinarith only [hd1, hβ16]
          have hcoeff : 1 + 4 * (d : ℝ) * β ≤ 5 * (d : ℝ) * β := by linarith only [h1le]
          have hmul := mul_le_mul_of_nonneg_right hcoeff
            (show 0 ≤ C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) by positivity)
          linarith only [hcomb, hmul]
        refine hle_M.trans ((Finset.sum_le_sum (fun q₁ _ => Finset.sum_le_sum (fun q₂ _ => hper_q q₁ q₂))).trans ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hj1R : (j a₁ : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hja1.2
        have hj2R : (j a₂ : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hja2.2
        have hjj : (j a₁ : ℝ) * (j a₂ : ℝ) ≤ (N_ent : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hj1R hj2R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right hjj
          (show 0 ≤ (5 * (d : ℝ) * β) * C_0 * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) * h ^ (-s) by positivity)
        linarith only [hmul]
      dsimp only at hpeel
      have hpeel_clean : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
                (∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
                    midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂) then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
          (C_tr ^ m * ∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s)) *
            ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
              edgeMass β ωL * edgeMass β ωR *
                ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
                  if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
                     midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧
                     (∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
                       midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ t₁ =
                         midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ t₂) then
                    singleMidMass β N b₁ * singleMidMass β N b₂ else 0 := by
        refine le_trans (le_of_eq ?_) (hpeel.trans (le_of_eq ?_))
        · exact Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
            Finset.sum_congr rfl fun B _ => ite_dec_irrel
        · refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
            congrArg (fun t : ℝ => edgeMass β ωL * edgeMass β ωR * t) (Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ite_dec_irrel))
      refine hpeel_clean.trans ?_
      have hprod_nn : 0 ≤ C_tr ^ m * ∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
      refine (mul_le_mul_of_nonneg_left h2track hprod_nn).trans_eq ?_
      have hprod_12 : ((j a₁ : ℝ) * β) ^ (-s) * (((j a₂ : ℝ) * β) ^ (-s) *
            ∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s)) =
          ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) := by
        rw [Finset.mul_prod_erase (Finset.univ.erase a₁) (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s))
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩),
            Finset.mul_prod_erase Finset.univ (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s)) (Finset.mem_univ a₁)]
      calc C_tr ^ m * (∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s)) *
            ((5 * (d : ℝ) * C_0) * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) *
              ((N_ent : ℝ) ^ 2 * β * h ^ (-s)))
          = (5 * (d : ℝ) * C_tr ^ m * C_0) *
            (((j a₁ : ℝ) * β) ^ (-s) * (((j a₂ : ℝ) * β) ^ (-s) *
              ∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s))) *
            ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) := by ring
        _ = (5 * (d : ℝ) * C_tr ^ m * C_0) *
            (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) := by rw [hprod_12]
    · rw [ite_eq_right hne]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)))
        (by positivity)
  refine hunion_pair.trans ((Finset.sum_le_sum (fun a₁ _ => Finset.sum_le_sum (fun a₂ _ => hper_pair a₁ a₂))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  have hAm2 : (A₀.card : ℝ) * (A₀.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul hAmR hAmR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hAm2
    (show 0 ≤ (5 * (d : ℝ) * C_tr ^ m * C_0) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) ^ 2 * β * h ^ (-s)) from
      mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)))
        (by positivity))
  dsimp only [C_0] at hmul
  linarith only [hmul]

/-! ## Section 4: Master Theorem `ref_bad_contact_bound` -/

set_option maxHeartbeats 600000 in
/-- Master upper bound on the reference bad-contact probability `∑_{j ∈ lapTuples} P(MatchEnd ∧ ¬ GoodSysAt)`. -/
theorem ref_bad_contact_bound {d m : ℕ} (hd3 : 3 ≤ d) (hd : 0 < d) (hm1 : 1 ≤ m) :
    ∃ (C_ref A₀_2p : ℝ), 0 < C_ref ∧ 1 ≤ A₀_2p ∧
      ∀ {β : ℝ}, 16 ≤ β →
      ∀ {L N N_ent r_h : ℕ} [NeZero L]
        (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
        (hNent1 : 1 ≤ N_ent) (hr1 : 1 ≤ r_h) (hr2 : 2 ≤ r_h) (hrN : r_h ≤ N) (h2rh : 2 * r_h ≤ N) (h4rh : 4 * r_h ≤ N)
        (hL_2p : 4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) < L)
        (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
        (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
          ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2))),
        let s : ℝ := (d : ℝ) / 2
        let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
        let κ : ℝ := δ * min 1 (s - 1) / 8
        let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
        β ^ (1 - δ) / 2 ≤ h → h ≤ 2 * β ^ (1 - δ) →
        (N_ent : ℝ) ≤ β ^ (δ / 4) →
        ∀ {T₀ A₀ : Finset (Tor d L)} {φ₀ : Tor d L → Tor d L},
          T₀.card ≤ m → A₀ ⊆ T₀ → Set.InjOn φ₀ (A₀ : Set (Tor d L)) →
          (∑ j ∈ lapTuples A₀ N_ent,
            ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
              ∑ B : MidBits d L N r_h A₀ j,
                if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
                   ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
                  edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
          C_ref * β ^ (-((A₀.card : ℝ) * s) - κ) := by
  obtain ⟨C_2p, A₀_2p, hC2p_pos, hA₀_ge, h2p_thm⟩ := two_particle_diff_prob_le hd3
  let s : ℝ := (d : ℝ) / 2
  let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
  let κ : ℝ := δ * min 1 (s - 1) / 8
  let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
  let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
  let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
  let C_early : ℝ := (m : ℝ) ^ 2 * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z
  let C_Q : ℝ := (m : ℝ) ^ 2 * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z
  let C_self : ℝ := (m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ m * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z
  let C_pair : ℝ := (m : ℝ) ^ 2 * 5 * (d : ℝ) * C_tr ^ m * ((3 : ℝ) ^ d * C_s ^ 3 + (12 : ℝ) ^ d * C_2p * C_s ^ 2)
  let C_ref : ℝ := (C_early + 4 * C_Q + C_self + (2 : ℝ) ^ s * C_pair) * Z ^ m
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hCref_pos : 0 < C_ref := by
    dsimp only [C_ref, C_early, C_Q, C_self, C_pair, C_tr, C_s]; positivity
  refine ⟨C_ref, A₀_2p, hCref_pos, hA₀_ge, ?_⟩
  intro β hβ16 L N N_ent r_h _ hL hL4 hN hNent1 hr1 hr2 hrN h2rh h4rh hL_2p hN_big hL_tail herr
    s' δ' κ' h hh_lo hh_hi hNent_le T₀ A₀ φ₀ hTm hAT hφ_inj
  change β ^ (1 - δ) / 2 ≤ h at hh_lo
  change h ≤ 2 * β ^ (1 - δ) at hh_hi
  change (N_ent : ℝ) ≤ β ^ (δ / 4) at hNent_le
  change (∑ j ∈ lapTuples A₀ N_ent, _) ≤ C_ref * β ^ (-((A₀.card : ℝ) * s) - κ)
  have hβpos : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hAm : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  have h2βN : 2 * (β / (N : ℝ)) ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [mul_div_assoc', div_le_one hNpos]; nlinarith
  -- Exponent inequalities:
  have hδ_le_16 : δ ≤ 1 / 16 := by
    dsimp only [δ]
    rw [div_le_iff₀ (by positivity)]
    have : (s - 1) * 16 ≤ 4 * s * ((m : ℝ) + 3) := by nlinarith
    linarith
  have hδ_s_half : δ * (s + 1 / 2) ≤ (s - 1) / 8 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs1_pos.le
    nlinarith only [hs_ge, hmR]
  have hκ_le : κ ≤ (s - 1) / 8 := by
    dsimp only [κ]
    have hmin : min 1 (s - 1) ≤ 1 := min_le_left _ _
    have hδ_le : δ ≤ s - 1 := by linarith only [hδ_le_16, hs_ge]
    linarith only [mul_le_mul_of_nonneg_left hmin hδ_pos.le, hδ_le]
  have hhh4 : 4 ≤ h := by
    have h15 : (15 : ℝ) / 16 ≤ 1 - δ := by linarith
    have h16_pow : (8 : ℝ) ≤ (16 : ℝ) ^ ((15 : ℝ) / 16) := by
      have h8 : (8 : ℝ) ^ (16 : ℕ) ≤ (16 : ℝ) ^ (15 : ℕ) := by norm_num
      have h8r : ((8 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) ≤ ((16 : ℝ) ^ (15 : ℕ)) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) h8 (by positivity)
      rw [← Real.rpow_natCast (8 : ℝ) 16, ← Real.rpow_natCast (16 : ℝ) 15,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h8r
      have h1 : (16 : ℝ) * (1 / 16) = 1 := by norm_num
      have h2 : (15 : ℝ) * (1 / 16) = 15 / 16 := by norm_num
      push_cast at h8r
      rw [h1, Real.rpow_one, h2] at h8r; exact h8r
    have hβ_pow : (8 : ℝ) ≤ β ^ (1 - δ) :=
      h16_pow.trans ((Real.rpow_le_rpow (by norm_num) hβ16 (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hβ1 h15))
    linarith
  have h2p_all : ∀ {x₁ x₂ : Tor d L} (_hne : x₁ ≠ x₂) (v : Tor d L),
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωL => uEnd hL hd hN r_h ωL x₁ - uEnd hL hd hN r_h ωL x₂ = v) ≤
        C_2p * h ^ (-s) ∧
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωR => vEnd hL hd hN r_h hr1 hrN ωR x₁ -
                   vEnd hL hd hN r_h hr1 hrN ωR x₂ = v) ≤
        C_2p * h ^ (-s) := by
    intro x₁ x₂ hne v
    constructor
    · have hres := h2p_thm hβ1 hL hN hL_2p hN_big (sLStart hd hN) (by simp [sLStart])
        r_h hr2 (by omega) (by dsimp only [h] at hhh4; linarith) true hne v
      dsimp only [ite_true] at hres
      exact (Finset.sum_congr rfl fun ωL _ => ite_congr_iff (by rfl)).trans_le hres
    · have hsR_mod : (sRStart hd hN r_h hr1 hrN).val % (2 * d) = 0 := by
        dsimp only [sRStart]; exact Nat.mul_mod_right _ _
      have hres := h2p_thm hβ1 hL hN hL_2p hN_big (sRStart hd hN r_h hr1 hrN) hsR_mod
        r_h hr2 (by omega) (by dsimp only [h] at hhh4; linarith) false hne v
      dsimp only [Bool.false_eq_true, ite_false] at hres
      exact (Finset.sum_congr rfl fun ωR _ => ite_congr_iff (by rfl)).trans_le hres
  -- Bound all 5 scalar error factors by `β ^ (-κ)`:
  have herr_1 : β ^ (-s) ≤ β ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hκ_le, hs_ge])
  have herr_2 : h * β ^ (-s) ≤ 2 * β ^ (-κ) := by
    have h1 := mul_le_mul_of_nonneg_right hh_hi (Real.rpow_nonneg hβpos.le (-s))
    refine h1.trans ?_
    rw [mul_assoc, ← Real.rpow_add hβpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hδ_pos, hκ_le, hs_ge])) (by norm_num)
  have herr_3 : (N_ent : ℝ) * β ^ (1 - s) ≤ β ^ (-κ) := by
    have h1 := mul_le_mul_of_nonneg_right hNent_le (Real.rpow_nonneg hβpos.le (1 - s))
    refine h1.trans ?_
    rw [← Real.rpow_add hβpos]
    exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hδ_le_16, hκ_le, hs_ge])
  have herr_4 : (N_ent : ℝ) ^ 2 * β * h ^ (-s) ≤ (2 : ℝ) ^ s * β ^ (-κ) := by
    have hN2 : (N_ent : ℝ) ^ 2 ≤ β ^ (δ / 2) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg N_ent) hNent_le 2
      rw [← Real.rpow_natCast (β ^ (δ / 4)) 2, ← Real.rpow_mul hβpos.le] at h1
      simpa only [show δ / 4 * (2 : ℕ) = δ / 2 by push_cast; ring] using h1
    have hh_neg : h ^ (-s) ≤ (2 : ℝ) ^ s * β ^ (-(1 - δ) * s) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hh_lo (show -s ≤ 0 by linarith only [hs_ge])
      refine h1.trans_eq ?_
      rw [Real.div_rpow (Real.rpow_nonneg hβpos.le _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          ← Real.rpow_mul hβpos.le, mul_comm]
      congr 2; ring
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hN2 hβpos.le) hh_neg
      (Real.rpow_nonneg (by linarith only [hhh4]) _) (by positivity)
    refine hmul.trans ?_
    have hrew : β ^ (δ / 2) * β * ((2 : ℝ) ^ s * β ^ (-(1 - δ) * s)) =
        (2 : ℝ) ^ s * (β ^ (δ / 2) * β ^ (1 : ℝ) * β ^ (-(1 - δ) * s)) := by
      rw [Real.rpow_one]; ring
    rw [hrew, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by
      have hcomb : δ / 2 + 1 + -(1 - δ) * s = 1 - s + δ * (s + 1 / 2) := by ring
      linarith only [hcomb, hδ_s_half, hκ_le, hs_ge])) (by positivity)
  -- Per-`j` union bound across all 5 failure modes of `¬ GoodSysAt`:
  have hper_j : ∀ j ∈ lapTuples A₀ N_ent,
      (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
           ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      (C_early + 4 * C_Q + C_self + (2 : ℝ) ^ s * C_pair) * β ^ (-κ) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) := by
    intro j hj
    let PE : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop := fun ωL _ B =>
      ¬ (∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a))
    let PQL : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop := fun ωL _ B =>
      ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉ Q_L_all hL hd hN r_h A₀ ωL)
    let PQR : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop := fun ωL ωR B =>
      ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR)
    let PS : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop := fun ωL _ B =>
      ∃ (a : ↥A₀) (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
          midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂
    let PP : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop := fun ωL _ B =>
      ∃ (a₁ a₂ : ↥A₀), a₁ ≠ a₂ ∧
        ∃ (t₁ : Fin (midLen d N r_h (j a₁))) (t₂ : Fin (midLen d N r_h (j a₂))),
          midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁ =
            midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂
    have hcover : ∀ ωL ωR B,
        MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
          ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B →
        PE ωL ωR B ∨ PQL ωL ωR B ∨ PQR ωL ωR B ∨ PS ωL ωR B ∨ PP ωL ωR B := by
      intro ωL ωR B ⟨hm, hng⟩
      by_contra hnone
      simp only [not_or] at hnone
      obtain ⟨hE, hQL, hQR, hS, hP⟩ := hnone
      apply hng
      refine ⟨hm, not_not.mp hE, not_not.mp hQL, not_not.mp hQR, ?_⟩
      intro p₁ p₂ heq
      by_cases ha : p₁.1 = p₂.1
      · rcases p₁ with ⟨a₁, t₁⟩; rcases p₂ with ⟨a₂, t₂⟩; dsimp only at ha; subst ha
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact False.elim (hS ⟨a₁, t₁, t₂, hlt, heq⟩)
        · rfl
        · exact False.elim (hS ⟨a₁, t₂, t₁, hgt, heq.symm⟩)
      · exact False.elim (hP ⟨p₁.1, p₂.1, ha, p₁.2, p₂.2, heq⟩)
    have hsplit5 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
             ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PE ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) +
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PQL ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) +
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PQR ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) +
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PS ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) +
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PP ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro ωL _; apply Finset.sum_le_sum; intro ωR _; apply Finset.sum_le_sum; intro B _
      have hnn := mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))
        (midBitMass_nonneg hβpos hN r_h A₀ j B)
      have hn1 : 0 ≤ (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PE ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by split_ifs; exact hnn; exact le_rfl
      have hn2 : 0 ≤ (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PQL ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by split_ifs; exact hnn; exact le_rfl
      have hn3 : 0 ≤ (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PQR ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by split_ifs; exact hnn; exact le_rfl
      have hn4 : 0 ≤ (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PS ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by split_ifs; exact hnn; exact le_rfl
      have hn5 : 0 ≤ (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ PP ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by split_ifs; exact hnn; exact le_rfl
      by_cases h0 : MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
          ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B
      · rw [ite_eq_left h0]
        rcases hcover ωL ωR B h0 with h1 | h2 | h3 | h4 | h5
        · rw [ite_eq_left (And.intro h0.1 h1)]; linarith only [hn2, hn3, hn4, hn5]
        · rw [ite_eq_left (And.intro h0.1 h2)]; linarith only [hn1, hn3, hn4, hn5]
        · rw [ite_eq_left (And.intro h0.1 h3)]; linarith only [hn1, hn2, hn4, hn5]
        · rw [ite_eq_left (And.intro h0.1 h4)]; linarith only [hn1, hn2, hn3, hn5]
        · rw [ite_eq_left (And.intro h0.1 h5)]; linarith only [hn1, hn2, hn3, hn4]
      · rw [ite_eq_right h0]; linarith only [hn1, hn2, hn3, hn4, hn5]
    have hW_nn : 0 ≤ ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) :=
      Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
    have hβ4 : 4 ≤ β := by linarith only [hβ16]
    have hh1 : 1 ≤ h := by linarith only [hhh4]
    have hb1 := (refBad_early_at_j hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h2rh h4rh
      hTm hAT φ₀ hj).trans (mul_le_mul_of_nonneg_left herr_1 (mul_nonneg (by positivity) hW_nn))
    have hb2 := (refBad_hitQL_at_j hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h4rh
      hh1 hAm φ₀ hj).trans (mul_le_mul_of_nonneg_left herr_2 (mul_nonneg (by positivity) hW_nn))
    have hb3 := (refBad_hitQR_at_j hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h4rh
      hh1 hAm φ₀ hj).trans (mul_le_mul_of_nonneg_left herr_2 (mul_nonneg (by positivity) hW_nn))
    have hb4 := (refBad_self_at_j hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh
      hAm φ₀ hj).trans (mul_le_mul_of_nonneg_left herr_3 (mul_nonneg (by positivity) hW_nn))
    have hb5 := (refBad_pair_at_j hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh
      hhh4 hAm φ₀ hφ_inj hj h2p_all).trans (mul_le_mul_of_nonneg_left herr_4 (mul_nonneg (by positivity) hW_nn))
    have hcomb := add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5
    refine hsplit5.trans ((le_of_eq ?_).trans (hcomb.trans_eq ?_))
    · repeat' apply congrArg₂ (· + ·)
      all_goals
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ite_dec_irrel
    · dsimp only [C_early, C_Q, C_self, C_pair, s, C_tr, C_s, Z]; ring
  refine (Finset.sum_le_sum hper_j).trans ?_
  rw [← Finset.mul_sum]
  have hsumW := sum_lapTuples_rpow_le hd3 hβpos A₀ hAm N_ent
  refine (mul_le_mul_of_nonneg_left hsumW (by dsimp only [C_early, C_Q, C_self, C_pair, C_tr, C_s]; positivity)).trans_eq ?_
  dsimp only [C_ref]
  rw [show -((A₀.card : ℝ) * s) - κ = -((A₀.card : ℝ) * s) + -κ by ring, Real.rpow_add hβpos]; ring

end
end TothPRG
