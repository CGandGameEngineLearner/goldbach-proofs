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
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefPairCase1L

namespace TothPRG

open scoped Matrix Classical

noncomputable section

lemma pair_layer_case3R {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β C_2p : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k₁ k₂ : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hk1 : 1 ≤ k₁) (hk1N : k₁ ≤ N_ent) (hk2 : 1 ≤ k₂) (hk2N : k₂ ≤ N_ent)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ midLen d N r_h k₁) (ht₂ : t₂ ≤ midLen d N r_h k₂)
    (ht1_hi : midLen d N r_h k₁ - t₁ < 2 * d * r_h) (ht2_hi : midLen d N r_h k₂ - t₂ < 2 * d * r_h)
    (mode : Fin 3) (a₁ a₂ y₁ y₂ : Tor d L)
    (h2p : ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωR => vEnd hL hd hN r_h hr1 hrN ωR y₁ -
                   vEnd hL hd hN r_h hr1 hrN ωR y₂ = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2))) :
    let s : ℝ := (d : ℝ) / 2
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      edgeMass β ωL * edgeMass β ωR *
        ∑ b₁ : Fin (midLen d N r_h k₁) → Bool, ∑ b₂ : Fin (midLen d N r_h k₂) → Bool,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ (midLen d N r_h k₁) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ (midLen d N r_h k₂) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁)
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂) ≤ 1 then
            singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
    modeWeight β N mode * (12 : ℝ) ^ d * C_2p * C_s ^ 2 *
      ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
  intro s C_s h
  have hβpos : 0 < β := by linarith only [hβ16]
  have hC2p_nn : 0 ≤ C_2p := by
    have h0 := h2p 0
    have hnn := edgeProb_nonneg hβpos hN
      (fun ωR => vEnd hL hd hN r_h hr1 hrN ωR y₁ - vEnd hL hd hN r_h hr1 hrN ωR y₂ = 0)
    have hp : 0 < h ^ (-s) := Real.rpow_pos_of_pos (by dsimp only [h]; positivity) _
    nlinarith only [h0, hnn, hp]
  have hN2 : 2 ≤ N := by
    have h1 : 2 * β ≤ (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2βN (Nat.cast_nonneg N)
      rw [mul_div_assoc', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at this
      exact this
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  let K₁ := midLen d N r_h k₁
  let K₂ := midLen d N r_h k₂
  let R₁ := K₁ - t₁
  let R₂ := K₂ - t₂
  have hK1_eq : K₁ = t₁ + R₁ := by omega
  have hK2_eq : K₂ = t₂ + R₂ := by omega
  have ht_ge : ∀ (k t : ℕ), 1 ≤ k → t ≤ midLen d N r_h k → midLen d N r_h k - t < 2 * d * r_h →
      1 ≤ t ∧ k * (d * N) ≤ 4 * (t - 1) := by
    intro k t hk ht hhi
    unfold midLen numLayers at ht hhi
    have h5 : 12 * (2 * d * r_h) ≤ 6 * (d * N) := by nlinarith only [h4rh]
    have h5b : 2 * d * r_h ≤ d * N := by nlinarith only [h4rh]
    have h6 : 6 * (d * N) + k * (d * N) ≤ 7 * (k * (d * N)) := by
      have : d * N ≤ k * (d * N) := Nat.le_mul_of_pos_left _ hk; nlinarith only [this]
    have h7 : 4 * (k * (2 * d * N)) = 8 * (k * (d * N)) := by ring
    have h8 : k * (2 * d * N) = 2 * (k * (d * N)) := by ring
    have hdn4 : 4 ≤ k * (d * N) := by
      have : 4 ≤ d * N := by nlinarith only [hd3, hN2]
      exact this.trans (Nat.le_mul_of_pos_left _ hk)
    constructor <;> omega
  -- Helper for initial-segment sum (unforced or forced last bit):
  have hpre_unforced : ∀ (k t : ℕ) (hk1' : 1 ≤ k) (hkN' : k ≤ N_ent) (ht' : t ≤ midLen d N r_h k)
      (hhi' : midLen d N r_h k - t < 2 * d * r_h) (u w : Tor d L),
      (∑ bp : Fin t → Bool,
        if midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl = w then singleMidMass β N bp else 0) ≤
        C_s * ((k : ℝ) * β) ^ (-s) := by
    intro k t hk1' hkN' ht' hhi' u w
    rw [sum_singleMidMass_midWalkFrom_eq_rwSegMat]
    have hge := (ht_ge k t hk1' ht' hhi').2
    exact rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1'
      (ht'.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN'))) (by omega) _ u w
  have hpre_forced : ∀ (k t : ℕ) (hk1' : 1 ≤ k) (hkN' : k ≤ N_ent) (ht' : t ≤ midLen d N r_h k)
      (hhi' : midLen d N r_h k - t < 2 * d * r_h) (ht1' : 1 ≤ t) (u w : Tor d L),
      (∑ bp : Fin t → Bool,
        if bp ⟨t - 1, by omega⟩ = true ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl = w then
          singleMidMass β N bp else 0) ≤
        pEdge β N * C_s * ((k : ℝ) * β) ^ (-s) := by
    intro k t hk1' hkN' ht' hhi' ht1' u w
    have hrew : (∑ bp : Fin t → Bool,
        if bp ⟨t - 1, by omega⟩ = true ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl = w then
          singleMidMass β N bp else 0) =
        ∑ bp : Fin t → Bool,
          if bp ⟨t - 1, by omega⟩ = true ∧ midWalk hL hd hN r_h u bp ((t - 1) + 1) (by omega) = w ∧
             midWalk hL hd hN r_h u bp t le_rfl = w then singleMidMass β N bp else 0 := by
      apply Finset.sum_congr rfl; intro bp _
      have heq : midWalk hL hd hN r_h u bp ((t - 1) + 1) (by omega) = midWalk hL hd hN r_h u bp t le_rfl := by
        have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ t) (h2 : m₂ ≤ t), m₁ = m₂ →
            midWalk hL hd hN r_h u bp m₁ h1 = midWalk hL hd hN r_h u bp m₂ h2 := by
          rintro _ _ _ _ rfl; rfl
        exact haux _ _ _ _ (by omega)
      rw [heq, midWalk_eq_midWalkFrom hL hd hN (by omega)]
      by_cases hb : bp ⟨t - 1, by omega⟩ = true <;>
      by_cases hw : midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl = w <;> simp [hb, hw]
    rw [hrew, sum_singleMidMass_forced_bit hL hd hN β (by omega) u w w (t₀ := t - 1) (by omega)]
    have hsub0 : t - ((t - 1) + 1) = 0 := by omega
    rw [hsub0, rwSegMat, Matrix.one_apply_eq, mul_one]
    have hge := (ht_ge k t hk1' ht' hhi').2
    have hb := rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1'
      ((Nat.sub_le _ _).trans (ht'.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN'))))
      hge (midLayer hd hN r_h 0) u (mate (layerM hd (midLayer hd hN r_h (t - 1))) w)
    exact (mul_le_mul_of_nonneg_left hb (pEdge_pos hβpos hN).le).trans_eq (by ring)
  -- Step 1: For fixed `(ωL, ωR)`, split `(b₁, b₂)` into `(bp, bs)` and bound the `(b₁p, b₂p)` sum uniformly:
  have hfixed_ω : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ b₁ : Fin K₁ → Bool, ∑ b₂ : Fin K₂ → Bool,
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ K₁ le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ K₂ le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
           modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁)
                (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂) ≤ 1 then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
      (modeWeight β N mode * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
        ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
          if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                    (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                  (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                    (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0 := by
    intro ωL ωR
    let u₁ := uEnd hL hd hN r_h ωL a₁
    let u₂ := uEnd hL hd hN r_h ωL a₂
    let v₁ := vEnd hL hd hN r_h hr1 hrN ωR y₁
    let v₂ := vEnd hL hd hN r_h hr1 hrN ωR y₂
    let e1 : (Fin K₁ → Bool) ≃ (Fin t₁ → Bool) × (Fin R₁ → Bool) :=
      (Equiv.arrowCongr (finCongr hK1_eq) (Equiv.refl Bool)).trans (bitSplitEquiv t₁ R₁)
    let e2 : (Fin K₂ → Bool) ≃ (Fin t₂ → Bool) × (Fin R₂ → Bool) :=
      (Equiv.arrowCongr (finCongr hK2_eq) (Equiv.refl Bool)).trans (bitSplitEquiv t₂ R₂)
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have he_walk : ∀ {K t R : ℕ} (hK : K = t + R) (u v : Tor d L)
        (bp : Fin t → Bool) (bs : Fin R → Bool),
        let e : (Fin K → Bool) ≃ (Fin t → Bool) × (Fin R → Bool) :=
          (Equiv.arrowCongr (finCongr hK) (Equiv.refl Bool)).trans (bitSplitEquiv t R)
        midWalk hL hd hN r_h u (e.symm (bp, bs)) t (by omega) =
          midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl ∧
        (midWalk hL hd hN r_h u (e.symm (bp, bs)) K le_rfl = v ↔
          midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl =
            midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t) v bs R le_rfl) ∧
        singleMidMass β N (e.symm (bp, bs)) = singleMidMass β N bp * singleMidMass β N bs ∧
        ∀ (i : ℕ) (hi : i < t), e.symm (bp, bs) ⟨i, by omega⟩ = bp ⟨i, hi⟩ := by
      intro K t R hK u v bp bs e
      subst hK
      have he_eq : e.symm (bp, bs) = (bitSplitEquiv t R).symm (bp, bs) := by
        funext i; simp [e, Equiv.arrowCongr, finCongr]
      rw [he_eq, midWalk_eq_midWalkFrom hL hd hN (by omega), midWalk_eq_midWalkFrom hL hd hN (by omega),
          midWalkFrom_bitSplit_left hL hd (midLayer hd hN r_h 0) u bp bs t le_rfl,
          midWalkFrom_bitSplit_right hL hd hN (midLayer hd hN r_h 0) u bp bs R le_rfl,
          singleMidMass_bitSplitEquiv]
      exact ⟨rfl, midWalkFrom_eq_iff_midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t) _ v bs,
        rfl, fun i hi => by simp [bitSplitEquiv, hi]⟩
    -- Move `(b₁s, b₂s)` to the outside and `(b₁p, b₂p)` to the inside:
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin t₁ → Bool)))
      (t := (Finset.univ : Finset (Fin t₂ → Bool)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin t₁ → Bool)))
      (t := (Finset.univ : Finset (Fin R₂ → Bool)))]
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro b₁s _
    rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_le_sum; intro b₂s _
    let w₁ := midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) v₁ b₁s R₁ le_rfl
    let w₂ := midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) v₂ b₂s R₂ le_rfl
    by_cases hrho : rhoT w₁ w₂ ≤ 1
    · have hrho' : rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
          (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 := hrho
      simp only [hrho', ite_true]
      -- Evaluate inner `(b₁p, b₂p)` sum for each `mode`:
      have hfactor : ∀ (P1 : (Fin t₁ → Bool) → Prop) (P2 : (Fin t₂ → Bool) → Prop)
          [DecidablePred P1] [DecidablePred P2],
          (∀ b₁p b₂p, modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ↔
            P1 b₁p ∧ P2 b₂p) →
          (∑ b₂p : Fin t₂ → Bool, ∑ b₁p : Fin t₁ → Bool,
            if midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) K₁ le_rfl = v₁ ∧
               midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) K₂ le_rfl = v₂ ∧
               modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ∧
               rhoT (midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) t₁ ht₁)
                    (midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) t₂ ht₂) ≤ 1 then
              singleMidMass β N (e1.symm (b₁p, b₁s)) * singleMidMass β N (e2.symm (b₂p, b₂s)) else 0) =
          ((∑ b₁p : Fin t₁ → Bool, if P1 b₁p ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl = w₁ then
              singleMidMass β N b₁p else 0) *
           (∑ b₂p : Fin t₂ → Bool, if P2 b₂p ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then
              singleMidMass β N b₂p else 0)) * (singleMidMass β N b₁s * singleMidMass β N b₂s) := by
        intro P1 P2 _ _ hPiff
        rw [Finset.sum_comm, Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b₁p _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₂p _
        obtain ⟨hw1, hend1, hm1, _⟩ := he_walk hK1_eq u₁ v₁ b₁p b₁s
        obtain ⟨hw2, hend2, hm2, _⟩ := he_walk hK2_eq u₂ v₂ b₂p b₂s
        change midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) K₁ le_rfl = v₁ ↔
          midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl = w₁ at hend1
        change midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) K₂ le_rfl = v₂ ↔
          midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ at hend2
        rw [hw1, hw2, hm1, hm2]
        simp only [hend1, hend2, hPiff]
        by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl = w₁ <;>
        by_cases h2 : midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ <;>
        by_cases hp1 : P1 b₁p <;> by_cases hp2 : P2 b₂p <;>
          simp [h1, h2, hp1, hp2, hrho]
        ring
      have hs_nn := mul_nonneg (singleMidMass_nonneg hβpos hN b₁s) (singleMidMass_nonneg hβpos hN b₂s)
      have hmodes : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
      rcases hmodes with rfl | rfl | rfl
      · change _ ≤ (modeWeight β N 0 * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) * _
        rw [hfactor (fun _ => True) (fun _ => True) (fun _ _ => by simp [modeBitPred])]
        have hb1 : (∑ b₁p : Fin t₁ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl = w₁ then
            singleMidMass β N b₁p else 0) ≤ C_s * ((k₁ : ℝ) * β) ^ (-s) := by
          simp_rw [true_and]; exact hpre_unforced k₁ t₁ hk1 hk1N ht₁ ht1_hi u₁ w₁
        have hb2 : (∑ b₂p : Fin t₂ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then
            singleMidMass β N b₂p else 0) ≤ C_s * ((k₂ : ℝ) * β) ^ (-s) := by
          simp_rw [true_and]; exact hpre_unforced k₂ t₂ hk2 hk2N ht₂ ht2_hi u₂ w₂
        have hnn2 : 0 ≤ ∑ b₂p : Fin t₂ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then
            singleMidMass β N b₂p else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN _; exact le_rfl)
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul hb1 hb2 hnn2 (show 0 ≤ C_s * ((k₁ : ℝ) * β) ^ (-s) by positivity)) hs_nn).trans_eq ?_
        dsimp only [modeWeight]; simp only [ite_true]; ring
      · have ht1_pos : 1 ≤ t₁ := (ht_ge k₁ t₁ hk1 ht₁ ht1_hi).1
        rw [hfactor (fun b₁p => b₁p ⟨t₁ - 1, by omega⟩ = true) (fun _ => True) (fun b₁p b₂p => by
          obtain ⟨_, _, _, hb1⟩ := he_walk hK1_eq u₁ v₁ b₁p b₁s
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          simp only [modeBitPred, h10, ite_false, ite_true, and_true]
          constructor
          · rintro ⟨_, he⟩
            rw [← hb1 (t₁ - 1) (by omega)]
            exact he
          · intro he
            exact ⟨ht1_pos, by rw [hb1 (t₁ - 1) (by omega)]; exact he⟩)]
        have hb1 := hpre_forced k₁ t₁ hk1 hk1N ht₁ ht1_hi ht1_pos u₁ w₁
        have hb2 : (∑ b₂p : Fin t₂ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then
            singleMidMass β N b₂p else 0) ≤ C_s * ((k₂ : ℝ) * β) ^ (-s) := by
          simp_rw [true_and]; exact hpre_unforced k₂ t₂ hk2 hk2N ht₂ ht2_hi u₂ w₂
        have hnn2 : 0 ≤ ∑ b₂p : Fin t₂ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then
            singleMidMass β N b₂p else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN _; exact le_rfl)
        refine (mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 hnn2
          (show 0 ≤ pEdge β N * C_s * ((k₁ : ℝ) * β) ^ (-s) from
            mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le (by positivity)) (by positivity))) hs_nn).trans_eq ?_
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        dsimp only [modeWeight]; simp only [h10, ite_false]; ring
      · have ht2_pos : 1 ≤ t₂ := (ht_ge k₂ t₂ hk2 ht₂ ht2_hi).1
        rw [hfactor (fun _ => True) (fun b₂p => b₂p ⟨t₂ - 1, by omega⟩ = true) (fun b₁p b₂p => by
          obtain ⟨_, _, _, hb2⟩ := he_walk hK2_eq u₂ v₂ b₂p b₂s
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [modeBitPred, h20, h21, ite_false, true_and]
          constructor
          · rintro ⟨_, he⟩
            rw [← hb2 (t₂ - 1) (by omega)]
            exact he
          · intro he
            exact ⟨ht2_pos, by rw [hb2 (t₂ - 1) (by omega)]; exact he⟩)]
        have hb1 : (∑ b₁p : Fin t₁ → Bool, if True ∧ midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl = w₁ then
            singleMidMass β N b₁p else 0) ≤ C_s * ((k₁ : ℝ) * β) ^ (-s) := by
          simp_rw [true_and]; exact hpre_unforced k₁ t₁ hk1 hk1N ht₁ ht1_hi u₁ w₁
        have hb2 := hpre_forced k₂ t₂ hk2 hk2N ht₂ ht2_hi ht2_pos u₂ w₂
        have hnn2 : 0 ≤ ∑ b₂p : Fin t₂ → Bool, if b₂p ⟨t₂ - 1, by omega⟩ = true ∧
            midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl = w₂ then singleMidMass β N b₂p else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN _; exact le_rfl)
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul hb1 hb2 hnn2 (show 0 ≤ C_s * ((k₁ : ℝ) * β) ^ (-s) by positivity)) hs_nn).trans_eq ?_
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        dsimp only [modeWeight]; simp only [h20, ite_false]; ring
    · have hrho' : ¬ rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
          (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 := hrho
      simp only [hrho', ite_false, mul_zero]
      have h0 : (∑ b₂p : Fin t₂ → Bool, ∑ b₁p : Fin t₁ → Bool,
          if midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) K₁ le_rfl = v₁ ∧
             midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) K₂ le_rfl = v₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ∧
             rhoT (midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) t₁ ht₁)
                  (midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) t₂ ht₂) ≤ 1 then
            singleMidMass β N (e1.symm (b₁p, b₁s)) * singleMidMass β N (e2.symm (b₂p, b₂s)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b₂p _; apply Finset.sum_eq_zero; intro b₁p _
        obtain ⟨hw1, hend1, _, _⟩ := he_walk hK1_eq u₁ v₁ b₁p b₁s
        obtain ⟨hw2, hend2, _, _⟩ := he_walk hK2_eq u₂ v₂ b₂p b₂s
        have hnot : ¬ (midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) K₁ le_rfl = v₁ ∧
            midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) K₂ le_rfl = v₂ ∧
            modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ∧
            rhoT (midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) t₁ ht₁)
                 (midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) t₂ ht₂) ≤ 1) := by
          rintro ⟨he1', he2', _, hr'⟩
          rw [hw1, hw2, hend1.mp he1', hend2.mp he2'] at hr'
          exact hrho hr'
        simp [hnot]
      rw [h0]
  -- Step 2: Collapse `∑ ωL, edgeMass β ωL = 1`, then parity-decompose `(vEnd ωR y₁, vEnd ωR y₂)` and apply `h2p`:
  have havg1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∑ b₁ : Fin K₁ → Bool, ∑ b₂ : Fin K₂ → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ K₁ le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ K₂ le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
               modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
               rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁)
                    (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂) ≤ 1 then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
      (modeWeight β N mode * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
        ∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
          ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
            if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                      (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                    (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                      (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
              singleMidMass β N b₁s * singleMidMass β N b₂s else 0 := by
    refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
      mul_le_mul_of_nonneg_left (hfixed_ω ωL ωR)
        (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))).trans_eq ?_
    rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ωR _
    have hrew : ∀ ωL : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ((modeWeight β N mode * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
            ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
              if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                        (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                      (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                        (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
                singleMidMass β N b₁s * singleMidMass β N b₂s else 0) =
        edgeMass β ωL *
          ((modeWeight β N mode * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) * (edgeMass β ωR *
            ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
              if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                        (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                      (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                        (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
                singleMidMass β N b₁s * singleMidMass β N b₂s else 0)) := fun ωL => by ring
    simp_rw [hrew, ← Finset.sum_mul, sum_edgeMass_eq_one (L := L), one_mul]
  let ball0 : Finset (Tor d L) := Finset.univ.filter (fun δ : Tor d L => rhoT δ 0 ≤ 1)
  have havg_R : (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
        ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
          if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                    (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                  (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                    (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0) ≤
      (12 : ℝ) ^ d * C_2p * h ^ (-s) := by
    have hpt : ∀ (ωR : EdgeCfg d L N hd) (b₁s : Fin R₁ → Bool) (b₂s : Fin R₂ → Bool),
        (if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                  (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                  (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
          singleMidMass β N b₁s * singleMidMass β N b₂s else 0) ≤
        ∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
          if vEnd hL hd hN r_h hr1 hrN ωR y₁ - vEnd hL hd hN r_h hr1 hrN ωR y₂ =
               (parRep p₁ - parRep p₂) + δ -
                 (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
                  midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl) then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0 := by
      intro ωR b₁s b₂s
      have hnn := mul_nonneg (singleMidMass_nonneg hβpos hN b₁s) (singleMidMass_nonneg hβpos hN b₂s)
      split_ifs with hc
      · let v₁ := vEnd hL hd hN r_h hr1 hrN ωR y₁
        let v₂ := vEnd hL hd hN r_h hr1 hrN ωR y₂
        let p₁ := parT v₁
        let p₂ := parT v₂
        let e₁ := v₁ - parRep p₁
        let e₂ := v₂ - parRep p₂
        have he1 : isEvenTor e₁ := sub_parRep_isEvenTor hL (by omega) v₁
        have he2 : isEvenTor e₂ := sub_parRep_isEvenTor hL (by omega) v₂
        have hv1 : v₁ = parRep p₁ + e₁ := by simp [e₁]
        have hv2 : v₂ = parRep p₂ + e₂ := by simp [e₂]
        let w₁ := midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) v₁ b₁s R₁ le_rfl
        let w₂ := midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) v₂ b₂s R₂ le_rfl
        let δ₀ := w₁ - w₂
        have hδ₀ : δ₀ ∈ ball0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← rhoT_sub_zero w₁ w₂]; exact hc⟩
        have hw1_eq : w₁ = midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl + e₁ := by
          dsimp only [w₁]; conv_lhs => rw [hv1]
          exact midWalkRevFrom_add_even hL hd _ _ _ he1 b₁s R₁ le_rfl
        have hw2_eq : w₂ = midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl + e₂ := by
          dsimp only [w₂]; conv_lhs => rw [hv2]
          exact midWalkRevFrom_add_even hL hd _ _ _ he2 b₂s R₂ le_rfl
        have hdiff_eq : v₁ - v₂ = (parRep p₁ - parRep p₂) + δ₀ -
            (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
             midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl) := by
          have : δ₀ = (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
              midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl) + (e₁ - e₂) := by
            dsimp only [δ₀]; rw [hw1_eq, hw2_eq]; abel
          have he12 : e₁ - e₂ = (v₁ - v₂) - (parRep p₁ - parRep p₂) := by dsimp only [e₁, e₂]; abel
          rw [this, he12]; abel
        have h3 := Finset.single_le_sum (f := fun δ : Tor d L =>
          if v₁ - v₂ = (parRep p₁ - parRep p₂) + δ -
              (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
               midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl) then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0)
          (fun _ _ => by split_ifs; exact hnn; exact le_rfl) hδ₀
        rw [ite_eq_left hdiff_eq] at h3
        have h2 := Finset.single_le_sum (f := fun p₂' : Fin d → Bool => ∑ δ ∈ ball0,
          if v₁ - v₂ = (parRep p₁ - parRep p₂') + δ -
              (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
               midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂') b₂s R₂ le_rfl) then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl))
          (Finset.mem_univ p₂)
        have h1 := Finset.single_le_sum (f := fun p₁' : Fin d → Bool => ∑ p₂' : Fin d → Bool, ∑ δ ∈ ball0,
          if v₁ - v₂ = (parRep p₁' - parRep p₂') + δ -
              (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁') b₁s R₁ le_rfl -
               midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂') b₂s R₂ le_rfl) then
            singleMidMass β N b₁s * singleMidMass β N b₂s else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)))
          (Finset.mem_univ p₁)
        exact h3.trans (h2.trans h1)
      · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          split_ifs; exact hnn; exact le_rfl)))
    have hswap1 : (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
          ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
            if rhoT (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
                      (vEnd hL hd hN r_h hr1 hrN ωR y₁) b₁s R₁ le_rfl)
                    (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
                      (vEnd hL hd hN r_h hr1 hrN ωR y₂) b₂s R₂ le_rfl) ≤ 1 then
              singleMidMass β N b₁s * singleMidMass β N b₂s else 0) ≤
        ∑ b₁s : Fin R₁ → Bool, ∑ b₂s : Fin R₂ → Bool,
          (singleMidMass β N b₁s * singleMidMass β N b₂s) *
          ∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
            edgeProb (L := L) (N := N) (hd := hd) β (fun ωR =>
              vEnd hL hd hN r_h hr1 hrN ωR y₁ - vEnd hL hd hN r_h hr1 hrN ωR y₂ =
                (parRep p₁ - parRep p₂) + δ -
                  (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
                   midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl)) := by
      refine (Finset.sum_le_sum (fun ωR _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun b₁s _ => Finset.sum_le_sum (fun b₂s _ => hpt ωR b₁s b₂s)))
        (edgeMass_nonneg hβpos hN ωR))).trans_eq ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₁s _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₂s _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₂ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro δ _
      unfold edgeProb; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωR _
      split_ifs <;> ring
    refine hswap1.trans ?_
    have hinner_bd : ∀ (b₁s : Fin R₁ → Bool) (b₂s : Fin R₂ → Bool),
        (∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωR =>
            vEnd hL hd hN r_h hr1 hrN ωR y₁ - vEnd hL hd hN r_h hr1 hrN ωR y₂ =
              (parRep p₁ - parRep p₂) + δ -
                (midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁) (parRep p₁) b₁s R₁ le_rfl -
                 midWalkRevFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂) (parRep p₂) b₂s R₂ le_rfl))) ≤
        (12 : ℝ) ^ d * C_2p * h ^ (-s) := by
      intro b₁s b₂s
      refine (Finset.sum_le_sum (fun p₁ _ => Finset.sum_le_sum (fun p₂ _ =>
        Finset.sum_le_sum (fun δ _ => h2p _)))).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hbc : (ball0.card : ℝ) ≤ (3 : ℝ) ^ d := ball1_card_le 0
      have h12 : (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (3 : ℝ) ^ d) = (12 : ℝ) ^ d := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbc (mul_nonneg hC2p_nn (show (0 : ℝ) ≤ h ^ (-s) by positivity)))
          (show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity))
        (show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity)
      calc (2 : ℝ) ^ d * ((2 : ℝ) ^ d * ((ball0.card : ℝ) * (C_2p * h ^ (-s))))
          ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * ((3 : ℝ) ^ d * (C_2p * h ^ (-s)))) := hmul
        _ = ((2 : ℝ) ^ d * ((2 : ℝ) ^ d * (3 : ℝ) ^ d)) * C_2p * h ^ (-s) := by ring
        _ = (12 : ℝ) ^ d * C_2p * h ^ (-s) := by rw [h12]
    refine (Finset.sum_le_sum (fun b₁s _ => Finset.sum_le_sum (fun b₂s _ =>
      mul_le_mul_of_nonneg_left (hinner_bd b₁s b₂s)
        (mul_nonneg (singleMidMass_nonneg hβpos hN _) (singleMidMass_nonneg hβpos hN _))))).trans ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_singleMidMass_eq_one, mul_one]
    rw [sum_singleMidMass_eq_one, one_mul]
  have hmw_nn : 0 ≤ modeWeight β N mode := by
    dsimp only [modeWeight]; split_ifs
    · exact zero_le_one
    · exact (pEdge_pos hβpos hN).le
  have hcoef_nn : 0 ≤ modeWeight β N mode * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) :=
    mul_nonneg (mul_nonneg (mul_nonneg hmw_nn (by positivity)) (by positivity)) (by positivity)
  refine havg1.trans ((mul_le_mul_of_nonneg_left havg_R hcoef_nn).trans_eq ?_)
  ring

set_option maxHeartbeats 500000 in
/-- Unified fixed-layer bound covering all 4 cases (`1, 2, 3L, 3R`) for any synchronized layer `lay`. -/
lemma pair_layer_all_cases {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β C_2p : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k₁ k₂ q₁ q₂ lay : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hh4 : 4 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hk1 : 1 ≤ k₁) (hk1N : k₁ ≤ N_ent) (hk2 : 1 ≤ k₂) (hk2N : k₂ ≤ N_ent)
    (hq1 : q₁ < k₁) (hq2 : q₂ < k₂)
    (hlay_lo : (if q₁ = 0 ∨ q₂ = 0 then 2 * d * r_h else 0) ≤ lay)
    (hlay_hi : lay < if q₁ + 1 = k₁ ∨ q₂ + 1 = k₂ then numLayers d N - 2 * d * r_h else numLayers d N)
    (mode : Fin 3) (a₁ a₂ y₁ y₂ : Tor d L)
    (h2pL : ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωL => uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (h2pR : ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωR => vEnd hL hd hN r_h hr1 hrN ωR y₁ -
                   vEnd hL hd hN r_h hr1 hrN ωR y₂ = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2))) :
    let s : ℝ := (d : ℝ) / 2
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    let t₁ := q₁ * numLayers d N + lay - 2 * d * r_h
    let t₂ := q₂ * numLayers d N + lay - 2 * d * r_h
    have ht₁ : t₁ ≤ midLen d N r_h k₁ := by
      dsimp only [t₁]; unfold midLen numLayers; unfold numLayers at hlay_hi
      have h4 : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith
      have hmul : q₁ * (2 * d * N) + 2 * d * N ≤ k₁ * (2 * d * N) := by
        simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) hq1
      by_cases hlast : q₁ + 1 = k₁ ∨ q₂ + 1 = k₂
      · simp only [hlast, ite_true] at hlay_hi; omega
      · simp only [hlast, ite_false] at hlay_hi
        have hq1_lt : q₁ + 2 ≤ k₁ := by omega
        have hmul2 : q₁ * (2 * d * N) + 2 * (2 * d * N) ≤ k₁ * (2 * d * N) := by
          simpa [add_mul] using Nat.mul_le_mul_right (2 * d * N) hq1_lt
        omega
    have ht₂ : t₂ ≤ midLen d N r_h k₂ := by
      dsimp only [t₂]; unfold midLen numLayers; unfold numLayers at hlay_hi
      have h4 : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith
      have hmul : q₂ * (2 * d * N) + 2 * d * N ≤ k₂ * (2 * d * N) := by
        simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) hq2
      by_cases hlast : q₁ + 1 = k₁ ∨ q₂ + 1 = k₂
      · simp only [hlast, ite_true] at hlay_hi; omega
      · simp only [hlast, ite_false] at hlay_hi
        have hq2_lt : q₂ + 2 ≤ k₂ := by omega
        have hmul2 : q₂ * (2 * d * N) + 2 * (2 * d * N) ≤ k₂ * (2 * d * N) := by
          simpa [add_mul] using Nat.mul_le_mul_right (2 * d * N) hq2_lt
        omega
    (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      edgeMass β ωL * edgeMass β ωR *
        ∑ b₁ : Fin (midLen d N r_h k₁) → Bool, ∑ b₂ : Fin (midLen d N r_h k₂) → Bool,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ (midLen d N r_h k₁) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ (midLen d N r_h k₂) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁)
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂) ≤ 1 then
            singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
    modeWeight β N mode * ((3 : ℝ) ^ d * C_s ^ 3 + (12 : ℝ) ^ d * C_2p * C_s ^ 2) *
      ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
  intro s C_s h t₁ t₂ ht₁ ht₂
  have hβpos : 0 < β := by linarith only [hβ16]
  have hC2p_nn : 0 ≤ C_2p := by
    have h0 := h2pL 0
    have hnn := edgeProb_nonneg hβpos hN (fun ωL => uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ = 0)
    have hp : 0 < h ^ (-s) := Real.rpow_pos_of_pos (by dsimp only [h]; positivity) _
    nlinarith only [h0, hnn, hp]
  have hmw_nn : 0 ≤ modeWeight β N mode := by
    dsimp only [modeWeight]; split_ifs
    · exact zero_le_one
    · exact (pEdge_pos hβpos hN).le
  by_cases hc1 : 2 * d * r_h ≤ t₁ ∧ 2 * d * r_h ≤ midLen d N r_h k₁ - t₁
  · trans (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          (modeWeight β N mode * (3 : ℝ) ^ d * C_s ^ 3 *
            ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s)))
    · apply Finset.sum_le_sum; intro ωL _
      apply Finset.sum_le_sum; intro ωR _
      exact mul_le_mul_of_nonneg_left
        (pair_layer_case1 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 h4rh hh4
          hk1 hk1N hk2 hk2N ht₁ ht₂ hc1.1 hc1.2 mode
          (uEnd hL hd hN r_h ωL a₁) (vEnd hL hd hN r_h hr1 hrN ωR y₁)
          (uEnd hL hd hN r_h ωL a₂) (vEnd hL hd hN r_h hr1 hrN ωR y₂))
        (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))
    have hcol : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          (modeWeight β N mode * (3 : ℝ) ^ d * C_s ^ 3 *
            ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s))) =
        modeWeight β N mode * (3 : ℝ) ^ d * C_s ^ 3 *
          ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
      rw [sum_edgeMass_eq_one (L := L), one_mul]
    rw [hcol]
    have hadd : 0 ≤ modeWeight β N mode * ((12 : ℝ) ^ d * C_2p * C_s ^ 2) *
        ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmw_nn (mul_nonneg (mul_nonneg (by positivity) hC2p_nn) (by positivity)))
        (by positivity)) (by positivity)) (by positivity)
    linarith only [hadd]
  · by_cases hc2 : 2 * d * r_h ≤ t₂ ∧ 2 * d * r_h ≤ midLen d N r_h k₂ - t₂
    · -- Swap track 1 and track 2 (`mode'`: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1`) and apply `pair_layer_case1`:
      let mode' : Fin 3 := if mode = 0 then 0 else if mode = 1 then 2 else 1
      have hmw_eq : modeWeight β N mode' = modeWeight β N mode := by
        fin_cases mode <;> simp [mode', modeWeight]
      have hswap_pt : ∀ ωL ωR : EdgeCfg d L N hd,
          (∑ b₁ : Fin (midLen d N r_h k₁) → Bool, ∑ b₂ : Fin (midLen d N r_h k₂) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ (midLen d N r_h k₁) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ (midLen d N r_h k₂) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
               modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
               rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁)
                    (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂) ≤ 1 then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
          (∑ b₂ : Fin (midLen d N r_h k₂) → Bool, ∑ b₁ : Fin (midLen d N r_h k₁) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ (midLen d N r_h k₂) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₂ ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ (midLen d N r_h k₁) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR y₁ ∧
               modeBitPred t₂ t₁ ht₂ ht₁ mode' b₂ b₁ ∧
               rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂)
                    (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁) b₁ t₁ ht₁) ≤ 1 then
              singleMidMass β N b₂ * singleMidMass β N b₁ else 0) := by
        intro ωL ωR; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b₂ _; apply Finset.sum_congr rfl; intro b₁ _
        have hmode_iff : modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ↔ modeBitPred t₂ t₁ ht₂ ht₁ mode' b₂ b₁ := by
          fin_cases mode <;> simp [mode', modeBitPred]
        rw [rhoT_symm (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂) b₂ t₂ ht₂)]
        rw [← hmode_iff, mul_comm (singleMidMass β N b₂)]
        exact ite_congr_iff and_left_comm
      simp_rw [hswap_pt]
      trans (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR *
            (modeWeight β N mode' * (3 : ℝ) ^ d * C_s ^ 3 *
              ((k₂ : ℝ) * β) ^ (-s) * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s)))
      · apply Finset.sum_le_sum; intro ωL _
        apply Finset.sum_le_sum; intro ωR _
        exact mul_le_mul_of_nonneg_left
          (pair_layer_case1 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 h4rh hh4
            hk2 hk2N hk1 hk1N ht₂ ht₁ hc2.1 hc2.2 mode'
            (uEnd hL hd hN r_h ωL a₂) (vEnd hL hd hN r_h hr1 hrN ωR y₂)
            (uEnd hL hd hN r_h ωL a₁) (vEnd hL hd hN r_h hr1 hrN ωR y₁))
          (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))
      have hcol : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR *
            (modeWeight β N mode' * (3 : ℝ) ^ d * C_s ^ 3 *
              ((k₂ : ℝ) * β) ^ (-s) * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s))) =
          modeWeight β N mode * (3 : ℝ) ^ d * C_s ^ 3 *
            ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
        rw [sum_edgeMass_eq_one (L := L), one_mul, hmw_eq]; ring
      rw [hcol]
      have hadd : 0 ≤ modeWeight β N mode * ((12 : ℝ) ^ d * C_2p * C_s ^ 2) *
          ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmw_nn (mul_nonneg (mul_nonneg (by positivity) hC2p_nn) (by positivity)))
          (by positivity)) (by positivity)) (by positivity)
      linarith only [hadd]
    · -- Neither Case 1 nor Case 2 holds: prove Case 3L (`t₁ < S_h ∧ t₂ < S_h`) or Case 3R (`K₁ - t₁ < S_h ∧ K₂ - t₂ < S_h`)!
      have h3LR : (t₁ < 2 * d * r_h ∧ t₂ < 2 * d * r_h) ∨
          (midLen d N r_h k₁ - t₁ < 2 * d * r_h ∧ midLen d N r_h k₂ - t₂ < 2 * d * r_h) := by
        have hlt_lay : ∀ {k q t : ℕ}, q < k → t = q * numLayers d N + lay - 2 * d * r_h →
            t < 2 * d * r_h → lay < 2 * (2 * d * r_h) := by
          intro k q t _ ht_def htlt
          have hS : 2 * (2 * d * r_h) ≤ numLayers d N := by unfold numLayers; nlinarith
          by_cases hq0 : q = 0
          · subst hq0; simp only [zero_mul, zero_add] at ht_def; omega
          · have : numLayers d N ≤ q * numLayers d N := Nat.le_mul_of_pos_left _ (by omega)
            omega
        have hhi_lay : ∀ {k q t : ℕ}, q < k → t = q * numLayers d N + lay - 2 * d * r_h →
            (if q = 0 then 2 * d * r_h else 0) ≤ lay →
            midLen d N r_h k - t < 2 * d * r_h → numLayers d N - 2 * (2 * d * r_h) < lay := by
          intro k q t hqk ht_def hlo hhi
          have hS : 2 * (2 * d * r_h) ≤ numLayers d N := by unfold numLayers; nlinarith
          have hge_Sh : 2 * d * r_h ≤ q * numLayers d N + lay := by
            by_cases hq0 : q = 0
            · subst hq0; simp only [ite_true] at hlo; omega
            · have : numLayers d N ≤ q * numLayers d N := Nat.le_mul_of_pos_left _ (by omega); omega
          have hmul : q * numLayers d N + numLayers d N ≤ k * numLayers d N := by
            simpa [add_mul] using Nat.mul_le_mul_right (numLayers d N) hqk
          unfold midLen at hhi
          omega
        have hlo1 : (if q₁ = 0 then 2 * d * r_h else 0) ≤ lay := by
          by_cases h : q₁ = 0
          · simp only [h, ite_true]; simpa [h] using hlay_lo
          · simp [h]
        have hlo2 : (if q₂ = 0 then 2 * d * r_h else 0) ≤ lay := by
          by_cases h : q₂ = 0
          · simp only [h, ite_true]; simpa [h] using hlay_lo
          · simp [h]
        have hS2 : 2 * (2 * d * r_h) ≤ numLayers d N - 2 * (2 * d * r_h) := by
          unfold numLayers
          have : 2 * (2 * (2 * d * r_h)) ≤ 2 * d * N := by nlinarith
          omega
        have h1 : t₁ < 2 * d * r_h ∨ midLen d N r_h k₁ - t₁ < 2 * d * r_h := by omega
        have h2 : t₂ < 2 * d * r_h ∨ midLen d N r_h k₂ - t₂ < 2 * d * r_h := by omega
        rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
        · exact Or.inl ⟨h1L, h2L⟩
        · have ha := hlt_lay hq1 rfl h1L
          have hb := hhi_lay hq2 rfl hlo2 h2R
          omega
        · have ha := hlt_lay hq2 rfl h2L
          have hb := hhi_lay hq1 rfl hlo1 h1R
          omega
        · exact Or.inr ⟨h1R, h2R⟩
      rcases h3LR with ⟨h1L, h2L⟩ | ⟨h1R, h2R⟩
      · have h3L := pair_layer_case3L hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh
          hk1 hk1N hk2 hk2N ht₁ ht₂ h1L h2L mode a₁ a₂ y₁ y₂ h2pL
        refine h3L.trans ?_
        have hadd : 0 ≤ modeWeight β N mode * ((3 : ℝ) ^ d * C_s ^ 3) *
            ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmw_nn (by positivity))
            (by positivity)) (by positivity)) (by positivity)
        linarith only [hadd]
      · have h3R := pair_layer_case3R hd3 hd hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hr1 hrN h4rh
          hk1 hk1N hk2 hk2N ht₁ ht₂ h1R h2R mode a₁ a₂ y₁ y₂ h2pR
        refine h3R.trans ?_
        have hadd : 0 ≤ modeWeight β N mode * ((3 : ℝ) ^ d * C_s ^ 3) *
            ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmw_nn (by positivity))
            (by positivity)) (by positivity)) (by positivity)
        linarith only [hadd]

/-- Helper for swapping an outer finite sum past `∑ ωL, ∑ ωR, edgeMass * edgeMass * ∑ b₁, ∑ b₂`. -/
lemma sum_swap_outer {ι B₁ B₂ : Type*} [Fintype ι] [Fintype B₁] [Fintype B₂]
    {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ)
    (f : ι → EdgeCfg d L N hd → EdgeCfg d L N hd → B₁ → B₂ → ℝ) :
    (∑ i : ι, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      edgeMass β ωL * edgeMass β ωR * ∑ b₁ : B₁, ∑ b₂ : B₂, f i ωL ωR b₁ b₂) =
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      edgeMass β ωL * edgeMass β ωR * ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ i : ι, f i ωL ωR b₁ b₂ := by
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ωL _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ωR _
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.sum_comm]


end
end TothPRG
