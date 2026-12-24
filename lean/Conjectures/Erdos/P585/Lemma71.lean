import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.LoopErasedWalk
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Lemma71Trees
import Conjectures.Erdos.P585.Lemma71Bridges

/-!
# Section 7 Lemma 7.1: Disjoint Connections Outside `B`

Completes the formalization of Section 7 Lemma 7.1 of `2612.05410v1`,
proving `lemma71_of_lemma41 : Spec.Prop_Lemma41 → Spec.Prop_Lemma51 → Spec.Prop_Lemma71`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical
open Finset SimpleGraph

/-! ## Section 3: Step 7 — Sequential Rejection Sampling of Disjoint Bridges -/

section RejectionSamplingStep

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma inv_pow10_le_half {T : ℝ} (hT : 4 ≤ T) : T ^ (-10 : ℤ) ≤ 1 / 2 := by
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hT10 : (2 : ℝ) ≤ T ^ (10 : ℕ) :=
    le_trans (by norm_num : (2 : ℝ) ≤ 4) (le_trans hT (le_self_pow₀ hT1 (by omega)))
  rw [zpow_neg, zpow_ofNat]
  exact (inv_anti₀ (by norm_num) hT10).trans (by norm_num)

private lemma three_mul_neg20_le {T : ℝ} (hT : 4 ≤ T) :
    3 * T ^ (-20 : ℤ) ≤ T ^ (-10 : ℤ) / 4 := by
  have hTpos : 0 < T := by linarith only [hT]
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have h12 : (12 : ℝ) ≤ T ^ (10 : ℕ) := by
    have h2 : (12 : ℝ) ≤ T ^ (2 : ℕ) := by nlinarith only [hT]
    exact h2.trans (pow_le_pow_right₀ hT1 (by omega))
  have hrew : T ^ (-10 : ℤ) = T ^ (10 : ℕ) * T ^ (-20 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hTpos.ne']; norm_num
  have hmul : 12 * T ^ (-20 : ℤ) ≤ T ^ (-10 : ℤ) := by
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  linarith only [hmul]

private lemma one_add_T_lt_T10_div4 {T : ℝ} (hT : 4 ≤ T) :
    1 + T < T ^ (10 : ℕ) / 4 := by
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hT3 : T ^ (3 : ℕ) ≤ T ^ (10 : ℕ) := pow_le_pow_right₀ hT1 (by omega)
  have h16T : 16 * T ≤ T ^ (3 : ℕ) := by
    have hT2 : (16 : ℝ) ≤ T ^ (2 : ℕ) := by nlinarith only [hT]
    have h1 : 16 * T ≤ T ^ (2 : ℕ) * T := mul_le_mul_of_nonneg_right hT2 (by linarith only [hT])
    have h2 : T ^ (2 : ℕ) * T = T ^ (3 : ℕ) := by ring
    linarith only [h1, h2]
  have h4 : (1 + T) * 4 < 16 * T := by linarith only [hT]
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (lt_of_lt_of_le h4 (h16T.trans hT3))

private lemma K_neg25_le_T_neg30 {K : ℕ} {T : ℝ} (hT : 4 ≤ T)
    (hK : T ^ (40 : ℕ) ≤ (K : ℝ)) :
    (K : ℝ) ^ (-25 : ℤ) ≤ T ^ (-30 : ℤ) := by
  have hTpos : 0 < T := by linarith only [hT]
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have h1 : T ^ (30 : ℕ) ≤ T ^ (40 : ℕ) := pow_le_pow_right₀ hT1 (by omega)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ hT1).trans hK
  have h2 : (K : ℝ) ≤ (K : ℝ) ^ (25 : ℕ) := le_self_pow₀ hK1 (by omega)
  have hT_pow : T ^ (30 : ℕ) ≤ (K : ℝ) ^ (25 : ℕ) := h1.trans (hK.trans h2)
  have hL : (K : ℝ) ^ (-25 : ℤ) = ((K : ℝ) ^ (25 : ℕ))⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hR : T ^ (-30 : ℤ) = (T ^ (30 : ℕ))⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hL, hR]
  exact inv_anti₀ (pow_pos hTpos 30) hT_pow

private lemma K_neg3_le_half_T_neg10 {K : ℕ} {T : ℝ} (hT : 4 ≤ T)
    (hK : T ^ (40 : ℕ) ≤ (K : ℝ)) :
    (K : ℝ) ^ (-3 : ℤ) ≤ T ^ (-10 : ℤ) / 2 := by
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have h1 : 2 * T ^ (10 : ℕ) ≤ T ^ (11 : ℕ) := by
    have h2 : 2 * T ^ (10 : ℕ) ≤ T * T ^ (10 : ℕ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
    have h3 : T * T ^ (10 : ℕ) = T ^ (11 : ℕ) := by ring
    linarith only [h2, h3]
  have h2 : T ^ (11 : ℕ) ≤ T ^ (40 : ℕ) := pow_le_pow_right₀ hT1 (by omega)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ hT1).trans hK
  have h3 : (K : ℝ) ≤ (K : ℝ) ^ (3 : ℕ) := le_self_pow₀ hK1 (by omega)
  have h2T : 2 * T ^ (10 : ℕ) ≤ (K : ℝ) ^ (3 : ℕ) := h1.trans (h2.trans (hK.trans h3))
  have hL : (K : ℝ) ^ (-3 : ℤ) = ((K : ℝ) ^ (3 : ℕ))⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hR : T ^ (-10 : ℤ) / 2 = (2 * T ^ (10 : ℕ))⁻¹ := by
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm, ← mul_inv]
  rw [hL, hR]
  exact inv_anti₀ (by positivity) h2T

/-- Step 7 of Lemma 7.1: apply `Sec678Engine.lemma8_1_rejection_sampling_survival` to select
`m` pairwise vertex-disjoint lazy-walk trajectories `ω : Fin m → (Fin (3τ + 1) → J)` with
positive bridge probability and total `ℓ`-step random-walk mass `< T^{-10} / 2`. -/
theorem lemma71_rejection_sample_bridges
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {J : Finset V} [Nonempty J]
    {m τ ℓ : ℕ} {T : ℝ}
    (hT_ge : 4 ≤ T)
    (hm_le : m ≤ Fintype.card V)
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (bridgeProb : Fin m → (Fin (3 * τ + 1) → J) → ℝ)
    (hbp_nonneg : ∀ i γ, 0 ≤ bridgeProb i γ)
    (hbp_sum : ∀ i, ∑ γ : Fin (3 * τ + 1) → J, bridgeProb i γ = 1)
    (hw_sum_z : ∀ i : Fin m,
      ∑ z : J, (∑ γ : Fin (3 * τ + 1) → J,
        bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0)) ≤ T ^ (10 : ℕ))
    (hw_sum_i : ∀ z : J,
      ∑ i : Fin m, (∑ γ : Fin (3 * τ + 1) → J,
        bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0)) ≤ T ^ (-30 : ℤ))
    (h3τ_le : ((3 * τ + 1 : ℕ) : ℝ) ≤ T ^ (10 : ℕ))
    (hPℓ_le : ∀ x : V, ∀ z : J, Spec.rwPow H ℓ x z.1 ≤ T ^ (-30 : ℤ))
    (hdeg_pos : ∀ x : V, 0 < H.degree x) :
    ∃ ω : Fin m → (Fin (3 * τ + 1) → J),
      (∀ i : Fin m, 0 < bridgeProb i (ω i)) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (Finset.univ.image (ω i)) (Finset.univ.image (ω j))) ∧
      (∀ x : V,
        Spec.rwMass H ℓ x
          (Finset.univ.biUnion (fun i : Fin m => (Finset.univ.image (ω i)).image Subtype.val))
          < T ^ (-10 : ℤ) / 2) := by
  let α := Fin (3 * τ + 1) → J
  let ι := Sum (Fin m) V
  let γ₀ : α := fun _ => Classical.arbitrary J
  let w : Fin m → J → ℝ := fun i z =>
    ∑ γ : α, bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0)
  let ωTest : ι → J → ℝ := fun idx z =>
    match idx with
    | Sum.inl i => w i z
    | Sum.inr x => Spec.rwPow H ℓ x z.1
  let stepVal : ι → α → ℝ := fun idx γ => ∑ z ∈ Finset.univ.image γ, ωTest idx z
  let τ_stop : ℝ := T ^ (-10 : ℤ) / 2
  let a_param : ℝ := T ^ (-10 : ℤ) / 4
  let b_step : ℝ := T ^ (-20 : ℤ)
  have hT_pos : 0 < T := by linarith
  have hb_pos : 0 < b_step := by dsimp only [b_step]; positivity
  let K_raw : (t : ℕ) → (Fin t → α) → α → ℝ := fun t _ γ =>
    if ht : t < m then bridgeProb ⟨t, ht⟩ γ else (if γ = γ₀ then 1 else 0)
  let stopped : (t : ℕ) → (Fin t → α) → Prop := fun t h =>
    m ≤ t ∨ ∃ idx : ι, τ_stop ≤ ∑ s : Fin t, stepVal idx (h s)
  let usedVerts : (t : ℕ) → (Fin t → α) → Finset J := fun t h =>
    Finset.univ.biUnion (fun s : Fin t => Finset.univ.image (h s))
  let Acc : (t : ℕ) → (Fin t → α) → Finset α := fun t h =>
    Finset.univ.filter (fun γ : α => Disjoint (Finset.univ.image γ) (usedVerts t h))
  let Δ : ι → (t : ℕ) → (Fin t → α) → α → ℝ := fun idx t h γ =>
    if stopped t h then 0 else stepVal idx γ
  let mu : ι → ℕ → ℝ := fun idx t =>
    if ht : t < m then ∑ z : J, ωTest idx z * w ⟨t, ht⟩ z else 0
  have hw_nn : ∀ i z, 0 ≤ w i z := fun i z =>
    Finset.sum_nonneg fun γ _ => mul_nonneg (hbp_nonneg i γ) (by split_ifs <;> norm_num)
  have hω_nn : ∀ idx z, 0 ≤ ωTest idx z := by
    intro idx z
    cases idx with
    | inl i => exact hw_nn i z
    | inr x => exact l71_rwPow_nonneg H ℓ x z.1
  have hω_le : ∀ idx z, ωTest idx z ≤ T ^ (-30 : ℤ) := by
    intro idx z
    cases idx with
    | inl i =>
      exact (Finset.single_le_sum (f := fun j : Fin m => w j z) (fun j _ => hw_nn j z)
        (Finset.mem_univ i)).trans (hw_sum_i z)
    | inr x => exact hPℓ_le x z
  have hK_nn : ∀ t h γ, 0 ≤ K_raw t h γ := by
    intro t h γ
    dsimp only [K_raw]
    split_ifs
    · exact hbp_nonneg _ γ
    · norm_num
    · norm_num
  have hK_sum : ∀ t h, ∑ γ : α, K_raw t h γ = 1 := by
    intro t h
    dsimp only [K_raw]
    by_cases ht : t < m
    · simp only [ht, ↓reduceDIte]
      exact hbp_sum ⟨t, ht⟩
    · simp only [ht, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hτ_le_third : τ_stop ≤ 1 / 3 := by
    dsimp only [τ_stop]
    have hinv := inv_pow10_le_half hT_ge
    linarith only [hinv]
  have hacc : ∀ t h, ¬ stopped t h → (2 / 3 : ℝ) ≤ ∑ γ ∈ Acc t h, K_raw t h γ := by
    intro t h hns
    have ht : t < m := by
      by_contra hge
      exact hns (Or.inl (Nat.le_of_not_lt hge))
    have hlt_stop : ∑ s : Fin t, stepVal (Sum.inl ⟨t, ht⟩) (h s) < τ_stop := by
      by_contra hge
      push Not at hge
      exact hns (Or.inr ⟨Sum.inl ⟨t, ht⟩, hge⟩)
    have hcompl : ∑ γ ∈ Finset.univ \ Acc t h, K_raw t h γ ≤ τ_stop := by
      have hpt : ∀ γ ∈ Finset.univ \ Acc t h,
          K_raw t h γ ≤ bridgeProb ⟨t, ht⟩ γ *
            ∑ z ∈ usedVerts t h, (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) := by
        intro γ hγ
        have hnd : ¬ Disjoint (Finset.univ.image γ) (usedVerts t h) := by
          have := (Finset.mem_sdiff.mp hγ).2
          simpa [Acc] using this
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨z₀, hz₀_img, hz₀_used⟩
        have hsum_ge1 : (1 : ℝ) ≤ ∑ z ∈ usedVerts t h, (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) := by
          have h1 : (if z₀ ∈ Finset.univ.image γ then (1 : ℝ) else 0) = 1 := by simp [hz₀_img]
          conv_lhs => rw [← h1]
          exact Finset.single_le_sum (f := fun z => if z ∈ Finset.univ.image γ then (1 : ℝ) else 0)
            (fun z _ => by split_ifs <;> norm_num) hz₀_used
        dsimp only [K_raw]
        simp only [ht, ↓reduceDIte]
        calc bridgeProb ⟨t, ht⟩ γ = bridgeProb ⟨t, ht⟩ γ * 1 := (mul_one _).symm
          _ ≤ bridgeProb ⟨t, ht⟩ γ *
                ∑ z ∈ usedVerts t h, (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left hsum_ge1 (hbp_nonneg _ γ)
      calc ∑ γ ∈ Finset.univ \ Acc t h, K_raw t h γ
          ≤ ∑ γ ∈ Finset.univ \ Acc t h, bridgeProb ⟨t, ht⟩ γ *
              ∑ z ∈ usedVerts t h, (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ γ : α, bridgeProb ⟨t, ht⟩ γ *
              ∑ z ∈ usedVerts t h, (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun γ _ _ =>
              mul_nonneg (hbp_nonneg _ γ) (Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num)
        _ = ∑ z ∈ usedVerts t h, w ⟨t, ht⟩ z := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ s : Fin t, ∑ z ∈ Finset.univ.image (h s), w ⟨t, ht⟩ z :=
            sum_biUnion_le_of_nonneg Finset.univ (fun s => Finset.univ.image (h s))
              (w ⟨t, ht⟩) (hw_nn ⟨t, ht⟩)
        _ ≤ τ_stop := hlt_stop.le
    have htot : ∑ γ ∈ Acc t h, K_raw t h γ + ∑ γ ∈ Finset.univ \ Acc t h, K_raw t h γ = 1 := by
      have hcompl_eq : Finset.univ \ Acc t h = (Acc t h)ᶜ := by ext γ; simp
      rw [hcompl_eq, Finset.sum_add_sum_compl, hK_sum t h]
    linarith
  have hΔ_nn : ∀ idx ∈ (Finset.univ : Finset ι), ∀ t h γ, 0 ≤ Δ idx t h γ := by
    intro idx _ t h γ
    dsimp only [Δ]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun z _ => hω_nn idx z
  have hΔ_le : ∀ idx ∈ (Finset.univ : Finset ι), ∀ t h γ, Δ idx t h γ ≤ b_step := by
    intro idx _ t h γ
    dsimp only [Δ]
    split_ifs
    · exact hb_pos.le
    · have hcard_img : ((Finset.univ.image γ).card : ℝ) ≤ ((3 * τ + 1 : ℕ) : ℝ) := by
        have h1 : (Finset.univ.image γ).card ≤ 3 * τ + 1 := by
          calc (Finset.univ.image γ).card ≤ (Finset.univ : Finset (Fin (3 * τ + 1))).card :=
                Finset.card_image_le
            _ = 3 * τ + 1 := by simp
        exact_mod_cast h1
      calc stepVal idx γ
          ≤ ∑ _z ∈ Finset.univ.image γ, T ^ (-30 : ℤ) :=
            Finset.sum_le_sum fun z _ => hω_le idx z
        _ = ((Finset.univ.image γ).card : ℝ) * T ^ (-30 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T ^ (10 : ℕ) * T ^ (-30 : ℤ) :=
            mul_le_mul_of_nonneg_right (hcard_img.trans h3τ_le) (by positivity)
        _ = b_step := by
            dsimp only [b_step]
            rw [← zpow_natCast, ← zpow_add₀ hT_pos.ne']
            norm_num
  have hΔ_stop : ∀ idx ∈ (Finset.univ : Finset ι), ∀ t h γ, stopped t h → Δ idx t h γ = 0 := by
    intro idx _ t h γ hs
    simp [Δ, hs]
  have hmu_nn : ∀ idx ∈ (Finset.univ : Finset ι), ∀ t, 0 ≤ mu idx t := by
    intro idx _ t
    dsimp only [mu]
    split_ifs
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (hω_nn idx z) (hw_nn _ z)
    · exact le_rfl
  have hraw_mean : ∀ idx ∈ (Finset.univ : Finset ι), ∀ t h,
      ∑ γ : α, K_raw t h γ * Δ idx t h γ ≤ mu idx t := by
    intro idx _ t h
    by_cases hs : stopped t h
    · simp only [Δ, hs, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact hmu_nn idx (Finset.mem_univ _) t
    · have ht : t < m := by
        by_contra hge
        exact hs (Or.inl (Nat.le_of_not_lt hge))
      simp only [K_raw, Δ, mu, hs, ht, ↓reduceIte, ↓reduceDIte]
      have hrew : ∀ γ : α,
          bridgeProb ⟨t, ht⟩ γ * stepVal idx γ =
            ∑ z : J, ωTest idx z * (bridgeProb ⟨t, ht⟩ γ * (if z ∈ Finset.univ.image γ then 1 else 0)) := by
        intro γ
        dsimp only [stepVal]
        rw [Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun z => z ∈ Finset.univ.image γ) = Finset.univ.image γ := by
          ext z; simp
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ Finset.univ.image γ <;> simp [hz, mul_comm]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
      rw [← Finset.mul_sum]
  have hbudget : ∀ idx ∈ (Finset.univ : Finset ι),
      3 * (∑ t : Fin m, mu idx t.1) + a_param ≤ τ_stop := by
    intro idx _
    have hsum_ω : ∑ z : J, ωTest idx z ≤ T ^ (10 : ℕ) := by
      cases idx with
      | inl i => exact hw_sum_z i
      | inr x =>
        have hle1 : ∑ z : J, Spec.rwPow H ℓ x z.1 ≤ 1 := by
          have hsum_eq : ∑ z : J, Spec.rwPow H ℓ x z.1 = Spec.rwMass H ℓ x J := by
            unfold Spec.rwMass
            exact Finset.sum_coe_sort J (fun y => Spec.rwPow H ℓ x y)
          rw [hsum_eq]
          exact l71_rwMass_le_one H hdeg_pos ℓ x J
        have h1T : (1 : ℝ) ≤ T ^ (10 : ℕ) := one_le_pow₀ (by linarith)
        exact hle1.trans h1T
    have hmu_sum : ∑ t : Fin m, mu idx t.1 ≤ T ^ (-20 : ℤ) := by
      have hrew : ∑ t : Fin m, mu idx t.1 = ∑ z : J, ωTest idx z * ∑ t : Fin m, w t z := by
        have hpt : ∀ t : Fin m, mu idx t.1 = ∑ z : J, ωTest idx z * w t z := fun t => by
          simp only [mu, t.isLt, ↓reduceDIte]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      calc ∑ z : J, ωTest idx z * ∑ t : Fin m, w t z
          ≤ ∑ z : J, ωTest idx z * T ^ (-30 : ℤ) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hw_sum_i z) (hω_nn idx z)
        _ = (∑ z : J, ωTest idx z) * T ^ (-30 : ℤ) := (Finset.sum_mul _ _ _).symm
        _ ≤ T ^ (10 : ℕ) * T ^ (-30 : ℤ) :=
            mul_le_mul_of_nonneg_right hsum_ω (by positivity)
        _ = T ^ (-20 : ℤ) := by
            rw [← zpow_natCast, ← zpow_add₀ hT_pos.ne']; norm_num
    have h3_le : 3 * T ^ (-20 : ℤ) ≤ T ^ (-10 : ℤ) / 4 := three_mul_neg20_le hT_ge
    calc 3 * (∑ t : Fin m, mu idx t.1) + a_param
        ≤ 3 * T ^ (-20 : ℤ) + T ^ (-10 : ℤ) / 4 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hmu_sum (by norm_num)) le_rfl
      _ ≤ T ^ (-10 : ℤ) / 4 + T ^ (-10 : ℤ) / 4 := add_le_add h3_le le_rfl
      _ = τ_stop := by dsimp only [τ_stop]; ring
  obtain ⟨_, hsurv_res⟩ :=
    lemma8_1_rejection_sampling_survival m (Finset.univ : Finset ι)
      K_raw stopped Acc Δ mu b_step a_param τ_stop
      hb_pos hK_nn hK_sum hacc hΔ_nn hΔ_le hΔ_stop hmu_nn hraw_mean hbudget
  have hunion : ((Finset.univ : Finset ι).card : ℝ) * Real.exp (-a_param / b_step) < 1 := by
    have hcard_ι : ((Finset.univ : Finset ι).card : ℝ) ≤ 2 * Real.exp T := by
      have h1 : (Finset.univ : Finset ι).card = m + Fintype.card V := by
        simp [ι]
      have h2 : ((Finset.univ : Finset ι).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
        rw [h1]; push_cast
        have hmR : (m : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm_le
        linarith only [hmR]
      linarith only [h2, hcardV]
    have hratio_ab : a_param / b_step = T ^ (10 : ℕ) / 4 := by
      dsimp only [a_param, b_step]
      have h1 : T ^ (-10 : ℤ) / T ^ (-20 : ℤ) = T ^ (10 : ℕ) := by
        rw [← zpow_sub₀ hT_pos.ne', ← zpow_natCast]
        norm_num
      rw [div_right_comm, h1]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hT_big : 1 + T < T ^ (10 : ℕ) / 4 := one_add_T_lt_T10_div4 hT_ge
    calc ((Finset.univ : Finset ι).card : ℝ) * Real.exp (-a_param / b_step)
        ≤ (2 * Real.exp T) * Real.exp (-(a_param / b_step)) := by
          rw [neg_div]
          exact mul_le_mul_of_nonneg_right hcard_ι (Real.exp_pos _).le
      _ ≤ (Real.exp 1 * Real.exp T) * Real.exp (-(T ^ (10 : ℕ) / 4)) := by
          rw [hratio_ab]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos T).le) (Real.exp_pos _).le
      _ = Real.exp (1 + T - T ^ (10 : ℕ) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [hT_big])
      _ = 1 := Real.exp_zero
  obtain ⟨ω, hpos_path, hsurv⟩ := hsurv_res hunion
  -- Prove by strong induction on `k < m` that the stopping condition never triggers along `ω`
  have hnever_stop : ∀ (k : ℕ) (hk : k < m), ¬ stopped k (histPrefix ω ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hst
      rcases hst with hge | ⟨idx, hge⟩
      · omega
      · have hsum_le : ∑ s : Fin k, stepVal idx (histPrefix ω ⟨k, hk⟩ s) ≤
            ∑ t : Fin m, Δ idx t.1 (histPrefix ω t) (ω t) := by
          let emb : Fin k ↪ Fin m := ⟨fun s => ⟨s.1, lt_trans s.isLt hk⟩, fun a b h => by
            apply Fin.ext; simpa using congrArg Fin.val h⟩
          have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
          calc ∑ s : Fin k, stepVal idx (histPrefix ω ⟨k, hk⟩ s)
              = ∑ s : Fin k, Δ idx (emb s).1 (histPrefix ω (emb s)) (ω (emb s)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have hns_s : ¬ stopped (emb s).1 (histPrefix ω (emb s)) :=
                  ih s.1 s.isLt (lt_trans s.isLt hk)
                simp only [Δ, hns_s, ↓reduceIte]
                rfl
            _ = ∑ t ∈ Finset.univ.map emb, Δ idx t.1 (histPrefix ω t) (ω t) := by
                rw [Finset.sum_map]
            _ ≤ ∑ t : Fin m, Δ idx t.1 (histPrefix ω t) (ω t) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
                  hΔ_nn idx (Finset.mem_univ _) t.1 _ _
        have hlt := hsurv idx (Finset.mem_univ idx)
        linarith
  -- Extract step-wise positivity of `K` and hence positive `bridgeProb` + acceptance disjointness
  let K := rejectionKernel K_raw stopped Acc
  have hK_step_pos : ∀ t : Fin m, 0 < K t.1 (histPrefix ω t) (ω t) := by
    intro t
    by_contra hle
    push Not at hle
    have h0 : K t.1 (histPrefix ω t) (ω t) = 0 :=
      le_antisymm hle (rejectionKernel_nonneg K_raw stopped Acc hK_nn t.1 _ _)
    have hp0 : pathProb K m ω = 0 := by
      unfold pathProb
      exact Finset.prod_eq_zero (Finset.mem_univ t) h0
    linarith
  have hω_acc : ∀ t : Fin m, ω t ∈ Acc t.1 (histPrefix ω t) ∧ 0 < bridgeProb t (ω t) := by
    intro t
    have hns := hnever_stop t.1 t.isLt
    have hpos := hK_step_pos t
    dsimp only [K] at hpos
    rw [rejectionKernel.eq_def] at hpos
    simp only [hns, ↓reduceIte] at hpos
    by_cases hmem : ω t ∈ Acc t.1 (histPrefix ω t)
    · simp only [hmem, ↓reduceIte] at hpos
      have hden_pos : 0 < ∑ x ∈ Acc t.1 (histPrefix ω t), K_raw t.1 (histPrefix ω t) x :=
        lt_of_lt_of_le (by norm_num) (hacc t.1 (histPrefix ω t) hns)
      have hnum_pos : 0 < K_raw t.1 (histPrefix ω t) (ω t) := (div_pos_iff_of_pos_right hden_pos).mp hpos
      simp only [K_raw, t.isLt, ↓reduceDIte] at hnum_pos
      exact ⟨hmem, hnum_pos⟩
    · simp only [hmem, ↓reduceIte] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (Finset.univ.image (ω i)) (Finset.univ.image (ω j)) := by
    have hlt_disj : ∀ i j : Fin m, i.1 < j.1 →
        Disjoint (Finset.univ.image (ω i)) (Finset.univ.image (ω j)) := by
      intro i j hij
      have hacc_j := (hω_acc j).1
      have hd : Disjoint (Finset.univ.image (ω j)) (usedVerts j.1 (histPrefix ω j)) :=
        (Finset.mem_filter.mp hacc_j).2
      have hsub : Finset.univ.image (ω i) ⊆ usedVerts j.1 (histPrefix ω j) := by
        intro z hz
        refine Finset.mem_biUnion.mpr ⟨⟨i.1, hij⟩, Finset.mem_univ _, ?_⟩
        simpa [histPrefix] using hz
      exact (hd.mono_right hsub).symm
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj i j hlt
    · exact (hlt_disj j i hgt).symm
  have hmass_J : ∀ x : V,
      Spec.rwMass H ℓ x
        (Finset.univ.biUnion (fun i : Fin m => (Finset.univ.image (ω i)).image Subtype.val))
        < T ^ (-10 : ℤ) / 2 := by
    intro x
    have h1 : Spec.rwMass H ℓ x
        (Finset.univ.biUnion (fun i : Fin m => (Finset.univ.image (ω i)).image Subtype.val)) ≤
        ∑ i : Fin m, ∑ v ∈ (Finset.univ.image (ω i)).image Subtype.val, Spec.rwPow H ℓ x v :=
      sum_biUnion_le_of_nonneg Finset.univ _ (fun v => Spec.rwPow H ℓ x v) (l71_rwPow_nonneg H ℓ x)
    have h2 : ∑ i : Fin m, ∑ v ∈ (Finset.univ.image (ω i)).image Subtype.val, Spec.rwPow H ℓ x v =
        ∑ t : Fin m, Δ (Sum.inr x) t.1 (histPrefix ω t) (ω t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hns := hnever_stop t.1 t.isLt
      simp only [Δ, hns, ↓reduceIte, stepVal, ωTest]
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    have hlt := hsurv (Sum.inr x) (Finset.mem_univ _)
    exact lt_of_le_of_lt (h1.trans h2.le) hlt
  exact ⟨ω, fun i => (hω_acc i).2, hdisj, hmass_J⟩

end RejectionSamplingStep

/-! ## Section 4: Main Theorem (`lemma71_of_lemma41`) -/

section MainTheorem

/-- Section 7 Lemma 7.1 (disjoint connections outside `B`): proved from Lemma 4.1 (`h41`)
and Lemma 5.1 (`h51`). -/
theorem lemma71_of_lemma41 (h41 : Spec.Prop_Lemma41) (h51 : Spec.Prop_Lemma51) :
    Spec.Prop_Lemma71 := by
  intro δ ν C_P hδ0 hδ8 hν0 hν hCP
  let θ : ℝ := δ / 20
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ_le : θ ≤ 1 / 40 := by dsimp only [θ]; linarith
  obtain ⟨η₀, C_P_J, d₀_J, hη₀_pos, hη₀_le, hCPJ_ge, hd₀J_ge, hsampleJ⟩ :=
    lemma71_sample_J h41 h51 hδ0 hδ8 hν0 hν hCP
  obtain ⟨d₀_I, hd₀I_ge, hsampleI⟩ := lemma71_sample_I hθ0 hθ_le hη₀_le
  let d₀ : ℕ := max (max d₀_J d₀_I) (max (2 ^ 80) (Nat.ceil ((72 / θ ^ 2) ^ (25 : ℕ))))
  have hd₀_ge16 : 16 ≤ d₀ := le_trans hd₀I_ge (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨η₀, d₀, hη₀_pos, hd₀_ge16, ?_⟩
  intro d hd
  have hd_ge_J : d₀_J ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_ge_I : d₀_I ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_ge_280 : 2 ^ 80 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_ge_b : Nat.ceil ((72 / θ ^ 2) ^ (25 : ℕ)) ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hd_ge64 : 64 ≤ d := le_trans hd₀J_ge hd_ge_J
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨M_g_J, T₀_J, hMgJ_pos, hT₀J_ge, hsampleJ_d⟩ := hsampleJ d hd_ge_J
  let M_g : ℝ := max M_g_J 2000201
  let T₀ : ℝ := max (max T₀_J 4) (max (d : ℝ) (2016 * C_P_J))
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hMgJ_pos (le_max_left _ _)
  have hT₀_ge2 : 2 ≤ T₀ := le_trans (by norm_num : (2 : ℝ) ≤ 4)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨M_g, T₀, hMg_pos, hT₀_ge2, ?_⟩
  intro T hT V _ _ _ H _ L R _ _ B A Pair _ hbip hcard hgirth hCP_H hCB_H hB_mass hB_dir hAB hA_mass hPair
  have hT_ge_J : T₀_J ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_ge4 : 4 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_ge_d : (d : ℝ) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_ge_C : 2016 * C_P_J ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT_pos : 0 < T := by linarith
  -- Enumerate the pairing `Pair` on `A`; handle the trivial case `m = 0` (`A = ∅`) immediately
  obtain ⟨m, pairL, pairR, hm_le, hpair_adj_i, hpair_mem, hpair_ne, hpair_adj, hpair_cover, hpair_disj⟩ :=
    enumerate_pairing hPair
  by_cases hm0 : m = 0
  · subst hm0
    have hA_empty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u huA
      rcases hpair_cover u huA with ⟨i, _⟩
      exact Fin.elim0 i
    refine ⟨⊥, inferInstance, ∅, bot_le, Finset.disjoint_empty_left B, ?_, ?_, ?_, ?_, ?_, ?_,
      SimpleGraph.isAcyclic_bot, ?_, ?_⟩
    · intro u v h; exact False.elim h
    · intro u v h; exact False.elim h
    · intro u hu; rw [hA_empty] at hu; exact False.elim (Finset.notMem_empty u hu)
    · intro u hu; exact False.elim (Finset.notMem_empty u hu)
    · intro u _; simp
    · intro u v huv
      have huA := (hPair.1 u v huv).1
      rw [hA_empty] at huA
      exact False.elim (Finset.notMem_empty u huA)
    · intro x; simp [Spec.rwMass]; linarith
    · intro x; simp [Spec.rwMass]; positivity
  -- Main case: `1 ≤ m`
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  -- Degree bounds on `H` from `ConditionB H L R d (d^(-1/40))`
  have hd_ge280R : (2 : ℝ) ^ (80 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_280
  have hd40_le : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 40 : ℝ) := by
      have h4eq : (4 : ℝ) = ((2 : ℝ) ^ (80 : ℝ)) ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_mul zero_le_two]; norm_num
      rw [h4eq]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hd_ge280R
    rw [Real.rpow_neg hd_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hd_pos _) (by norm_num)]
    linarith
  have hdeg_H : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ) := by
    intro x
    have hdb := hCB_H.degree_bounds hbip (Real.rpow_nonneg hd_pos.le _) (by linarith) x
    have hd40_nn : 0 ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_nonneg hd_pos.le _
    have hlo : (1 / 2 : ℝ) * (d : ℝ) ≤ (d : ℝ) / (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : (1 / 2 : ℝ) * (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      linarith
    have hhi : (d : ℝ) / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 2 * (d : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 : ℝ) ≤ 2 * (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      linarith
    exact ⟨hlo.trans hdb.1, hdb.2.trans hhi⟩
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (by positivity) (hdeg_H x).1
    exact_mod_cast h
  -- Scale parameter estimates for `u = sec6_u d T`, `K = sec6_K d T`, `ℓ = sec6_ell d T`
  let u : ℕ := Spec.sec6_u d T
  let K : ℕ := Spec.sec6_K d T
  let ℓ : ℕ := Spec.sec6_ell d T
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT_pos]
    linarith [Real.exp_one_lt_d9]
  have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
    rw [Real.le_log_iff_exp_le hd_pos]
    have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
    linarith [Real.exp_one_lt_d9]
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hlog_ratio_ge1 : 1 ≤ Real.log T / Real.log (d : ℝ) := by
    rw [one_le_div hlogd_pos]
    exact Real.log_le_log hd_pos hT_ge_d
  have hu_ge : 10000 ≤ u := by
    have h1 : (10000 : ℝ) ≤ 10000 * (Real.log T / Real.log (d : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_left hlog_ratio_ge1 (by norm_num : (0 : ℝ) ≤ 10000)
    have h2 : (10000 : ℝ) ≤ (u : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hu_ge2 : 2 ≤ u := by omega
  have hlogK_ge : 10000 * Real.log T ≤ (u : ℝ) * Real.log (d : ℝ) := by
    have hu_ceil : 10000 * (Real.log T / Real.log (d : ℝ)) ≤ (u : ℝ) := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_right hu_ceil hlogd_pos.le
    have hne : Real.log (d : ℝ) ≠ 0 := hlogd_pos.ne'
    have hcancel : 10000 * (Real.log T / Real.log (d : ℝ)) * Real.log (d : ℝ) = 10000 * Real.log T := by
      field_simp [hne]
    linarith only [h, hcancel]
  have hK_ge_T40 : T ^ (40 : ℕ) ≤ (K : ℝ) := by
    have hlog40 : ((40 : ℕ) : ℝ) * Real.log T ≤ (u : ℝ) * Real.log (d : ℝ) := by
      have : ((40 : ℕ) : ℝ) * Real.log T ≤ 10000 * Real.log T :=
        mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hlogT_ge1])
      exact this.trans hlogK_ge
    have hexp := Real.exp_le_exp.mpr hlog40
    have hL : Real.exp (((40 : ℕ) : ℝ) * Real.log T) = T ^ (40 : ℕ) := by
      rw [Real.exp_nat_mul, Real.exp_log hT_pos]
    have hR : Real.exp ((u : ℝ) * Real.log (d : ℝ)) = (K : ℝ) := by
      rw [Real.exp_nat_mul, Real.exp_log hd_pos]
      simp [K, Spec.sec6_K, u]
    linarith only [hexp, hL, hR]
  have hgirth_J : Spec.girthGt H (Nat.ceil (M_g_J * Real.log T)) := by
    intro v c hc
    have hle : Nat.ceil (M_g_J * Real.log T) ≤ Nat.ceil (M_g * Real.log T) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    exact lt_of_le_of_lt hle (hgirth v c hc)
  have hgirth_2ℓ : Spec.girthGt H (2 * ℓ) := by
    have h2ℓ_le : 2 * ℓ ≤ Nat.ceil (M_g * Real.log T) := by
      have hu_lt : (u : ℝ) < 10000 * (Real.log T / Real.log (d : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hratio_le : Real.log T / Real.log (d : ℝ) ≤ Real.log T :=
        div_le_self (by linarith) hlogd_ge1
      have h2ℓR : ((2 * ℓ : ℕ) : ℝ) ≤ M_g * Real.log T := by
        have h200 : ((2 * ℓ : ℕ) : ℝ) = 200 * (u : ℝ) := by
          simp only [ℓ, Spec.sec6_ell, u]; push_cast; ring
        have hMg_ge : (2000201 : ℝ) ≤ M_g := le_max_right _ _
        rw [h200]
        have h1 : 10000 * (Real.log T / Real.log (d : ℝ)) ≤ 10000 * Real.log T :=
          mul_le_mul_of_nonneg_left hratio_le (by norm_num)
        have h2 : 200 * (u : ℝ) ≤ 2000200 * Real.log T := by linarith
        have h3 : 2000200 * Real.log T ≤ M_g * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        exact h2.trans h3
      exact Nat.le_ceil _ |> fun h => by
        have hnat : ((2 * ℓ : ℕ) : ℝ) ≤ (Nat.ceil (M_g * Real.log T) : ℝ) := h2ℓR.trans h
        exact_mod_cast hnat
    intro v c hc
    exact lt_of_le_of_lt h2ℓ_le (hgirth v c hc)
  -- Step 1: Sample `J` disjoint from `B` via `lemma71_sample_J`
  obtain ⟨J, hJ_ne, hJ_disj_B, hCP_J, hJ_mass⟩ :=
    hsampleJ_d T hT_ge_J H L R B hbip hcard hgirth_J hCP_H hCB_H hB_mass hB_dir
  have : Nonempty J := hJ_ne.to_subtype
  -- Step 2: Sample `I` disjoint from `B ∪ J` via `lemma71_sample_I`
  obtain ⟨I, hI_disj_B, hI_disj_J, hI_mass⟩ :=
    hsampleI d hd_ge_I H B J hdeg_H hJ_disj_B hB_mass (fun x => (hJ_mass x).2)
  -- Step 3: Shortest-path bound `β_ℓ(X_u) ≤ K^(-3)`
  let X := A.biUnion (fun a => Spec.ballFinset H a u)
  have hX_mass : Spec.rwMassLe H ℓ X ((K : ℝ) ^ (-3 : ℤ)) := by
    have h2d_ge2 : (2 : ℝ) ≤ 2 * (d : ℝ) := by
      have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have hstep := rwMass_ball_biUnion_le H (D_max := 2 * (d : ℝ)) (β := (K : ℝ) ^ (-5 : ℤ))
      (u := u) (ℓ := ℓ) (A := A) h2d_ge2
      (by positivity) hdeg_pos (fun v => (hdeg_H v).2) hA_mass
    have h2du_le_K2 : (2 * (d : ℝ)) ^ (u + 1) ≤ (K : ℝ) ^ (2 : ℕ) := by
      have h2u_le : (2 : ℝ) ^ (u + 1) ≤ (d : ℝ) ^ (u - 1) := by
        have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd_ge64
        calc (2 : ℝ) ^ (u + 1)
            ≤ (2 : ℝ) ^ (6 * (u - 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (u - 1) := by rw [pow_mul]
          _ ≤ (d : ℝ) ^ (u - 1) := pow_le_pow_left₀ (by positivity) h64 (u - 1)
      have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by simp [K, Spec.sec6_K, u]
      have hdu : (d : ℝ) ^ (u - 1) * (d : ℝ) = (d : ℝ) ^ u := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
      calc (2 * (d : ℝ)) ^ (u + 1)
          = (2 : ℝ) ^ (u + 1) * (d : ℝ) * (d : ℝ) ^ u := by rw [mul_pow, pow_succ]; ring
        _ ≤ (d : ℝ) ^ (u - 1) * (d : ℝ) * (d : ℝ) ^ u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2u_le hd_pos.le) (by positivity)
        _ = (K : ℝ) ^ (2 : ℕ) := by rw [hdu, hK_eq, sq]
    intro x
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have : 0 < K := pow_pos (by omega) u
      exact_mod_cast this
    calc Spec.rwMass H ℓ x X
        ≤ (2 * (d : ℝ)) ^ (u + 1) * (K : ℝ) ^ (-5 : ℤ) := hstep x
      _ ≤ (K : ℝ) ^ (2 : ℕ) * (K : ℝ) ^ (-5 : ℤ) :=
          mul_le_mul_of_nonneg_right h2du_le_K2 (by positivity)
      _ = (K : ℝ) ^ (-3 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hK_pos.ne']; norm_num
  -- Steps 4-5: Hall `b`-expansion into `I` and `J`, and growth of disjoint depth-`u` trees
  let b : ℕ := Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 50))
  have hb_ge_rpow : (d : ℝ) ^ ((1 : ℝ) / 50) ≤ (b : ℝ) := Nat.le_ceil _
  have hd50_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 50) := by
    have h2eq : (2 : ℝ) = ((2 : ℝ) ^ (50 : ℝ)) ^ ((1 : ℝ) / 50) := by
      rw [← Real.rpow_mul zero_le_two]; norm_num
    rw [h2eq]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have h50 : (2 : ℝ) ^ (50 : ℕ) ≤ (2 : ℝ) ^ (80 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [Real.rpow_natCast] using h50.trans hd_ge280R
  have hb_pos : 0 < b := by
    have : (2 : ℝ) ≤ (b : ℝ) := hd50_ge2.trans hb_ge_rpow
    exact_mod_cast (by linarith : (0 : ℝ) < (b : ℝ))
  have hb_le_exp : (b : ℝ) ≤ (θ ^ 2 / 36) * (d : ℝ) ^ ((3 : ℝ) / 50) := by
    have hb_lt : (b : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 50) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hb_le2 : (b : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 50) := by linarith
    have hd25_ge : 72 / θ ^ 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 25) := by
      have hceil : (72 / θ ^ 2) ^ (25 : ℕ) ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hd_ge_b)
      have hpow := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 25)
      have hL : ((72 / θ ^ 2) ^ (25 : ℕ)) ^ ((1 : ℝ) / 25) = 72 / θ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_right hd25_ge (Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 50))
    have hadd_rpow : (d : ℝ) ^ ((1 : ℝ) / 25) * (d : ℝ) ^ ((1 : ℝ) / 50) = (d : ℝ) ^ ((3 : ℝ) / 50) := by
      rw [← Real.rpow_add hd_pos]; norm_num
    rw [hadd_rpow] at hmul
    have h2le : 2 * (d : ℝ) ^ ((1 : ℝ) / 50) ≤ (θ ^ 2 / 36) * (d : ℝ) ^ ((3 : ℝ) / 50) := by
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ θ ^ 2 / 36 by positivity)
      have hL : θ ^ 2 / 36 * (72 / θ ^ 2 * (d : ℝ) ^ ((1 : ℝ) / 50)) = 2 * (d : ℝ) ^ ((1 : ℝ) / 50) := by
        have hθ2 : θ ^ 2 ≠ 0 := (sq_pos_of_pos hθ0).ne'
        field_simp [hθ2]; ring
      linarith
    exact hb_le2.trans h2le
  have hexpI := lemma71_hall_expansion H (by omega) (by omega : 1 ≤ u) hθ0 hdeg_H
    hX_mass (fun x => (hI_mass x).1) hb_le_exp
  have hexpJ := lemma71_hall_expansion H (by omega) (by omega : 1 ≤ u) hθ0 hdeg_H
    hX_mass (fun x => (hJ_mass x).1) hb_le_exp
  obtain ⟨treeLeaf, treeWalk, htree_path, htree_J, htree_supp, htree_disj, htree_leaf_inj⟩ :=
    lemma71_grow_trees H (by omega : 1 ≤ u) hAB hI_disj_B hJ_disj_B hI_disj_J hexpI hexpJ
  -- Step 6: Lazy random walk bridges on `G := H[J]`
  let G := Spec.induceFinset H J
  let d_min_J : ℝ := (θ / 6) * (d : ℝ)
  let d_max_J : ℝ := 4 * θ * (d : ℝ)
  have hd_minJ_pos : 0 < d_min_J := by dsimp only [d_min_J]; positivity
  have hdeg_J : ∀ x : J, d_min_J ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ d_max_J := by
    intro x
    have hdeg_eq : G.degree x = (H.neighborFinset x.1 ∩ J).card := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H x.1 y.1).mpr ((SimpleGraph.mem_neighborFinset G x y).mp hy), y.2⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hadj, hvJ⟩
        exact ⟨⟨v, hvJ⟩, (SimpleGraph.mem_neighborFinset G x ⟨v, hvJ⟩).mpr
          ((SimpleGraph.mem_neighborFinset H x.1 v).mp hadj), rfl⟩
    rw [hdeg_eq]
    have hjm := hJ_mass x.1
    rw [rwMass_one_eq] at hjm
    have hdx_pos : (0 : ℝ) < (H.degree x.1 : ℝ) := lt_of_lt_of_le (by positivity) (hdeg_H x.1).1
    have hlo : (θ / 3) * (H.degree x.1 : ℝ) ≤ ((H.neighborFinset x.1 ∩ J).card : ℝ) :=
      (le_div_iff₀ hdx_pos).mp hjm.1
    have hhi : ((H.neighborFinset x.1 ∩ J).card : ℝ) ≤ (2 * θ) * (H.degree x.1 : ℝ) :=
      (div_le_iff₀ hdx_pos).mp hjm.2
    have hdh := hdeg_H x.1
    dsimp only [d_min_J, d_max_J]
    constructor
    · have h1 : (θ / 3) * ((1 / 2 : ℝ) * (d : ℝ)) ≤ (θ / 3) * (H.degree x.1 : ℝ) :=
        mul_le_mul_of_nonneg_left hdh.1 (by positivity)
      linarith
    · have h2 : (2 * θ) * (H.degree x.1 : ℝ) ≤ (2 * θ) * (2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hdh.2 (by positivity)
      linarith
  have hcardJ : (Fintype.card J : ℝ) ≤ Real.exp T := by
    have hle : Fintype.card J ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ J
    exact (by exact_mod_cast hle : (Fintype.card J : ℝ) ≤ (Fintype.card V : ℝ)).trans hcard
  let Z_deg : ℝ := ∑ x : J, (G.degree x : ℝ)
  let π_J : J → ℝ := fun x => (G.degree x : ℝ) / Z_deg
  let τ : ℕ := Nat.ceil (8 * C_P_J * T ^ 3)
  have hτ_pos : 0 < τ := by
    have hT3 : (1 : ℝ) ≤ T ^ (3 : ℕ) := one_le_pow₀ (by linarith)
    have h1 : (1 : ℝ) ≤ 8 * C_P_J * T ^ (3 : ℕ) := by
      have hct : (1 : ℝ) ≤ C_P_J * T ^ (3 : ℕ) :=
        (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hCPJ_ge hT3 zero_le_one (by linarith))
      linarith
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast (by linarith : (0 : ℝ) < (τ : ℝ))
  obtain ⟨_, hπ_pos, hL_rev, hmix⟩ :=
    lazy_mixing_of_conditionP G hCPJ_ge hT_ge4 hd_minJ_pos (by dsimp only [d_min_J, d_max_J]; ring_nf; rfl)
      hcardJ hdeg_J hCP_J
  let leafSet : V → Finset J := fun a =>
    if ha : a ∈ A then Finset.univ.image (fun σ : Fin u → Fin b => ⟨treeLeaf a σ, htree_J a ha σ⟩)
    else ∅
  let M : ℕ := b ^ u
  have hM_pos : 0 < M := pow_pos hb_pos u
  have hleaf_card : ∀ a ∈ A, (leafSet a).card = M := by
    intro a ha
    simp only [leafSet, ha, ↓reduceDIte]
    rw [Finset.card_image_of_injective]
    · simp [M]
    · intro σ₁ σ₂ h
      exact (htree_leaf_inj a ha σ₁ a ha σ₂ (congrArg Subtype.val h)).2
  have hleaf_disj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (leafSet a₁) (leafSet a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [leafSet, ha₁, ha₂, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
    rcases hv₁ with ⟨σ₁, hσ₁⟩
    rcases hv₂ with ⟨σ₂, hσ₂⟩
    exact hne (htree_leaf_inj a₁ ha₁ σ₁ a₂ ha₂ σ₂
      ((congrArg Subtype.val hσ₁).trans (congrArg Subtype.val hσ₂).symm)).1
  let leafL : Fin m → Finset J := fun i => leafSet (pairL i)
  let leafR : Fin m → Finset J := fun i => leafSet (pairR i)
  obtain ⟨hbp_nn, hbp_sum, _, hw_sum_z_raw, hw_sum_i_raw⟩ :=
    lazy_bridge_visit_bounds G hM_pos hτ_pos hd_minJ_pos
      (by dsimp only [d_min_J, d_max_J]; ring_nf; rfl)
      hdeg_J (fun _ => rfl) hπ_pos hL_rev hmix leafL leafR
      (fun i => hleaf_card (pairL i) (hpair_mem i).1)
      (fun i => hleaf_card (pairR i) (hpair_mem i).2)
      (fun i j hij => hleaf_disj _ (hpair_mem i).1 _ (hpair_mem j).1 (hpair_disj i j hij).1)
      (fun i j hij => hleaf_disj _ (hpair_mem i).2 _ (hpair_mem j).2 (hpair_disj i j hij).2.2.2)
  -- Quantitative bounds on `M`, `3τ + 1`, and `P^ℓ(x, z)`
  have hM_ge_T40 : T ^ (40 : ℕ) ≤ (M : ℝ) := by
    have h1 : (K : ℝ) ^ ((1 : ℝ) / 50) ≤ (M : ℝ) := by
      have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by simp [K, Spec.sec6_K, u]
      have hM_eq : (M : ℝ) = (b : ℝ) ^ u := by simp [M]
      rw [hK_eq, hM_eq, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      have hmul : (u : ℝ) * ((1 : ℝ) / 50) = ((1 : ℝ) / 50) * (u : ℝ) := mul_comm _ _
      rw [hmul, Real.rpow_mul hd_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hb_ge_rpow u
    have h2 : T ^ (40 : ℕ) ≤ (K : ℝ) ^ ((1 : ℝ) / 50) := by
      have hlog : ((40 : ℕ) : ℝ) * Real.log T ≤ ((1 : ℝ) / 50) * ((u : ℝ) * Real.log (d : ℝ)) := by
        have h40 : ((40 : ℕ) : ℝ) * Real.log T ≤ 200 * Real.log T :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hlogT_ge1])
        have h200 : 200 * Real.log T ≤ ((1 : ℝ) / 50) * ((u : ℝ) * Real.log (d : ℝ)) := by
          linarith only [hlogK_ge]
        exact h40.trans h200
      have hexp := Real.exp_le_exp.mpr hlog
      have hL : Real.exp (((40 : ℕ) : ℝ) * Real.log T) = T ^ (40 : ℕ) := by
        rw [Real.exp_nat_mul, Real.exp_log hT_pos]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by
        have : 0 < K := pow_pos (by omega) u
        exact_mod_cast this
      have hR : Real.exp (((1 : ℝ) / 50) * ((u : ℝ) * Real.log (d : ℝ))) = (K : ℝ) ^ ((1 : ℝ) / 50) := by
        have hK_log : Real.log (K : ℝ) = (u : ℝ) * Real.log (d : ℝ) := by
          have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by simp [K, Spec.sec6_K, u]
          rw [hK_eq, Real.log_pow]
        rw [← hK_log, mul_comm, ← Real.rpow_def_of_pos hK_pos]
      rw [← hL, ← hR]
      exact hexp
    exact h2.trans h1
  have h3τ_le_28 : (3 * τ + 1 : ℝ) ≤ 28 * C_P_J * T ^ (3 : ℕ) := by
    have hτ_lt : (τ : ℝ) < 8 * C_P_J * T ^ (3 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ C_P_J * T ^ (3 : ℕ) := by
      have hT3 : (1 : ℝ) ≤ T ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hT_ge4])
      exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hCPJ_ge hT3 zero_le_one (by linarith only [hCPJ_ge]))
    linarith only [hτ_lt, h1_le]
  have h3τ_le_T10 : ((3 * τ + 1 : ℕ) : ℝ) ≤ T ^ (10 : ℕ) := by
    push_cast
    have h1 : 28 * C_P_J * T ^ (3 : ℕ) ≤ T * T ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hT_ge_C, hCPJ_ge]) (by positivity)
    have h2 : T * T ^ (3 : ℕ) = T ^ (4 : ℕ) := by ring
    have h3 : T ^ (4 : ℕ) ≤ T ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith only [hT_ge4]) (by omega)
    linarith only [h3τ_le_28, h1, h2, h3]
  have hw_sum_i_T30 : ∀ z : J,
      ∑ i : Fin m, (∑ γ : Fin (3 * τ + 1) → J,
        (if γ 0 ∈ leafL i ∧ γ (Fin.last (3 * τ)) ∈ leafR i then
          seqProb (lazyKernel (Spec.rwStep G)) (3 * τ) γ /
            ((M : ℝ) ^ 2 * markovPow (lazyKernel (Spec.rwStep G)) (3 * τ) (γ 0) (γ (Fin.last (3 * τ))))
        else 0) * (if z ∈ Finset.univ.image γ then 1 else 0)) ≤ T ^ (-30 : ℤ) := by
    intro z
    have h1 := hw_sum_i_raw z
    have hnum : 72 * (3 * τ + 1 : ℝ) ≤ T ^ (4 : ℕ) := by
      have h2 : 72 * (3 * τ + 1 : ℝ) ≤ (2016 * C_P_J) * T ^ (3 : ℕ) := by linarith only [h3τ_le_28]
      have h3 : (2016 * C_P_J) * T ^ (3 : ℕ) ≤ T * T ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right hT_ge_C (by positivity)
      have h4 : T * T ^ (3 : ℕ) = T ^ (4 : ℕ) := by ring
      linarith only [h2, h3, h4]
    have hT4_le_10 : T ^ (4 : ℕ) ≤ T ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith only [hT_ge4]) (by omega)
    have hdiv : 72 * ((3 * τ + 1 : ℝ) / (M : ℝ)) ≤ T ^ (-30 : ℤ) := by
      have hrew : 72 * ((3 * τ + 1 : ℝ) / (M : ℝ)) = (72 * (3 * τ + 1 : ℝ)) / (M : ℝ) := by ring
      rw [hrew]
      calc (72 * (3 * τ + 1 : ℝ)) / (M : ℝ)
          ≤ T ^ (10 : ℕ) / (M : ℝ) := div_le_div_of_nonneg_right (hnum.trans hT4_le_10) (by positivity)
        _ ≤ T ^ (10 : ℕ) / T ^ (40 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge_T40
        _ = T ^ (-30 : ℤ) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hT_pos.ne']; norm_num
    exact h1.trans hdiv
  have hPℓ_le : ∀ x : V, ∀ z : J, Spec.rwPow H ℓ x z.1 ≤ T ^ (-30 : ℤ) := by
    intro x z
    have hd_minH : (1 : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) := by
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      linarith only [h2d]
    have htree := rwPow_le_of_girthGt hbip hd_minH hgirth_2ℓ (fun v => (hdeg_H v).1) x z.1
    have hbase : 2 / Real.sqrt ((1 / 2 : ℝ) * (d : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt ((1 / 2 : ℝ) * (d : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hrp_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hd_pos _
      rw [Real.rpow_neg hd_pos.le, div_le_iff₀ hsq_pos, inv_mul_eq_div, le_div_iff₀ hrp_pos]
      have hsq : (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) ≤ (Real.sqrt ((1 / 2 : ℝ) * (d : ℝ))) ^ (2 : ℕ) := by
        rw [Real.sq_sqrt (by positivity), mul_pow]
        have hrp2 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
        rw [hrp2]
        have h8 : (8 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
          have h8eq : (8 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h8eq]
          exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hd_ge64) (by norm_num)
        have hm := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 2))
        have hadd : (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) := by
          rw [← Real.rpow_add hd_pos]; norm_num
        rw [hadd] at hm
        linarith only [hm]
      exact le_of_sq_le_sq hsq hsq_pos.le
    have hpow : (2 / Real.sqrt ((1 / 2 : ℝ) * (d : ℝ))) ^ ℓ ≤ (K : ℝ) ^ (-25 : ℤ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase ℓ
      have h2 : ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ ℓ = (K : ℝ) ^ (-25 : ℤ) := by
        have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by simp [K, Spec.sec6_K, u]
        rw [hK_eq, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul hd_pos.le]
        congr 1
        simp only [ℓ, Spec.sec6_ell, u]
        push_cast; ring
      exact h1.trans h2.le
    exact htree.trans (hpow.trans (K_neg25_le_T_neg30 hT_ge4 hK_ge_T40))
  -- Step 7: Sequential rejection sampling yields pairwise disjoint lazy bridges `ω`
  let L_J := lazyKernel (Spec.rwStep G)
  let bridgeProb : Fin m → (Fin (3 * τ + 1) → J) → ℝ := fun i γ =>
    if γ 0 ∈ leafL i ∧ γ (Fin.last (3 * τ)) ∈ leafR i then
      seqProb L_J (3 * τ) γ / ((M : ℝ) ^ 2 * markovPow L_J (3 * τ) (γ 0) (γ (Fin.last (3 * τ))))
    else 0
  obtain ⟨ω, hω_pos, hω_disj, hω_mass⟩ :=
    lemma71_rejection_sample_bridges H hT_ge4 hm_le hcard bridgeProb hbp_nn hbp_sum
      (fun i => (hw_sum_z_raw i).trans (by exact_mod_cast h3τ_le_T10))
      hw_sum_i_T30 h3τ_le_T10 hPℓ_le hdeg_pos
  -- Step 8: Extract simple paths in `H[J]`, glue to root-to-leaf tree paths, and take union
  have hω_end_seq : ∀ i : Fin m,
      (ω i) 0 ∈ leafL i ∧ (ω i) (Fin.last (3 * τ)) ∈ leafR i ∧ 0 < seqProb L_J (3 * τ) (ω i) := by
    intro i
    have hp := hω_pos i
    dsimp only [bridgeProb] at hp
    by_cases hmem : (ω i) 0 ∈ leafL i ∧ (ω i) (Fin.last (3 * τ)) ∈ leafR i
    · simp only [hmem.1, hmem.2, and_self, ↓reduceIte] at hp
      have hden_pos : 0 < (M : ℝ) ^ 2 * markovPow L_J (3 * τ) ((ω i) 0) ((ω i) (Fin.last (3 * τ))) := by
        have hmp := (hmix (3 * τ) (by omega) ((ω i) 0) ((ω i) (Fin.last (3 * τ)))).1
        have hπ := hπ_pos ((ω i) (Fin.last (3 * τ)))
        have hmp_pos : 0 < markovPow L_J (3 * τ) ((ω i) 0) ((ω i) (Fin.last (3 * τ))) := by
          linarith only [hmp, hπ]
        positivity
      exact ⟨hmem.1, hmem.2, (div_pos_iff_of_pos_right hden_pos).mp hp⟩
    · simp only [hmem, ↓reduceIte] at hp
      exact absurd hp (lt_irrefl 0)
  have hσL_ex : ∀ i : Fin m, ∃ σ : Fin u → Fin b, treeLeaf (pairL i) σ = ((ω i) 0).1 := by
    intro i
    have hmem := (hω_end_seq i).1
    simp only [leafL, leafSet, (hpair_mem i).1, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨σ, hσ⟩
    exact ⟨σ, congrArg Subtype.val hσ⟩
  have hσR_ex : ∀ i : Fin m, ∃ σ : Fin u → Fin b, treeLeaf (pairR i) σ = ((ω i) (Fin.last (3 * τ))).1 := by
    intro i
    have hmem := (hω_end_seq i).2.1
    simp only [leafR, leafSet, (hpair_mem i).2, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨σ, hσ⟩
    exact ⟨σ, congrArg Subtype.val hσ⟩
  let σL : Fin m → Fin u → Fin b := fun i => Classical.choose (hσL_ex i)
  let σR : Fin m → Fin u → Fin b := fun i => Classical.choose (hσR_ex i)
  have hσL_eq : ∀ i : Fin m, treeLeaf (pairL i) (σL i) = ((ω i) 0).1 :=
    fun i => Classical.choose_spec (hσL_ex i)
  have hσR_eq : ∀ i : Fin m, treeLeaf (pairR i) (σR i) = ((ω i) (Fin.last (3 * τ))).1 :=
    fun i => Classical.choose_spec (hσR_ex i)
  have hbr_ex : ∀ i : Fin m, ∃ br : G.Walk ((ω i) 0) ((ω i) (Fin.last (3 * τ))),
      br.IsPath ∧ ∀ v ∈ br.support, v ∈ Finset.univ.image (ω i) :=
    fun i => walk_of_lazy_seqProb_pos G (3 * τ) (ω i) (hω_end_seq i).2.2
  let brG : ∀ i : Fin m, G.Walk ((ω i) 0) ((ω i) (Fin.last (3 * τ))) :=
    fun i => Classical.choose (hbr_ex i)
  have hbrG_path : ∀ i : Fin m, (brG i).IsPath := fun i => (Classical.choose_spec (hbr_ex i)).1
  have hbrG_supp : ∀ i : Fin m, ∀ v ∈ (brG i).support, v ∈ Finset.univ.image (ω i) :=
    fun i => (Classical.choose_spec (hbr_ex i)).2
  let liftG : G →g H := ⟨Subtype.val, fun h => h⟩
  let brH : ∀ i : Fin m, H.Walk ((ω i) 0).1 ((ω i) (Fin.last (3 * τ))).1 :=
    fun i => (brG i).map liftG
  have hbrH_path : ∀ i : Fin m, (brH i).IsPath := fun i => (hbrG_path i).map Subtype.val_injective
  have hbrH_supp : ∀ i : Fin m, ∀ z ∈ (brH i).support,
      z ∈ (Finset.univ.image (ω i)).image Subtype.val := by
    intro i z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨v, hv, rfl⟩
    exact Finset.mem_image.mpr ⟨v, hbrG_supp i v hv, rfl⟩
  have hbrH_J : ∀ i : Fin m, ∀ z ∈ (brH i).support, z ∈ J := by
    intro i z hz
    rcases Finset.mem_image.mp (hbrH_supp i z hz) with ⟨v, _, rfl⟩
    exact v.2
  let pL : ∀ i : Fin m, H.Walk (pairL i) ((ω i) 0).1 :=
    fun i => (treeWalk (pairL i) (σL i)).copy rfl (hσL_eq i)
  let pR : ∀ i : Fin m, H.Walk ((ω i) (Fin.last (3 * τ))).1 (pairR i) :=
    fun i => ((treeWalk (pairR i) (σR i)).copy rfl (hσR_eq i)).reverse
  let fullPath : ∀ i : Fin m, H.Walk (pairL i) (pairR i) :=
    fun i => (pL i).append ((brH i).append (pR i))
  have hpL_supp : ∀ i z, z ∈ (pL i).support ↔ z ∈ (treeWalk (pairL i) (σL i)).support := by
    intro i z; simp [pL]
  have hpR_supp : ∀ i z, z ∈ (pR i).support ↔ z ∈ (treeWalk (pairR i) (σR i)).support := by
    intro i z; simp [pR]
  have hpL_J_eq : ∀ i z, z ∈ (pL i).support → z ∈ J → z = ((ω i) 0).1 := by
    intro i z hz hzJ
    rcases htree_supp (pairL i) (hpair_mem i).1 (σL i) z ((hpL_supp i z).mp hz) with rfl | ⟨hzI, _⟩ | rfl
    · exact absurd (hAB (hpair_mem i).1) (Finset.disjoint_left.mp hJ_disj_B hzJ)
    · exact absurd hzJ (Finset.disjoint_left.mp hI_disj_J hzI)
    · exact hσL_eq i
  have hpR_J_eq : ∀ i z, z ∈ (pR i).support → z ∈ J → z = ((ω i) (Fin.last (3 * τ))).1 := by
    intro i z hz hzJ
    rcases htree_supp (pairR i) (hpair_mem i).2 (σR i) z ((hpR_supp i z).mp hz) with rfl | ⟨hzI, _⟩ | rfl
    · exact absurd (hAB (hpair_mem i).2) (Finset.disjoint_left.mp hJ_disj_B hzJ)
    · exact absurd hzJ (Finset.disjoint_left.mp hI_disj_J hzI)
    · exact hσR_eq i
  have hpath_isPath : ∀ i : Fin m, (fullPath i).IsPath := by
    intro i
    have hpL_path : (pL i).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (htree_path (pairL i) (hpair_mem i).1 (σL i)).1.support_nodup
    have hpR_path : (pR i).IsPath := by
      have h1 : ((treeWalk (pairR i) (σR i)).copy rfl (hσR_eq i)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact (htree_path (pairR i) (hpair_mem i).2 (σR i)).1.support_nodup
      exact h1.reverse
    refine isPath_append_bridge H (p₁ := pL i) (bridge := brH i) (p₂ := pR i) hpL_path (hbrH_path i) hpR_path ?_ ?_ ?_
    · intro z hzL hzR
      exact htree_disj (pairL i) (hpair_mem i).1 (pairR i) (hpair_mem i).2 (hpair_ne i)
        (σL i) (σR i) z ((hpL_supp i z).mp hzL) ((hpR_supp i z).mp hzR)
    · intro z hzB hzL
      exact hpL_J_eq i z hzL (hbrH_J i z hzB)
    · intro z hzB hzR
      exact hpR_J_eq i z hzR (hbrH_J i z hzB)
  have hpath_len : ∀ i : Fin m, 2 ≤ (fullPath i).length := by
    intro i
    have hLlen : (pL i).length = u := by
      simpa [pL] using (htree_path (pairL i) (hpair_mem i).1 (σL i)).2
    have hRlen : (pR i).length = u := by
      simpa [pR] using (htree_path (pairR i) (hpair_mem i).2 (σR i)).2
    have htot : (fullPath i).length = (pL i).length + ((brH i).length + (pR i).length) := by
      simp [fullPath]
    omega
  have hpath_disj : ∀ i j : Fin m, i ≠ j → ∀ z, z ∈ (fullPath i).support → z ∉ (fullPath j).support := by
    intro i j hij z hzi hzj
    have hdj := hpair_disj i j hij
    have hωd : Disjoint ((Finset.univ.image (ω i)).image Subtype.val)
        ((Finset.univ.image (ω j)).image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
      have : x₁ = x₂ := Subtype.ext hEq.symm
      subst this
      exact Finset.disjoint_left.mp (hω_disj i j hij) hx₁ hx₂
    rw [support_append_bridge] at hzi hzj
    rcases hzi with hzLi | hzBi | hzRi <;> rcases hzj with hzLj | hzBj | hzRj
    · exact htree_disj _ (hpair_mem i).1 _ (hpair_mem j).1 hdj.1 _ _ z
        ((hpL_supp i z).mp hzLi) ((hpL_supp j z).mp hzLj)
    · have hzEq := hpL_J_eq i z hzLi (hbrH_J j z hzBj)
      have hz_in_i : z ∈ (Finset.univ.image (ω i)).image Subtype.val :=
        Finset.mem_image.mpr ⟨(ω i) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, hzEq.symm⟩
      exact Finset.disjoint_left.mp hωd hz_in_i (hbrH_supp j z hzBj)
    · exact htree_disj _ (hpair_mem i).1 _ (hpair_mem j).2 hdj.2.1 _ _ z
        ((hpL_supp i z).mp hzLi) ((hpR_supp j z).mp hzRj)
    · have hzEq := hpL_J_eq j z hzLj (hbrH_J i z hzBi)
      have hz_in_j : z ∈ (Finset.univ.image (ω j)).image Subtype.val :=
        Finset.mem_image.mpr ⟨(ω j) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, hzEq.symm⟩
      exact Finset.disjoint_left.mp hωd (hbrH_supp i z hzBi) hz_in_j
    · exact Finset.disjoint_left.mp hωd (hbrH_supp i z hzBi) (hbrH_supp j z hzBj)
    · have hzEq := hpR_J_eq j z hzRj (hbrH_J i z hzBi)
      have hz_in_j : z ∈ (Finset.univ.image (ω j)).image Subtype.val :=
        Finset.mem_image.mpr ⟨(ω j) (Fin.last (3 * τ)),
          Finset.mem_image.mpr ⟨Fin.last (3 * τ), Finset.mem_univ _, rfl⟩, hzEq.symm⟩
      exact Finset.disjoint_left.mp hωd (hbrH_supp i z hzBi) hz_in_j
    · exact htree_disj _ (hpair_mem i).2 _ (hpair_mem j).1 hdj.2.2.1 _ _ z
        ((hpR_supp i z).mp hzRi) ((hpL_supp j z).mp hzLj)
    · have hzEq := hpR_J_eq i z hzRi (hbrH_J j z hzBj)
      have hz_in_i : z ∈ (Finset.univ.image (ω i)).image Subtype.val :=
        Finset.mem_image.mpr ⟨(ω i) (Fin.last (3 * τ)),
          Finset.mem_image.mpr ⟨Fin.last (3 * τ), Finset.mem_univ _, rfl⟩, hzEq.symm⟩
      exact Finset.disjoint_left.mp hωd hz_in_i (hbrH_supp j z hzBj)
    · exact htree_disj _ (hpair_mem i).2 _ (hpair_mem j).2 hdj.2.2.2 _ _ z
        ((hpR_supp i z).mp hzRi) ((hpR_supp j z).mp hzRj)
  let Z_J : Finset V :=
    Finset.univ.biUnion (fun i : Fin m => (Finset.univ.image (ω i)).image Subtype.val)
  have hpath_int_props : ∀ i : Fin m, ∀ z ∈ (fullPath i).support,
      z ≠ pairL i → z ≠ pairR i → (z ∈ I ∪ J) ∧ (z ∈ X ∪ Z_J) := by
    intro i z hz hL hR
    rw [support_append_bridge] at hz
    rcases hz with hzL | hzB | hzR
    · rcases htree_supp (pairL i) (hpair_mem i).1 (σL i) z ((hpL_supp i z).mp hzL) with rfl | ⟨hzI, hzX⟩ | rfl
      · exact absurd rfl hL
      · exact ⟨Finset.mem_union_left J hzI, Finset.mem_union_left Z_J hzX⟩
      · refine ⟨Finset.mem_union_right I (htree_J (pairL i) (hpair_mem i).1 (σL i)),
          Finset.mem_union_right X ?_⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        exact Finset.mem_image.mpr ⟨(ω i) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, (hσL_eq i).symm⟩
    · exact ⟨Finset.mem_union_right I (hbrH_J i z hzB),
        Finset.mem_union_right X (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbrH_supp i z hzB⟩)⟩
    · rcases htree_supp (pairR i) (hpair_mem i).2 (σR i) z ((hpR_supp i z).mp hzR) with rfl | ⟨hzI, hzX⟩ | rfl
      · exact absurd rfl hR
      · exact ⟨Finset.mem_union_left J hzI, Finset.mem_union_left Z_J hzX⟩
      · refine ⟨Finset.mem_union_right I (htree_J (pairR i) (hpair_mem i).2 (σR i)),
          Finset.mem_union_right X ?_⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        exact Finset.mem_image.mpr ⟨(ω i) (Fin.last (3 * τ)),
          Finset.mem_image.mpr ⟨Fin.last (3 * τ), Finset.mem_univ _, rfl⟩, (hσR_eq i).symm⟩
  have hpath_int_B : ∀ i : Fin m, ∀ z ∈ (fullPath i).support, z ≠ pairL i → z ≠ pairR i → z ∉ B := by
    intro i z hz hL hR
    rcases Finset.mem_union.mp (hpath_int_props i z hz hL hR).1 with hzI | hzJ
    · exact Finset.disjoint_left.mp hI_disj_B hzI
    · exact Finset.disjoint_left.mp hJ_disj_B hzJ
  obtain ⟨hQ_le_H, hZ_disj_B, hQ_supp, hQ_noAA, hdeg_A, hdeg_Z, hdeg_out, hreach, hacyc, hZ_char⟩ :=
    disjoint_paths_union_spec H Pair hAB pairL pairR hpair_mem hpair_adj hpair_cover
      fullPath hpath_isPath hpath_len hpath_disj hpath_int_B
  let Q : SimpleGraph V :=
    { Adj := fun u v => ∃ i : Fin m, (walkGraph (fullPath i)).Adj u v
      symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
      loopless := ⟨fun _ ⟨_i, hi⟩ => hi.ne rfl⟩ }
  let Z : Finset V :=
    (Finset.univ.biUnion (fun i : Fin m => (fullPath i).support.toFinset)) \ A
  have hZ_sub_IJ : Z ⊆ I ∪ J := by
    intro z hz
    rcases hZ_char z hz with ⟨i, hzi, hL, hR⟩
    exact (hpath_int_props i z hzi hL hR).1
  have hZ_sub_XZJ : Z ⊆ X ∪ Z_J := by
    intro z hz
    rcases hZ_char z hz with ⟨i, hzi, hL, hR⟩
    exact (hpath_int_props i z hzi hL hR).2
  have hZ_mass1 : ∀ x : V, Spec.rwMass H 1 x Z ≤ δ := by
    intro x
    calc Spec.rwMass H 1 x Z
        ≤ Spec.rwMass H 1 x (I ∪ J) := l71_rwMass_mono H 1 x hZ_sub_IJ
      _ ≤ Spec.rwMass H 1 x I + Spec.rwMass H 1 x J := l71_rwMass_union_le H 1 x I J
      _ ≤ 2 * θ + 2 * θ := add_le_add (hI_mass x).2 (hJ_mass x).2
      _ ≤ δ := by dsimp only [θ]; linarith only [hδ0]
  have hZ_mass_ℓ : Spec.rwMassLe H ℓ Z (T ^ (-10 : ℤ)) := by
    intro x
    have hK3_le : (K : ℝ) ^ (-3 : ℤ) ≤ T ^ (-10 : ℤ) / 2 :=
      K_neg3_le_half_T_neg10 hT_ge4 hK_ge_T40
    calc Spec.rwMass H ℓ x Z
        ≤ Spec.rwMass H ℓ x (X ∪ Z_J) := l71_rwMass_mono H ℓ x hZ_sub_XZJ
      _ ≤ Spec.rwMass H ℓ x X + Spec.rwMass H ℓ x Z_J := l71_rwMass_union_le H ℓ x X Z_J
      _ ≤ (K : ℝ) ^ (-3 : ℤ) + T ^ (-10 : ℤ) / 2 := add_le_add (hX_mass x) (hω_mass x).le
      _ ≤ T ^ (-10 : ℤ) / 2 + T ^ (-10 : ℤ) / 2 := add_le_add hK3_le le_rfl
      _ = T ^ (-10 : ℤ) := by ring
  exact ⟨Q, inferInstance, Z, hQ_le_H, hZ_disj_B, hQ_supp, hQ_noAA,
    hdeg_A, hdeg_Z, hdeg_out, hreach, hacyc, hZ_mass1, hZ_mass_ℓ⟩

end MainTheorem

end Conjectures.Erdos.P585
