import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefWalkBounds
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleBase

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 4: `BadSelf` Bound -/

/-- Helper bounding a 3-segment forced-bit sum over `rhoT w₂ w₁ ≤ 1` when the middle segment has
uniform bound `B_mid` and EITHER initial segment or suffix has uniform bound `B_out`. -/
private lemma sum_ball1_three_seg_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β B_mid B_out : ℝ} (hβ : 0 < β) (hBm : 0 ≤ B_mid) (hBo : 0 ≤ B_out)
    (s₁ s₂ s₃ : Fin (numLayers d N)) (K₁ K₂ K₃ : ℕ) (u v : Tor d L)
    (f₁ f₂ : Tor d L → Tor d L) (hf₁ : Function.Bijective f₁)
    (hmid : ∀ w₁ w₂ : Tor d L, rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ ≤ B_mid)
    (hout : (∀ w₁ : Tor d L, rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u ≤ B_out) ∨
            (∀ w₂ : Tor d L, rwSegMat (L := L) hd β s₃ K₃ v w₂ ≤ B_out)) :
    (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
      rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u *
      rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ *
      rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
    (3 : ℝ) ^ d * B_mid * B_out := by
  have hS1 := rwSegMat_doubly_stoch hL hd hN hβ s₁ K₁
  have hS2 := rwSegMat_doubly_stoch hL hd hN hβ s₂ K₂
  have hS3 := rwSegMat_doubly_stoch hL hd hN hβ s₃ K₃
  rcases hout with hpre | hsuf
  · -- Prefix bounded by `B_out`; collapse `w₁` to `3^d` and sum `w₂` via row-stochasticity of `S3`:
    have hrew : (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
        rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u *
        rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ *
        rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
        ∑ w₂ : Tor d L, ∑ w₁ ∈ Finset.univ.filter (fun w => rhoT w w₂ ≤ 1),
          B_out * B_mid * rwSegMat (L := L) hd β s₃ K₃ v w₂ := by
      have h1 : (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
          rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u *
          rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ *
          rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
          ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
            B_out * B_mid * rwSegMat (L := L) hd β s₃ K₃ v w₂ :=
        Finset.sum_le_sum (fun w₁ _ => Finset.sum_le_sum (fun w₂ _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hpre w₁) (hmid w₁ w₂) (hS2.1 _ _) hBo) (hS3.1 _ _)))
      refine h1.trans_eq ?_
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w₂ _; apply Finset.sum_congr rfl; intro w₁ _
      rw [rhoT_symm w₂ w₁]
    refine hrew.trans ?_
    have hper : ∀ w₂ : Tor d L, (∑ _w₁ ∈ Finset.univ.filter (fun w => rhoT w w₂ ≤ 1),
        B_out * B_mid * rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
        ((3 : ℝ) ^ d * B_mid * B_out) * rwSegMat (L := L) hd β s₃ K₃ v w₂ := by
      intro w₂; rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ball1_card_le w₂)
        (mul_nonneg (mul_nonneg hBo hBm) (hS3.1 _ _))).trans_eq (by ring)
    refine (Finset.sum_le_sum (fun w₂ _ => hper w₂)).trans ?_
    rw [← Finset.mul_sum, hS3.2.1 v, mul_one]
  · -- Suffix bounded by `B_out`; collapse `w₂` to `3^d` and sum `w₁` via bijection `f₁` + col-stochasticity of `S1`:
    have h1 : (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
        rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u *
        rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ *
        rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
        ∑ w₁ : Tor d L, ((3 : ℝ) ^ d * B_mid * B_out) * rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u := by
      apply Finset.sum_le_sum; intro w₁ _
      have h2 : (∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
          rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u *
          rwSegMat (L := L) hd β s₂ K₂ (f₂ w₂) w₁ *
          rwSegMat (L := L) hd β s₃ K₃ v w₂) ≤
          ∑ _w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
            rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u * B_mid * B_out :=
        Finset.sum_le_sum (fun w₂ _ =>
          mul_le_mul (mul_le_mul_of_nonneg_left (hmid w₁ w₂) (hS1.1 _ _)) (hsuf w₂) (hS3.1 _ _)
            (mul_nonneg (hS1.1 _ _) hBm))
      refine h2.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ball1_card_le w₁)
        (mul_nonneg (mul_nonneg (hS1.1 _ _) hBm) hBo)).trans_eq (by ring)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have hbij : (∑ w₁ : Tor d L, rwSegMat (L := L) hd β s₁ K₁ (f₁ w₁) u) =
        ∑ w : Tor d L, rwSegMat (L := L) hd β s₁ K₁ w u :=
      Fintype.sum_bijective f₁ hf₁ _ _ (fun _ => rfl)
    rw [hbij, hS1.2.2 u, mul_one]

/-- Single-track self-intersection bound for a fixed lap count `k` (`1 ≤ k ≤ N_ent`). -/
private lemma single_track_self_collision_le {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k : ℕ} (h4rh : 4 * r_h ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N_ent)
    (u v : Tor d L) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    (∑ b : Fin (midLen d N r_h k) → Bool,
      if midWalk hL (by omega) hN r_h u b (midLen d N r_h k) le_rfl = v ∧
          ∃ t₁ t₂ : Fin (midLen d N r_h k), t₁ < t₂ ∧
            midSw hL (by omega) hN r_h u b t₁ = midSw hL (by omega) hN r_h u b t₂ then
        singleMidMass β N b else 0) ≤
    (5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
      ((k : ℝ) * β) ^ (-s) * ((N_ent : ℝ) * β ^ (1 - s)) := by
  intro s Z C_s
  have hd : 0 < d := by omega
  have hβpos : 0 < β := by linarith
  have hN2 : 2 ≤ N := by
    have h1 : 2 * β ≤ (N : ℝ) := by
      have := (mul_le_mul_of_nonneg_right h2βN (Nat.cast_nonneg N))
      rw [mul_div_assoc', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at this
      exact this
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  let K := midLen d N r_h k
  have hK_le : K ≤ N_ent * numLayers d N :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN)
  -- Helper: uniform `rwSegMat` bound when length `M` satisfies `q * d * N ≤ 4 * M`:
  have hbd_len8 : ∀ (q M : ℕ) (hq1 : 1 ≤ q) (hMle : M ≤ N_ent * numLayers d N)
      (hMge : q * (d * N) ≤ 4 * M) (s₀ : Fin (numLayers d N)) (x y : Tor d L),
      rwSegMat (L := L) hd β s₀ M y x ≤ C_s * ((q : ℝ) * β) ^ (-s) := by
    intro q M hq1 hMle hMge s₀ x y
    have ht_R : ((q : ℝ) * β) / 8 ≤ (M : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
      have hMR : ((q * (d * N) : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by
        have : ((q * (d * N) : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast hMge
        push_cast at this ⊢; linarith
      have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
      have hdiv := mul_le_mul_of_nonneg_right hMR (show 0 ≤ β / (8 * (d : ℝ) * (N : ℝ)) by positivity)
      refine le_trans ?_ (hdiv.trans_eq ?_)
      · push_cast; field_simp [hdn.ne']; linarith
      · push_cast; field_simp [hdn.ne']; ring
    have ht2 : (2 : ℝ) ≤ ((q : ℝ) * β) / 8 := by
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith only [hqR, hβ16]
    have h := rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
      s₀ hMle ht2 ht_R x y
    refine h.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 8),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul]
    dsimp only [C_s, s]; ring
  -- Any self-intersection `t₁ < t₂` has `t₂ - t₁ = ℓ * S` for some `ℓ ∈ Ioo 0 k`:
  have hdecomp : ∀ b : Fin K → Bool,
      (∃ t₁ t₂ : Fin K, t₁ < t₂ ∧ midSw hL hd hN r_h u b t₁ = midSw hL hd hN r_h u b t₂) →
      ∃ ℓ ∈ Finset.Ioo 0 k, ∃ t : ℕ, ∃ ht : t < K - ℓ * numLayers d N,
        rhoT (midWalk hL hd hN r_h u b t (by omega))
          (midWalk hL hd hN r_h u b (t + ℓ * numLayers d N) (by omega)) ≤ 1 := by
    intro b ⟨t₁, t₂, hlt, heq⟩
    obtain ⟨hlay, hrho⟩ := edgeSwOf_eq_imp hL hd heq
    have hmod := congrArg Fin.val hlay
    simp only [midLayer] at hmod
    have hdiff_mod : (t₂.val - t₁.val) % numLayers d N = 0 := by
      have hlt' : t₁.val < t₂.val := hlt
      have h1 : (2 * d * r_h + t₂.val) = (2 * d * r_h + t₁.val) + (t₂.val - t₁.val) := by omega
      have hdvd : numLayers d N ∣ (t₂.val - t₁.val) := by
        have hcong : (2 * d * r_h + t₁.val) ≡ (2 * d * r_h + t₂.val) [MOD numLayers d N] := hmod
        have := Nat.ModEq.dvd hcong
        have hsub : ((2 * d * r_h + t₂.val : ℕ) : ℤ) - ((2 * d * r_h + t₁.val : ℕ) : ℤ) =
            ((t₂.val - t₁.val : ℕ) : ℤ) := by omega
        rw [hsub] at this
        exact Int.ofNat_dvd.mp this
      exact Nat.mod_eq_zero_of_dvd hdvd
    let ℓ := (t₂.val - t₁.val) / numLayers d N
    have hmul : ℓ * numLayers d N = t₂.val - t₁.val := by
      have := Nat.div_add_mod (t₂.val - t₁.val) (numLayers d N)
      rw [hdiff_mod, Nat.add_zero, mul_comm] at this; exact this
    have hℓ_pos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hℓ0, zero_mul] at hmul; have : t₁.val < t₂.val := hlt; omega
    have hℓ_lt : ℓ < k := by
      have ht2_lt : t₂.val < k * numLayers d N := lt_of_lt_of_le t₂.isLt (Nat.sub_le _ _)
      have : ℓ * numLayers d N < k * numLayers d N := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have ht2_eq : t₁.val + ℓ * numLayers d N = t₂.val := by
      have : t₁.val < t₂.val := hlt; omega
    refine ⟨ℓ, Finset.mem_Ioo.mpr ⟨hℓ_pos, hℓ_lt⟩, t₁.val, by have := t₂.isLt; omega, ?_⟩
    have hwalk_eq : midWalk hL hd hN r_h u b (t₁.val + ℓ * numLayers d N) (by have := t₂.isLt; omega) =
        midWalk hL hd hN r_h u b t₂.val (le_of_lt t₂.isLt) := by
      have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
          midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      exact haux _ _ _ _ ht2_eq
    rw [hwalk_eq]; exact hrho
  -- Union bound over `ℓ ∈ Ioo 0 k`:
  have hsub_ℓ : (∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ t₁ t₂ : Fin K, t₁ < t₂ ∧ midSw hL hd hN r_h u b t₁ = midSw hL hd hN r_h u b t₂ then
          singleMidMass β N b else 0) ≤
      ∑ ℓ ∈ Finset.Ioo 0 k, ∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ t : Fin (K - ℓ * numLayers d N),
              rhoT (midWalk hL hd hN r_h u b t.val (by omega))
                (midWalk hL hd hN r_h u b (t.val + ℓ * numLayers d N) (by omega)) ≤ 1 then
          singleMidMass β N b else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro b _
    split_ifs with h
    · obtain ⟨ℓ, hℓ, t, ht, hrho⟩ := hdecomp b h.2
      have hter := Finset.single_le_sum (f := fun ℓ' =>
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ t' : Fin (K - ℓ' * numLayers d N),
              rhoT (midWalk hL hd hN r_h u b t'.val (by omega))
                (midWalk hL hd hN r_h u b (t'.val + ℓ' * numLayers d N) (by omega)) ≤ 1 then
          singleMidMass β N b else 0)
        (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl) hℓ
      rw [ite_eq_left ⟨h.1, ⟨⟨t, ht⟩, hrho⟩⟩] at hter
      exact hter
    · exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl)
  -- Per-lag `ℓ ∈ Ioo 0 k` bound via first-contact decomposition:
  have hper_ℓ : ∀ ℓ ∈ Finset.Ioo 0 k,
      (∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ t : Fin (K - ℓ * numLayers d N),
              rhoT (midWalk hL hd hN r_h u b t.val (by omega))
                (midWalk hL hd hN r_h u b (t.val + ℓ * numLayers d N) (by omega)) ≤ 1 then
          singleMidMass β N b else 0) ≤
      (5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * β ^ (-2 * s) * ((N_ent : ℝ) * β)) *
        ((ℓ : ℝ) ^ (-s) * ((k - ℓ : ℕ) : ℝ) ^ (-s)) := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Ioo.mp hℓ).1
    have hℓk : ℓ < k := (Finset.mem_Ioo.mp hℓ).2
    have hkℓ1 : 1 ≤ k - ℓ := by omega
    let L_ov := K - ℓ * numLayers d N
    have hLov_ge : (k - ℓ) * (d * N) ≤ L_ov := by
      dsimp only [L_ov, K]; unfold midLen numLayers
      have h1 : ℓ * (2 * d * N) + (k - ℓ) * (2 * d * N) = k * (2 * d * N) := by
        rw [← add_mul, Nat.add_sub_of_le (le_of_lt hℓk)]
      have h2 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
      have h3 : d * N ≤ (k - ℓ) * (d * N) := Nat.le_mul_of_pos_left _ hkℓ1
      have h4 : (k - ℓ) * (2 * d * N) = 2 * ((k - ℓ) * (d * N)) := by ring
      omega
    have hLov_pos : 0 < L_ov := by
      have : 0 < (k - ℓ) * (d * N) := by positivity
      omega
    let E0 : (Fin K → Bool) → Prop := fun b =>
      midWalk hL hd hN r_h u b K le_rfl = v ∧
        rhoT (midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega)) u ≤ 1
    let E1 : Fin L_ov → (Fin K → Bool) → Prop := fun t b =>
      t.val + 1 < L_ov ∧ b ⟨t.val, by omega⟩ = true ∧ midWalk hL hd hN r_h u b K le_rfl = v ∧
        rhoT (midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega))
          (midWalk hL hd hN r_h u b (t.val + 1) (by omega)) ≤ 1
    let E2 : Fin L_ov → (Fin K → Bool) → Prop := fun t b =>
      t.val + 1 < L_ov ∧ b ⟨t.val + ℓ * numLayers d N, by omega⟩ = true ∧
        midWalk hL hd hN r_h u b K le_rfl = v ∧
        rhoT (midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega))
          (midWalk hL hd hN r_h u b (t.val + 1) (by omega)) ≤ 1
    have hfirst : ∀ b : Fin K → Bool,
        midWalk hL hd hN r_h u b K le_rfl = v ∧
          (∃ t : Fin L_ov, rhoT (midWalk hL hd hN r_h u b t.val (by omega))
            (midWalk hL hd hN r_h u b (t.val + ℓ * numLayers d N) (by omega)) ≤ 1) →
        E0 b ∨ (∃ t : Fin L_ov, E1 t b) ∨ (∃ t : Fin L_ov, E2 t b) := by
      rintro b ⟨hvend, t, ht⟩
      have hex : ∃ n : ℕ, ∃ hn : n < L_ov,
          rhoT (midWalk hL hd hN r_h u b n (by omega))
            (midWalk hL hd hN r_h u b (n + ℓ * numLayers d N) (by omega)) ≤ 1 :=
        ⟨t.val, t.isLt, ht⟩
      have hspec := Nat.find_spec hex
      generalize ht0_def : Nat.find hex = t₀ at hspec
      obtain ⟨ht0_lt, ht0_rho⟩ := hspec
      cases t₀ with
      | zero =>
        left
        have haux0 : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
            midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
          rintro _ _ _ _ rfl; rfl
        rw [haux0 (0 + ℓ * numLayers d N) (ℓ * numLayers d N) _ _ (zero_add _)] at ht0_rho
        exact ⟨hvend, by rw [rhoT_symm]; exact ht0_rho⟩
      | succ t' =>
        have ht'_lt : t' < L_ov := by omega
        have hnot_prev : ¬ (rhoT (midWalk hL hd hN r_h u b t' (by omega))
            (midWalk hL hd hN r_h u b (t' + ℓ * numLayers d N) (by omega)) ≤ 1) := by
          intro hprev; have hle := Nat.find_min' hex ⟨ht'_lt, hprev⟩; rw [ht0_def] at hle; omega
        by_cases hb1 : b ⟨t', by omega⟩ = true
        · right; left
          refine ⟨⟨t', ht'_lt⟩, by omega, hb1, hvend, ?_⟩
          rw [rhoT_symm]; exact ht0_rho
        · right; right
          have hb2 : b ⟨t' + ℓ * numLayers d N, by omega⟩ = true := by
            by_contra hbf
            have h1f : b ⟨t', by omega⟩ = false := Bool.eq_false_iff.mpr hb1
            have h2f : b ⟨t' + ℓ * numLayers d N, by omega⟩ = false := Bool.eq_false_iff.mpr hbf
            have hw1 : midWalk hL hd hN r_h u b (t' + 1) (by omega) =
                midWalk hL hd hN r_h u b t' (by omega) := by simp [midWalk, h1f]
            have hw2 : midWalk hL hd hN r_h u b (t' + 1 + ℓ * numLayers d N) (by omega) =
                midWalk hL hd hN r_h u b (t' + ℓ * numLayers d N) (by omega) := by
              have haux : ∀ (m : ℕ) (hm : m ≤ K), m = (t' + ℓ * numLayers d N) + 1 →
                  midWalk hL hd hN r_h u b m hm = midWalk hL hd hN r_h u b (t' + ℓ * numLayers d N) (by omega) := by
                rintro _ _ rfl; simp [midWalk, h2f]
              exact haux _ _ (by omega)
            apply hnot_prev; rw [← hw1, ← hw2]; exact ht0_rho
          refine ⟨⟨t', ht'_lt⟩, by omega, hb2, hvend, ?_⟩
          rw [rhoT_symm]; exact ht0_rho
    have hsplit : (∑ b : Fin K → Bool,
          if midWalk hL hd hN r_h u b K le_rfl = v ∧
              ∃ t : Fin L_ov, rhoT (midWalk hL hd hN r_h u b t.val (by omega))
                (midWalk hL hd hN r_h u b (t.val + ℓ * numLayers d N) (by omega)) ≤ 1 then
            singleMidMass β N b else 0) ≤
        (∑ b : Fin K → Bool, if E0 b then singleMidMass β N b else 0) +
        (∑ t : Fin L_ov, ∑ b : Fin K → Bool, if E1 t b then singleMidMass β N b else 0) +
        (∑ t : Fin L_ov, ∑ b : Fin K → Bool, if E2 t b then singleMidMass β N b else 0) := by
      conv_rhs =>
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t b => if E1 t b then singleMidMass β N b else 0),
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t b => if E2 t b then singleMidMass β N b else 0),
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b _
      have hnn := singleMidMass_nonneg hβpos hN b
      have hs1_nn : 0 ≤ ∑ t : Fin L_ov, if E1 t b then singleMidMass β N b else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)
      have hs2_nn : 0 ≤ ∑ t : Fin L_ov, if E2 t b then singleMidMass β N b else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)
      have h0_nn : 0 ≤ if E0 b then singleMidMass β N b else 0 := by split_ifs; exact hnn; exact le_rfl
      by_cases h : midWalk hL hd hN r_h u b K le_rfl = v ∧
          ∃ t : Fin L_ov, rhoT (midWalk hL hd hN r_h u b t.val (by omega))
            (midWalk hL hd hN r_h u b (t.val + ℓ * numLayers d N) (by omega)) ≤ 1
      · rw [ite_eq_left h]
        rcases hfirst b h with h0 | ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ite_eq_left h0]; linarith only [hs1_nn, hs2_nn]
        · have hter := Finset.single_le_sum (f := fun t : Fin L_ov => if E1 t b then singleMidMass β N b else 0)
            (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ t)
          rw [ite_eq_left ht] at hter; linarith only [hter, h0_nn, hs2_nn]
        · have hter := Finset.single_le_sum (f := fun t : Fin L_ov => if E2 t b then singleMidMass β N b else 0)
            (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ t)
          rw [ite_eq_left ht] at hter; linarith only [hter, h0_nn, hs1_nn]
      · rw [ite_eq_right h]; linarith only [h0_nn, hs1_nn, hs2_nn]
    -- Part 0 (`E0`):
    have hE0 : (∑ b : Fin K → Bool, if E0 b then singleMidMass β N b else 0) ≤
        (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
      let ballu := Finset.univ.filter (fun w : Tor d L => rhoT w u ≤ 1)
      have hrew : (∑ b : Fin K → Bool, if E0 b then singleMidMass β N b else 0) =
          ∑ w ∈ ballu, ∑ b : Fin K → Bool,
            if midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega) = w ∧
               midWalk hL hd hN r_h u b K le_rfl = v then
              singleMidMass β N b else 0 := by
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        by_cases h : E0 b
        · simp only [h, ite_true]
          rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega))]
          · simp [h.1]
          · intro w _ hw; rw [ite_eq_right (fun hc => hw hc.1.symm)]
          · intro hnot
            have hmem : midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega) ∈ ballu :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
            exact absurd hmem hnot
        · simp only [h, ite_false]; symm; apply Finset.sum_eq_zero; intro w hw
          have hnot : ¬ (midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega) = w ∧
              midWalk hL hd hN r_h u b K le_rfl = v) := by
            rintro ⟨hw_eq, hv⟩; apply h; exact ⟨hv, hw_eq ▸ (Finset.mem_filter.mp hw).2⟩
          simp [hnot]
      rw [hrew]
      have hpt : ∀ w ∈ ballu, (∑ b : Fin K → Bool,
          if midWalk hL hd hN r_h u b (ℓ * numLayers d N) (by omega) = w ∧
             midWalk hL hd hN r_h u b K le_rfl = v then singleMidMass β N b else 0) ≤
          C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
        intro w _
        rw [sum_singleMidMass_at_time hL hd hN β (by omega)]
        have h1 := hbd_len8 ℓ (ℓ * numLayers d N) hℓ1 (Nat.mul_le_mul_right _ (by omega))
          (by unfold numLayers; nlinarith) (midLayer hd hN r_h 0) u w
        have h2 := hbd_len8 (k - ℓ) L_ov hkℓ1 ((Nat.sub_le _ _).trans hK_le) (by linarith)
          (midLayer hd hN r_h (ℓ * numLayers d N)) w v
        exact (mul_le_mul h1 h2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v w) (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ball1_card_le u) (by positivity)).trans_eq (by ring)
    -- Helper bound for each `t` in `E1` and `E2`:
    have hE1_t : ∀ t : Fin L_ov,
        (∑ b : Fin K → Bool, if E1 t b then singleMidMass β N b else 0) ≤
        pEdge β N * (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
      intro t
      by_cases htl : t.val + 1 < L_ov
      · let t₁ := t.val
        let t₂ := t.val + ℓ * numLayers d N
        have h12 : t₁ < t₂ := by
          have : 0 < ℓ * numLayers d N := by unfold numLayers; positivity
          omega
        have ht2K : t₂ < K := by dsimp only [t₂, L_ov] at htl ⊢; omega
        have hrew : (∑ b : Fin K → Bool, if E1 t b then singleMidMass β N b else 0) =
            ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
              ∑ b : Fin K → Bool,
                if b ⟨t₁, by omega⟩ = true ∧
                   midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
                   midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧
                   midWalk hL hd hN r_h u b K le_rfl = v then
                  singleMidMass β N b else 0 := by
          conv_rhs =>
            arg 2; ext w₁; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          by_cases h : E1 t b
          · simp only [h, ite_true]
            set W1 := midWalk hL hd hN r_h u b (t₁ + 1) (by omega)
            set W2 := midWalk hL hd hN r_h u b (t₂ + 1) ht2K
            rw [Finset.sum_eq_single W1]
            · rw [Finset.sum_eq_single W2]
              · rw [ite_eq_left ⟨h.2.1, rfl, rfl, h.2.2.1⟩]
              · intro w₂ _ hw2; rw [ite_eq_right (fun hc => hw2 hc.2.2.1.symm)]
              · intro hnot
                have hrho : rhoT W2 W1 ≤ 1 := by
                  have hW2eq : W2 = midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega) := by
                    have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
                        midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
                      rintro _ _ _ _ rfl; rfl
                    exact haux _ _ _ _ (by omega)
                  rw [hW2eq]; exact h.2.2.2
                have hmem : W2 ∈ Finset.univ.filter (fun w => rhoT w W1 ≤ 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrho⟩
                exact absurd hmem hnot
            · intro w₁ _ hw1; apply Finset.sum_eq_zero; intro w₂ _; rw [ite_eq_right (fun hc => hw1 hc.2.1.symm)]
            · intro hnot; exact absurd (Finset.mem_univ W1) hnot
          · simp only [h, ite_false]; symm
            apply Finset.sum_eq_zero; intro w₁ _; apply Finset.sum_eq_zero; intro w₂ hw2
            have hnot : ¬ (b ⟨t₁, by omega⟩ = true ∧ midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
                midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧ midWalk hL hd hN r_h u b K le_rfl = v) := by
              rintro ⟨hb, hw1, hw2', hv⟩; apply h
              refine ⟨htl, hb, hv, ?_⟩
              have hW2eq : midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega) = w₂ := by
                rw [← hw2']
                have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
                    midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
                  rintro _ _ _ _ rfl; rfl
                exact haux _ _ _ _ (by omega)
              rw [hW2eq, hw1]; exact (Finset.mem_filter.mp hw2).2
            simp [hnot]
        rw [hrew]
        have hbit1 : ∀ w₁ w₂ : Tor d L, (∑ b : Fin K → Bool,
            if b ⟨t₁, by omega⟩ = true ∧ midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
               midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧ midWalk hL hd hN r_h u b K le_rfl = v then
              singleMidMass β N b else 0) =
            pEdge β N * (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₁
                (mate (layerM hd (midLayer hd hN r_h t₁)) w₁) u *
              (rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - t₁) w₂ w₁ *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂)) := fun w₁ w₂ => by
          rw [sum_singleMidMass_two_times_bit1 hL hd hN β (by omega) u w₁ w₂ v h12 ht2K]; ring
        simp_rw [hbit1]
        have hp_pull : ∀ (f : Tor d L → Tor d L → ℝ),
            (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1), pEdge β N * f w₁ w₂) =
            pEdge β N * ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1), f w₁ w₂ :=
          fun f => by simp_rw [← Finset.mul_sum]
        rw [hp_pull]
        have hmid_bd : ∀ w₁ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - t₁) w₂ w₁ ≤
              C_s * ((ℓ : ℝ) * β) ^ (-s) := fun w₁ w₂ =>
          hbd_len8 ℓ (t₂ - t₁) hℓ1 (by omega) (by
            dsimp only [t₁, t₂]; unfold numLayers
            rw [Nat.add_sub_cancel_left]
            have h2 : ℓ * (2 * d * N) = 2 * (ℓ * (d * N)) := by ring
            omega) _ w₁ w₂
        have hsum_out : (k - ℓ) * (d * N) ≤ 4 * t₁ ∨ (k - ℓ) * (d * N) ≤ 4 * (K - (t₂ + 1)) := by
          have htot : t₁ + (K - (t₂ + 1)) = L_ov - 1 := by dsimp only [t₁, t₂, L_ov]; omega
          have hdn2 : 2 ≤ (k - ℓ) * (d * N) := by
            have : 2 ≤ d * N := by nlinarith
            exact this.trans (Nat.le_mul_of_pos_left _ hkℓ1)
          omega
        have hout_bd : (∀ w₁ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₁
              (mate (layerM hd (midLayer hd hN r_h t₁)) w₁) u ≤ C_s * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)) ∨
            (∀ w₂ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ ≤
              C_s * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)) := by
          rcases hsum_out with hL1 | hR1
          · exact Or.inl (fun w₁ => hbd_len8 (k - ℓ) t₁ hkℓ1 (by omega) hL1 _ u _)
          · exact Or.inr (fun w₂ => hbd_len8 (k - ℓ) (K - (t₂ + 1)) hkℓ1 ((Nat.sub_le _ _).trans hK_le) hR1 _ w₂ v)
        have hbij_mate : Function.Bijective (fun w₁ : Tor d L => mate (layerM hd (midLayer hd hN r_h t₁)) w₁) :=
          Function.Involutive.bijective (mate_invol hL _)
        have h3 := sum_ball1_three_seg_le hL hd hN hβpos (by positivity) (by positivity)
          (midLayer hd hN r_h 0) (midLayer hd hN r_h (t₁ + 1)) (midLayer hd hN r_h (t₂ + 1))
          t₁ (t₂ - t₁) (K - (t₂ + 1)) u v
          (fun w₁ => mate (layerM hd (midLayer hd hN r_h t₁)) w₁) id hbij_mate hmid_bd hout_bd
        have hrew3 : (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₁ (mate (layerM hd (midLayer hd hN r_h t₁)) w₁) u *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - t₁) w₂ w₁ *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂)) =
            ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₁ (mate (layerM hd (midLayer hd hN r_h t₁)) w₁) u *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - t₁) w₂ w₁ *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm))
        rw [hrew3]
        exact (mul_le_mul_of_nonneg_left h3 (pEdge_pos hβpos hN).le).trans_eq (by ring)
      · have h0 : (∑ b : Fin K → Bool, if E1 t b then singleMidMass β N b else 0) = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [E1, htl]
        rw [h0]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le (by positivity))
          (by positivity)) (by positivity)) (by positivity)
    have hE2_t : ∀ t : Fin L_ov,
        (∑ b : Fin K → Bool, if E2 t b then singleMidMass β N b else 0) ≤
        pEdge β N * (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
      intro t
      by_cases htl : t.val + 1 < L_ov
      · let t₁ := t.val
        let t₂ := t.val + ℓ * numLayers d N
        have h12 : t₁ < t₂ := by
          have : 0 < ℓ * numLayers d N := by unfold numLayers; positivity
          omega
        have ht2K : t₂ < K := by dsimp only [t₂, L_ov] at htl ⊢; omega
        have hrew : (∑ b : Fin K → Bool, if E2 t b then singleMidMass β N b else 0) =
            ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
              ∑ b : Fin K → Bool,
                if b ⟨t₂, ht2K⟩ = true ∧
                   midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
                   midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧
                   midWalk hL hd hN r_h u b K le_rfl = v then
                  singleMidMass β N b else 0 := by
          conv_rhs =>
            arg 2; ext w₁; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          by_cases h : E2 t b
          · simp only [h, ite_true]
            set W1 := midWalk hL hd hN r_h u b (t₁ + 1) (by omega)
            set W2 := midWalk hL hd hN r_h u b (t₂ + 1) ht2K
            rw [Finset.sum_eq_single W1]
            · rw [Finset.sum_eq_single W2]
              · rw [ite_eq_left ⟨h.2.1, rfl, rfl, h.2.2.1⟩]
              · intro w₂ _ hw2; rw [ite_eq_right (fun hc => hw2 hc.2.2.1.symm)]
              · intro hnot
                have hrho : rhoT W2 W1 ≤ 1 := by
                  have hW2eq : W2 = midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega) := by
                    have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
                        midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
                      rintro _ _ _ _ rfl; rfl
                    exact haux _ _ _ _ (by omega)
                  rw [hW2eq]; exact h.2.2.2
                have hmem : W2 ∈ Finset.univ.filter (fun w => rhoT w W1 ≤ 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrho⟩
                exact absurd hmem hnot
            · intro w₁ _ hw1; apply Finset.sum_eq_zero; intro w₂ _; rw [ite_eq_right (fun hc => hw1 hc.2.1.symm)]
            · intro hnot; exact absurd (Finset.mem_univ W1) hnot
          · simp only [h, ite_false]; symm
            apply Finset.sum_eq_zero; intro w₁ _; apply Finset.sum_eq_zero; intro w₂ hw2
            have hnot : ¬ (b ⟨t₂, ht2K⟩ = true ∧ midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
                midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧ midWalk hL hd hN r_h u b K le_rfl = v) := by
              rintro ⟨hb, hw1, hw2', hv⟩; apply h
              refine ⟨htl, hb, hv, ?_⟩
              have hW2eq : midWalk hL hd hN r_h u b (t.val + 1 + ℓ * numLayers d N) (by omega) = w₂ := by
                rw [← hw2']
                have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
                    midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
                  rintro _ _ _ _ rfl; rfl
                exact haux _ _ _ _ (by omega)
              rw [hW2eq, hw1]; exact (Finset.mem_filter.mp hw2).2
            simp [hnot]
        rw [hrew]
        have hbit2 : ∀ w₁ w₂ : Tor d L, (∑ b : Fin K → Bool,
            if b ⟨t₂, ht2K⟩ = true ∧ midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
               midWalk hL hd hN r_h u b (t₂ + 1) ht2K = w₂ ∧ midWalk hL hd hN r_h u b K le_rfl = v then
              singleMidMass β N b else 0) =
            pEdge β N * (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (t₁ + 1) w₁ u *
              (rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - (t₁ + 1))
                (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) w₁ *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂)) := fun w₁ w₂ => by
          rw [sum_singleMidMass_two_times_bit2 hL hd hN β (by omega) u w₁ w₂ v h12 ht2K]; ring
        simp_rw [hbit2]
        have hp_pull : ∀ (f : Tor d L → Tor d L → ℝ),
            (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1), pEdge β N * f w₁ w₂) =
            pEdge β N * ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1), f w₁ w₂ :=
          fun f => by simp_rw [← Finset.mul_sum]
        rw [hp_pull]
        have hmid_bd : ∀ w₁ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - (t₁ + 1))
              (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) w₁ ≤ C_s * ((ℓ : ℝ) * β) ^ (-s) := fun w₁ w₂ =>
          hbd_len8 ℓ (t₂ - (t₁ + 1)) hℓ1 (by omega) (by
            dsimp only [t₁, t₂]; unfold numLayers
            have hsub : t.val + ℓ * (2 * d * N) - (t.val + 1) = ℓ * (2 * d * N) - 1 := by omega
            have h2 : ℓ * (2 * d * N) = 2 * (ℓ * (d * N)) := by ring
            have : 2 ≤ ℓ * (d * N) := by
              have : 2 ≤ d * N := by nlinarith
              exact this.trans (Nat.le_mul_of_pos_left _ hℓ1)
            omega) _ w₁ _
        have hsum_out : (k - ℓ) * (d * N) ≤ 4 * (t₁ + 1) ∨ (k - ℓ) * (d * N) ≤ 4 * (K - (t₂ + 1)) := by
          have htot : (t₁ + 1) + (K - (t₂ + 1)) = L_ov := by dsimp only [t₁, t₂, L_ov]; omega
          omega
        have hout_bd : (∀ w₁ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (t₁ + 1) w₁ u ≤
              C_s * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)) ∨
            (∀ w₂ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ ≤
              C_s * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)) := by
          rcases hsum_out with hL1 | hR1
          · exact Or.inl (fun w₁ => hbd_len8 (k - ℓ) (t₁ + 1) hkℓ1 (by omega) hL1 _ u w₁)
          · exact Or.inr (fun w₂ => hbd_len8 (k - ℓ) (K - (t₂ + 1)) hkℓ1 ((Nat.sub_le _ _).trans hK_le) hR1 _ w₂ v)
        have h3 := sum_ball1_three_seg_le hL hd hN hβpos (by positivity) (by positivity)
          (midLayer hd hN r_h 0) (midLayer hd hN r_h (t₁ + 1)) (midLayer hd hN r_h (t₂ + 1))
          (t₁ + 1) (t₂ - (t₁ + 1)) (K - (t₂ + 1)) u v
          id (fun w₂ => mate (layerM hd (midLayer hd hN r_h t₂)) w₂) Function.bijective_id hmid_bd hout_bd
        have hrew3 : (∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (t₁ + 1) w₁ u *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - (t₁ + 1))
              (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) w₁ *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂)) =
            ∑ w₁ : Tor d L, ∑ w₂ ∈ Finset.univ.filter (fun w => rhoT w w₁ ≤ 1),
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (t₁ + 1) w₁ u *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - (t₁ + 1))
                (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) w₁ *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm))
        rw [hrew3]
        exact (mul_le_mul_of_nonneg_left h3 (pEdge_pos hβpos hN).le).trans_eq (by ring)
      · have h0 : (∑ b : Fin K → Bool, if E2 t b then singleMidMass β N b else 0) = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [E2, htl]
        rw [h0]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le (by positivity))
          (by positivity)) (by positivity)) (by positivity)
    have hLov_p : (L_ov : ℝ) * pEdge β N ≤ 2 * (d : ℝ) * (N_ent : ℝ) * β := by
      have hLov_le : L_ov ≤ N_ent * (2 * d * N) := (Nat.sub_le _ _).trans (by
        change K ≤ N_ent * numLayers d N; exact hK_le)
      have h1 : (L_ov : ℝ) ≤ (N_ent : ℝ) * (2 * (d : ℝ) * (N : ℝ)) := by
        have : (L_ov : ℝ) ≤ ((N_ent * (2 * d * N) : ℕ) : ℝ) := by exact_mod_cast hLov_le
        push_cast at this; linarith
      have hp : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
      refine (mul_le_mul h1 hp (pEdge_pos hβpos hN).le (by positivity)).trans_eq ?_
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNne]
    have hE1_sum : (∑ t : Fin L_ov, ∑ b : Fin K → Bool, if E1 t b then singleMidMass β N b else 0) ≤
        (2 * (d : ℝ) * (N_ent : ℝ) * β) * (3 : ℝ) ^ d * C_s ^ 2 *
          ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
      refine (Finset.sum_le_sum (fun t _ => hE1_t t)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hLov_p
        (show 0 ≤ (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) by positivity)
      linarith only [hmul]
    have hE2_sum : (∑ t : Fin L_ov, ∑ b : Fin K → Bool, if E2 t b then singleMidMass β N b else 0) ≤
        (2 * (d : ℝ) * (N_ent : ℝ) * β) * (3 : ℝ) ^ d * C_s ^ 2 *
          ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) := by
      refine (Finset.sum_le_sum (fun t _ => hE2_t t)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hLov_p
        (show 0 ≤ (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) by positivity)
      linarith only [hmul]
    refine (hsplit.trans (add_le_add (add_le_add hE0 hE1_sum) hE2_sum)).trans ?_
    have h1_le : (1 : ℝ) ≤ (d : ℝ) * (N_ent : ℝ) * β := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hN1 : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hNent1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hN1) (by linarith only [hβ16])
    have hcomb : (1 + 2 * (d : ℝ) * (N_ent : ℝ) * β + 2 * (d : ℝ) * (N_ent : ℝ) * β) ≤
        5 * (d : ℝ) * (N_ent : ℝ) * β := by linarith
    have hpow_fac : ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) =
        β ^ (-2 * s) * ((ℓ : ℝ) ^ (-s) * ((k - ℓ : ℕ) : ℝ) ^ (-s)) := by
      rw [Real.mul_rpow (Nat.cast_nonneg ℓ) hβpos.le,
          Real.mul_rpow (Nat.cast_nonneg (k - ℓ)) hβpos.le]
      have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by rw [← Real.rpow_add hβpos]; congr 1; ring
      calc (ℓ : ℝ) ^ (-s) * β ^ (-s) * (((k - ℓ : ℕ) : ℝ) ^ (-s) * β ^ (-s))
          = (β ^ (-s) * β ^ (-s)) * ((ℓ : ℝ) ^ (-s) * ((k - ℓ : ℕ) : ℝ) ^ (-s)) := by ring
        _ = β ^ (-2 * s) * ((ℓ : ℝ) ^ (-s) * ((k - ℓ : ℕ) : ℝ) ^ (-s)) := by rw [hβ2]
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (show 0 ≤ (3 : ℝ) ^ d * C_s ^ 2 * (((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)) by positivity)
    calc (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) +
          2 * (d : ℝ) * (N_ent : ℝ) * β * (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s) +
          2 * (d : ℝ) * (N_ent : ℝ) * β * (3 : ℝ) ^ d * C_s ^ 2 * ((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s)
        = (1 + 2 * (d : ℝ) * (N_ent : ℝ) * β + 2 * (d : ℝ) * (N_ent : ℝ) * β) *
            ((3 : ℝ) ^ d * C_s ^ 2 * (((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s))) := by ring
      _ ≤ (5 * (d : ℝ) * (N_ent : ℝ) * β) *
            ((3 : ℝ) ^ d * C_s ^ 2 * (((ℓ : ℝ) * β) ^ (-s) * (((k - ℓ : ℕ) : ℝ) * β) ^ (-s))) := hmul
      _ = 5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * β ^ (-2 * s) * ((N_ent : ℝ) * β) *
            ((ℓ : ℝ) ^ (-s) * ((k - ℓ : ℕ) : ℝ) ^ (-s)) := by rw [hpow_fac]; ring
  refine hsub_ℓ.trans ((Finset.sum_le_sum hper_ℓ).trans ?_)
  rw [← Finset.mul_sum]
  have hconv := sum_Ioo_rpow_conv_le hd3 k hk1
  refine (mul_le_mul_of_nonneg_left hconv (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg k) hβpos.le]
  have hβ_split : β ^ (-2 * s) * β = β ^ (-s) * β ^ (1 - s) := by
    rw [show β ^ (-2 * s) * β = β ^ (-2 * s) * β ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
  calc 5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * β ^ (-2 * s) * ((N_ent : ℝ) * β) *
        ((2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s))
      = 5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z *
        (k : ℝ) ^ (-s) * (N_ent : ℝ) * (β ^ (-2 * s) * β) := by ring
    _ = 5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z *
        (k : ℝ) ^ (-s) * (N_ent : ℝ) * (β ^ (-s) * β ^ (1 - s)) := by rw [hβ_split]
    _ = 5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z *
        ((k : ℝ) ^ (-s) * β ^ (-s)) * ((N_ent : ℝ) * β ^ (1 - s)) := by ring

/-- Bound on `MatchEnd ∧ ∃ a, ∃ t₁ < t₂, midSw a t₁ = midSw a t₂` at fixed `j ∈ lapTuples A₀ N_ent`. -/
lemma refBad_self_at_j {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (a : ↥A₀) (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ m * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) * β ^ (1 - s)) := by
  intro s Z C_tr C_s
  have hβpos : 0 < β := by linarith
  have hunion_a : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (a : ↥A₀) (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ∑ a : ↥A₀, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωL _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωR _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro B _
    split_ifs with h
    · obtain ⟨hm, a₀, t₁, t₂, hlt, heq⟩ := h
      have := Finset.single_le_sum (f := fun a : ↥A₀ =>
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
              (midBitMass_nonneg hβpos hN _ _ _ _)
          · exact le_rfl) (Finset.mem_univ a₀)
      simpa [hm, show ∃ t₁ t₂, t₁ < t₂ ∧ midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) t₁ =
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) t₂ from ⟨t₁, t₂, hlt, heq⟩] using this
    · exact Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
            (midBitMass_nonneg hβpos hN _ _ _ _)
        · exact le_rfl)
  have hper_a : ∀ a : ↥A₀,
      (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      (5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ m * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) * β ^ (1 - s)) := by
    intro a
    have hja := (mem_lapTuples.mp hj).1 a
    have hpeel := refBadMass_single_track_le hd3 hd hL hL4 hN hNent1 (by linarith only [hβ16]) h2βN hL_tail herr hr1 hrN h4rh
      hAm φ₀ hj a (fun ωL _ b => ∃ t₁ t₂ : Fin (midLen d N r_h (j a)), t₁ < t₂ ∧
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₁ =
          midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₂)
    dsimp only at hpeel
    have hpeel_clean : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ∃ (t₁ t₂ : Fin (midLen d N r_h (j a))), t₁ < t₂ ∧
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ =
                  midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   ∃ t₁ t₂ : Fin (midLen d N r_h (j a)), t₁ < t₂ ∧
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₁ =
                       midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₂ then
                  singleMidMass β N b else 0 := by
      refine le_trans (le_of_eq ?_) (hpeel.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          Finset.sum_congr rfl fun B _ => ite_dec_irrel
      · refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          congrArg _ (Finset.sum_congr rfl fun b _ => ite_dec_irrel))
    refine hpeel_clean.trans ?_
    have havg : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR *
            ∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                  vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                 ∃ t₁ t₂ : Fin (midLen d N r_h (j a)), t₁ < t₂ ∧
                   midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₁ =
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t₂ then
                singleMidMass β N b else 0) ≤
        (5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
          ((j a : ℝ) * β) ^ (-s) * ((N_ent : ℝ) * β ^ (1 - s)) := by
      refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
        mul_le_mul_of_nonneg_left
          (single_track_self_collision_le (L := L) hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr h4rh hja.1 hja.2
            (uEnd hL hd hN r_h ωL a.1) (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1)))
          (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))).trans_eq ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
      rw [sum_edgeMass_eq_one (L := L), one_mul]
    have hprod_nn : 0 ≤ C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    refine (mul_le_mul_of_nonneg_left havg hprod_nn).trans_eq ?_
    have hprod_a : ((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) =
        ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) :=
      Finset.mul_prod_erase Finset.univ (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s)) (Finset.mem_univ a)
    calc C_tr ^ m * (∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ((5 * (d : ℝ) * (3 : ℝ) ^ d * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
            ((j a : ℝ) * β) ^ (-s) * ((N_ent : ℝ) * β ^ (1 - s)))
        = (5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ m * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
          (((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ((N_ent : ℝ) * β ^ (1 - s)) := by ring
      _ = (5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ m * C_s ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
          (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * ((N_ent : ℝ) * β ^ (1 - s)) := by rw [hprod_a]
  refine hunion_a.trans ((Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  exact (mul_le_mul_of_nonneg_right hAmR (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))) (by positivity))).trans_eq (by ring)

end
end TothPRG
