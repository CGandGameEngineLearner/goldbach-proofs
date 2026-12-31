import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoParticleNash
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealLoc
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadCasesA
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadCasesB
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefLoc

/-!
# Reference Bad-Contact Master Bound (§16.5)

Assembles `RefLoc` + `RefBadCasesA` + `RefBadCasesB` to prove `ref_bad_contact_bound`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

section
variable {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} {r : ℕ}
    {A : Finset (Tor d L)} {j : ↥A → ℕ}
    {G : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    {ι : Type*} {S : Finset ι}

private lemma coverProof {P : Prop}
    {E : P → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ h : P, refMassAt β r A j (fun x y z => G x y z ∧ E h x y z) ≤ M) :
    refMassAt β r A j (fun x y z => G x y z ∧ ∃ h : P, E h x y z) ≤ M := by
  by_cases h : P
  · refine le_trans ?_ (hf h)
    exact refMassAt_mono hβ hN r A j (fun _ _ _ ⟨hg, _, he⟩ => ⟨hg, he⟩)
  · simpa [refMassAt, h] using hM

private lemma coverDepSum
    {E : ∀ i, i ∈ S → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {M : ι → ℝ} (hM : ∀ i ∈ S, 0 ≤ M i)
    (hf : ∀ i, ∀ hi : i ∈ S, refMassAt β r A j (fun x y z => G x y z ∧ E i hi x y z) ≤ M i) :
    refMassAt β r A j (fun x y z => G x y z ∧ ∃ i, ∃ hi : i ∈ S, E i hi x y z) ≤
      ∑ i ∈ S, M i := by
  refine le_trans ?_ ((refMassAt_biUnion_le hβ hN S r A j
    (fun i x y z => G x y z ∧ ∃ hi : i ∈ S, E i hi x y z)).trans
      (Finset.sum_le_sum (fun i hi => coverProof hβ hN (hM i hi) (hf i))))
  exact refMassAt_mono hβ hN r A j (fun _ _ _ ⟨hg, i, hi, he⟩ => ⟨i, hi, hg, hi, he⟩)

private lemma coverDep
    {E : ∀ i, i ∈ S → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {C M : ℝ} (hc : (S.card : ℝ) ≤ C) (hM : 0 ≤ M)
    (hf : ∀ i, ∀ hi : i ∈ S, refMassAt β r A j (fun x y z => G x y z ∧ E i hi x y z) ≤ M) :
    refMassAt β r A j (fun x y z => G x y z ∧ ∃ i, ∃ hi : i ∈ S, E i hi x y z) ≤ C * M := by
  refine (coverDepSum hβ hN (M := fun _ => M) (fun _ _ => hM) hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hM

private lemma coverFin
    {E : ι → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {C M : ℝ} (hc : (S.card : ℝ) ≤ C) (hM : 0 ≤ M)
    (hf : ∀ i ∈ S, refMassAt β r A j (fun x y z => G x y z ∧ E i x y z) ≤ M) :
    refMassAt β r A j (fun x y z => G x y z ∧ ∃ i ∈ S, E i x y z) ≤ C * M := by
  refine le_trans ?_ ((refMassAt_biUnion_le hβ hN S r A j
    (fun i x y z => G x y z ∧ E i x y z)).trans ((Finset.sum_le_sum hf).trans ?_))
  · exact refMassAt_mono hβ hN r A j (fun _ _ _ ⟨hg, i, hi, he⟩ => ⟨i, hi, hg, he⟩)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hM
private lemma coverFinSum
    {E : ι → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {M : ι → ℝ}
    (hf : ∀ i ∈ S, refMassAt β r A j (fun x y z => G x y z ∧ E i x y z) ≤ M i) :
    refMassAt β r A j (fun x y z => G x y z ∧ ∃ i ∈ S, E i x y z) ≤ ∑ i ∈ S, M i := by
  refine le_trans ?_ ((refMassAt_biUnion_le hβ hN S r A j
    (fun i x y z => G x y z ∧ E i x y z)).trans (Finset.sum_le_sum hf))
  exact refMassAt_mono hβ hN r A j (fun _ _ _ ⟨hg, i, hi, he⟩ => ⟨i, hi, hg, he⟩)
private lemma coverGuard {P : Prop}
    {E : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r A j → Prop}
    (hβ : 0 < β) (hN : 0 < N) {M : ℝ} (hM : 0 ≤ M)
    (hf : P → refMassAt β r A j (fun x y z => G x y z ∧ E x y z) ≤ M) :
    refMassAt β r A j (fun x y z => G x y z ∧ P ∧ E x y z) ≤ M := by
  by_cases hp : P
  · refine le_trans ?_ (hf hp)
    exact refMassAt_mono hβ hN r A j (fun _ _ _ ⟨hg, _, he⟩ => ⟨hg, he⟩)
  · simpa [refMassAt, hp] using hM
end

set_option maxHeartbeats 1500000 in
/-- Master §16.5 reference bad-contact bound summed over `j ∈ lapTuples A₀ N_ent`. -/
theorem ref_bad_contact_bound {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ (C_ref b_ref A₀_2p : ℝ), 0 < C_ref ∧ 1 < b_ref ∧ 1 ≤ A₀_2p ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N),
        ∀ {β h : ℝ} (hβb : b_ref ≤ β),
        let s : ℝ := (d : ℝ) / 2
        let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
        let κ : ℝ := δ * min 1 (s - 1) / 8
        β ^ (1 - δ) / 2 ≤ h → h ≤ 2 * β ^ (1 - δ) →
        ∀ {r_h N_ent : ℕ} (hr2 : 2 ≤ r_h) (h4rh : 4 * r_h ≤ N),
        h = (r_h : ℝ) * (β / (N : ℝ)) →
        1 ≤ N_ent → (N_ent : ℝ) ≤ β ^ (δ / 4) →
        4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) < L →
        4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ) →
        max (8 * (d : ℝ) * β) (12 * β) ≤ (N : ℝ) →
        (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
          ((N_ent : ℝ) * β) ^ (-s) →
        ∀ (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L),
        T₀.card ≤ m → A₀ ⊆ T₀ → A₀.Nonempty →
        Set.InjOn φ₀ (A₀ : Set (Tor d L)) → (∀ a ∈ A₀, φ₀ a ∈ T₀) →
        (∑ j ∈ lapTuples A₀ N_ent,
          ∑ ωL : EdgeCfg d L N (by omega), ∑ ωR : EdgeCfg d L N (by omega), ∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL (by omega) hN r_h (by omega) (by omega) A₀ φ₀ j ωL ωR B ∧
               ¬ GoodSysAt hL (by omega) hN r_h (by omega) (by omega) T₀ A₀ φ₀ j ωL ωR B then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
            else 0) ≤
          C_ref * β ^ (-((A₀.card : ℝ) * s) - κ) := by
  have hd : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
  let κ : ℝ := δ * min 1 (s - 1) / 8
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
  have hκ_pos : 0 < κ := by
    have : 0 < min (1 : ℝ) (s - 1) := lt_min zero_lt_one (by linarith)
    dsimp only [κ]; positivity
  -- Exponents strictly less than `-κ`:
  have hδ_le_s : δ * (s + 1 / 2) ≤ (s - 1) / 8 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [mul_assoc (s - 1), mul_comm (s + 1 / 2)]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hs1])
    nlinarith only [hs1, hm_ge1]
  have hκ_le_s1 : κ ≤ (s - 1) / 16 := by
    have hmin : min (1 : ℝ) (s - 1) ≤ 1 := min_le_left _ _
    have hδ_le : δ ≤ (s - 1) / 24 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hs1])
      have hs : 3 / 2 ≤ s := by dsimp only [s]; linarith only [hdR]
      nlinarith only [hs, hm_ge1]
    dsimp only [κ]; nlinarith
  have hκ_le_s : κ ≤ s := by linarith
  have hexp_diff : 1 - s + δ * (s + 1 / 2) + κ / 4 ≤ -κ := by linarith
  have hexp_single : 1 - s + δ / 4 + κ / 4 ≤ -κ := by
    have : δ / 4 ≤ δ * (s + 1 / 2) := by nlinarith
    linarith
  -- Get constants from `two_particle_diff_prob_le` and `exp_neg_rpow_le_rpow`:
  obtain ⟨C_2p, A₀_2p, hC2p_pos, hA0_2p, h2p_all⟩ := two_particle_diff_prob_le hd3
  let P_loc : ℝ := δ / 4 + 1 + κ
  obtain ⟨C_exp, hCexp_pos, hExp_dec⟩ := exp_neg_rpow_le_rpow
    (c := 1) (α := κ / (4 * (d : ℝ))) (P := P_loc) zero_lt_one (by positivity) (by dsimp only [P_loc]; positivity)
  let Z : ℝ := max 1 (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s))
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hZ_ge : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) ≤ Z := le_max_right _ _
  let C_tr : ℝ := (2 * (2 : ℝ) ^ s) ^ m
  let K_ball : ℝ := (6 * (16 * (d : ℝ) + 1)) ^ d
  let C_loc : ℝ := C_tr * (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * 3 * C_exp
  let C_early : ℝ := C_tr * (m : ℝ) ^ 2 * 4 * (2 : ℝ) ^ (3 * s + 1) * Z
  let C_LR : ℝ := 2 * (m : ℝ) ^ 2 * 3 * C_tr * K_ball * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ s)
  let C_same : ℝ := (m : ℝ) * 3 * C_tr * K_ball * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z)
  let C_diff : ℝ := (m : ℝ) ^ 2 * 3 * C_tr * K_ball *
    (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * (2 : ℝ) ^ s
  let C_per : ℝ := C_loc + C_early + C_LR + C_same + C_diff
  let C_ref : ℝ := C_per * Z ^ m
  let b_ref : ℝ := max 8 (max ((8 : ℝ) ^ (1 / (1 - δ))) ((8 : ℝ) ^ (1 / δ)))
  have hb_gt1 : 1 < b_ref := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_ref, b_ref, A₀_2p, by dsimp only [C_ref, C_per, C_loc, C_early, C_LR, C_same, C_diff, C_tr, K_ball]; positivity,
    hb_gt1, hA0_2p, ?_⟩
  intro L N _ hL hL4 hN β h hβb s' δ' κ' hh_lo hh_hi r_h N_ent hr2 h4rh hh_eq hNent1 hNent_le
    hL_2p hL_tail hN_ge herr_le T₀ A₀ φ₀ hTm hAT hAne hφ₀_inj hφ₀T
  have hβ8 : 8 ≤ β := (le_max_left _ _).trans hβb
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hAm : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  have hr1 : 1 ≤ r_h := by omega
  -- Verify `4 ≤ h`:
  have hβ_1mδ : 8 ≤ β ^ (1 - δ) := by
    have h1 : (8 : ℝ) ^ (1 / (1 - δ)) ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβb)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 - δ by linarith)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), one_div_mul_cancel (by linarith : (1 - δ) ≠ 0), Real.rpow_one] at h2
    exact h2
  have hh4 : 4 ≤ h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hhpos : 0 < h := by linarith
  -- Discharge `hKer` ONCE via `rwSegMat_le_two_rpow`:
  have hTmax1 : 1 ≤ (N_ent : ℝ) * β := by
    have : (1 : ℝ) ≤ (N_ent : ℝ) := (by exact_mod_cast hNent1); nlinarith
  have hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-s) := fun s₀ hs₀ M ht1 htm v u =>
    rwSegMat_le_two_rpow hL hL4 hd hN hβpos hTmax1 hL_tail (by rw [← mul_assoc (8 : ℝ)]; exact herr_le) s₀ hs₀ M ht1 htm v u
  -- Discharge `h2p` ONCE via `two_particle_diff_prob_le`:
  have h2p : ∀ (fwd : Bool) {u₁ u₂ : Tor d L}, u₁ ≠ u₂ → ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        (if fwd then uEnd hL hd hN r_h ωe u₁ - uEnd hL hd hN r_h ωe u₂
         else vEnd hL hd hN r_h hr1 (by omega) ωe u₁ - vEnd hL hd hN r_h hr1 (by omega) ωe u₂) = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-s) := by
    intro fwd u₁ u₂ hne v
    cases fwd
    · simp only [Bool.false_eq_true, ite_false]
      have hsR_mod : (sRStart hd hN r_h hr1 (by omega)).val % (2 * d) = 0 := by
        dsimp only [sRStart]; exact Nat.mul_mod_right _ _
      have hres := h2p_all hβ1 hL hN hL_2p ((le_max_left _ _).trans hN_ge)
        (sRStart hd hN r_h hr1 (by omega)) hsR_mod r_h hr2 (by omega) (by rw [← hh_eq]; exact hh1) false hne v
      simpa only [Bool.false_eq_true, ite_false, vEnd, bwdEndSeq] using hres
    · simp only [ite_true]
      have hres := h2p_all hβ1 hL hN hL_2p ((le_max_left _ _).trans hN_ge)
        (sLStart hd hN) (by simp [sLStart]) r_h hr2 (by omega) (by rw [← hh_eq]; exact hh1) true hne v
      simpa only [ite_true, uEnd, fwdEndSeq] using hres
  -- Chunk parameters `K_N, r₁, H, R_jmp`:
  let K_N : ℕ := Nat.ceil (2 * β)
  let r₁ : ℕ := (N + K_N - 1) / K_N
  have hKN_ge : 2 * β ≤ (K_N : ℝ) := Nat.le_ceil _
  have hKN_le : (K_N : ℝ) ≤ 3 * β := by
    have hlt : (K_N : ℝ) < 2 * β + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hKN_pos : 0 < K_N := by
    have : (0 : ℝ) < (K_N : ℝ) := by linarith
    exact_mod_cast this
  have h4KN : 4 * K_N ≤ N := by
    have h1 : (4 * K_N : ℝ) ≤ 12 * β := by linarith only [hKN_le]
    have h2 : 12 * β ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
    exact_mod_cast h1.trans h2
  have hr₁_pos : 1 ≤ r₁ := by
    dsimp only [r₁]; exact Nat.div_pos (by omega) hKN_pos
  have hN_cov : N ≤ K_N * r₁ := by
    dsimp only [r₁]
    have h1 := Nat.div_add_mod (N + K_N - 1) K_N
    have h2 := Nat.mod_lt (N + K_N - 1) hKN_pos
    omega
  have hr₁_le : (r₁ : ℝ) * (β / (N : ℝ)) ≤ 1 := by
    have hr1_nat : r₁ * K_N ≤ N + K_N := by
      have := Nat.div_mul_le_self (N + K_N - 1) K_N; dsimp only [r₁]; omega
    have hr1_R : (r₁ : ℝ) * (K_N : ℝ) ≤ (N : ℝ) + (K_N : ℝ) := by exact_mod_cast hr1_nat
    have h1 : (r₁ : ℝ) ≤ (N : ℝ) / (K_N : ℝ) + 1 := by
      have hKpos : (0 : ℝ) < (K_N : ℝ) := Nat.cast_pos.mpr hKN_pos
      rw [← sub_le_iff_le_add, le_div_iff₀ hKpos]
      linarith only [hr1_R]
    have h2 : β / (K_N : ℝ) ≤ 1 / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hKN_pos)).mpr (by linarith)
    have h3 : β / (N : ℝ) ≤ 1 / 12 := (div_le_iff₀ hNpos).mpr (by linarith [(le_max_right (8 * (d : ℝ) * β) (12 * β)).trans hN_ge])
    calc (r₁ : ℝ) * (β / (N : ℝ)) ≤ ((N : ℝ) / (K_N : ℝ) + 1) * (β / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = β / (K_N : ℝ) + β / (N : ℝ) := by field_simp [hNpos.ne', (Nat.cast_pos.mpr hKN_pos : (0 : ℝ) < (K_N : ℝ)).ne']
      _ ≤ 1 / 2 + 1 / 12 := add_le_add h2 h3
      _ ≤ 1 := by norm_num
  let H : ℝ := β ^ (κ / (4 * (d : ℝ)))
  have hH1 : 1 ≤ H := Real.one_le_rpow hβ1 (by positivity)
  let R_jmp : ℝ := 8 * (d : ℝ) * H
  let R_ball : ℝ := 2 * R_jmp + 1
  have hRball1 : 1 ≤ R_ball := by dsimp only [R_ball, R_jmp]; linarith [show (0 : ℝ) ≤ 8 * (d : ℝ) * H by positivity]
  have hBall_pow : (6 * R_ball) ^ d ≤ K_ball * β ^ (κ / 4) := by
    have h1 : 6 * R_ball ≤ (6 * (16 * (d : ℝ) + 1)) * H := by
      dsimp only [R_ball, R_jmp]; nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) h1 d
    rw [mul_pow _ H] at hpow
    have hHd : H ^ d = β ^ (κ / 4) := by
      dsimp only [H]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
      congr 1; field_simp [show (d : ℝ) ≠ 0 by positivity]
    rwa [hHd] at hpow
  have hh_pow : h ^ (-s) ≤ (2 : ℝ) ^ s * β ^ (-(1 - δ) * s) := by
    have h1 : (β ^ (1 - δ) / 2) ^ (-s) = (2 : ℝ) ^ s * β ^ (-(1 - δ) * s) := by
      rw [Real.div_rpow (Real.rpow_nonneg hβpos.le _) (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm,
        ← Real.rpow_mul hβpos.le]
      congr 2; ring
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hh_lo (by dsimp only [s]; linarith)
  -- Per-`j` bound `≤ C_per * β^(-κ) * ∏ b, (j b * β)^(-s)`:
  have hper_j : ∀ j ∈ lapTuples A₀ N_ent,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        ¬ GoodSysAt hL hd hN r_h hr1 (by omega) T₀ A₀ φ₀ j ωL ωR B) ≤
      C_per * β ^ (-κ) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro j hj
    set W : ℝ := ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)
    have hW_nn : 0 ≤ W := Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
    have hj_pos : ∀ a : ↥A₀, 1 ≤ j a := fun a => ((mem_lapTuples.mp hj).1 a).1
    have hNent_R : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hNent1
    -- Split `MatchEnd ∧ ¬ GoodSysAt` into 6 events:
    -- E1: `¬ RefLoc`, E2: `¬ midNoEarlyHit`, E3: HitL, E4: HitR, E5: SameMid, E6: DiffMid
    have h1 := refMassAt_not_RefLoc_le hL hd hN hβ8 hH1 hr1 h4rh hr₁_le hKer A₀ hAm φ₀ hj (K_N := K_N)
    have h1_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ¬ (RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL ∧
             RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR ∧
             RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B)) ≤
        C_loc * β ^ (-κ) * W := by
      refine h1.trans ?_
      have hexp_b := hExp_dec β hβ1
      rw [neg_one_mul] at hexp_b
      have hN_mul : (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H) ≤
          (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * 3 * C_exp * β ^ (-κ) := by
        have hsum_le : 2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ) ≤
            (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * (N_ent : ℝ) := by nlinarith
        have hprod_le : (N_ent : ℝ) * (K_N : ℝ) * Real.exp (-H) ≤ 3 * C_exp * β ^ (-κ) := by
          have hNK : (N_ent : ℝ) * (K_N : ℝ) ≤ 3 * β ^ (δ / 4 + 1) := by
            calc (N_ent : ℝ) * (K_N : ℝ) ≤ β ^ (δ / 4) * (3 * β) := mul_le_mul hNent_le hKN_le (by positivity) (by positivity)
              _ = 3 * (β ^ (δ / 4) * β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
              _ = 3 * β ^ (δ / 4 + 1) := by rw [← Real.rpow_add hβpos]
          calc (N_ent : ℝ) * (K_N : ℝ) * Real.exp (-H)
              ≤ (3 * β ^ (δ / 4 + 1)) * (C_exp * β ^ (-P_loc)) :=
                mul_le_mul hNK hexp_b (Real.exp_pos _).le (by positivity)
            _ = 3 * C_exp * (β ^ (δ / 4 + 1) * β ^ (-P_loc)) := by ring
            _ = 3 * C_exp * β ^ (-κ) := by
                rw [← Real.rpow_add hβpos]; congr 2; dsimp only [P_loc]; ring
        calc (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H)
            ≤ ((2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg _)) (Real.exp_pos _).le
          _ = (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * ((N_ent : ℝ) * (K_N : ℝ) * Real.exp (-H)) := by ring
          _ ≤ (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * (3 * C_exp * β ^ (-κ)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = _ := by ring
      calc C_tr * (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H) * W
          = C_tr * ((2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H)) * W := by ring
        _ ≤ C_tr * ((2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ)) * 3 * C_exp * β ^ (-κ)) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_mul (by dsimp only [C_tr]; positivity)) hW_nn
        _ = C_loc * β ^ (-κ) * W := by dsimp only [C_loc]; ring
    have h2 := refMassAt_earlyHit_le hd3 hL hN hβ8 hr1 h4rh hKer T₀ A₀ hTm hAT φ₀ hj
    have h2_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ¬ ∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h (by omega) T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) ≤
        C_early * β ^ (-κ) * W := by
      refine h2.trans ?_
      have hβs : β ^ (-s) ≤ β ^ (-κ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      have hZ_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
      calc C_tr * (m : ℝ) ^ 2 * 4 * (2 : ℝ) ^ (3 * s + 1) * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)) * β ^ (-s) * W
          ≤ C_tr * (m : ℝ) ^ 2 * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-κ) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hZ_ge (by dsimp only [C_tr]; positivity))
              hβs (Real.rpow_nonneg hβpos.le _) (by dsimp only [C_tr]; positivity)) hW_nn
        _ = C_early * β ^ (-κ) * W := rfl
    have hcardA : ((Finset.univ : Finset ↥A₀).card : ℝ) ≤ m := by
      rw [Finset.card_univ, Fintype.card_coe]; exact_mod_cast hAm
    have hcardK : ((Finset.range K_N).card : ℝ) ≤ K_N := by simp
    have hindex : ∀ (a : ↥A₀) {i : ℕ}, i ≤ j a * N - 2 * r_h →
        2 * d * i ≤ midLen d N r_h (j a) := by
      intro a i hi
      rw [midLen_eq_rounds (hj_pos a) (by omega)]
      exact Nat.mul_le_mul_left _ hi
    have hleft : ∀ (a : ↥A₀) {l c : ℕ}, l ∈ Finset.Ico 1 (j a) → c * r₁ < r_h →
        2 * d * (l * N + c * r₁ - r_h) ≤ midLen d N r_h (j a) := by
      intro a l c hl hc
      have h := Nat.mul_le_mul_right N (show l + 1 ≤ j a from (Finset.mem_Ico.mp hl).2)
      rw [Nat.succ_mul] at h
      apply hindex; omega
    have hright : ∀ (a : ↥A₀) {l c : ℕ}, l ∈ Finset.range (j a - 1) →
        2 * d * (l * N + min N ((c + 1) * r₁) - r_h) ≤ midLen d N r_h (j a) := by
      intro a l c hl
      have := Finset.mem_range.mp hl
      have h := Nat.mul_le_mul_right N (show l + 2 ≤ j a by omega)
      rw [Nat.add_mul] at h
      apply hindex; omega
    -- Bound 3 (Hit Band L):
    have h3_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
            ∃ l, ∃ hl_mem : l ∈ Finset.Ico 1 (j a), ∃ c ∈ Finset.range K_N, ∃ hcr : c * r₁ < r_h,
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l * N + c * r₁ - r_h)) (hleft a hl_mem hcr))
                (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁))
                  (Nat.mul_le_mul_left _ (le_of_lt hcr))) ≤ R_ball) ≤
        (C_LR / 2) * β ^ (-κ) * W := by
      let M := C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * (β / 2) ^ (-s)) * W
      have hM : 0 ≤ M := mul_nonneg (by dsimp only [C_tr]; positivity) hW_nn
      refine le_trans (b := (m : ℝ) ^ 2 * (N_ent : ℝ) * (K_N : ℝ) * M) ?_ ?_
      · conv_rhs => simp only [sq, mul_assoc]
        refine coverFin hβpos hN hcardA (by positivity) ?_
        intro a _
        refine coverFin hβpos hN hcardA (by positivity) ?_
        intro b _
        have hcard : ((Finset.Ico 1 (j a)).card : ℝ) ≤ N_ent := by
          rw [Nat.card_Ico]
          exact_mod_cast le_trans (Nat.sub_le (j a) 1) ((mem_lapTuples.mp hj).1 a).2
        refine coverDep hβpos hN hcard (by positivity) ?_
        intro l hl
        refine coverFin hβpos hN hcardK hM ?_
        intro c _
        refine coverProof hβpos hN hM ?_
        intro hcr
        have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
        have hlj : l < j a := (Finset.mem_Ico.mp hl).2
        have hmr : l * N + c * r₁ - r_h ≤ j a * N - 2 * r_h := by
          have h1 : l * N + N ≤ j a * N := by calc l * N + N = (l + 1) * N := by ring
            _ ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
          omega
        have hpre : β / 2 ≤ ((l * N + c * r₁ - r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by
          have hge : N / 2 ≤ l * N + c * r₁ - r_h := by
            have : N ≤ l * N := Nat.le_mul_of_pos_left N (by omega); omega
          have h1 : (N : ℝ) / 2 ≤ ((l * N + c * r₁ - r_h : ℕ) : ℝ) := by
            have hN1 : N - r_h ≤ l * N + c * r₁ - r_h := by
              have : N ≤ l * N := Nat.le_mul_of_pos_left N (by omega); omega
            have h2 : (N : ℝ) / 2 ≤ ((N - r_h : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : r_h ≤ N)]
              have : (4 * r_h : ℝ) ≤ (N : ℝ) := (by exact_mod_cast h4rh); linarith
            exact h2.trans (by exact_mod_cast hN1)
          calc β / 2 = ((N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
        have hsuf : β / 2 ≤ ((j a * N - 2 * r_h - (l * N + c * r₁ - r_h) : ℕ) : ℝ) * (β / (N : ℝ)) := by
          have h1 : N - 2 * r_h ≤ j a * N - 2 * r_h - (l * N + c * r₁ - r_h) := by
            have h2 : l * N + N ≤ j a * N := by calc l * N + N = (l + 1) * N := by ring
              _ ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
            omega
          have h2 : (N : ℝ) / 2 ≤ ((N - 2 * r_h : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 * r_h ≤ N)]
            have : (4 * r_h : ℝ) ≤ (N : ℝ) := (by exact_mod_cast h4rh); push_cast; linarith
          calc β / 2 = ((N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans (by exact_mod_cast h1)) (by positivity)
        exact refMassAt_single_mid_ball_le hL hd hN hβ8 (show 1 ≤ β / 2 by linarith only [hβ8]) hRball1 hr1 h4rh hKer A₀ hAm φ₀ hj a
          (l * N + c * r₁ - r_h) hmr hpre hsuf
          (fun ωL _ => seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁)) (Nat.mul_le_mul_left _ (le_of_lt hcr)))
      dsimp only [M]
      have h2β : (β / 2) ^ (-s) = (2 : ℝ) ^ s * β ^ (-s) := by
        rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      rw [h2β]
      have hpow_bd : (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s) ≤ 3 * K_ball * β ^ (-κ) := by
        calc (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)
            ≤ β ^ (δ / 4) * (3 * β) * (K_ball * β ^ (κ / 4)) * β ^ (-s) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hNent_le hKN_le (by positivity) (by positivity))
                hBall_pow (by positivity) (by positivity)) (Real.rpow_nonneg hβpos.le _)
          _ = 3 * K_ball * (β ^ (δ / 4) * β ^ (1 : ℝ) * β ^ (κ / 4) * β ^ (-s)) := by rw [Real.rpow_one]; ring
          _ = 3 * K_ball * β ^ (1 - s + δ / 4 + κ / 4) := by
              rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 2; ring
          _ ≤ 3 * K_ball * β ^ (-κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_single) (by dsimp only [K_ball]; positivity)
      calc (m : ℝ) ^ 2 * (N_ent : ℝ) * (K_N : ℝ) * (C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * ((2 : ℝ) ^ s * β ^ (-s))) * W)
          = (m : ℝ) ^ 2 * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ s) * ((N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)) * W := by ring
        _ ≤ (m : ℝ) ^ 2 * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ s) * (3 * K_ball * β ^ (-κ)) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_bd (by dsimp only [C_tr]; positivity)) hW_nn
        _ = (C_LR / 2) * β ^ (-κ) * W := by dsimp only [C_LR]; ring
    -- Bound 4 (Hit Band R): symmetric to Bound 3!
    have h4_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
            ∃ l, ∃ hl_mem : l ∈ Finset.range (j a - 1), ∃ c ∈ Finset.range K_N, ∃ hcr : N - r_h < min N ((c + 1) * r₁),
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a)
                (2 * d * (l * N + min N ((c + 1) * r₁) - r_h)) (hright a (c := c) hl_mem))
                (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
                  (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) ≤ R_ball) ≤
        (C_LR / 2) * β ^ (-κ) * W := by
      let M := C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * (β / 2) ^ (-s)) * W
      have hM : 0 ≤ M := mul_nonneg (by dsimp only [C_tr]; positivity) hW_nn
      refine le_trans (b := (m : ℝ) ^ 2 * (N_ent : ℝ) * (K_N : ℝ) * M) ?_ ?_
      · conv_rhs => simp only [sq, mul_assoc]
        refine coverFin hβpos hN hcardA (by positivity) ?_
        intro a _
        refine coverFin hβpos hN hcardA (by positivity) ?_
        intro b _
        have hcard : ((Finset.range (j a - 1)).card : ℝ) ≤ N_ent := by
          rw [Finset.card_range]
          exact_mod_cast le_trans (Nat.sub_le (j a) 1) ((mem_lapTuples.mp hj).1 a).2
        refine coverDep hβpos hN hcard (by positivity) ?_
        intro l hl
        refine coverFin hβpos hN hcardK hM ?_
        intro c _
        refine coverProof hβpos hN hM ?_
        intro hcr
        have hlj : l < j a - 1 := Finset.mem_range.mp hl
        have hmr : l * N + min N ((c + 1) * r₁) - r_h ≤ j a * N - 2 * r_h := by
          have h1 : (l + 2) * N ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul] at h1; omega
        have hpre : β / 2 ≤ ((l * N + min N ((c + 1) * r₁) - r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by
          have h1 : N - 2 * r_h ≤ l * N + min N ((c + 1) * r₁) - r_h := by omega
          have h2 : (N : ℝ) / 2 ≤ ((N - 2 * r_h : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 * r_h ≤ N)]
            have : (4 * r_h : ℝ) ≤ (N : ℝ) := (by exact_mod_cast h4rh); push_cast; linarith
          calc β / 2 = ((N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans (by exact_mod_cast h1)) (by positivity)
        have hsuf : β / 2 ≤ ((j a * N - 2 * r_h - (l * N + min N ((c + 1) * r₁) - r_h) : ℕ) : ℝ) * (β / (N : ℝ)) := by
          have h1 : N - r_h ≤ j a * N - 2 * r_h - (l * N + min N ((c + 1) * r₁) - r_h) := by
            have h2 : (l + 2) * N ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul] at h2; omega
          have h2 : (N : ℝ) / 2 ≤ ((N - r_h : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : r_h ≤ N)]
            have : (4 * r_h : ℝ) ≤ (N : ℝ) := (by exact_mod_cast h4rh); linarith
          calc β / 2 = ((N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans (by exact_mod_cast h1)) (by positivity)
        exact refMassAt_single_mid_ball_le hL hd hN hβ8 (show 1 ≤ β / 2 by linarith only [hβ8]) hRball1 hr1 h4rh hKer A₀ hAm φ₀ hj a
          (l * N + min N ((c + 1) * r₁) - r_h) hmr hpre hsuf
          (fun _ ωR => seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
            (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega)))
      dsimp only [M]
      have h2β : (β / 2) ^ (-s) = (2 : ℝ) ^ s * β ^ (-s) := by
        rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      rw [h2β]
      have hpow_bd : (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s) ≤ 3 * K_ball * β ^ (-κ) := by
        calc (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)
            ≤ β ^ (δ / 4) * (3 * β) * (K_ball * β ^ (κ / 4)) * β ^ (-s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hNent_le hKN_le (by positivity) (by positivity))
                hBall_pow (by positivity) (by positivity)) (Real.rpow_nonneg hβpos.le _)
          _ = 3 * K_ball * (β ^ (δ / 4) * β ^ (1 : ℝ) * β ^ (κ / 4) * β ^ (-s)) := by rw [Real.rpow_one]; ring
          _ = 3 * K_ball * β ^ (1 - s + δ / 4 + κ / 4) := by
              rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 2; ring
          _ ≤ 3 * K_ball * β ^ (-κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_single) (by dsimp only [K_ball]; positivity)
      calc (m : ℝ) ^ 2 * (N_ent : ℝ) * (K_N : ℝ) * (C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * ((2 : ℝ) ^ s * β ^ (-s))) * W)
          = (m : ℝ) ^ 2 * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ s) * ((N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)) * W := by ring
        _ ≤ (m : ℝ) ^ 2 * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ s) * (3 * K_ball * β ^ (-κ)) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_bd (by dsimp only [C_tr]; positivity)) hW_nn
        _ = (C_LR / 2) * β ^ (-κ) * W := by dsimp only [C_LR]; ring
    -- Bound 5 (Same-track middle collision):
    have h5_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ l₁ ∈ Finset.range (j a), ∃ l₂, ∃ hl_mem : l₂ ∈ Finset.Ioo l₁ (j a),
            ∃ c ∈ Finset.range K_N,
              let r_lo := if l₁ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
              ∃ hle : l₂ * N + r_lo ≤ j a * N - r_h,
                rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a (by omega)))
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₁ * N + r_lo - r_h))
                    (hindex a (by have := Nat.mul_le_mul_right N (le_of_lt (Finset.mem_Ioo.mp hl_mem).1); omega))) ≤ R_ball) ≤
        C_same * β ^ (-κ) * W := by
      have hcardEq : ((Finset.univ : Finset ↥A₀).card : ℝ) ≤ A₀.card := by simp
      refine le_trans (b := (A₀.card : ℝ) * ((K_N : ℝ) * C_tr * (6 * R_ball) ^ d *
          (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z * (N_ent : ℝ) * β ^ (-s)) * W)) ?_ ?_
      · refine coverFin hβpos hN hcardEq (by dsimp only [C_tr]; positivity) ?_
        intro a _
        have hja_pos : (0 : ℝ) < (j a : ℝ) := Nat.cast_pos.mpr (hj_pos a)
        have hcancel : (j a : ℝ) ^ s * (j a : ℝ) ^ (-s) = 1 := by
          rw [← Real.rpow_add hja_pos, add_neg_cancel, Real.rpow_zero]
        refine le_trans (b := ∑ l₁ ∈ Finset.range (j a),
            ∑ l₂ ∈ Finset.Ioo l₁ (j a), (K_N : ℝ) * (C_tr * (6 * R_ball) ^ d *
              (4 * (4 : ℝ) ^ s * β ^ (-s) * ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) *
                ((j a - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) * (j a : ℝ) ^ s) * W)) ?_ ?_
        · refine coverFinSum hβpos hN ?_
          intro l₁ hl₁
          refine coverDepSum hβpos hN (fun _ _ => by dsimp only [C_tr]; positivity) ?_
          intro l₂ hl₂
          refine coverFin hβpos hN hcardK (by dsimp only [C_tr]; positivity) ?_
          intro c _
          let r_lo := if l₁ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
          refine coverProof hβpos hN (by dsimp only [C_tr]; positivity) ?_
          intro hle
          change l₂ * N + r_lo ≤ j a * N - r_h at hle
          have hl12 : l₁ < l₂ := (Finset.mem_Ioo.mp hl₂).1
          have hl2j : l₂ < j a := (Finset.mem_Ioo.mp hl₂).2
          have hge1 : r_h ≤ l₁ * N + r_lo := by
            dsimp only [r_lo]; split_ifs with h0
            · rw [h0, zero_mul, zero_add]; exact le_max_left _ _
            · have := Nat.le_mul_of_pos_left N (by omega : 0 < l₁); omega
          have hdiff : l₂ * N + r_lo - r_h = (l₁ * N + r_lo - r_h) + (l₂ - l₁) * N := by
            have : (l₂ - l₁) * N = l₂ * N - l₁ * N := Nat.sub_mul _ _ _
            have : l₁ * N ≤ l₂ * N := Nat.mul_le_mul_right N (le_of_lt hl12)
            omega
          exact refMassAt_sameMid_single_le hL hd hN hβ8 hRball1 hr1 h4rh hKer A₀ hAm φ₀ hj a
            hl12 hl2j hdiff (by omega)
        have hpull : (∑ l₁ ∈ Finset.range (j a), ∑ l₂ ∈ Finset.Ioo l₁ (j a),
              (K_N : ℝ) * (C_tr * (6 * R_ball) ^ d *
                (4 * (4 : ℝ) ^ s * β ^ (-s) * ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) *
                  ((j a - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) * (j a : ℝ) ^ s) * W)) =
            ((K_N : ℝ) * C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * β ^ (-s) * (j a : ℝ) ^ s) * W) *
            ∑ l₁ ∈ Finset.range (j a), ∑ l₂ ∈ Finset.Ioo l₁ (j a),
              ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) * ((j a - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l₂ _; ring
        rw [hpull]
        have hsp := sum_pairs_rpow_le hs1 (j a)
        have hspZ : (∑ l₁ ∈ Finset.range (j a), ∑ l₂ ∈ Finset.Ioo l₁ (j a),
              ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) * ((j a - (l₂ - l₁) : ℕ) : ℝ) ^ (-s)) ≤
            (2 : ℝ) ^ (s + 1) * Z * (N_ent : ℝ) * (j a : ℝ) ^ (-s) := by
          refine hsp.trans ?_
          have hjaN : (j a : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast ((mem_lapTuples.mp hj).1 a).2
          have hZ_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hZ_ge (by positivity))
            hjaN (Nat.cast_nonneg _) (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        calc _ ≤ ((K_N : ℝ) * C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * β ^ (-s) * (j a : ℝ) ^ s) * W) *
                  ((2 : ℝ) ^ (s + 1) * Z * (N_ent : ℝ) * (j a : ℝ) ^ (-s)) :=
                mul_le_mul_of_nonneg_left hspZ (mul_nonneg (by dsimp only [C_tr]; positivity) hW_nn)
          _ = (K_N : ℝ) * C_tr * (6 * R_ball) ^ d *
                (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z * (N_ent : ℝ) * β ^ (-s)) *
                ((j a : ℝ) ^ s * (j a : ℝ) ^ (-s)) * W := by ring
          _ = _ := by rw [hcancel, mul_one]
      have hpow_bd : (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s) ≤ 3 * K_ball * β ^ (-κ) := by
        calc (N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)
            ≤ β ^ (δ / 4) * (3 * β) * (K_ball * β ^ (κ / 4)) * β ^ (-s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hNent_le hKN_le (by positivity) (by positivity))
                hBall_pow (by positivity) (by positivity)) (Real.rpow_nonneg hβpos.le _)
          _ = 3 * K_ball * (β ^ (δ / 4) * β ^ (1 : ℝ) * β ^ (κ / 4) * β ^ (-s)) := by rw [Real.rpow_one]; ring
          _ = 3 * K_ball * β ^ (1 - s + δ / 4 + κ / 4) := by
              rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 2; ring
          _ ≤ 3 * K_ball * β ^ (-κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_single) (by dsimp only [K_ball]; positivity)
      have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
      calc (A₀.card : ℝ) * ((K_N : ℝ) * C_tr * (6 * R_ball) ^ d *
              (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z * (N_ent : ℝ) * β ^ (-s)) * W)
          = (A₀.card : ℝ) * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z) *
              ((N_ent : ℝ) * (K_N : ℝ) * (6 * R_ball) ^ d * β ^ (-s)) * W := by ring
        _ ≤ (m : ℝ) * C_tr * (4 * (4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) * Z) * (3 * K_ball * β ^ (-κ)) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hAmR (by dsimp only [C_tr]; positivity)) (by positivity))
              hpow_bd (by positivity) (by dsimp only [C_tr]; positivity)) hW_nn
        _ = C_same * β ^ (-κ) * W := by dsimp only [C_same]; ring
    -- Bound 6 (Different-track middle collision):
    have h6_clean : refMassAt β r_h A₀ j (fun ωL ωR B =>
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a₁ ∈ (Finset.univ : Finset ↥A₀), ∃ a₂ ∈ (Finset.univ : Finset ↥A₀), a₁ ≠ a₂ ∧
            ∃ l₁ ∈ Finset.range (j a₁), ∃ l₂ ∈ Finset.range (j a₂), ∃ c ∈ Finset.range K_N,
              let r_lo := if l₁ = 0 ∨ l₂ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
              ∃ hle1 : l₁ * N + r_lo ≤ j a₁ * N - r_h, ∃ hle2 : l₂ * N + r_lo ≤ j a₂ * N - r_h,
                rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (l₁ * N + r_lo - r_h)) (hindex a₁ (by omega)))
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a₂ (by omega))) ≤ R_ball) ≤
        C_diff * β ^ (-κ) * W := by
      let M_diff : ℝ := C_tr * (6 * R_ball) ^ d *
        (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * h ^ (-s) * W
      have hMdiff_nn : 0 ≤ M_diff := mul_nonneg (by dsimp only [C_tr]; positivity) hW_nn
      have hcardEq : ((Finset.univ : Finset ↥A₀).card : ℝ) ≤ A₀.card := by simp
      have hcardJ (a : ↥A₀) : ((Finset.range (j a)).card : ℝ) ≤ N_ent := by
        rw [Finset.card_range]; exact_mod_cast ((mem_lapTuples.mp hj).1 a).2
      refine le_trans (b := (A₀.card : ℝ) * ((m : ℝ) * (N_ent : ℝ) ^ 2 * (K_N : ℝ) * M_diff)) ?_ ?_
      · conv_rhs => simp only [sq, mul_assoc]
        refine coverFin hβpos hN hcardEq (by positivity) ?_
        intro a₁ _
        refine coverFin hβpos hN hcardA (by positivity) ?_
        intro a₂ _
        refine coverGuard hβpos hN (by positivity) ?_
        · intro hne
          refine coverFin hβpos hN (hcardJ a₁) (by positivity) ?_
          intro l₁ hl₁
          refine coverFin hβpos hN (hcardJ a₂) (by positivity) ?_
          intro l₂ hl₂
          refine coverFin hβpos hN hcardK hMdiff_nn ?_
          intro c _
          let r_lo := if l₁ = 0 ∨ l₂ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
          refine coverProof hβpos hN hMdiff_nn ?_
          intro hv1
          refine coverProof hβpos hN hMdiff_nn ?_
          intro hv2
          have hvalid : l₁ * N + r_lo ≤ j a₁ * N - r_h ∧ l₂ * N + r_lo ≤ j a₂ * N - r_h := ⟨hv1, hv2⟩
          set m₁ := l₁ * N + r_lo - r_h
          set m₂ := l₂ * N + r_lo - r_h
          have hm1_le : m₁ ≤ j a₁ * N - 2 * r_h := by omega
          have hm2_le : m₂ ≤ j a₂ * N - 2 * r_h := by omega
          have hge1 : r_h ≤ l₁ * N + r_lo := by
            dsimp only [r_lo]; split_ifs with h0
            · exact le_trans (le_max_left _ _) (Nat.le_add_left _ _)
            · have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero (fun h : l₁ = 0 => h0 (Or.inl h))); omega
          have hge2 : r_h ≤ l₂ * N + r_lo := by
            dsimp only [r_lo]; split_ifs with h0
            · exact le_trans (le_max_left _ _) (Nat.le_add_left _ _)
            · have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero (fun h : l₂ = 0 => h0 (Or.inr h))); omega
          by_cases hbulk1 : r_h ≤ m₁ ∧ r_h ≤ j a₁ * N - 2 * r_h - m₁
          · have hbd := refMassAt_diffMid_bulk_le hL hd hN hβ8 hRball1 hr1 h4rh (by rw [← hh_eq]; exact hh1) hKer
              A₀ hAm φ₀ hj hne hm1_le hm2_le hbulk1.1 hbulk1.2
            rw [← hh_eq] at hbd
            refine hbd.trans ?_
            dsimp only [M_diff]
            have h1 : 4 * (4 : ℝ) ^ s ≤ 2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p := by
              have : 0 ≤ 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p := by positivity
              have : 0 ≤ 4 * (4 : ℝ) ^ s := by positivity
              linarith
            calc C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * W
                = C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s) * h ^ (-s) * W := by ring
              _ ≤ C_tr * (6 * R_ball) ^ d * (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * h ^ (-s) * W :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by dsimp only [C_tr]; positivity))
                  (Real.rpow_nonneg hhpos.le _)) hW_nn
          · by_cases hbulk2 : r_h ≤ m₂ ∧ r_h ≤ j a₂ * N - 2 * r_h - m₂
            · have hbd := refMassAt_diffMid_bulk_le hL hd hN hβ8 hRball1 hr1 h4rh (by rw [← hh_eq]; exact hh1) hKer
                A₀ hAm φ₀ hj hne.symm hm2_le hm1_le hbulk2.1 hbulk2.2
              rw [← hh_eq] at hbd
              refine le_trans ?_ (hbd.trans ?_)
              · apply refMassAt_mono hβpos hN
                rintro ωL ωR B ⟨hM, hr⟩
                exact ⟨hM, by rwa [rhoT_symm]⟩
              dsimp only [M_diff]
              have h1 : 4 * (4 : ℝ) ^ s ≤ 2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p := by
                have : 0 ≤ 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p := by positivity
                have : 0 ≤ 4 * (4 : ℝ) ^ s := by positivity
                linarith
              calc C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * W
                  = C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s) * h ^ (-s) * W := by ring
                _ ≤ C_tr * (6 * R_ball) ^ d * (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * h ^ (-s) * W :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by dsimp only [C_tr]; positivity))
                    (Real.rpow_nonneg hhpos.le _)) hW_nn
            · -- Both tracks are within `< r_h` rounds of an endpoint; since `4*r_h ≤ N`, they MUST be near the SAME end!
              have hrlo_le_N : r_lo ≤ N := by
                dsimp only [r_lo]; split_ifs
                · exact max_le (by omega) (min_le_left _ _)
                · exact min_le_left _ _
              have hnear1 : m₁ < r_h ∨ j a₁ * N - 2 * r_h - m₁ < r_h := by omega
              have hnear2 : m₂ < r_h ∨ j a₂ * N - 2 * r_h - m₂ < r_h := by omega
              have hm1_L : m₁ < r_h → l₁ = 0 ∧ r_lo < 2 * r_h := by
                intro hlt; have : l₁ * N + r_lo < 2 * r_h := by omega
                have hl0 : l₁ = 0 := by by_contra hne0; have : N ≤ l₁ * N := Nat.le_mul_of_pos_left N (by omega); omega
                exact ⟨hl0, by rw [hl0, zero_mul, zero_add] at this; exact this⟩
              have hm2_L : m₂ < r_h → l₂ = 0 ∧ r_lo < 2 * r_h := by
                intro hlt; have : l₂ * N + r_lo < 2 * r_h := by omega
                have hl0 : l₂ = 0 := by by_contra hne0; have : N ≤ l₂ * N := Nat.le_mul_of_pos_left N (by omega); omega
                exact ⟨hl0, by rw [hl0, zero_mul, zero_add] at this; exact this⟩
              have hm1_R : j a₁ * N - 2 * r_h - m₁ < r_h → l₁ = j a₁ - 1 ∧ N - 2 * r_h < r_lo := by
                intro hlt
                have h1 : (j a₁ - l₁) * N - r_lo < 2 * r_h := by
                  have hsub : (j a₁ - l₁) * N = j a₁ * N - l₁ * N := Nat.sub_mul _ _ _
                  have hlj : l₁ < j a₁ := Finset.mem_range.mp hl₁
                  have : l₁ * N + N ≤ j a₁ * N := by calc l₁ * N + N = (l₁ + 1) * N := by ring
                    _ ≤ j a₁ * N := Nat.mul_le_mul_right _ (by omega)
                  dsimp only [m₁] at hlt; omega
                have hlj : l₁ < j a₁ := Finset.mem_range.mp hl₁
                have hdiff1 : j a₁ - l₁ = 1 := by
                  by_contra hne1
                  have : 2 * N ≤ (j a₁ - l₁) * N := Nat.mul_le_mul_right N (by omega)
                  omega
                rw [hdiff1, one_mul] at h1
                exact ⟨by omega, by omega⟩
              have hm2_R : j a₂ * N - 2 * r_h - m₂ < r_h → l₂ = j a₂ - 1 ∧ N - 2 * r_h < r_lo := by
                intro hlt
                have h1 : (j a₂ - l₂) * N - r_lo < 2 * r_h := by
                  have hsub : (j a₂ - l₂) * N = j a₂ * N - l₂ * N := Nat.sub_mul _ _ _
                  have hlj : l₂ < j a₂ := Finset.mem_range.mp hl₂
                  have : l₂ * N + N ≤ j a₂ * N := by calc l₂ * N + N = (l₂ + 1) * N := by ring
                    _ ≤ j a₂ * N := Nat.mul_le_mul_right _ (by omega)
                  dsimp only [m₂] at hlt; omega
                have hlj : l₂ < j a₂ := Finset.mem_range.mp hl₂
                have hdiff1 : j a₂ - l₂ = 1 := by
                  by_contra hne1
                  have : 2 * N ≤ (j a₂ - l₂) * N := Nat.mul_le_mul_right N (by omega)
                  omega
                rw [hdiff1, one_mul] at h1
                exact ⟨by omega, by omega⟩
              have hnear : (m₁ = m₂ ∧ m₁ < r_h) ∨
                  (j a₁ * N - 2 * r_h - m₁ = j a₂ * N - 2 * r_h - m₂ ∧
                   j a₁ * N - 2 * r_h - m₁ < r_h ∧
                   midLayer hd hN r_h (2 * d * m₁) = midLayer hd hN r_h (2 * d * m₂)) := by
                rcases hnear1 with h1L | h1R
                · rcases hnear2 with h2L | h2R
                  · left; obtain ⟨hl10, _⟩ := hm1_L h1L; obtain ⟨hl20, _⟩ := hm2_L h2L
                    exact ⟨by dsimp only [m₁, m₂]; rw [hl10, hl20], h1L⟩
                  · exfalso; obtain ⟨_, hloL⟩ := hm1_L h1L; obtain ⟨_, hloR⟩ := hm2_R h2R; omega
                · rcases hnear2 with h2L | h2R
                  · exfalso; obtain ⟨_, hloR⟩ := hm1_R h1R; obtain ⟨_, hloL⟩ := hm2_L h2L; omega
                  · right
                    obtain ⟨hl1R, _⟩ := hm1_R h1R; obtain ⟨hl2R, _⟩ := hm2_R h2R
                    have hmul1 : j a₁ * N = l₁ * N + N := by
                      rw [hl1R]; cases h : j a₁ with | zero => have := hj_pos a₁; omega | succ k => simp [Nat.succ_mul]
                    have hmul2 : j a₂ * N = l₂ * N + N := by
                      rw [hl2R]; cases h : j a₂ with | zero => have := hj_pos a₂; omega | succ k => simp [Nat.succ_mul]
                    have heq_rem : j a₁ * N - 2 * r_h - m₁ = j a₂ * N - 2 * r_h - m₂ := by
                      dsimp only [m₁, m₂]; omega
                    have hlay : midLayer hd hN r_h (2 * d * m₁) = midLayer hd hN r_h (2 * d * m₂) := by
                      apply Fin.ext; dsimp only [midLayer]
                      have ha1 : 2 * d * r_h + 2 * d * m₁ = l₁ * numLayers d N + 2 * d * r_lo := by
                        unfold numLayers; dsimp only [m₁]; rw [← Nat.mul_add, Nat.add_sub_of_le hge1]; ring
                      have ha2 : 2 * d * r_h + 2 * d * m₂ = l₂ * numLayers d N + 2 * d * r_lo := by
                        unfold numLayers; dsimp only [m₂]; rw [← Nat.mul_add, Nat.add_sub_of_le hge2]; ring
                      rw [ha1, ha2, mul_comm l₁, Nat.mul_add_mod, mul_comm l₂, Nat.mul_add_mod]
                    exact ⟨heq_rem, h1R, hlay⟩
              have hbd := refMassAt_diffMid_nearEnd_le hL hd hN hβ8 hRball1 hC2p_pos hr1 h4rh hKer h2p
                A₀ hAm φ₀ hφ₀_inj hj hne hm1_le hm2_le hnear
              rw [← hh_eq] at hbd
              refine hbd.trans ?_
              dsimp only [M_diff]
              have h1 : 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p ≤
                  2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p := by
                have : 0 ≤ 2 * (4 * (4 : ℝ) ^ s) := (by positivity); linarith
              calc C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p * h ^ (-s)) * W
                  = C_tr * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * h ^ (-s) * W := by ring
                _ ≤ C_tr * (6 * R_ball) ^ d * (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) * h ^ (-s) * W :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by dsimp only [C_tr]; positivity))
                    (Real.rpow_nonneg hhpos.le _)) hW_nn
      have hpow_bd : (N_ent : ℝ) ^ 2 * (K_N : ℝ) * (6 * R_ball) ^ d * h ^ (-s) ≤
          3 * K_ball * (2 : ℝ) ^ s * β ^ (-κ) := by
        have hN2 : (N_ent : ℝ) ^ 2 ≤ β ^ (δ / 2) := by
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N_ent) hNent_le 2
          refine hsq.trans_eq ?_
          change (β ^ (δ / 4)) ^ (2 : ℕ) = β ^ (δ / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
          congr 1; norm_num; ring
        calc (N_ent : ℝ) ^ 2 * (K_N : ℝ) * (6 * R_ball) ^ d * h ^ (-s)
            ≤ β ^ (δ / 2) * (3 * β) * (K_ball * β ^ (κ / 4)) * ((2 : ℝ) ^ s * β ^ (-(1 - δ) * s)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hN2 hKN_le (by positivity) (by positivity))
                hBall_pow (by positivity) (by positivity)) hh_pow (Real.rpow_nonneg hhpos.le _) (by positivity)
          _ = 3 * K_ball * (2 : ℝ) ^ s * (β ^ (δ / 2) * β ^ (1 : ℝ) * β ^ (κ / 4) * β ^ (-(1 - δ) * s)) := by
              rw [Real.rpow_one]; ring
          _ = 3 * K_ball * (2 : ℝ) ^ s * β ^ (1 - s + δ * (s + 1 / 2) + κ / 4) := by
              rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 2; ring
          _ ≤ 3 * K_ball * (2 : ℝ) ^ s * β ^ (-κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_diff) (by dsimp only [K_ball]; positivity)
      calc (A₀.card : ℝ) * ((m : ℝ) * (N_ent : ℝ) ^ 2 * (K_N : ℝ) * M_diff)
          = (A₀.card : ℝ) * (m : ℝ) * C_tr * (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) *
              ((N_ent : ℝ) ^ 2 * (K_N : ℝ) * (6 * R_ball) ^ d * h ^ (-s)) * W := by dsimp only [M_diff]; ring
        _ ≤ (m : ℝ) * (m : ℝ) * C_tr * (2 * (4 * (4 : ℝ) ^ s) + 4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p) *
              (3 * K_ball * (2 : ℝ) ^ s * β ^ (-κ)) * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) (Nat.cast_nonneg m)) (by dsimp only [C_tr]; positivity)) (by positivity))
              hpow_bd (by positivity) (by dsimp only [C_tr]; positivity)) hW_nn
        _ = C_diff * β ^ (-κ) * W := by dsimp only [C_diff]; ring
    -- Combine all 6 bounds using `not_SwDisj_of_RefLoc`:
    have hall_imp : ∀ ωL ωR B,
        (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
         ¬ GoodSysAt hL hd hN r_h hr1 (by omega) T₀ A₀ φ₀ j ωL ωR B) →
        ((MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ¬ (RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL ∧
             RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR ∧
             RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B)) ∨
         (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ¬ ∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h (by omega) T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a))) ∨
        ((MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
            ∃ l, ∃ hl_mem : l ∈ Finset.Ico 1 (j a), ∃ c ∈ Finset.range K_N, ∃ hcr : c * r₁ < r_h,
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l * N + c * r₁ - r_h)) (hleft a hl_mem hcr))
                (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁))
                  (Nat.mul_le_mul_left _ (le_of_lt hcr))) ≤ R_ball) ∨
         (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
            ∃ l, ∃ hl_mem : l ∈ Finset.range (j a - 1), ∃ c ∈ Finset.range K_N, ∃ hcr : N - r_h < min N ((c + 1) * r₁),
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a)
                (2 * d * (l * N + min N ((c + 1) * r₁) - r_h)) (hright a (c := c) hl_mem))
                (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
                  (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) ≤ R_ball)) ∨
        ((MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ l₁ ∈ Finset.range (j a), ∃ l₂, ∃ hl_mem : l₂ ∈ Finset.Ioo l₁ (j a),
            ∃ c ∈ Finset.range K_N,
              let r_lo := if l₁ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
              ∃ hle : l₂ * N + r_lo ≤ j a * N - r_h,
                rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a (by omega)))
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₁ * N + r_lo - r_h))
                    (hindex a (by have := Nat.mul_le_mul_right N (le_of_lt (Finset.mem_Ioo.mp hl_mem).1); omega))) ≤ R_ball) ∨
         (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ a₁ ∈ (Finset.univ : Finset ↥A₀), ∃ a₂ ∈ (Finset.univ : Finset ↥A₀), a₁ ≠ a₂ ∧
            ∃ l₁ ∈ Finset.range (j a₁), ∃ l₂ ∈ Finset.range (j a₂), ∃ c ∈ Finset.range K_N,
              let r_lo := if l₁ = 0 ∨ l₂ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
              ∃ hle1 : l₁ * N + r_lo ≤ j a₁ * N - r_h, ∃ hle2 : l₂ * N + r_lo ≤ j a₂ * N - r_h,
                rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (l₁ * N + r_lo - r_h)) (hindex a₁ (by omega)))
                  (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a₂ (by omega))) ≤ R_ball)) := by
      intro ωL ωR B ⟨hM, hnotG⟩
      by_cases hloc : RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL ∧
          RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR ∧
          RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B
      · by_cases hno : ∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h (by omega) T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a)
        · have hnotSw : ¬ SwDisj hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B := fun hsw =>
            hnotG ⟨hM, hno, hsw⟩
          rcases not_SwDisj_of_RefLoc hL hd hN hr1 h4rh hr₁_pos hN_cov A₀ φ₀ j hj_pos ωL ωR B
            hloc.1 hloc.2.1 hloc.2.2 hnotSw with hA | hB | hC | hD
          · exact Or.inr (Or.inl (Or.inl ⟨hM, hA⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hM, hB⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hM, hC⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hM, hD⟩))
        · exact Or.inl (Or.inr ⟨hM, hno⟩)
      · exact Or.inl (Or.inl ⟨hM, hloc⟩)
    have hstep := (refMassAt_mono hβpos hN r_h A₀ j hall_imp).trans
      ((refMassAt_union_le hβpos hN r_h A₀ j _ _).trans
        (add_le_add (refMassAt_union_le hβpos hN r_h A₀ j _ _)
          ((refMassAt_union_le hβpos hN r_h A₀ j _ _).trans
            (add_le_add (refMassAt_union_le hβpos hN r_h A₀ j _ _)
              (refMassAt_union_le hβpos hN r_h A₀ j _ _)))))
    refine (hstep.trans (add_le_add (add_le_add h1_clean h2_clean)
      (add_le_add (add_le_add h3_clean h4_clean) (add_le_add h5_clean h6_clean)))).trans_eq ?_
    dsimp only [C_per]; ring
  -- Sum over `j ∈ lapTuples A₀ N_ent` via `sum_lapTuples_rpow_le`:
  have hsum_le : ∑ j ∈ lapTuples A₀ N_ent,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        ¬ GoodSysAt hL hd hN r_h hr1 (by omega) T₀ A₀ φ₀ j ωL ωR B) ≤
      C_per * β ^ (-κ) * ∑ j ∈ lapTuples A₀ N_ent, ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_j
  have hlap := sum_lapTuples_rpow_le hd3 hβpos A₀ hAm N_ent
  refine le_trans (le_of_eq ?_) (hsum_le.trans ?_)
  · unfold refMassAt
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    exact (ite_eq_ite _ _ _).mpr trivial
  calc C_per * β ^ (-κ) * ∑ j ∈ lapTuples A₀ N_ent, ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)
      ≤ C_per * β ^ (-κ) * (Z ^ m * β ^ (-((A₀.card : ℝ) * s))) :=
        mul_le_mul_of_nonneg_left hlap (by dsimp only [C_per, C_loc, C_early, C_LR, C_same, C_diff, C_tr, K_ball]; positivity)
    _ = (C_per * Z ^ m) * (β ^ (-((A₀.card : ℝ) * s)) * β ^ (-κ)) := by ring
    _ = C_ref * β ^ (-((A₀.card : ℝ) * s) - κ) := by
        rw [← Real.rpow_add hβpos]; dsimp only [C_ref, s']; congr 2

end
end TothJBE
