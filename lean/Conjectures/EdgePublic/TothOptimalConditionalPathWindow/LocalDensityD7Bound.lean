import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LocalDensityD7

/-!
# Section 16.7.1 Master Good-Exposure Probability Bound for `GoodExposureD7`

Proves `goodExposureD7_exists_bound`: for `d ≥ 3` and any `C_A ≥ 1`,
`¬ GoodExposureD7` fails with probability at most `C_fail * β^(1 - 2 * s^2)`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 4: Master Probability Bound for `GoodExposureD7` -/

private def d7KBlk (d : ℕ) : ℕ := 256 + 128 * d ^ 2

set_option maxHeartbeats 1200000 in
/-- Deterministic implication: if `Bad1`, `Bad2`, `Bad3` all fail for `ω`, then `GoodExposureD7` holds. -/
private lemma d7_det_goodExposure {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β A : ℝ} (hβ1 : 1 ≤ β) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (T_blk : ℕ)
    (hMsnap_ge1 : 1 ≤ Nat.ceil β) (hMsnap_le : (Nat.ceil β : ℝ) ≤ 2 * β)
    (hW_ge1 : 1 ≤ Nat.ceil (Real.sqrt β)) (hW_le : (Nat.ceil (Real.sqrt β) : ℝ) ≤ 2 * Real.sqrt β)
    (hℓ_le : (Nat.ceil (β ^ ((1 : ℝ) / 64)) : ℝ) ≤ 2 * β ^ ((1 : ℝ) / 64))
    (hℓ_le_sqrt : (Nat.ceil (β ^ ((1 : ℝ) / 64)) : ℝ) ≤ Real.sqrt β)
    (hTblk_le : (T_blk : ℝ) ≤ 2 * β ^ ((1 : ℝ) / 64))
    (hℓ_leA : (Nat.ceil (β ^ ((1 : ℝ) / 64)) : ℝ) ≤ A)
    (hSqrt_le_A : Real.sqrt β ≤ A)
    (ω : SwCfg d L N bt.hd) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let M_snap : ℕ := Nat.ceil β
    let W : ℕ := Nat.ceil (Real.sqrt β)
    let ℓ : ℕ := Nat.ceil (β ^ ((1 : ℝ) / 64))
    let R_snap : ℕ := N / M_snap + 2
    let G_rad : ℕ := Nat.ceil ((2 * A + 2) / (W : ℝ)) + 1
    let gridPts : Finset (Fin d → ℤ) := cubeZ 0 G_rad
    let gridCenter : (Fin d → ℤ) → (Fin d → ℤ) := fun g i => x₀ i + g i * (W : ℤ)
    let snapLayer : Fin M_snap → Fin (numLayers d N) := fun m => cycLayer s₀ (2 * d * (m.val * N / M_snap))
    let boxVerts : Finset (Fin d → ℤ) := cubeZ x₀ (Nat.floor (A + 2))
    let badRound : Fin N → SwCfg d L N bt.hd → Prop := fun r ω =>
      ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s₀ (2 * d * r.val)) ∧
         nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
           x₀ A bt.M_nash (L / 4 + 2))
    let Bad2 : SwCfg d L N bt.hd → Prop := fun ω =>
      ∃ m : Fin M_snap, ∃ g ∈ gridPts,
        T_blk ≤ (((cubeZ (gridCenter g) W).image (redT (L := L))).filter
          (fun v => v ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card
    let Bad3 : SwCfg d L N bt.hd → Prop := fun ω =>
      ∃ m : Fin M_snap, ∃ w ∈ boxVerts,
        ∃ k ≤ 2 * d * R_snap,
          ℓ ≤ pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap)
            ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w))
    ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ) ≤ (N : ℝ) / (100 * β) →
    ¬ Bad2 ω → ¬ Bad3 ω →
    GoodExposureD7 bt hL hN β s₀ T₀ x₀ A (48 * (24 : ℝ) ^ d) ω := by
  intro P M_snap W ℓ R_snap G_rad gridPts gridCenter snapLayer boxVerts badRound Bad2 Bad3
    h1_ok h2_ok h3_ok
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hMpos : 0 < M_snap := by dsimp only [M_snap]; omega
  have hWposN : 0 < W := by dsimp only [W]; omega
  have hW_ge_sqrt : Real.sqrt β ≤ (W : ℝ) := Nat.le_ceil _
  have hA_ge1 : 1 ≤ A := (Real.one_le_sqrt.mpr hβ1).trans hSqrt_le_A
  dsimp only [Bad2, Bad3] at h2_ok h3_ok
  push Not at h2_ok h3_ok
  let C_d7 : ℝ := 48 * (24 : ℝ) ^ d
  -- Shared deterministic helpers for `(D7)` properties (2) & (3):
  have hlayer_snap : ∀ s_lay : Fin (numLayers d N), ∃ (m : Fin M_snap) (k : ℕ),
      k < 2 * d * R_snap ∧ s_lay = cycLayer (snapLayer m) k ∧
      m.val = min (M_snap - 1) (((s_lay.val + numLayers d N - s₀.val) % numLayers d N / (2 * d)) * M_snap / N) := by
    intro s_lay
    let Δ : ℕ := (s_lay.val + numLayers d N - s₀.val) % numLayers d N
    have hΔ_lt : Δ < numLayers d N := Nat.mod_lt _ (numLayers_pos bt.hd hN)
    let r_Δ : ℕ := Δ / (2 * d)
    have hrΔ_lt : r_Δ < N := by
      have : 2 * d * r_Δ ≤ Δ := Nat.mul_div_le Δ (2 * d)
      unfold numLayers at hΔ_lt; nlinarith [bt.hd]
    let m_val : ℕ := min (M_snap - 1) (r_Δ * M_snap / N)
    have hm_lt : m_val < M_snap := lt_of_le_of_lt (min_le_left _ _) (by omega)
    let m : Fin M_snap := ⟨m_val, hm_lt⟩
    have hlo : m.val * N / M_snap ≤ r_Δ := by
      have h1 : m.val ≤ r_Δ * M_snap / N := min_le_right _ _
      have h2 : m.val * N ≤ r_Δ * M_snap := (Nat.mul_le_mul_right N h1).trans (Nat.div_mul_le_self _ _)
      exact Nat.div_le_of_le_mul (by rw [mul_comm M_snap]; exact h2)
    have hhi : r_Δ < m.val * N / M_snap + R_snap := by
      by_cases hlast : r_Δ * M_snap / N < M_snap - 1
      · have hm_eq : m.val = r_Δ * M_snap / N := min_eq_right hlast.le
        have h1 : r_Δ * M_snap < (m.val + 1) * N := by
          rw [hm_eq]; have := Nat.lt_div_mul_add (a := r_Δ * M_snap) (b := N) hN; nlinarith
        have hdiv1 := Nat.div_add_mod (m.val * N) M_snap
        have hdiv2 := Nat.div_add_mod N M_snap
        have hm1 := Nat.mod_lt (m.val * N) hMpos
        have hm2 := Nat.mod_lt N hMpos
        have hlt_mul : r_Δ * M_snap < (m.val * N / M_snap + N / M_snap + 2) * M_snap := by nlinarith
        have hlt_q : r_Δ < m.val * N / M_snap + N / M_snap + 2 := Nat.lt_of_mul_lt_mul_right hlt_mul
        dsimp only [R_snap]; omega
      · have hm_eq : m.val = M_snap - 1 := min_eq_left (by omega)
        have hdiv1 := Nat.div_add_mod (m.val * N) M_snap
        have hdiv2 := Nat.div_add_mod N M_snap
        have hm1 := Nat.mod_lt (m.val * N) hMpos
        have hm2 := Nat.mod_lt N hMpos
        have hmul : (m.val + 1) * N = M_snap * N := by rw [hm_eq, Nat.sub_add_cancel hMsnap_ge1]
        have hlt_mul : r_Δ * M_snap < (m.val * N / M_snap + N / M_snap + 2) * M_snap := by nlinarith
        have hlt_q : r_Δ < m.val * N / M_snap + N / M_snap + 2 := Nat.lt_of_mul_lt_mul_right hlt_mul
        dsimp only [R_snap]; omega
    let k : ℕ := Δ - 2 * d * (m.val * N / M_snap)
    have hk_lt : k < 2 * d * R_snap := by
      have h2d_pos : 0 < 2 * d := by have := bt.hd; omega
      have h1 : Δ < 2 * d * (r_Δ + 1) := by
        have hdm := Nat.div_add_mod Δ (2 * d)
        have hml := Nat.mod_lt Δ h2d_pos
        dsimp only [r_Δ]; rw [Nat.mul_add, mul_one]; omega
      have h2 : 2 * d * (m.val * N / M_snap) ≤ Δ := by
        have hle := Nat.mul_div_le Δ (2 * d)
        have hle2 := Nat.mul_le_mul_left (2 * d) hlo
        dsimp only [r_Δ] at hle2; omega
      have hlt_Δ : Δ < 2 * d * (m.val * N / M_snap) + 2 * d * R_snap :=
        lt_of_lt_of_le h1 (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * d) hhi)
      dsimp only [k]; omega
    refine ⟨m, k, hk_lt, ?_, rfl⟩
    apply Fin.ext; unfold snapLayer cycLayer; dsimp only
    have hstep : 2 * d * (m.val * N / M_snap) + k = Δ := by
      have h2 : 2 * d * (m.val * N / M_snap) ≤ Δ := by
        have := Nat.mul_div_le Δ (2 * d); dsimp only [r_Δ] at hlo; nlinarith
      dsimp only [k]; omega
    have hmod1 : ((s₀.val + 2 * d * (m.val * N / M_snap)) % numLayers d N + k) % numLayers d N =
        (s₀.val + Δ) % numLayers d N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hstep]
    rw [hmod1]
    have hmod2 : (s₀.val + Δ) % numLayers d N = s_lay.val := by
      dsimp only [Δ]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hge : s₀.val ≤ s_lay.val + numLayers d N := by omega
      rw [show s₀.val + (s_lay.val + numLayers d N - s₀.val) = s_lay.val + numLayers d N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt s_lay.isLt]
    exact hmod2.symm
  have hsnap_cnt : ∀ (m : Fin M_snap) (z : Fin d → ℤ) (r' : ℝ),
      rhoZ z x₀ ≤ A + 2 → 1 ≤ r' →
      (((cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
          rhoZ u z ≤ r' ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω)).card : ℝ) ≤
      (8 * (1 + r' / Real.sqrt β)) ^ d * (T_blk : ℝ) := by
    intro m z r' _hzA hr'1
    let nearG : Finset (Fin d → ℤ) := gridPts.filter (fun g => rhoZ (gridCenter g) z ≤ r' + (W : ℝ))
    have hcov_u : (cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
        rhoZ u z ≤ r' ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω) ⊆
        nearG.biUnion (fun g => (cubeZ (gridCenter g) W).filter
          (fun u => redT (L := L) u ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)) := by
      intro u hu
      obtain ⟨hu_box, huz, hu_blk⟩ := Finset.mem_filter.mp hu
      let g : Fin d → ℤ := fun i => (u i - x₀ i) / (W : ℤ)
      have hg_dist : rhoZ u (gridCenter g) ≤ (W : ℝ) := by
        unfold rhoZ; rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg W)]; intro i
        rw [Real.norm_eq_abs, abs_le]; dsimp only [gridCenter, g]
        have hWpos : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW_ge1
        have hmod_nn : 0 ≤ (u i - x₀ i) % (W : ℤ) := Int.emod_nonneg _ hWpos.ne'
        have hmod_lt : (u i - x₀ i) % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos _ hWpos
        have hdiv := Int.mul_ediv_add_emod (u i - x₀ i) (W : ℤ)
        have hdiff : u i - (x₀ i + (u i - x₀ i) / (W : ℤ) * (W : ℤ)) = (u i - x₀ i) % (W : ℤ) := by linarith
        have hcast : (u i : ℝ) - ((x₀ i + (u i - x₀ i) / (W : ℤ) * (W : ℤ) : ℤ) : ℝ) =
            (((u i - x₀ i) % (W : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiff
        rw [hcast]; exact ⟨by exact_mod_cast (by linarith : -(W : ℤ) ≤ (u i - x₀ i) % (W : ℤ)),
          by exact_mod_cast hmod_lt.le⟩
      have hg_mem : g ∈ gridPts := by
        rw [mem_cubeZ_iff_rhoZ_le]; unfold rhoZ
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg G_rad)]; intro i
        have hu_r : rhoZ u x₀ ≤ 2 * A + 2 :=
          (mem_cubeZ_iff_rhoZ_le.mp hu_box).trans (Nat.floor_le (by linarith))
        have hg_r : rhoZ (gridCenter g) x₀ ≤ 2 * A + 2 + (W : ℝ) :=
          (rhoZ_tri _ u x₀).trans (by rw [rhoZ_symm]; linarith)
        have hgi : |(g i : ℝ) * (W : ℝ)| ≤ 2 * A + 2 + (W : ℝ) := by
          have h1 := (norm_le_pi_norm (fun j => ((gridCenter g j : ℤ) : ℝ) - (x₀ j : ℝ)) i).trans hg_r
          have h2 : ((gridCenter g i : ℤ) : ℝ) - (x₀ i : ℝ) = (g i : ℝ) * (W : ℝ) := by
            dsimp only [gridCenter]; push_cast; ring
          simpa [Real.norm_eq_abs, h2] using h1
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (W : ℝ))] at hgi
        have hdiv : |(g i : ℝ)| ≤ (2 * A + 2) / (W : ℝ) + 1 := by
          have hWposR : (0 : ℝ) < (W : ℝ) := by positivity
          have heq : ((2 * A + 2) / (W : ℝ) + 1) * (W : ℝ) = 2 * A + 2 + (W : ℝ) := by field_simp
          nlinarith [heq, hgi, hWposR]
        have hG : (2 * A + 2) / (W : ℝ) + 1 ≤ (G_rad : ℝ) := by
          dsimp only [G_rad]; push_cast; linarith [Nat.le_ceil ((2 * A + 2) / (W : ℝ))]
        simpa [Real.norm_eq_abs] using hdiv.trans hG
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_mem,
        (rhoZ_tri _ u z).trans (by rw [rhoZ_symm]; linarith)⟩,
        Finset.mem_filter.mpr ⟨mem_cubeZ_iff_rhoZ_le.mpr hg_dist,
          blockedAtLayer_subset_blockedEAt hL bt.hd hN s₀ (snapLayer m) T₀ ω hu_blk⟩⟩
    have hnear_card : (nearG.card : ℝ) ≤ (8 * (1 + r' / Real.sqrt β)) ^ d := by
      let g₀ : Fin d → ℤ := fun i => (z i - x₀ i) / (W : ℤ)
      let R_g : ℕ := Nat.ceil (r' / (W : ℝ)) + 2
      have hsub_g : nearG ⊆ cubeZ g₀ R_g := by
        intro g hg
        have hgz : rhoZ (gridCenter g) z ≤ r' + (W : ℝ) := (Finset.mem_filter.mp hg).2
        rw [mem_cubeZ_iff_rhoZ_le]; unfold rhoZ
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R_g)]; intro i
        have hi := (norm_le_pi_norm (fun j => ((gridCenter g j : ℤ) : ℝ) - (z j : ℝ)) i).trans hgz
        rw [Real.norm_eq_abs] at hi ⊢
        have hWpos : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW_ge1
        have hmod_nn : 0 ≤ (z i - x₀ i) % (W : ℤ) := Int.emod_nonneg _ hWpos.ne'
        have hmod_lt : (z i - x₀ i) % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos _ hWpos
        have hdiv := Int.mul_ediv_add_emod (z i - x₀ i) (W : ℤ)
        have heq : ((g i : ℝ) - (g₀ i : ℝ)) * (W : ℝ) =
            (((gridCenter g i : ℤ) : ℝ) - (z i : ℝ)) + (((z i - x₀ i) % (W : ℤ) : ℤ) : ℝ) := by
          have hz_int : (g i - g₀ i) * (W : ℤ) = (gridCenter g i - z i) + (z i - x₀ i) % (W : ℤ) := by
            dsimp only [gridCenter, g₀]; linarith
          exact_mod_cast hz_int
        have habs_mul : |(g i : ℝ) - (g₀ i : ℝ)| * (W : ℝ) ≤ r' + 2 * (W : ℝ) := by
          have h1 : |(g i : ℝ) - (g₀ i : ℝ)| * (W : ℝ) = |((g i : ℝ) - (g₀ i : ℝ)) * (W : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (W : ℝ))]
          rw [h1, heq]
          have hmod_R : |(((z i - x₀ i) % (W : ℤ) : ℤ) : ℝ)| ≤ (W : ℝ) := by
            rw [abs_of_nonneg (by exact_mod_cast hmod_nn)]; exact_mod_cast hmod_lt.le
          exact (abs_add_le _ _).trans (by linarith)
        have hdiv_le : |(g i : ℝ) - (g₀ i : ℝ)| ≤ r' / (W : ℝ) + 2 := by
          have hWposR : (0 : ℝ) < (W : ℝ) := by positivity
          have heq2 : (r' / (W : ℝ) + 2) * (W : ℝ) = r' + 2 * (W : ℝ) := by field_simp
          nlinarith [heq2, habs_mul, hWposR]
        have hRg : r' / (W : ℝ) + 2 ≤ (R_g : ℝ) := by
          dsimp only [R_g]; push_cast; linarith [Nat.le_ceil (r' / (W : ℝ))]
        exact hdiv_le.trans hRg
      have hcard_le : (nearG.card : ℝ) ≤ ((2 * R_g + 1 : ℕ) : ℝ) ^ d := by
        have := Finset.card_le_card hsub_g; rw [card_cubeZ] at this; exact_mod_cast this
      refine hcard_le.trans (pow_le_pow_left₀ (by positivity) ?_ d)
      have h1 : (R_g : ℝ) < r' / (W : ℝ) + 3 := by
        have hcl := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r' / (W : ℝ))
        dsimp only [R_g]; push_cast; linarith only [hcl]
      have h2 : r' / (W : ℝ) ≤ r' / Real.sqrt β :=
        div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hβpos) hW_ge_sqrt
      have hdiv_nn : 0 ≤ r' / Real.sqrt β := by positivity
      push_cast; linarith
    have hper_g : ∀ g ∈ nearG,
        (((cubeZ (gridCenter g) W).filter (fun u => redT (L := L) u ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card : ℝ) ≤
        (T_blk : ℝ) := by
      intro g hg
      have hg_pt : g ∈ gridPts := (Finset.mem_filter.mp hg).1
      have hlt := h2_ok m g hg_pt
      have hinj : Set.InjOn (redT (L := L)) (cubeZ (gridCenter g) W : Set (Fin d → ℤ)) := by
        intro a ha b hb hab
        have hWL : (W : ℝ) < (L : ℝ) / 2 := by
          linarith [hW_le, hSqrt_le_A, hLA]
        have ha' : rhoZ a (gridCenter g) < (L : ℝ) / 2 := (mem_cubeZ_iff_rhoZ_le.mp ha).trans_lt hWL
        have hb' : rhoZ b (gridCenter g) < (L : ℝ) / 2 := (mem_cubeZ_iff_rhoZ_le.mp hb).trans_lt hWL
        rw [← liftT_redT ha', ← liftT_redT hb', hab]
      have hcard_eq : ((cubeZ (gridCenter g) W).filter (fun u => redT (L := L) u ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card =
          (((cubeZ (gridCenter g) W).image (redT (L := L))).filter (fun v => v ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card := by
        rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
        congr 1; ext v; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨⟨u, hu1, rfl⟩, hu2⟩
        · rintro ⟨⟨u, hu1, rfl⟩, hu2⟩; exact ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [hcard_eq]; exact_mod_cast hlt.le
    have hbi_le := (Finset.card_le_card hcov_u).trans Finset.card_biUnion_le
    have hR_le : (((cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
        rhoZ u z ≤ r' ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω)).card : ℝ) ≤
        ∑ g ∈ nearG, (((cubeZ (gridCenter g) W).filter
          (fun u => redT (L := L) u ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card : ℝ) := by
      exact_mod_cast hbi_le
    calc _ ≤ ∑ _g ∈ nearG, (T_blk : ℝ) := hR_le.trans (Finset.sum_le_sum hper_g)
      _ = (nearG.card : ℝ) * (T_blk : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (1 + r' / Real.sqrt β)) ^ d * (T_blk : ℝ) := mul_le_mul_of_nonneg_right hnear_card (Nat.cast_nonneg _)
  have hβ64_le32 : β ^ ((1 : ℝ) / 64) ≤ β ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
  have hβ64_sq : β ^ ((1 : ℝ) / 64) * β ^ ((1 : ℝ) / 64) = β ^ ((1 : ℝ) / 32) := by
    rw [← Real.rpow_add hβpos]; norm_num
  refine ⟨h1_ok, ?_, ?_⟩
  · -- Verify `(D7)` property (2): blocked sites in `B(z, r) ∩ B(x₀, A + 1)` at EVERY layer `s`!
    intro s_lay z hzA r hr1
    obtain ⟨m, k, hk_lt, rfl, _⟩ := hlayer_snap s_lay
    let S_w := (cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
      rhoZ w z ≤ r ∧ redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (cycLayer (snapLayer m) k) ω)
    let S_u := (cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
      rhoZ u z ≤ r + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω)
    let backLift : (Fin d → ℤ) → (Fin d → ℤ) := fun w =>
      liftT (L := L) x₀ ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w))
    have hmaps_w : ∀ w ∈ S_w, backLift w ∈ S_u := by
      intro w hw
      obtain ⟨hw_box, hwz, hw_blk⟩ := Finset.mem_filter.mp hw
      have hw_vert : w ∈ boxVerts := by
        rw [mem_cubeZ_iff_rhoZ_le]; exact (mem_cubeZ_iff_rhoZ_le.mp hw_box).trans (by
          have h1 : Nat.floor (A + 1) ≤ Nat.floor (A + 2) := Nat.floor_mono (by linarith)
          exact_mod_cast h1)
      have hjmp_lt : pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap)
          ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w)) < ℓ :=
        h3_ok m w hw_vert k hk_lt.le
      have hdistT : rhoT (redT (L := L) w) ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w)) ≤ (ℓ : ℝ) := by
        have h1 := rhoT_segPermFwd_le hL bt.hd hN ω (snapLayer m) hk_lt.le
          ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w))
        rw [Equiv.apply_symm_apply] at h1
        exact h1.trans (by exact_mod_cast hjmp_lt.le)
      have hw_rad : rhoZ w x₀ ≤ A + 1 := (mem_cubeZ_iff_rhoZ_le.mp hw_box).trans (Nat.floor_le (by linarith))
      have hdist_x0 : rhoT ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w)) (redT x₀) ≤ 2 * A + 1 := by
        have htw : rhoT (redT (L := L) w) (redT x₀) = rhoZ w x₀ := rhoT_redT_eq_rhoZ (by linarith)
        have htri := rhoT_tri ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w)) (redT w) (redT x₀)
        rw [rhoT_symm _ (redT w), htw] at htri; linarith
      have hu_rad : rhoZ (backLift w) x₀ ≤ 2 * A + 1 := by
        dsimp only [backLift]; rw [rhoZ_liftT]; exact hdist_x0
      have hu_box : backLift w ∈ cubeZ x₀ (Nat.floor (2 * A + 2)) := by
        rw [mem_cubeZ_iff_rhoZ_le]
        have hfl : 2 * A + 1 ≤ (Nat.floor (2 * A + 2) : ℝ) := by
          have := Nat.lt_floor_add_one (2 * A + 2); linarith
        linarith
      have hu_z : rhoZ (backLift w) z ≤ r + (ℓ : ℝ) := by
        have hwu_lt : rhoZ (backLift w) w < (L : ℝ) / 2 :=
          (rhoZ_tri _ x₀ w).trans_lt (by rw [rhoZ_symm x₀ w]; linarith)
        have hwu_eq : rhoZ (backLift w) w = rhoT (redT (L := L) (backLift w)) (redT w) :=
          (rhoT_redT_eq_rhoZ hwu_lt).symm
        dsimp only [backLift] at hwu_eq; rw [redT_liftT, rhoT_symm] at hwu_eq
        exact (rhoZ_tri _ w z).trans (by linarith)
      have hu_blk : redT (L := L) (backLift w) ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω := by
        dsimp only [backLift]; rw [redT_liftT]
        have hiff := segPermFwd_mem_blockedAtLayer hL bt.hd hN s₀ T₀ ω (snapLayer m) k
          ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w))
        rw [Equiv.apply_symm_apply] at hiff
        exact hiff.mp hw_blk
      exact Finset.mem_filter.mpr ⟨hu_box, hu_z, hu_blk⟩
    have hinj_w : Set.InjOn backLift S_w := by
      intro w₁ h1 w₂ h2 heq
      have hred := congrArg (redT (L := L)) heq
      dsimp only [backLift] at hred; rw [redT_liftT, redT_liftT] at hred
      have hred_eq : redT (L := L) w₁ = redT (L := L) w₂ := (segPermFwd hL bt.hd hN ω (snapLayer m) k).symm.injective hred
      have hw1 : rhoZ w₁ x₀ < (L : ℝ) / 2 :=
        ((mem_cubeZ_iff_rhoZ_le.mp (Finset.mem_filter.mp h1).1).trans (Nat.floor_le (by linarith))).trans_lt (by linarith)
      have hw2 : rhoZ w₂ x₀ < (L : ℝ) / 2 :=
        ((mem_cubeZ_iff_rhoZ_le.mp (Finset.mem_filter.mp h2).1).trans (Nat.floor_le (by linarith))).trans_lt (by linarith)
      rw [← liftT_redT hw1, ← liftT_redT hw2, hred_eq]
    have hcard_le : (S_w.card : ℝ) ≤ (S_u.card : ℝ) := by
      have hnat : S_w.card ≤ S_u.card := by
        rw [← Finset.card_image_of_injOn hinj_w]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_w)
      exact_mod_cast hnat
    have hsnap := hsnap_cnt m z (r + (ℓ : ℝ)) (by linarith) (by linarith)
    refine (hcard_le.trans hsnap).trans ?_
    have h1r : 8 * (1 + (r + (ℓ : ℝ)) / Real.sqrt β) ≤ 24 * (1 + r / Real.sqrt β) := by
      rw [add_div]
      have hℓ_div : (ℓ : ℝ) / Real.sqrt β ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hβpos)).mpr hℓ_le_sqrt
      have hr_nn : 0 ≤ r / Real.sqrt β := by positivity
      linarith
    have hTblk32 : (T_blk : ℝ) ≤ 2 * β ^ ((1 : ℝ) / 32) :=
      hTblk_le.trans (mul_le_mul_of_nonneg_left hβ64_le32 (by norm_num))
    calc (8 * (1 + (r + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ)
        ≤ (24 * (1 + r / Real.sqrt β)) ^ d * (2 * β ^ ((1 : ℝ) / 32)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1r d) hTblk32 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (24 : ℝ) ^ d * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d := by rw [mul_pow]; ring
      _ ≤ C_d7 * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d := by
          dsimp only [C_d7]
          have : 0 ≤ (24 : ℝ) ^ d * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d := by positivity
          linarith
  · -- Verify `(D7)` property (3): unit-interval forced jumps touching `B(z, r) ∩ B(x₀, A + 1)`!
    intro r₀ R_u hRu z hzA r hr1
    have hRu_le_N : R_u ≤ N := by
      have h1 : (R_u : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast h1
    -- Explicit 6-element finset `S_m` of snapshot indices covering all `i ∈ range (2 * d * R_u)`:
    let clampM : ℕ → Fin M_snap := fun a => ⟨min (M_snap - 1) a, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
    let m_st : ℕ := r₀.val * M_snap / N
    let S_m : Finset (Fin M_snap) :=
      {clampM m_st, clampM (m_st + 1), clampM (m_st + 2), clampM 0, clampM 1, clampM 2}
    have hSm_card : (S_m.card : ℝ) ≤ 6 := by
      have h6 : S_m.card ≤ 6 := by
        dsimp only [S_m]
        have c1 := Finset.card_insert_le (clampM m_st) {clampM (m_st + 1), clampM (m_st + 2), clampM 0, clampM 1, clampM 2}
        have c2 := Finset.card_insert_le (clampM (m_st + 1)) {clampM (m_st + 2), clampM 0, clampM 1, clampM 2}
        have c3 := Finset.card_insert_le (clampM (m_st + 2)) {clampM 0, clampM 1, clampM 2}
        have c4 := Finset.card_insert_le (clampM 0) {clampM 1, clampM 2}
        have c5 := Finset.card_insert_le (clampM 1) {clampM 2}
        simp only [Finset.card_singleton] at c5
        omega
      exact_mod_cast h6
    have hRuM_le : R_u * M_snap ≤ 2 * N := by
      have h1 : (R_u : ℝ) * (M_snap : ℝ) ≤ 2 * (N : ℝ) := by
        calc (R_u : ℝ) * (M_snap : ℝ) ≤ (R_u : ℝ) * (2 * β) := mul_le_mul_of_nonneg_left hMsnap_le (Nat.cast_nonneg _)
          _ = 2 * ((R_u : ℝ) * β) := by ring
          _ ≤ 2 * (N : ℝ) := by linarith
      exact_mod_cast h1
    -- Define the finite set `E_all` of forced-jump `(i, w)` pairs, split into `w ∈ B` (Case A) and `mate w ∈ B` (Case B):
    let layAt : ℕ → Fin (numLayers d N) := fun i => cycLayer (cycLayer s₀ (2 * d * r₀.val)) i
    let E_A : Finset (ℕ × (Fin d → ℤ)) :=
      ((Finset.range (2 * d * R_u)) ×ˢ cubeZ x₀ (Nat.floor (A + 1))).filter (fun p =>
        rhoZ p.2 z ≤ r ∧
        ω (Sum.inl (edgeSwOf hL bt.hd (layAt p.1) (redT p.2))) = true ∧
        redT (L := L) p.2 ∈ blockedAtLayer hL bt.hd hN P (layAt p.1) ω)
    let E_B : Finset (ℕ × (Fin d → ℤ)) :=
      ((Finset.range (2 * d * R_u)) ×ˢ cubeZ x₀ (Nat.floor (A + 1))).filter (fun p =>
        rhoZ p.2 z ≤ r ∧
        ω (Sum.inl (edgeSwOf hL bt.hd (layAt p.1) (redT p.2))) = true ∧
        mate (layerM bt.hd (layAt p.1)) (redT p.2) ∈ blockedAtLayer hL bt.hd hN P (layAt p.1) ω)
    have hsum_le_AB : (∑ i ∈ Finset.range (2 * d * R_u),
        (((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
            rhoZ w z ≤ r ∧
            ω (Sum.inl (edgeSwOf hL bt.hd (layAt i) (redT w))) = true ∧
            (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω ∨
             mate (layerM bt.hd (layAt i)) (redT w) ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω))).card : ℝ)) ≤
        (E_A.card : ℝ) + (E_B.card : ℝ) := by
      have hnat : (∑ i ∈ Finset.range (2 * d * R_u),
          ((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
            rhoZ w z ≤ r ∧
            ω (Sum.inl (edgeSwOf hL bt.hd (layAt i) (redT w))) = true ∧
            (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω ∨
             mate (layerM bt.hd (layAt i)) (redT w) ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω))).card) ≤
          E_A.card + E_B.card := by
        have hcard_eq : (∑ i ∈ Finset.range (2 * d * R_u),
            ((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
              rhoZ w z ≤ r ∧
              ω (Sum.inl (edgeSwOf hL bt.hd (layAt i) (redT w))) = true ∧
              (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω ∨
               mate (layerM bt.hd (layAt i)) (redT w) ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω))).card) =
            (E_A ∪ E_B).card := by
          have hbi : E_A ∪ E_B = (Finset.range (2 * d * R_u)).biUnion (fun i =>
              ((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
                rhoZ w z ≤ r ∧
                ω (Sum.inl (edgeSwOf hL bt.hd (layAt i) (redT w))) = true ∧
                (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω ∨
                 mate (layerM bt.hd (layAt i)) (redT w) ∈ blockedAtLayer hL bt.hd hN P (layAt i) ω))).image (fun w => (i, w))) := by
            ext ⟨i, w⟩
            simp only [E_A, E_B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro (⟨⟨hi, hw⟩, hrw, hsw, hblk⟩ | ⟨⟨hi, hw⟩, hrw, hsw, hblk⟩)
              · exact ⟨i, hi, w, ⟨hw, hrw, hsw, Or.inl hblk⟩, rfl, rfl⟩
              · exact ⟨i, hi, w, ⟨hw, hrw, hsw, Or.inr hblk⟩, rfl, rfl⟩
            · rintro ⟨i', hi', w', ⟨hw', hrw, hsw, hblk | hblk⟩, rfl, rfl⟩
              · exact Or.inl ⟨⟨hi', hw'⟩, hrw, hsw, hblk⟩
              · exact Or.inr ⟨⟨hi', hw'⟩, hrw, hsw, hblk⟩
          rw [hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro i _
            rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => (Prod.mk.inj h).2)]
          · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (Prod.mk.inj heq).1.symm
        rw [hcard_eq]; exact Finset.card_union_le E_A E_B
      exact_mod_cast hnat
    -- Show every `i < 2 * d * R_u` maps into `S_m`:
    have hlay_in_Sm : ∀ i ∈ Finset.range (2 * d * R_u),
        ∃ (m : Fin M_snap) (k : ℕ), m ∈ S_m ∧ k < 2 * d * R_snap ∧ layAt i = cycLayer (snapLayer m) k := by
      intro i hi
      have hi_lt : i < 2 * d * R_u := Finset.mem_range.mp hi
      obtain ⟨m, k, hk_lt, hlay_eq, hm_eq⟩ := hlayer_snap (layAt i)
      refine ⟨m, k, ?_, hk_lt, hlay_eq⟩
      have hΔ_eq : ((layAt i).val + numLayers d N - s₀.val) % numLayers d N =
          (2 * d * r₀.val + i) % numLayers d N := by
        unfold layAt cycLayer; dsimp only
        have hs0_lt : s₀.val < numLayers d N := s₀.isLt
        have h1 : ((s₀.val + 2 * d * r₀.val) % numLayers d N + i) % numLayers d N =
            (s₀.val + (2 * d * r₀.val + i)) % numLayers d N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1]
        have hlt := Nat.mod_lt (s₀.val + (2 * d * r₀.val + i)) (numLayers_pos bt.hd hN)
        have h2 : ((s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N - s₀.val) % numLayers d N =
            (2 * d * r₀.val + i) % numLayers d N := by
          have hmod_add : (s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N - s₀.val + s₀.val =
              (s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N := by omega
          have hcong : ((s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N - s₀.val) % numLayers d N + s₀.val ≡
              (2 * d * r₀.val + i) % numLayers d N + s₀.val [MOD numLayers d N] := by
            have ha := (Nat.mod_modEq ((s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N - s₀.val) (numLayers d N)).add_right s₀.val
            rw [hmod_add] at ha
            have hb : (s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N ≡
                s₀.val + (2 * d * r₀.val + i) [MOD numLayers d N] := by
              rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
            have hc : s₀.val + (2 * d * r₀.val + i) ≡ (2 * d * r₀.val + i) % numLayers d N + s₀.val [MOD numLayers d N] := by
              rw [add_comm s₀.val]; exact (Nat.mod_modEq _ _).symm.add_right s₀.val
            exact ha.trans (hb.trans hc)
          have hx := Nat.mod_lt ((s₀.val + (2 * d * r₀.val + i)) % numLayers d N + numLayers d N - s₀.val) (numLayers_pos bt.hd hN)
          have hy := Nat.mod_lt (2 * d * r₀.val + i) (numLayers_pos bt.hd hN)
          have hsplit : ∀ a b : ℕ, a < numLayers d N → b < numLayers d N →
              (a + b) % numLayers d N = if a + b < numLayers d N then a + b else a + b - numLayers d N := by
            intro a b ha' hb'; split_ifs with hlt'
            · exact Nat.mod_eq_of_lt hlt'
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.ModEq, hsplit _ _ hx hs0_lt, hsplit _ _ hy hs0_lt] at hcong
          split_ifs at hcong <;> omega
        exact h2
      rw [hΔ_eq] at hm_eq
      let r_cur : ℕ := ((2 * d * r₀.val + i) % numLayers d N) / (2 * d)
      have hrcur_cases : (r₀.val ≤ r_cur ∧ r_cur < r₀.val + R_u) ∨ r_cur < R_u := by
        have h2d : 0 < 2 * d := by have := bt.hd; omega
        have hnum : numLayers d N = 2 * d * N := rfl
        by_cases hwrap : 2 * d * r₀.val + i < 2 * d * N
        · left
          dsimp only [r_cur]; rw [hnum, Nat.mod_eq_of_lt hwrap]
          have h1 : 2 * d * r₀.val ≤ 2 * d * r₀.val + i := Nat.le_add_right _ _
          have h2 : r₀.val ≤ (2 * d * r₀.val + i) / (2 * d) := by
            have := Nat.div_le_div_right (c := 2 * d) h1; rwa [Nat.mul_div_right _ h2d] at this
          have h3 : 2 * d * r₀.val + i < 2 * d * (r₀.val + R_u) := by nlinarith
          have h4 : (2 * d * r₀.val + i) / (2 * d) < r₀.val + R_u := by
            exact (Nat.div_lt_iff_lt_mul h2d).mpr (by nlinarith)
          exact ⟨h2, h4⟩
        · right
          have hlt2 : 2 * d * r₀.val + i < 2 * d * N + 2 * d * R_u := by
            have : r₀.val < N := r₀.isLt; nlinarith
          have hRu_2d : 2 * d * R_u ≤ 2 * d * N := Nat.mul_le_mul_left (2 * d) hRu_le_N
          have hsub_lt : 2 * d * r₀.val + i - 2 * d * N < 2 * d * R_u := by omega
          have hmod : (2 * d * r₀.val + i) % (2 * d * N) = 2 * d * r₀.val + i - 2 * d * N := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [r_cur]; rw [hnum, hmod]
          exact (Nat.div_lt_iff_lt_mul h2d).mpr (by rw [mul_comm R_u (2 * d)]; exact hsub_lt)
      have hval_in : r_cur * M_snap / N = m_st ∨ r_cur * M_snap / N = m_st + 1 ∨ r_cur * M_snap / N = m_st + 2 ∨
          r_cur * M_snap / N = 0 ∨ r_cur * M_snap / N = 1 ∨ r_cur * M_snap / N = 2 := by
        set q_m : ℕ := r_cur * M_snap / N
        rcases hrcur_cases with ⟨h1, h2⟩ | h2
        · have hlo : m_st ≤ q_m := Nat.div_le_div_right (Nat.mul_le_mul_right M_snap h1)
          have hhi : q_m ≤ m_st + 2 := by
            have hmul : r_cur * M_snap ≤ r₀.val * M_snap + 2 * N := by
              have := Nat.mul_le_mul_right M_snap h2.le
              rw [Nat.add_mul] at this; linarith
            have hdiv := Nat.div_le_div_right (c := N) hmul
            rw [Nat.add_mul_div_right _ _ hN] at hdiv
            exact hdiv
          omega
        · have hhi : q_m ≤ 2 := by
            have hmul : r_cur * M_snap ≤ 2 * N := (Nat.mul_le_mul_right M_snap h2.le).trans hRuM_le
            have hdiv := Nat.div_le_div_right (c := N) hmul
            rw [Nat.mul_div_cancel _ hN] at hdiv
            exact hdiv
          omega
      have hm_fin : m = clampM (r_cur * M_snap / N) := Fin.ext hm_eq
      rw [hm_fin]
      rcases hval_in with h | h | h | h | h | h <;> rw [h] <;> simp [S_m]
    -- Unified bound on `E_A.card` and `E_B.card` via injection into `S_m × S_u(r + 1 + ℓ) × Fin (2*d*R_snap)`!
    have hlay_inj : ∀ i₁ ∈ Finset.range (2 * d * R_u), ∀ i₂ ∈ Finset.range (2 * d * R_u),
        layAt i₁ = layAt i₂ → i₁ = i₂ := by
      intro i₁ h1 i₂ h2 heq
      have hlt1 : i₁ < numLayers d N := lt_of_lt_of_le (Finset.mem_range.mp h1) (Nat.mul_le_mul_left (2 * d) hRu_le_N)
      have hlt2 : i₂ < numLayers d N := lt_of_lt_of_le (Finset.mem_range.mp h2) (Nat.mul_le_mul_left (2 * d) hRu_le_N)
      have hval := congrArg Fin.val heq
      unfold layAt cycLayer at hval; dsimp only at hval
      set a0 := (cycLayer s₀ (2 * d * r₀.val)).val
      have ha0 : a0 < numLayers d N := (cycLayer s₀ (2 * d * r₀.val)).isLt
      have hsplit : ∀ b : ℕ, b < numLayers d N →
          (a0 + b) % numLayers d N = if a0 + b < numLayers d N then a0 + b else a0 + b - numLayers d N := by
        intro b hb; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      change (a0 + i₁) % numLayers d N = (a0 + i₂) % numLayers d N at hval
      rw [hsplit i₁ hlt1, hsplit i₂ hlt2] at hval
      split_ifs at hval <;> omega
    let targetOf : Fin M_snap → Finset ((Fin d → ℤ) × Fin (2 * d * R_snap)) := fun m =>
      ((cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
          rhoZ u z ≤ r + 1 + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω ∧
          pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u) < ℓ)).biUnion
        (fun u => (jumpIndicesFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u)).image (fun k => (u, k)))
    have htarget_card : ∀ m : Fin M_snap, ((targetOf m).card : ℝ) ≤
        (ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ)) := by
      intro m
      have hbi : (targetOf m).card ≤ ∑ u ∈ (cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
          rhoZ u z ≤ r + 1 + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω ∧
          pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u) < ℓ),
          ((jumpIndicesFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u)).image (fun k => (u, k))).card :=
        Finset.card_biUnion_le
      have hle_sum : ((targetOf m).card : ℝ) ≤
          ∑ u ∈ (cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
            rhoZ u z ≤ r + 1 + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω ∧
            pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u) < ℓ), (ℓ : ℝ) := by
        refine (Nat.cast_le.mpr hbi).trans ?_
        rw [Nat.cast_sum]
        apply Finset.sum_le_sum; intro u hu
        have hlt := (Finset.mem_filter.mp hu).2.2.2
        have hcard_img : ((jumpIndicesFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u)).image (fun k => (u, k))).card ≤ ℓ :=
          Finset.card_image_le.trans hlt.le
        exact_mod_cast hcard_img
      have hsub_cnt : ((cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
            rhoZ u z ≤ r + 1 + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω ∧
            pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u) < ℓ)).card ≤
          ((cubeZ x₀ (Nat.floor (2 * A + 2))).filter (fun u =>
            rhoZ u z ≤ r + 1 + (ℓ : ℝ) ∧ redT (L := L) u ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω)).card :=
        Finset.card_le_card (fun u hu => by
          have := Finset.mem_filter.mp hu; exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.1⟩)
      refine hle_sum.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr hsub_cnt).trans (hsnap_cnt m z (r + 1 + (ℓ : ℝ)) (by linarith) (by linarith)))
        (Nat.cast_nonneg _)
    let bigTarget : Finset (Fin M_snap × (Fin d → ℤ) × Fin (2 * d * R_snap)) :=
      S_m.biUnion (fun m => (targetOf m).image (fun p => (m, p)))
    have hbig_card : (bigTarget.card : ℝ) ≤
        6 * (ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ)) := by
      have h1 : (bigTarget.card : ℝ) ≤ ∑ m ∈ S_m, ((targetOf m).card : ℝ) := by
        have hnat : bigTarget.card ≤ ∑ m ∈ S_m, (targetOf m).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun m _ => Finset.card_image_le))
        exact_mod_cast hnat
      calc (bigTarget.card : ℝ)
          ≤ ∑ _m ∈ S_m, ((ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ))) :=
            h1.trans (Finset.sum_le_sum (fun m _ => htarget_card m))
        _ = (S_m.card : ℝ) * ((ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * ((ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ))) :=
            mul_le_mul_of_nonneg_right hSm_card (by positivity)
        _ = _ := by ring
    -- Helper: inject any set of `(i, w)` with `w'` (either `w` or `liftT x₀ (mate (redT w))`) into `bigTarget`!
    have hinj_into_big : ∀ (isB : Bool),
        ((if isB then E_B else E_A).card : ℝ) ≤ (bigTarget.card : ℝ) := by
      intro isB
      -- For each `p ∈ E`, pick `(m, k)` from `hlay_in_Sm` and map `p ↦ (m, u_0, k)`:
      let pickMK : ℕ → Fin M_snap × Fin (2 * d * R_snap) := fun i =>
        if hi : i ∈ Finset.range (2 * d * R_u) then
          let ex := hlay_in_Sm i hi
          (ex.choose, ⟨ex.choose_spec.choose, ex.choose_spec.choose_spec.2.1⟩)
        else (⟨0, hMsnap_ge1⟩, ⟨0, by have := bt.hd; dsimp only [R_snap]; positivity⟩)
      let activeV : ℕ × (Fin d → ℤ) → Tor d L := fun p =>
        if isB then mate (layerM bt.hd (layAt p.1)) (redT p.2) else redT p.2
      let mapF : ℕ × (Fin d → ℤ) → Fin M_snap × (Fin d → ℤ) × Fin (2 * d * R_snap) := fun p =>
        let mk := pickMK p.1
        (mk.1, liftT (L := L) x₀ ((segPermFwd hL bt.hd hN ω (snapLayer mk.1) mk.2.val).symm (activeV p)), mk.2)
      have hmaps : ∀ p ∈ (if isB then E_B else E_A), mapF p ∈ bigTarget := by
        intro p hp
        have hmem : p.1 ∈ Finset.range (2 * d * R_u) ∧ p.2 ∈ cubeZ x₀ (Nat.floor (A + 1)) ∧
            rhoZ p.2 z ≤ r ∧ ω (Sum.inl (edgeSwOf hL bt.hd (layAt p.1) (redT p.2))) = true ∧
            activeV p ∈ blockedAtLayer hL bt.hd hN P (layAt p.1) ω := by
          cases isB
          · have h := Finset.mem_filter.mp hp; have hpr := Finset.mem_product.mp h.1
            exact ⟨hpr.1, hpr.2, h.2.1, h.2.2.1, h.2.2.2⟩
          · have h := Finset.mem_filter.mp hp; have hpr := Finset.mem_product.mp h.1
            exact ⟨hpr.1, hpr.2, h.2.1, h.2.2.1, h.2.2.2⟩
        obtain ⟨hi_r, hw_box, hwz, hsw, hblk⟩ := hmem
        let ex := hlay_in_Sm p.1 hi_r
        have hmk : pickMK p.1 = (ex.choose, ⟨ex.choose_spec.choose, ex.choose_spec.choose_spec.2.1⟩) := by
          dsimp only [pickMK]; simp only [hi_r, ↓reduceDIte]
        set m := ex.choose
        set k := ex.choose_spec.choose
        have hm_Sm : m ∈ S_m := ex.choose_spec.choose_spec.1
        have hk_lt : k < 2 * d * R_snap := ex.choose_spec.choose_spec.2.1
        have hlay_eq : layAt p.1 = cycLayer (snapLayer m) k := ex.choose_spec.choose_spec.2.2
        let w' : Fin d → ℤ := liftT (L := L) x₀ (activeV p)
        have hw_rad : rhoZ p.2 x₀ ≤ A + 1 :=
          (mem_cubeZ_iff_rhoZ_le.mp hw_box).trans (Nat.floor_le (by linarith only [hA_ge1]))
        have hw'_dist_w : rhoT (activeV p) (redT p.2) ≤ 1 := by
          cases isB
          · simp only [activeV, Bool.false_eq_true, ite_false]; rw [rhoT_self]; norm_num
          · simp only [activeV, ite_true]; exact rhoT_mate_le_one _ _
        have hw'_rad : rhoZ w' x₀ ≤ A + 2 := by
          dsimp only [w']; rw [rhoZ_liftT]
          have htw : rhoT (redT (L := L) p.2) (redT x₀) = rhoZ p.2 x₀ :=
            rhoT_redT_eq_rhoZ (by linarith only [hw_rad, hLA, hA_ge1])
          exact (rhoT_tri _ (redT p.2) (redT x₀)).trans (by linarith only [hw'_dist_w, htw, hw_rad])
        have hw'_vert : w' ∈ boxVerts := by
          rw [mem_cubeZ_iff_rhoZ_le]
          have hint : rhoZ w' x₀ ≤ (Nat.floor (A + 2) : ℝ) := by
            unfold rhoZ at hw'_rad ⊢
            rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]; intro j
            have hj := (norm_le_pi_norm (fun c => (w' c : ℝ) - (x₀ c : ℝ)) j).trans hw'_rad
            rw [Real.norm_eq_abs] at hj ⊢
            have habs : |(w' j : ℝ) - (x₀ j : ℝ)| = (((w' j - x₀ j).natAbs : ℕ) : ℝ) := by
              rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
            rw [habs] at hj ⊢; exact_mod_cast (Nat.le_floor hj)
          exact hint
        have hw'_red : redT (L := L) w' = activeV p := redT_liftT x₀ (activeV p)
        have hjmp_lt : pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap)
            ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p)) < ℓ := by
          rw [← hw'_red]; exact h3_ok m w' hw'_vert k hk_lt.le
        set u₀ : Fin d → ℤ := liftT (L := L) x₀ ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p))
        have hu0_red : redT (L := L) u₀ = (segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p) :=
          redT_liftT x₀ _
        have hdistT_u0 : rhoT (activeV p) (redT u₀) ≤ (ℓ : ℝ) := by
          rw [hu0_red]
          have h1 := rhoT_segPermFwd_le hL bt.hd hN ω (snapLayer m) hk_lt.le
            ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p))
          rw [Equiv.apply_symm_apply] at h1
          exact h1.trans (by exact_mod_cast hjmp_lt.le)
        have hu0_rad : rhoZ u₀ x₀ ≤ 2 * A + 2 := by
          dsimp only [u₀]; rw [rhoZ_liftT]
          have htri := rhoT_tri ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p)) (activeV p) (redT x₀)
          rw [rhoT_symm _ (activeV p), ← hu0_red] at htri
          have ha_x0 : rhoT (activeV p) (redT x₀) ≤ A + 2 := by rw [← rhoZ_liftT x₀ (activeV p)]; exact hw'_rad
          rw [← hu0_red]
          linarith only [htri, hdistT_u0, ha_x0, hℓ_leA]
        have hu0_box : u₀ ∈ cubeZ x₀ (Nat.floor (2 * A + 2)) := by
          rw [mem_cubeZ_iff_rhoZ_le]; unfold rhoZ at hu0_rad ⊢
          rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]; intro j
          have hj := (norm_le_pi_norm (fun c => (u₀ c : ℝ) - (x₀ c : ℝ)) j).trans hu0_rad
          rw [Real.norm_eq_abs] at hj ⊢
          have habs : |(u₀ j : ℝ) - (x₀ j : ℝ)| = (((u₀ j - x₀ j).natAbs : ℕ) : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
          rw [habs] at hj ⊢; exact_mod_cast (Nat.le_floor hj)
        have hu0_z : rhoZ u₀ z ≤ r + 1 + (ℓ : ℝ) := by
          have huw_lt : rhoZ u₀ p.2 < (L : ℝ) / 2 :=
            (rhoZ_tri _ x₀ p.2).trans_lt (by rw [rhoZ_symm x₀ p.2]; linarith only [hu0_rad, hw_rad, hLA, hA_ge1])
          have huw_eq : rhoZ u₀ p.2 = rhoT (redT u₀) (redT p.2) := (rhoT_redT_eq_rhoZ huw_lt).symm
          have htri_t : rhoT (redT u₀) (redT p.2) ≤ 1 + (ℓ : ℝ) :=
            (rhoT_tri _ (activeV p) (redT p.2)).trans (by rw [rhoT_symm (redT u₀)]; linarith only [hdistT_u0, hw'_dist_w])
          exact (rhoZ_tri _ p.2 z).trans (by linarith only [huw_eq, htri_t, hwz])
        have hu0_blk : redT (L := L) u₀ ∈ blockedAtLayer hL bt.hd hN P (snapLayer m) ω := by
          rw [hu0_red]
          have hiff := segPermFwd_mem_blockedAtLayer hL bt.hd hN s₀ T₀ ω (snapLayer m) k
            ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (activeV p))
          rw [Equiv.apply_symm_apply, ← hlay_eq] at hiff
          exact hiff.mp hblk
        have hk_jmp : (⟨k, hk_lt⟩ : Fin (2 * d * R_snap)) ∈
            jumpIndicesFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap) (redT u₀) := by
          rw [jumpIndicesFwd, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hu0_red, Equiv.apply_symm_apply, ← hlay_eq]
          cases isB
          · exact hsw
          · simp only [activeV, ite_true]; rw [edgeSwOf_mate]; exact hsw
        dsimp only [mapF]; rw [hmk]
        refine Finset.mem_biUnion.mpr ⟨m, hm_Sm, Finset.mem_image.mpr ⟨(u₀, ⟨k, hk_lt⟩), ?_, rfl⟩⟩
        refine Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu0_box, hu0_z, hu0_blk, ?_⟩,
          Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, hk_jmp, rfl⟩⟩
        rw [hu0_red]; exact hjmp_lt
      have hinj : Set.InjOn mapF ↑(if isB then E_B else E_A) := by
        intro p₁ h1 p₂ h2 heq
        have hi1 : p₁.1 ∈ Finset.range (2 * d * R_u) ∧ p₁.2 ∈ cubeZ x₀ (Nat.floor (A + 1)) := by
          cases isB <;> exact Finset.mem_product.mp (Finset.mem_filter.mp h1).1
        have hi2 : p₂.1 ∈ Finset.range (2 * d * R_u) ∧ p₂.2 ∈ cubeZ x₀ (Nat.floor (A + 1)) := by
          cases isB <;> exact Finset.mem_product.mp (Finset.mem_filter.mp h2).1
        have hmk1 : layAt p₁.1 = cycLayer (snapLayer (pickMK p₁.1).1) (pickMK p₁.1).2.val := by
          dsimp only [pickMK]; simp only [hi1.1, ↓reduceDIte]; exact (hlay_in_Sm p₁.1 hi1.1).choose_spec.choose_spec.2.2
        have hmk2 : layAt p₂.1 = cycLayer (snapLayer (pickMK p₂.1).1) (pickMK p₂.1).2.val := by
          dsimp only [pickMK]; simp only [hi2.1, ↓reduceDIte]; exact (hlay_in_Sm p₂.1 hi2.1).choose_spec.choose_spec.2.2
        have h1eq : (pickMK p₁.1).1 = (pickMK p₂.1).1 := congrArg (fun x => x.1) heq
        have h2eq : (pickMK p₁.1).2 = (pickMK p₂.1).2 := congrArg (fun x => x.2.2) heq
        have hueq : liftT (L := L) x₀ ((segPermFwd hL bt.hd hN ω (snapLayer (pickMK p₁.1).1) (pickMK p₁.1).2.val).symm (activeV p₁)) =
            liftT (L := L) x₀ ((segPermFwd hL bt.hd hN ω (snapLayer (pickMK p₂.1).1) (pickMK p₂.1).2.val).symm (activeV p₂)) :=
          congrArg (fun x => x.2.1) heq
        have hlay12 : layAt p₁.1 = layAt p₂.1 := by rw [hmk1, hmk2, h1eq, h2eq]
        have hp1_eq : p₁.1 = p₂.1 := hlay_inj p₁.1 hi1.1 p₂.1 hi2.1 hlay12
        have hact : activeV p₁ = activeV p₂ := by
          have hred := congrArg (redT (L := L)) hueq
          rw [redT_liftT, redT_liftT, h1eq, h2eq] at hred
          exact (segPermFwd hL bt.hd hN ω (snapLayer (pickMK p₂.1).1) (pickMK p₂.1).2.val).symm.injective hred
        have hred_w : redT (L := L) p₁.2 = redT (L := L) p₂.2 := by
          cases isB
          · exact hact
          · simp only [activeV, ite_true] at hact; rw [hp1_eq] at hact
            have hinv := congrArg (mate (layerM bt.hd (layAt p₂.1))) hact
            rwa [mate_invol hL, mate_invol hL] at hinv
        have hw1 : rhoZ p₁.2 x₀ < (L : ℝ) / 2 :=
          ((mem_cubeZ_iff_rhoZ_le.mp hi1.2).trans (Nat.floor_le (by linarith only [hA_ge1]))).trans_lt (by linarith only [hLA, hA_ge1])
        have hw2 : rhoZ p₂.2 x₀ < (L : ℝ) / 2 :=
          ((mem_cubeZ_iff_rhoZ_le.mp hi2.2).trans (Nat.floor_le (by linarith only [hA_ge1]))).trans_lt (by linarith only [hLA, hA_ge1])
        have hp2_eq : p₁.2 = p₂.2 := by rw [← liftT_redT hw1, ← liftT_redT hw2, hred_w]
        exact Prod.ext hp1_eq hp2_eq
      have hnat : (if isB then E_B else E_A).card ≤ bigTarget.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      exact_mod_cast hnat
    have hEA := hinj_into_big false
    have hEB := hinj_into_big true
    simp only [Bool.false_eq_true, ite_false, ite_true] at hEA hEB
    have h1r : 8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β) ≤ 24 * (1 + r / Real.sqrt β) := by
      rw [add_div, add_div]
      have h1_div : 1 / Real.sqrt β ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hβpos)).mpr (Real.one_le_sqrt.mpr hβ1)
      have hℓ_div : (ℓ : ℝ) / Real.sqrt β ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hβpos)).mpr hℓ_le_sqrt
      have hr_nn : 0 ≤ r / Real.sqrt β := by positivity
      linarith
    calc _ ≤ (E_A.card : ℝ) + (E_B.card : ℝ) := hsum_le_AB
      _ ≤ 2 * (bigTarget.card : ℝ) := by linarith
      _ ≤ 12 * (ℓ : ℝ) * ((8 * (1 + (r + 1 + (ℓ : ℝ)) / Real.sqrt β)) ^ d * (T_blk : ℝ)) := by linarith
      _ ≤ 12 * (2 * β ^ ((1 : ℝ) / 64)) * ((24 * (1 + r / Real.sqrt β)) ^ d * (2 * β ^ ((1 : ℝ) / 64))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ_le (by norm_num))
            (mul_le_mul (pow_le_pow_left₀ (by positivity) h1r d) hTblk_le (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 48 * (24 : ℝ) ^ d * (β ^ ((1 : ℝ) / 64) * β ^ ((1 : ℝ) / 64)) * (1 + r / Real.sqrt β) ^ d := by
          rw [mul_pow]; ring
      _ = C_d7 * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d := by rw [hβ64_sq]

set_option maxHeartbeats 1200000 in
/-- Combined failure probability bound for `¬ GoodExposureD7` from `Bad1`, `Bad2`, `Bad3`. -/
private lemma d7_fail_prob_le {d L N : ℕ} [NeZero L] (hd3 : 3 ≤ d) (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N)
    (k_blk : ℕ) (hk_eq : (k_blk : ℝ) = 64 * (2 * (d : ℝ) ^ 2 + 4))
    {C_A C_loc C_far c_far ξ_far C_k β q : ℝ}
    (hCA1 : 1 ≤ C_A) (hCloc : 0 < C_loc) (hCk_pos : 0 < C_k)
    (hβ1 : 1 ≤ β) (hβ16 : 16 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_reg : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ))
    (hLA : 100 * (C_A * β ^ ((d : ℝ) / 2) + 1) ≤ (L : ℝ))
    (hN_jf : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-2 * ((d : ℝ) / 2) ^ 2))
    (hFar_bd : C_far * Real.exp (-c_far * (C_A * β ^ ((d : ℝ) / 2)) ^ ξ_far) ≤ β ^ (-2 * ((d : ℝ) / 2) ^ 2))
    (hPath_bd : let ℓ : ℕ := Nat.ceil (β ^ ((1 : ℝ) / 64))
      (16 * (d : ℝ) * Real.exp 1 ≤ (ℓ : ℝ)) ∧
      ((ℓ + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ ≤ β ^ (-(2 * (d : ℝ) ^ 2 + 4)))
    (hβ_kblk : (k_blk : ℝ) + 2 ≤ β ^ ((1 : ℝ) / 64))
    (hRegAll : ∀ (s_mid : Fin (numLayers d N)) (B_tor : SwCfg d L N bt.hd → Finset (Tor d L)),
      (∀ ω, B_tor ω ⊆ blockedEAt hL bt.hd hN s_mid ω) →
      ∀ (x₀ : Fin d → ℤ) {A' : ℝ}, 1 ≤ A' → 100 * (A' + 1) ≤ (L : ℝ) →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (B_tor ω)) x₀ A') ≤
      C_loc * A' ^ d * β ^ (-((d : ℝ) ^ 2)) + C_far * Real.exp (-c_far * A' ^ ξ_far))
    (hBlk_at : ∀ (s_l : Fin (numLayers d N)) (S : Finset (Tor d L)),
      S.card = k_blk →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => S ⊆ blockedEAt hL bt.hd hN s_l ω) ≤
      (C_k * β ^ (-((d : ℝ) / 2))) ^ k_blk)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ) :
    let s : ℝ := (d : ℝ) / 2
    let A : ℝ := C_A * β ^ s
    let C_d7 : ℝ := 48 * (24 : ℝ) ^ d
    let C_fail : ℝ := 100 * (C_loc * C_A ^ d + 2) + 3 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk + 6 * (10 * C_A) ^ d
    cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ GoodExposureD7 bt hL hN β s₀ T₀ x₀ A C_d7 ω) ≤
    C_fail * β ^ (1 - 2 * s ^ 2) := by
  intro s A C_d7 C_fail
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA_ge1 : 1 ≤ A := by
    have h1 : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
    dsimp only [A]; nlinarith
  have hFar_le : ∀ {β' : ℝ}, β' = β → C_far * Real.exp (-c_far * (C_A * β' ^ s) ^ ξ_far) ≤ β' ^ (-2 * s ^ 2) := by
    rintro _ rfl; exact hFar_bd
  have hPath_le : ∀ {β' : ℝ}, β' = β →
      let ℓ : ℕ := Nat.ceil (β' ^ ((1 : ℝ) / 64))
      (16 * (d : ℝ) * Real.exp 1 ≤ (ℓ : ℝ)) ∧
      ((ℓ + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ ≤ β' ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by
    rintro _ rfl; exact hPath_bd
  have hβ_f : β = β := rfl
  have hβ_p : β = β := rfl
  let P := softPins d L N ∪ testPins s₀ T₀
  -- Define the 3 failure events `Bad1` (abs bad rounds), `Bad2` (snapshot block density), `Bad3` (unit path length):
  -- Part 1: Absolute bad rounds per period `> N / (100 * β)`:
  let badRound : Fin N → SwCfg d L N bt.hd → Prop := fun r ω =>
    ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s₀ (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
         x₀ A bt.M_nash (L / 4 + 2))
  have hBad1_le : cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)) ≤
      100 * (C_loc * C_A ^ d + 2) * β ^ (1 - 2 * s ^ 2) := by
    have hM_le : bt.M_nash ≤ bt.fc.Mstar := bt.hfc_M ▸ bt.fc.hMstar_nash
    have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
      have hL100 : (100 : ℝ) ≤ (L : ℝ) := by linarith
      have hL100N : 100 ≤ L := by exact_mod_cast hL100
      have : 2 * (L / 4 + 2) < L := by omega
      have hcast : (2 : ℝ) * ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
      linarith
    have hper_r : ∀ r : Fin N, cfgProb (L := L) (N := N) (hd := bt.hd) β q (badRound r) ≤
        (C_loc * C_A ^ d + 2) * β ^ (-2 * s ^ 2) := by
      intro r
      let s_r := cycLayer s₀ (2 * d * r.val)
      have hsplit : ∀ ω, badRound r ω →
          ¬ JumpFreeRound hL bt.hd hN P ω s_r ∨
          ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A := by
        intro ω hbad
        by_cases hjf : JumpFreeRound hL bt.hd hN P ω s_r
        · right; intro hreg; apply hbad; refine ⟨hjf, ?_⟩
          intro z hz
          have h1 := hreg.1 z (by linarith)
          have hsub : ((cubeZ x₀ (L / 4 + 2)).filter (fun w => redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P s_r ω)).filter
              (fun w => rhoZ w z ≤ (bt.M_nash : ℝ)) ⊆
              (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)).filter (fun w => rhoZ w z ≤ (bt.fc.Mstar : ℝ)) := by
            intro w hw
            have hw1 := Finset.mem_filter.mp hw
            have hw2 := Finset.mem_filter.mp hw1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw2.1, hw2.2⟩, hw1.2.trans (by exact_mod_cast hM_le)⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
        · exact Or.inl hjf
      have hjf_bd : cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => ¬ JumpFreeRound hL bt.hd hN P ω s_r) ≤
          (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) :=
        cfgProb_not_jumpFreeRound_le hL bt.hd hN hβpos hq0.le hq1.le P s_r
      have hreg_bd : cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A) ≤
          C_loc * A ^ d * β ^ (-((d : ℝ) ^ 2)) + C_far * Real.exp (-c_far * A ^ ξ_far) :=
        hRegAll s_r (fun ω => blockedAtLayer hL bt.hd hN P s_r ω)
          (fun ω => blockedAtLayer_subset_blockedEAt hL bt.hd hN s₀ s_r T₀ ω) x₀ hA_ge1 hLA
      have hAd_eq : A ^ d * β ^ (-((d : ℝ) ^ 2)) = C_A ^ d * β ^ (-2 * s ^ 2) := by
        dsimp only [A]
        rw [mul_pow, ← Real.rpow_natCast (β ^ s) d, ← Real.rpow_mul hβpos.le, mul_assoc, ← Real.rpow_add hβpos]
        congr 2; dsimp only [s]; ring
      have hfar_bd := hFar_le hβ_f
      refine ((cfgProb_mono hβpos hN hq0.le hq1.le hsplit).trans
        (cfgProb_or_le hβpos hN hq0.le hq1.le _ _)).trans ?_
      rw [mul_assoc, hAd_eq] at hreg_bd
      linarith [hjf_bd, hN_jf, hreg_bd, hfar_bd]
    -- Markov inequality on `∑ r : Fin N, 1_{badRound r}`:
    have hmarkov : cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)) *
        ((N : ℝ) / (100 * β)) ≤
        ∑ r : Fin N, cfgProb (L := L) (N := N) (hd := bt.hd) β q (badRound r) := by
      have hpt : ∀ ω : SwCfg d L N bt.hd,
          (if (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)
           then (N : ℝ) / (100 * β) else 0) ≤
          ∑ r : Fin N, if badRound r ω then (1 : ℝ) else 0 := by
        intro ω; rw [Finset.sum_boole]
        split_ifs with hlt
        · exact hlt.le
        · exact Nat.cast_nonneg _
      have h1 := cfgExp_mono hβpos hN hq0.le hq1.le hpt
      have hlhs : cfgExp (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => if (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)
            then (N : ℝ) / (100 * β) else 0) =
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)) *
            ((N : ℝ) / (100 * β)) := by
        unfold cfgExp cfgProb; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _
        by_cases h : (N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)
        · simp [h]
        · simp [h]
      have hrhs : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ∑ r : Fin N, if badRound r ω then (1 : ℝ) else 0) =
          ∑ r : Fin N, cfgProb (L := L) (N := N) (hd := bt.hd) β q (badRound r) := by
        unfold cfgExp cfgProb; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro ω _; by_cases h : badRound r ω <;> simp [h]
      rwa [hlhs, hrhs] at h1
    have hsum_le : ∑ r : Fin N, cfgProb (L := L) (N := N) (hd := bt.hd) β q (badRound r) ≤
        (N : ℝ) * ((C_loc * C_A ^ d + 2) * β ^ (-2 * s ^ 2)) := by
      calc _ ≤ ∑ _r : Fin N, ((C_loc * C_A ^ d + 2) * β ^ (-2 * s ^ 2)) := Finset.sum_le_sum (fun r _ => hper_r r)
        _ = (N : ℝ) * ((C_loc * C_A ^ d + 2) * β ^ (-2 * s ^ 2)) := by simp
    have hdiv := (le_div_iff₀ (by positivity : 0 < (N : ℝ) / (100 * β))).mpr (hmarkov.trans hsum_le)
    refine hdiv.trans_eq ?_
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hβpow : β * β ^ (-2 * s ^ 2) = β ^ (1 - 2 * s ^ 2) := by
      calc β * β ^ (-2 * s ^ 2) = β ^ (1 : ℝ) * β ^ (-2 * s ^ 2) := by rw [Real.rpow_one]
        _ = β ^ (1 + (-2 * s ^ 2)) := (Real.rpow_add hβpos 1 (-2 * s ^ 2)).symm
        _ = β ^ (1 - 2 * s ^ 2) := by congr 1; ring
    calc (N : ℝ) * ((C_loc * C_A ^ d + 2) * β ^ (-2 * s ^ 2)) / ((N : ℝ) / (100 * β))
        = 100 * (C_loc * C_A ^ d + 2) * (β * β ^ (-2 * s ^ 2)) := by field_simp
      _ = 100 * (C_loc * C_A ^ d + 2) * β ^ (1 - 2 * s ^ 2) := by rw [hβpow]
  -- Part 2 & Part 3: Partition the period `[0, N)` into `M_snap = ⌈β⌉₊` subintervals of `≤ ⌈N / M_snap⌉` rounds!
  let M_snap : ℕ := Nat.ceil β
  have hMsnap_ge1 : 1 ≤ M_snap := by
    have : (1 : ℝ) ≤ (M_snap : ℝ) := hβ1.trans (Nat.le_ceil β)
    exact_mod_cast this
  have hMsnap_le : (M_snap : ℝ) ≤ 2 * β := by
    have h1 := Nat.ceil_lt_add_one hβpos.le
    dsimp only [M_snap]; linarith
  let W : ℕ := Nat.ceil (Real.sqrt β)
  have hW_ge1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ1
    have h2 : (1 : ℝ) ≤ (W : ℝ) := this.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hW_le : (W : ℝ) ≤ 2 * Real.sqrt β := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
    have h2 : (1 : ℝ) ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ1
    dsimp only [W]; linarith
  let ℓ : ℕ := Nat.ceil (β ^ ((1 : ℝ) / 64))
  have hℓ_ge1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ β ^ ((1 : ℝ) / 64) := Real.one_le_rpow hβ1 (by norm_num)
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hℓ_le : (ℓ : ℝ) ≤ 2 * β ^ ((1 : ℝ) / 64) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hβpos.le ((1 : ℝ) / 64))
    have h2 : (1 : ℝ) ≤ β ^ ((1 : ℝ) / 64) := Real.one_le_rpow hβ1 (by norm_num)
    dsimp only [ℓ]; linarith
  have hℓ_le_sqrt : (ℓ : ℝ) ≤ Real.sqrt β := by
    have h2 : (2 : ℝ) * β ^ ((1 : ℝ) / 64) ≤ β ^ ((1 : ℝ) / 2) := by
      have h1 : (2 : ℝ) ≤ β ^ ((1 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hβ16 (by norm_num)
      calc (2 : ℝ) * β ^ ((1 : ℝ) / 64)
          ≤ β ^ ((1 : ℝ) / 4) * β ^ ((1 : ℝ) / 64) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = β ^ ((1 : ℝ) / 4 + 1 / 64) := (Real.rpow_add hβpos _ _).symm
        _ ≤ β ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    rw [Real.sqrt_eq_rpow]; linarith
  -- Snapshot round start `rSnap m := m * N / M_snap` for `m ∈ Fin M_snap`, and span `K_snap = 2 * d * (N / M_snap + 1)`:
  let R_snap : ℕ := N / M_snap + 2
  have hRsnap_le : (R_snap : ℝ) * β ≤ 2 * (N : ℝ) := by
    have h1 : ((N / M_snap : ℕ) : ℝ) ≤ (N : ℝ) / (M_snap : ℝ) := Nat.cast_div_le
    have h2 : (N : ℝ) / (M_snap : ℝ) * β ≤ (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (M_snap : ℝ))]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil β) hNpos.le
    have h3 : 2 * β ≤ (N : ℝ) := by
      have h8 : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_reg
      nlinarith only [h8, hdR, hβpos]
    dsimp only [R_snap]; push_cast; nlinarith only [h1, h2, h3, hβpos]
  have hKsnap_le_nl : 2 * d * R_snap ≤ numLayers d N := by
    have hM2 : 2 ≤ M_snap := by
      have : (2 : ℝ) ≤ β := by linarith
      exact_mod_cast this.trans (Nat.le_ceil β)
    have hN4 : 4 ≤ N := by
      have h8 : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_reg
      have : (4 : ℝ) ≤ (N : ℝ) := by nlinarith only [h8, hdR, hβ1]
      exact_mod_cast this
    unfold numLayers R_snap
    have : N / M_snap + 2 ≤ N := by
      have hdiv : N / M_snap ≤ N / 2 := Nat.div_le_div_left hM2 (by omega)
      omega
    exact Nat.mul_le_mul_left (2 * d) this
  -- Grid centers covering `cubeZ x₀ (⌊2 * A + 2⌋₊)` with half-width `W`:
  let G_rad : ℕ := Nat.ceil ((2 * A + 2) / (W : ℝ)) + 1
  let gridPts : Finset (Fin d → ℤ) := cubeZ 0 G_rad
  let gridCenter : (Fin d → ℤ) → (Fin d → ℤ) := fun g i => x₀ i + g i * (W : ℤ)
  have hGrad_le : (2 * G_rad + 1 : ℝ) ≤ 10 * C_A * β ^ (s - 1 / 2) := by
    have h1 : (G_rad : ℝ) ≤ (2 * A + 2) / (W : ℝ) + 2 := by
      dsimp only [G_rad]; push_cast
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * A + 2) / (W : ℝ))
      linarith
    have hW_ge_sq : Real.sqrt β ≤ (W : ℝ) := Nat.le_ceil _
    have h2 : (2 * A + 2) / (W : ℝ) ≤ 4 * C_A * β ^ (s - 1 / 2) := by
      have hA_ge : 2 * A + 2 ≤ 4 * A := by linarith
      calc (2 * A + 2) / (W : ℝ)
          ≤ (4 * A) / Real.sqrt β := div_le_div₀ (by positivity) hA_ge (Real.sqrt_pos.mpr hβpos) hW_ge_sq
        _ = 4 * C_A * (β ^ s / β ^ ((1 : ℝ) / 2)) := by dsimp only [A]; rw [Real.sqrt_eq_rpow]; ring
        _ = 4 * C_A * β ^ (s - 1 / 2) := by rw [← Real.rpow_sub hβpos]
    have h3 : (1 : ℝ) ≤ C_A * β ^ (s - 1 / 2) :=
      one_le_mul_of_one_le_of_one_le hCA1 (Real.one_le_rpow hβ1 (by linarith only [hs_ge]))
    have h4 : (5 : ℝ) ≤ 2 * C_A * β ^ (s - 1 / 2) := by
      have h4a : (4 : ℝ) ≤ β ^ (s - 1 / 2) := by
        calc (4 : ℝ) ≤ β ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hβ16]
          _ ≤ β ^ (s - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
      have h4b : (4 : ℝ) ≤ C_A * β ^ (s - 1 / 2) := by
        calc (4 : ℝ) = 1 * 4 := by ring
          _ ≤ C_A * β ^ (s - 1 / 2) := mul_le_mul hCA1 h4a (by norm_num) (by linarith only [hCA1])
      linarith only [h4b]
    linarith only [h1, h2, h3, h4]
  have hgrid_card : (gridPts.card : ℝ) ≤ (10 * C_A) ^ d * β ^ (d * (s - 1 / 2)) := by
    dsimp only [gridPts]; rw [card_cubeZ, Nat.cast_pow]
    have h1 : ((2 * G_rad + 1 : ℕ) : ℝ) ≤ 10 * C_A * β ^ (s - 1 / 2) := by push_cast; exact hGrad_le
    calc ((2 * G_rad + 1 : ℕ) : ℝ) ^ d
        ≤ (10 * C_A * β ^ (s - 1 / 2)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = (10 * C_A) ^ d * (β ^ (s - 1 / 2)) ^ d := mul_pow _ _ _
      _ = (10 * C_A) ^ d * β ^ (d * (s - 1 / 2)) := by
          rw [← Real.rpow_natCast (β ^ (s - 1 / 2)) d, ← Real.rpow_mul hβpos.le]; congr 2; ring
  -- Event `Bad2`: some snapshot `m : Fin M_snap` and grid block `g ∈ gridPts` has `≥ T_blk` blocked sites!
  let T_blk : ℕ := Nat.ceil (β ^ ((1 : ℝ) / 64)) + k_blk
  let snapLayer : Fin M_snap → Fin (numLayers d N) := fun m => cycLayer s₀ (2 * d * (m.val * N / M_snap))
  let Bad2 : SwCfg d L N bt.hd → Prop := fun ω =>
    ∃ m : Fin M_snap, ∃ g ∈ gridPts,
      T_blk ≤ (((cubeZ (gridCenter g) W).image (redT (L := L))).filter
        (fun v => v ∈ blockedEAt hL bt.hd hN (snapLayer m) ω)).card
  have hBad2_le : cfgProb (L := L) (N := N) (hd := bt.hd) β q Bad2 ≤
      3 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk * β ^ (1 - 2 * s ^ 2) := by
    have hpair_cov : ∀ ω, Bad2 ω → ∃ p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ gridPts,
        T_blk ≤ (((cubeZ (gridCenter p.2) W).image (redT (L := L))).filter
          (fun v => v ∈ blockedEAt hL bt.hd hN (snapLayer p.1) ω)).card := by
      rintro ω ⟨m, g, hg, hcard⟩; exact ⟨(m, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, hcard⟩
    refine ((cfgProb_mono hβpos hN hq0.le hq1.le hpair_cov).trans
      (cfgProb_biUnion_finset_le hβpos hN hq0.le hq1.le _ _)).trans ?_
    have hsingle3 : ∀ p : Fin M_snap × (Fin d → ℤ),
        cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => T_blk ≤ (((cubeZ (gridCenter p.2) W).image (redT (L := L))).filter
            (fun v => v ∈ blockedEAt hL bt.hd hN (snapLayer p.1) ω)).card) ≤
        (3 ^ d * C_k) ^ k_blk * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by
      intro p
      have hkT : k_blk < T_blk := by dsimp only [T_blk]; omega
      have h1 := cfgProb_block_blocked_gt_le hL bt.hd hN hβpos hq0.le hq1.le
        (mul_nonneg hCk_pos.le (Real.rpow_nonneg hβpos.le _))
        (snapLayer p.1) ((cubeZ (gridCenter p.2) W).image (redT (L := L))) k_blk T_blk hkT
        (hBlk_at (snapLayer p.1))
      refine h1.trans ?_
      have hsqrt_ge4 : 4 ≤ Real.sqrt β := by
        rw [Real.le_sqrt (by norm_num) hβpos.le]; linarith
      have hQcard : ((((cubeZ (gridCenter p.2) W).image (redT (L := L))).card : ℕ) : ℝ) ≤ 3 ^ d * β ^ s := by
        have hle1 : ((cubeZ (gridCenter p.2) W).image (redT (L := L))).card ≤ (cubeZ (gridCenter p.2) W).card :=
          Finset.card_image_le
        have hW_lt : (W : ℝ) < Real.sqrt β + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
        have hle2 : ((2 * W + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt β := by push_cast; linarith
        calc ((((cubeZ (gridCenter p.2) W).image (redT (L := L))).card : ℕ) : ℝ)
            ≤ ((cubeZ (gridCenter p.2) W).card : ℝ) := by exact_mod_cast hle1
          _ = ((2 * W + 1 : ℕ) : ℝ) ^ d := by rw [card_cubeZ, Nat.cast_pow]
          _ ≤ (3 * Real.sqrt β) ^ d := pow_le_pow_left₀ (by positivity) hle2 d
          _ = 3 ^ d * (Real.sqrt β) ^ d := mul_pow _ _ _
          _ = 3 ^ d * β ^ s := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul hβpos.le]
              congr 2; dsimp only [s]; ring
      have hnum : ((((cubeZ (gridCenter p.2) W).image (redT (L := L))).card : ℝ) * (C_k * β ^ (-s))) ^ k_blk ≤
          (3 ^ d * C_k) ^ k_blk := by
        apply pow_le_pow_left₀ (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hQcard (by positivity : 0 ≤ C_k * β ^ (-s))
        refine hmul.trans_eq ?_
        rw [mul_assoc, mul_left_comm (β ^ s), ← Real.rpow_add hβpos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hden : β ^ (2 * (d : ℝ) ^ 2 + 4) ≤ ((T_blk - k_blk : ℕ) : ℝ) ^ k_blk := by
        have hsub : T_blk - k_blk = Nat.ceil (β ^ ((1 : ℝ) / 64)) := by dsimp only [T_blk]; omega
        rw [hsub]
        calc β ^ (2 * (d : ℝ) ^ 2 + 4)
            = (β ^ ((1 : ℝ) / 64)) ^ k_blk := by
              rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / 64)) k_blk, ← Real.rpow_mul hβpos.le]
              congr 1; rw [hk_eq]; ring
          _ ≤ ((Nat.ceil (β ^ ((1 : ℝ) / 64)) : ℕ) : ℝ) ^ k_blk :=
              pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k_blk
      rw [div_eq_mul_inv, show β ^ (-(2 * (d : ℝ) ^ 2 + 4)) = (β ^ (2 * (d : ℝ) ^ 2 + 4))⁻¹ from Real.rpow_neg hβpos.le _]
      have hTsub_pos : (0 : ℝ) < ((T_blk - k_blk : ℕ) : ℝ) ^ k_blk :=
        pow_pos (by exact_mod_cast (show 0 < T_blk - k_blk by omega)) k_blk
      exact mul_le_mul hnum ((inv_le_inv₀ hTsub_pos (Real.rpow_pos_of_pos hβpos _)).mpr hden) (by positivity) (by positivity)
    calc ∑ p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ gridPts, _
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ gridPts,
            ((3 ^ d * C_k) ^ k_blk * β ^ (-(2 * (d : ℝ) ^ 2 + 4))) := Finset.sum_le_sum (fun p _ => hsingle3 p)
      _ = ((M_snap : ℝ) * (gridPts.card : ℝ)) * ((3 ^ d * C_k) ^ k_blk * β ^ (-(2 * (d : ℝ) ^ 2 + 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      _ ≤ (2 * β * ((10 * C_A) ^ d * β ^ (d * (s - 1 / 2)))) *
            ((3 ^ d * C_k) ^ k_blk * β ^ (-(2 * (d : ℝ) ^ 2 + 4))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hMsnap_le hgrid_card (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ ≤ 3 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk * β ^ (1 - 2 * s ^ 2) := by
          have hexp_le : β * β ^ (d * (s - 1 / 2)) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) ≤ β ^ (1 - 2 * s ^ 2) := by
            have h1 : β * β ^ (d * (s - 1 / 2)) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) =
                β ^ (1 + (d : ℝ) * (s - 1 / 2) + (-(2 * (d : ℝ) ^ 2 + 4))) := by
              rw [Real.rpow_add hβpos, Real.rpow_add hβpos, Real.rpow_one]
            rw [h1]
            apply Real.rpow_le_rpow_of_exponent_le hβ1
            dsimp only [s]; nlinarith
          calc (2 * β * ((10 * C_A) ^ d * β ^ (d * (s - 1 / 2)))) *
                ((3 ^ d * C_k) ^ k_blk * β ^ (-(2 * (d : ℝ) ^ 2 + 4)))
              = 2 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk *
                (β * β ^ (d * (s - 1 / 2)) * β ^ (-(2 * (d : ℝ) ^ 2 + 4))) := by ring
            _ ≤ 2 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk * β ^ (1 - 2 * s ^ 2) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ ≤ 3 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk * β ^ (1 - 2 * s ^ 2) := by
                have : 0 ≤ (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk * β ^ (1 - 2 * s ^ 2) := by positivity
                linarith
  -- Event `Bad3`: some snapshot `m : Fin M_snap` and site `v ∈ cubeZ x₀ (⌊A + 2⌋₊)` has a touching trajectory
  -- on `[snapLayer m, snapLayer m + 2*d*R_snap)` with `≥ ℓ` jumps!
  let boxVerts : Finset (Fin d → ℤ) := cubeZ x₀ (Nat.floor (A + 2))
  let Bad3 : SwCfg d L N bt.hd → Prop := fun ω =>
    ∃ m : Fin M_snap, ∃ w ∈ boxVerts,
      ∃ k ≤ 2 * d * R_snap,
        ℓ ≤ pathJumpsFwd hL bt.hd hN ω (snapLayer m) (2 * d * R_snap)
          ((segPermFwd hL bt.hd hN ω (snapLayer m) k).symm (redT w))
  have hBad3_le : cfgProb (L := L) (N := N) (hd := bt.hd) β q Bad3 ≤
      6 * (10 * C_A) ^ d * β ^ (1 - 2 * s ^ 2) := by
    have hpair_cov : ∀ ω, Bad3 ω → ∃ p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ boxVerts,
        ∃ k ≤ 2 * d * R_snap,
          ℓ ≤ pathJumpsFwd hL bt.hd hN ω (snapLayer p.1) (2 * d * R_snap)
            ((segPermFwd hL bt.hd hN ω (snapLayer p.1) k).symm (redT p.2)) := by
      rintro ω ⟨m, w, hw, h⟩; exact ⟨(m, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩, h⟩
    refine ((cfgProb_mono hβpos hN hq0.le hq1.le hpair_cov).trans
      (cfgProb_biUnion_finset_le hβpos hN hq0.le hq1.le _ _)).trans ?_
    have hsingle : ∀ p : Fin M_snap × (Fin d → ℤ),
        cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ∃ k ≤ 2 * d * R_snap,
            ℓ ≤ pathJumpsFwd hL bt.hd hN ω (snapLayer p.1) (2 * d * R_snap)
              ((segPermFwd hL bt.hd hN ω (snapLayer p.1) k).symm (redT p.2))) ≤
        β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by
      intro p
      have h1 := cfgProb_any_traj_touching_long_le hL bt.hd hN hβpos hq0.le hq1.le
        (snapLayer p.1) hKsnap_le_nl (redT p.2) ℓ
      refine h1.trans ?_
      have hchoose : (Nat.choose (2 * d * R_snap) ℓ : ℝ) * (pEdge β N) ^ ℓ ≤
          (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by
        have hch_le : (Nat.choose (2 * d * R_snap) ℓ : ℝ) ≤ ((2 * d * R_snap : ℕ) : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ.factorial : ℝ)), mul_comm]
          have hnat : ℓ.factorial * Nat.choose (2 * d * R_snap) ℓ ≤ (2 * d * R_snap) ^ ℓ := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
          exact_mod_cast hnat
        have hkp : ((2 * d * R_snap : ℕ) : ℝ) * pEdge β N ≤ 4 * (d : ℝ) := by
          calc ((2 * d * R_snap : ℕ) : ℝ) * pEdge β N
              ≤ (2 * (d : ℝ) * (R_snap : ℝ)) * (β / (N : ℝ)) := by
                push_cast; exact mul_le_mul_of_nonneg_left pEdge_le_div (by positivity)
            _ = 2 * (d : ℝ) * ((R_snap : ℝ) * β / (N : ℝ)) := by ring
            _ ≤ 2 * (d : ℝ) * 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hNpos).mpr hRsnap_le) (by positivity)
            _ = 4 * (d : ℝ) := by ring
        have hstirling : ((ℓ : ℝ) / Real.exp 1) ^ ℓ ≤ (ℓ.factorial : ℝ) := by
          have hex := Real.sum_le_exp_of_nonneg (x := (ℓ : ℝ)) (by positivity) (ℓ + 1)
          have hterm := (Finset.single_le_sum (f := fun j => (ℓ : ℝ) ^ j / (j.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))).trans hex
          rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (ℓ.factorial : ℝ))).mp hterm
          linarith
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
        have h4le8 : 4 * (d : ℝ) * Real.exp 1 ≤ 8 * (d : ℝ) * Real.exp 1 := by
          have : (0 : ℝ) ≤ (d : ℝ) * Real.exp 1 := by positivity
          linarith
        calc (Nat.choose (2 * d * R_snap) ℓ : ℝ) * (pEdge β N) ^ ℓ
            ≤ (((2 * d * R_snap : ℕ) : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * (pEdge β N) ^ ℓ :=
              mul_le_mul_of_nonneg_right hch_le (pow_nonneg (pEdge_pos hβpos hN).le _)
          _ = (((2 * d * R_snap : ℕ) : ℝ) * pEdge β N) ^ ℓ / (ℓ.factorial : ℝ) := by rw [div_mul_eq_mul_div, ← mul_pow]
          _ ≤ (4 * (d : ℝ)) ^ ℓ / ((ℓ : ℝ) / Real.exp 1) ^ ℓ :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pEdge_pos hβpos hN).le) hkp ℓ)
                (pow_pos (div_pos hℓ_pos (Real.exp_pos 1)) ℓ) hstirling
          _ = (4 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by rw [← div_pow, div_div_eq_mul_div]
          _ ≤ (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ :=
              pow_le_pow_left₀ (div_nonneg (by positivity) hℓ_pos.le)
                (div_le_div_of_nonneg_right h4le8 hℓ_pos.le) ℓ
      calc ((ℓ + 1 : ℕ) : ℝ) * (Nat.choose (2 * d * R_snap) ℓ : ℝ) * (pEdge β N) ^ ℓ
          = ((ℓ + 1 : ℕ) : ℝ) * ((Nat.choose (2 * d * R_snap) ℓ : ℝ) * (pEdge β N) ^ ℓ) := by ring
        _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_left hchoose (by positivity)
        _ ≤ β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := (hPath_le hβ_p).2
    have hbox_card : (boxVerts.card : ℝ) ≤ (10 * C_A) ^ d * β ^ (d * s) := by
      dsimp only [boxVerts]; rw [card_cubeZ, Nat.cast_pow]
      have hfl : ((Nat.floor (A + 2) : ℕ) : ℝ) ≤ A + 2 := Nat.floor_le (by linarith)
      have hle : ((2 * Nat.floor (A + 2) + 1 : ℕ) : ℝ) ≤ 10 * C_A * β ^ s := by
        push_cast; dsimp only [A] at hfl hA_ge1 ⊢; linarith
      calc ((2 * Nat.floor (A + 2) + 1 : ℕ) : ℝ) ^ d
          ≤ (10 * C_A * β ^ s) ^ d := pow_le_pow_left₀ (by positivity) hle d
        _ = (10 * C_A) ^ d * (β ^ s) ^ d := mul_pow _ _ _
        _ = (10 * C_A) ^ d * β ^ (d * s) := by rw [← Real.rpow_natCast (β ^ s) d, ← Real.rpow_mul hβpos.le]; congr 2; ring
    calc ∑ p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ boxVerts, _
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M_snap)) ×ˢ boxVerts, β ^ (-(2 * (d : ℝ) ^ 2 + 4)) :=
          Finset.sum_le_sum (fun p _ => hsingle p)
      _ = ((M_snap : ℝ) * (boxVerts.card : ℝ)) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      _ ≤ (2 * β * ((10 * C_A) ^ d * β ^ (d * s))) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hMsnap_le hbox_card (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ ≤ 6 * (10 * C_A) ^ d * β ^ (1 - 2 * s ^ 2) := by
          have hexp_le : β * β ^ (d * s) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) ≤ β ^ (1 - 2 * s ^ 2) := by
            have h1 : β * β ^ (d * s) * β ^ (-(2 * (d : ℝ) ^ 2 + 4)) =
                β ^ (1 + (d : ℝ) * s + (-(2 * (d : ℝ) ^ 2 + 4))) := by
              rw [Real.rpow_add hβpos, Real.rpow_add hβpos, Real.rpow_one]
            rw [h1]
            apply Real.rpow_le_rpow_of_exponent_le hβ1
            dsimp only [s]; nlinarith
          calc (2 * β * ((10 * C_A) ^ d * β ^ (d * s))) * β ^ (-(2 * (d : ℝ) ^ 2 + 4))
              = 2 * (10 * C_A) ^ d * (β * β ^ (d * s) * β ^ (-(2 * (d : ℝ) ^ 2 + 4))) := by ring
            _ ≤ 2 * (10 * C_A) ^ d * β ^ (1 - 2 * s ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ ≤ 6 * (10 * C_A) ^ d * β ^ (1 - 2 * s ^ 2) := by
                have : 0 ≤ (10 * C_A) ^ d * β ^ (1 - 2 * s ^ 2) := by positivity
                linarith
  -- Deterministic implication: `¬ Bad1 ∧ ¬ Bad2 ∧ ¬ Bad3 → GoodExposureD7`!
  have hTblk_le : (T_blk : ℝ) ≤ 2 * β ^ ((1 : ℝ) / 64) := by
    have hk_le : (k_blk : ℝ) + 2 ≤ β ^ ((1 : ℝ) / 64) := hβ_kblk
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hβpos.le ((1 : ℝ) / 64))
    dsimp only [T_blk]; push_cast; linarith
  have hSqrt_le_A : Real.sqrt β ≤ A := by
    have hsq : Real.sqrt β ≤ β ^ s := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hpow : β ^ s ≤ A := by
      dsimp only [A]; exact le_mul_of_one_le_left (Real.rpow_nonneg hβpos.le _) hCA1
    exact hsq.trans hpow
  have hℓ_leA : (ℓ : ℝ) ≤ A := hℓ_le_sqrt.trans hSqrt_le_A
  have hdet : ∀ ω : SwCfg d L N bt.hd, ¬ GoodExposureD7 bt hL hN β s₀ T₀ x₀ A C_d7 ω →
      ((N : ℝ) / (100 * β) < ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ)) ∨
      Bad2 ω ∨ Bad3 ω := by
    intro ω hnot
    by_contra hor
    have h1_ok : ((Finset.univ.filter (fun r : Fin N => badRound r ω)).card : ℝ) ≤ (N : ℝ) / (100 * β) :=
      le_of_not_gt (fun h => hor (Or.inl h))
    have h2_ok : ¬ Bad2 ω := fun h => hor (Or.inr (Or.inl h))
    have h3_ok : ¬ Bad3 ω := fun h => hor (Or.inr (Or.inr h))
    exact hnot (d7_det_goodExposure bt hL hN hβ1 hLA s₀ T₀ x₀ T_blk
      hMsnap_ge1 hMsnap_le hW_ge1 hW_le hℓ_le hℓ_le_sqrt hTblk_le hℓ_leA hSqrt_le_A ω h1_ok h2_ok h3_ok)
  -- Final 3-way union bound:
  have hcomb := (cfgProb_mono hβpos hN hq0.le hq1.le hdet).trans
    ((cfgProb_or_le hβpos hN hq0.le hq1.le _ _).trans
      (by exact sum_mono_pair le_rfl (cfgProb_or_le hβpos hN hq0.le hq1.le _ _)))
  refine hcomb.trans ?_
  dsimp only [C_fail]; linarith only [hBad1_le, hBad2_le, hBad3_le]


set_option maxHeartbeats 750000 in
/-- Master §16.7.1 good-exposure probability theorem: for `d ≥ 3` and any `C_A ≥ 1`,
for `A = C_A * β^s`, `¬ GoodExposureD7` fails with probability at most `C_fail * β^(1 - 2 * s^2)`. -/
theorem goodExposureD7_exists_bound {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (bt : BootToolkit d), ∀ {C_A : ℝ} (_hCA1 : 1 ≤ C_A),
      ∃ (B₀ C₁ C_loc C_far c_far ξ_far C_d7 C_fail : ℝ),
        1 ≤ B₀ ∧ 0 < C₁ ∧ 0 < C_loc ∧ 0 < C_far ∧ 0 < c_far ∧ 0 < ξ_far ∧ 0 < C_d7 ∧ 0 < C_fail ∧
        ∀ {β : ℝ} (hβ1 : 1 ≤ β), B₀ ≤ β →
          ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1),
            ∃ L₀ : ℝ, 100 ≤ L₀ ∧
              ∀ {L : ℕ} [NeZero L] (hL : Even L), L₀ ≤ (L : ℝ) →
                ∃ N₀ : ℝ, 8 * (d : ℝ) * β ≤ N₀ ∧
                  ∀ {N : ℕ} (hN : 0 < N), 6 ∣ N → N₀ ≤ (N : ℝ) →
                    let s : ℝ := (d : ℝ) / 2
                    let A : ℝ := C_A * β ^ s
                    100 * (A + 1) ≤ (L : ℝ) ∧
                    -- Original `torus_bootstrap_improved` guarantees:
                    (∀ (s_l : Fin (numLayers d N)) (F : Finset (Tor d L)),
                      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
                      cfgProb (L := L) (N := N) (hd := bt.hd) β q
                        (fun ω => F ⊆ blockedEAt hL bt.hd hN s_l ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) ∧
                    (∀ (s_l : Fin (numLayers d N)) (T : Finset (Tor d L)) (hT : T.Nonempty),
                      T.card ≤ 2 →
                      returnRate hL bt.hd hN β q s_l T +
                      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
                        dirichletT hL bt.hd hN β q s_l T ω
                          ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 s_l T hT ω).f - etaT T)) ≤
                      C₁ * β ^ (-s)) ∧
                    (∀ (s_l : Fin (numLayers d N)) (x : Tor d L),
                      cfgProb (L := L) (N := N) (hd := bt.hd) β q
                        (fun ω => x ∈ blockedEAt hL bt.hd hN s_l ω) ≤ C₁ * β ^ (-s)) ∧
                    (∀ (s_mid : Fin (numLayers d N)) (B_tor : SwCfg d L N bt.hd → Finset (Tor d L)),
                      (∀ ω, B_tor ω ⊆ blockedEAt hL bt.hd hN s_mid ω) →
                      ∀ (x₀ : Fin d → ℤ) {A' : ℝ}, 1 ≤ A' → 100 * (A' + 1) ≤ (L : ℝ) →
                      cfgProb (L := L) (N := N) (hd := bt.hd) β q
                        (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (B_tor ω)) x₀ A') ≤
                      C_loc * A' ^ d * β ^ (-((d : ℝ) ^ 2)) + C_far * Real.exp (-c_far * A' ^ ξ_far)) ∧
                    -- New §16.7.1 good-exposure failure bound:
                    (∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ),
                      cfgProb (L := L) (N := N) (hd := bt.hd) β q
                        (fun ω => ¬ GoodExposureD7 bt hL hN β s₀ T₀ x₀ A C_d7 ω) ≤
                      C_fail * β ^ (1 - 2 * s ^ 2)) := by
  obtain ⟨bt, B_reg, C₁, C_loc, C_far, c_far, ξ_far, hBreg, hC₁, hCloc, hCfar, hcfar, hξfar, hRegPkg⟩ :=
    torus_bootstrap_improved hd3
  refine ⟨bt, fun {C_A} hCA1 => ?_⟩
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  -- Choose `k_blk = d7KBlk d = 256 + 128 * d^2 = 64 * (2 * d^2 + 4)` so `k_blk / 64 = 2 * d^2 + 4`:
  let k_blk : ℕ := d7KBlk d
  have hk_ge1 : 1 ≤ k_blk := by dsimp only [k_blk, d7KBlk]; omega
  have hk_eqR : (k_blk : ℝ) = 64 * (2 * (d : ℝ) ^ 2 + 4) := by
    dsimp only [k_blk, d7KBlk]; push_cast; ring
  obtain ⟨K_abs, hKabs, hAbs_full⟩ := returnRate_absorption bt
  have hAbs_K : ∃ K_abs' : ℝ, 0 < K_abs' ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
          8 * (d : ℝ) * β ≤ (N : ℝ) →
          ∀ {A : ℝ}, bt.A₀_all ≤ A → bt.C_prop * β ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
          ∀ {p : ℝ}, 0 ≤ p → p ≤ bt.fc.p₀_sp →
            (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
              F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
              cfgProb (L := L) (N := N) (hd := bt.hd) β q
                (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ p ^ F.card) →
            ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)) (hT : T.Nonempty),
              returnRate hL bt.hd hN β q s T ≤
                K_abs' * ((Real.exp (-bt.c_prop * β) +
                    (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
                    bt.fc.C_sp * A ^ d * p ^ (2 * d) +
                    bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) +
                  (T.card : ℝ) * β ^ (-(d : ℝ) / 2) +
                  (4 * (T.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((T.card : ℝ) * β) +
                  (T.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q) := by
    refine ⟨K_abs, hKabs, ?_⟩
    intro L N _ hL hN hN6 β q hβ1 hq0 hq1 hNbig A hAall hAprop hLA p hp0 hple hBoot s T hT
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have h1 := (hAbs_full hL hN hN6 hβ1 hq0 hq1 hNbig hAall hAprop hLA hp0 hple hBoot s T hT).1
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL bt.hd hN β q s T ω
          ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s T hT ω).f - etaT T)) := by
      apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
      have hsq : normSqT ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s T hT ω).f - etaT T) =
          ipT ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s T hT ω).f - etaT T)
            ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s T hT ω).f - etaT T) := by
        unfold normSqT ipT; simp_rw [sq]
      exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
        ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s T hT ω).hD_coercive _)
    exact (le_add_of_nonneg_right (div_nonneg hD_nn (by positivity))).trans h1
  obtain ⟨C_k, hCk_pos, hBlk_k⟩ := cfgProb_k_subset_blocked_le hd3 bt hAbs_K k_blk hk_ge1
  -- Exponential decay threshold for `exp(-c_far * (C_A * β^s)^ξ_far) ≤ β^(-2*s^2)` and `(4d*e/ℓ)^ℓ`:
  have hExpFar : ∃ B_f : ℝ, 1 ≤ B_f ∧ ∀ {β : ℝ}, B_f ≤ β →
      C_far * Real.exp (-c_far * (C_A * β ^ s) ^ ξ_far) ≤ β ^ (-2 * s ^ 2) := by
    have hc_eff : 0 < c_far * C_A ^ ξ_far := mul_pos hcfar (Real.rpow_pos_of_pos (by linarith) _)
    have hpow_pos : 0 < s * ξ_far := by positivity
    obtain ⟨C_e, hCe, he⟩ := exists_C_exp_neg_rpow_le hc_eff hpow_pos (show 0 ≤ 2 * s ^ 2 + 1 by positivity)
    let B_f : ℝ := max 1 (C_far * C_e + 1)
    refine ⟨B_f, le_max_left _ _, ?_⟩
    intro β hβ
    have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
    have hβpos : 0 < β := by linarith
    have hrew : -c_far * (C_A * β ^ s) ^ ξ_far = -(c_far * C_A ^ ξ_far) * β ^ (s * ξ_far) := by
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hβpos.le _), ← Real.rpow_mul hβpos.le]; ring
    rw [hrew]
    have h1 := he β hβ1
    have hCfCe : C_far * C_e ≤ β := by have := (le_max_right _ _).trans hβ; linarith
    calc C_far * Real.exp (-(c_far * C_A ^ ξ_far) * β ^ (s * ξ_far))
        ≤ C_far * (C_e * β ^ (-(2 * s ^ 2 + 1))) := mul_le_mul_of_nonneg_left h1 hCfar.le
      _ = (C_far * C_e) * β ^ (-(2 * s ^ 2 + 1)) := by ring
      _ ≤ β ^ (1 : ℝ) * β ^ (-(2 * s ^ 2 + 1)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hCfCe (Real.rpow_nonneg hβpos.le _)
      _ = β ^ (-2 * s ^ 2) := by rw [← Real.rpow_add hβpos]; congr 1; ring
  obtain ⟨B_f, hBf1, hFar_le⟩ := hExpFar
  -- Threshold for jump path decay `((ℓ + 1) * (8*d*e/ℓ)^ℓ) ≤ β^(-2*d^2 - 4)` with `ℓ = ⌈β^(1/64)⌉₊`:
  have hExpPath : ∃ B_p : ℝ, 1 ≤ B_p ∧ ∀ {β : ℝ}, B_p ≤ β →
      let ℓ : ℕ := Nat.ceil (β ^ ((1 : ℝ) / 64))
      (16 * (d : ℝ) * Real.exp 1 ≤ (ℓ : ℝ)) ∧
      ((ℓ + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ ≤ β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by
    obtain ⟨C_ep, hCep, hep⟩ := exists_C_exp_neg_rpow_le (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (0 : ℝ) < 1 / 64 by norm_num) (show 0 ≤ 2 * (d : ℝ) ^ 2 + 5 by positivity)
    let B_p : ℝ := max 1 (max ((16 * (d : ℝ) * Real.exp 1) ^ (64 : ℝ) + 1) (8 * C_ep + 1))
    refine ⟨B_p, le_max_left _ _, ?_⟩
    intro β hβ ℓ
    have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
    have hβpos : 0 < β := by linarith
    have hℓ_ge_rpow : β ^ ((1 : ℝ) / 64) ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hℓ_ge16 : 16 * (d : ℝ) * Real.exp 1 ≤ (ℓ : ℝ) := by
      have hB_pow : (16 * (d : ℝ) * Real.exp 1) ^ (64 : ℝ) ≤ β := by
        have := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ; linarith
      have h1 := Real.rpow_le_rpow (by positivity) hB_pow (by norm_num : (0 : ℝ) ≤ 1 / 64)
      rw [← Real.rpow_mul (by positivity), show (64 : ℝ) * ((1 : ℝ) / 64) = 1 by norm_num, Real.rpow_one] at h1
      exact h1.trans hℓ_ge_rpow
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith [show 0 < 16 * (d : ℝ) * Real.exp 1 by positivity]
    refine ⟨hℓ_ge16, ?_⟩
    have hrat_half : 8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hℓ_pos (by norm_num)]; linarith
    have hhalf_exp : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      -- Actually `e^(-1/2) ≈ 0.6065 ≥ 1/2`! Proof: `e^(1/2) ≤ 2` ↔ `e ≤ 4`!
      have he_le4 : Real.exp (1 : ℝ) ≤ 4 := by
        have := Real.exp_one_lt_d9; linarith
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) he_half_le2
    have hpow_le : (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) / 2) := by
      calc (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ
          ≤ (Real.exp (-(1 / 2 : ℝ))) ^ ℓ :=
            pow_le_pow_left₀ (by positivity) (hrat_half.trans hhalf_exp) ℓ
        _ = Real.exp ((ℓ : ℝ) * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(ℓ : ℝ) / 2) := by congr 1; ring
    have hlp1_le : ((ℓ + 1 : ℕ) : ℝ) ≤ 8 * Real.exp ((ℓ : ℝ) / 4) := by
      have h1 : ((ℓ : ℝ) / 4) + 1 ≤ Real.exp ((ℓ : ℝ) / 4) := Real.add_one_le_exp _
      push_cast; linarith
    have hprod_le : ((ℓ + 1 : ℕ) : ℝ) * Real.exp (-(ℓ : ℝ) / 2) ≤ 8 * Real.exp (-(1 / 4 : ℝ) * β ^ ((1 : ℝ) / 64)) := by
      calc ((ℓ + 1 : ℕ) : ℝ) * Real.exp (-(ℓ : ℝ) / 2)
          ≤ (8 * Real.exp ((ℓ : ℝ) / 4)) * Real.exp (-(ℓ : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hlp1_le (Real.exp_pos _).le
        _ = 8 * Real.exp (-(ℓ : ℝ) / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 8 * Real.exp (-(1 / 4 : ℝ) * β ^ ((1 : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have h8Cep : 8 * C_ep ≤ β := by have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ; linarith
    calc ((ℓ + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ
        ≤ ((ℓ + 1 : ℕ) : ℝ) * Real.exp (-(ℓ : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 8 * Real.exp (-(1 / 4 : ℝ) * β ^ ((1 : ℝ) / 64)) := hprod_le
      _ ≤ 8 * (C_ep * β ^ (-(2 * (d : ℝ) ^ 2 + 5))) := mul_le_mul_of_nonneg_left (hep β hβ1) (by norm_num)
      _ = (8 * C_ep) * β ^ (-(2 * (d : ℝ) ^ 2 + 5)) := by ring
      _ ≤ β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ) ^ 2 + 5)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h8Cep (Real.rpow_nonneg hβpos.le _)
      _ = β ^ (-(2 * (d : ℝ) ^ 2 + 4)) := by rw [← Real.rpow_add hβpos]; congr 1; ring
  obtain ⟨B_p, hBp1, hPath_le⟩ := hExpPath
  -- Choose final constants:
  let B_p0 : ℝ := bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)
  let B_blk : ℝ := max (16 : ℝ) (((k_blk : ℝ) + 2) ^ (64 : ℝ))
  let B₀ : ℝ := max (max (max B_reg B_f) (max B_p B_p0)) B_blk
  have hB0_ge1 : 1 ≤ B₀ := hBreg.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  let C_d7 : ℝ := 48 * (24 : ℝ) ^ d
  have hCd7_pos : 0 < C_d7 := by positivity
  let C_fail : ℝ := 100 * (C_loc * C_A ^ d + 2) + 3 * (10 * C_A) ^ d * (3 ^ d * C_k) ^ k_blk + 6 * (10 * C_A) ^ d
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA1
  have hCfail_pos : 0 < C_fail := by
    have h1 : 0 < 100 * (C_loc * C_A ^ d + 2) :=
      mul_pos (by norm_num) (add_pos (mul_pos hCloc (pow_pos hCA_pos d)) (by norm_num))
    have h3pos : (0 : ℝ) < 3 := by norm_num
    have h10pos : (0 : ℝ) < 10 := by norm_num
    have h2 : 0 < 3 * (10 * C_A) ^ d * ((3 : ℝ) ^ d * C_k) ^ k_blk :=
      mul_pos (mul_pos h3pos (pow_pos (mul_pos h10pos hCA_pos) d))
        (pow_pos (mul_pos (pow_pos h3pos d) hCk_pos) k_blk)
    have h3 : 0 < 6 * (10 * C_A) ^ d :=
      mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) hCA_pos) d)
    exact add_pos (add_pos h1 h2) h3
  refine ⟨B₀, C₁, C_loc, C_far, c_far, ξ_far, C_d7, C_fail,
    hB0_ge1, hC₁, hCloc, hCfar, hcfar, hξfar, hCd7_pos, hCfail_pos, ?_⟩
  intro β hβ1 hβ q hq0 hq1
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_reg : B_reg ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_f : B_f ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_p : B_p ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_p0 : B_p0 ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_blk : B_blk ≤ β := (le_max_right _ _).trans hβ
  have hβ16 : 16 ≤ β := (le_max_left _ _).trans hβ_blk
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have hBp0_pos : 0 < B_p0 := Real.rpow_pos_of_pos bt.fc.hp₀_pos _
    have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos hBp0_pos (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hβ_p0
    have h2 : B_p0 ^ (-(9 : ℝ) / 10) = bt.fc.p₀_sp := by
      unfold B_p0; rw [← Real.rpow_mul bt.fc.hp₀_pos.le]; norm_num
    linarith only [h1, h2]
  obtain ⟨L₀_reg, hL0reg_ge, hRegAtβ⟩ := hRegPkg hβ1 hβ_reg
  let A : ℝ := C_A * β ^ s
  have hA_ge1 : 1 ≤ A := by
    have h1 : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
    dsimp only [A]; nlinarith
  let A_boot : ℝ := max bt.A₀_all bt.C_prop * β
  let L₀ : ℝ := max (max L₀_reg (1 / q)) (max (100 * (A + 1)) (max (100 * (A_boot + 1)) β))
  refine ⟨L₀, hL0reg_ge.trans (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L _ hL hL_ge
  have hL_reg : L₀_reg ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hq_lo : 1 / (L : ℝ) ≤ q := by
    have h1 : 1 / q ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
    rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hq0).mp h1; linarith
  have hLA : 100 * (A + 1) ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hLA_boot : 100 * (A_boot + 1) ≤ (L : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hL_ge
  have hL_ge_β : β ≤ (L : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hL_ge
  let N₀ : ℝ := max (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d))
    ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * s ^ 2))
  refine ⟨N₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro N hN hN6 hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_reg : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge
  have hN_jf : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-2 * s ^ 2) := by
    have h1 : (d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * s ^ 2) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
    rw [div_le_iff₀ hNpos, show (-2 * s ^ 2 : ℝ) = -(2 * s ^ 2) by ring, Real.rpow_neg hβpos.le,
      mul_comm ((β ^ (2 * s ^ 2))⁻¹), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hβpos _)]
    exact h1
  obtain ⟨hBoot_all, hEq18, hBlk1, hRegAll⟩ := hRegAtβ hL hN hN6 hL_reg hN_reg hq0 hq1 hq_lo
  simp only [neg_div] at hEq18 hBlk1
  refine ⟨hLA, hBoot_all, hEq18, hBlk1, hRegAll, ?_⟩
  intro s₀ T₀ x₀
  have hβ_kblk : ((k_blk : ℕ) : ℝ) + 2 ≤ β ^ ((1 : ℝ) / 64) := by
    have h1 : ((k_blk : ℝ) + 2) ^ (64 : ℝ) ≤ β := (le_max_right _ _).trans hβ_blk
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
    rwa [← Real.rpow_mul (by positivity), show (64 : ℝ) * ((1 : ℝ) / 64) = 1 by norm_num, Real.rpow_one] at h2
  exact d7_fail_prob_le hd3 bt hL hN k_blk hk_eqR hCA1 hCloc hCk_pos hβ1 hβ16 hq0 hq1 hN_reg hLA hN_jf
    (hFar_le hβ_f) (hPath_le hβ_p) hβ_kblk hRegAll
    (fun s_l => by simpa only [neg_div] using hBlk_k hL hN hN6 hβ1 hq0 hq1 hp_le_p0 hLA_boot hL_ge_β hN_reg hq_lo hBoot_all s_l)
    s₀ T₀ x₀
end
end TothOCW
