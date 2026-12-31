import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder

/-!
# Reference Middle-Walk Bounds: Uniform `rwSegMat` Decay, Markov Splits, and Even-Shift Symmetry

Provides the self-contained single-track Markov toolkit for bounding the 5 bad-contact events
in the reference system `(j, ωL, ωR, B)`:
1. `rwSegMat_entry_le_of_len`: uniform pointwise upper bound
   `rwSegMat hd β s_st K v u ≤ 2^(s + 1) * (K * β / (2*d*N))^(-s)` for ANY starting layer `s_st`
   and ANY length `K` with `2 ≤ K * β / (2*d*N) ≤ N_ent * β`.
2. Exact 2-segment, 1-forced-bit, and 3-segment-forced-bit `singleMidMass` factorization identities.
3. Even-translation invariance and exact time-reversibility of `midWalkFrom` (used in `BadPair`
   Cases 3L and 3R to reduce to `TwoParticleNash.two_particle_diff_prob_le`).
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: `rwSegMat` Semigroup & Uniform Entry Upper Bound -/

lemma cycLayer_add {d N : ℕ} {hd : 0 < d} {hN : 0 < N} (s₀ : Fin (numLayers d N)) (k₁ k₂ : ℕ) :
    cycLayer (cycLayer s₀ k₁) k₂ = cycLayer s₀ (k₁ + k₂) := by
  apply Fin.ext; simp only [cycLayer, Nat.mod_add_mod, add_assoc]

lemma rwSegMat_mul_semigroup {d L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    (s₀ : Fin (numLayers d N)) (K₁ K₂ : ℕ) :
    rwSegMat (L := L) hd β s₀ (K₁ + K₂) =
      rwSegMat (L := L) hd β (cycLayer s₀ K₁) K₂ * rwSegMat (L := L) hd β s₀ K₁ := by
  induction K₂ with
  | zero => simp [rwSegMat]
  | succ K₂ ih =>
    rw [show K₁ + (K₂ + 1) = (K₁ + K₂) + 1 by omega, rwSegMat, ih, rwSegMat, Matrix.mul_assoc,
      cycLayer_add (hd := hd) (hN := hN)]

lemma rwSegMat_mul_entry_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β B : ℝ} (hβ : 0 < β) (hB : 0 ≤ B)
    (s₀ : Fin (numLayers d N)) (K₁ K₂ K₃ : ℕ)
    (hmid : ∀ x y : Tor d L, rwSegMat (L := L) hd β (cycLayer s₀ K₁) K₂ y x ≤ B)
    (u v : Tor d L) :
    rwSegMat (L := L) hd β s₀ (K₁ + K₂ + K₃) v u ≤ B := by
  rw [rwSegMat_mul_semigroup hd hN β s₀ (K₁ + K₂) K₃, rwSegMat_mul_semigroup hd hN β s₀ K₁ K₂]
  set A := rwSegMat (L := L) hd β (cycLayer s₀ (K₁ + K₂)) K₃
  set M := rwSegMat (L := L) hd β (cycLayer s₀ K₁) K₂
  set C := rwSegMat (L := L) hd β s₀ K₁
  have hA := rwSegMat_doubly_stoch hL hd hN hβ (cycLayer s₀ (K₁ + K₂)) K₃
  have hC := rwSegMat_doubly_stoch hL hd hN hβ s₀ K₁
  have hMC : ∀ w : Tor d L, (M * C) w u ≤ B := by
    intro w; rw [Matrix.mul_apply]
    calc ∑ x : Tor d L, M w x * C x u
        ≤ ∑ x : Tor d L, B * C x u :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hmid x w) (hC.1 x u))
      _ = B * ∑ x : Tor d L, C x u := by rw [← Finset.mul_sum]
      _ = B := by rw [hC.2.2 u, mul_one]
  rw [Matrix.mul_apply]
  calc ∑ w : Tor d L, A v w * (M * C) w u
      ≤ ∑ w : Tor d L, A v w * B :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hMC w) (hA.1 v w))
    _ = (∑ w : Tor d L, A v w) * B := by rw [← Finset.sum_mul]
    _ = B := by rw [hA.2.1 v, one_mul]

/-- Canonical shortest integer representative of `v - u` with `2 * |z i| ≤ L`. -/
lemma exists_short_diff_lift {d L : ℕ} [NeZero L] (u v : Tor d L) :
    ∃ x y : Fin d → ℤ, redT (L := L) x = u ∧ redT (L := L) y = v ∧
      ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L := by
  let x : Fin d → ℤ := fun i => ((u i).val : ℤ)
  let z : Fin d → ℤ := fun i =>
    let k := ((v - u) i).val
    if 2 * k ≤ L then (k : ℤ) else (k : ℤ) - (L : ℤ)
  refine ⟨x, fun i => x i + z i, ?_, ?_, ?_⟩
  · funext i; simp [redT, x]
  · funext i; simp only [redT, x, z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    split_ifs
    · simp
    · simp
  · intro i; dsimp only [z]
    have hsub : x i + (if 2 * ((v - u) i).val ≤ L then (((v - u) i).val : ℤ) else (((v - u) i).val : ℤ) - (L : ℤ)) - x i =
        if 2 * ((v - u) i).val ≤ L then (((v - u) i).val : ℤ) else (((v - u) i).val : ℤ) - (L : ℤ) := by ring
    rw [hsub]
    have hlt : ((v - u) i).val < L := ZMod.val_lt _
    split_ifs with h
    · rw [Int.natAbs_natCast]; exact h
    · have hna : (((((v - u) i).val : ℤ) - (L : ℤ)).natAbs : ℤ) = (L : ℤ) - (((v - u) i).val : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]; omega
      omega

/-- Uniform entry upper bound for `rwSegMat` at any starting layer `s₀` and any length `K`
with `2 ≤ K * β / (2 * d * N) ≤ N_ent * β`. -/
theorem rwSegMat_entry_le_of_len {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ1 : 1 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    (s₀ : Fin (numLayers d N)) {K : ℕ}
    (hK_le : K ≤ N_ent * numLayers d N)
    (hK_ge : 2 ≤ (K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)))
    (u v : Tor d L) :
    rwSegMat (L := L) (by omega) β s₀ K v u ≤
      (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * ((K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ))) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let s : ℝ := (d : ℝ) / 2
  let tK : ℝ := (K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ))
  let pre : ℕ := (2 * d - s₀.val % (2 * d)) % (2 * d)
  have hpre_lt : pre < 2 * d := Nat.mod_lt _ (by positivity)
  have h2d_le_K : 2 * d ≤ K := by
    by_contra hlt
    have hK_lt : (K : ℝ) < (2 * d : ℕ) := by exact_mod_cast (show K < 2 * d by omega)
    have htK_lt : tK < β / (N : ℝ) := by
      dsimp only [tK]
      have hcast : ((2 * d * N : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : (K : ℝ) * (β / (((2 * d : ℕ) : ℝ) * (N : ℝ))) = ((K : ℝ) / ((2 * d : ℕ) : ℝ)) * (β / (N : ℝ)) := by ring
      rw [h1]
      have h2 : (K : ℝ) / ((2 * d : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hK_lt
      nlinarith [div_pos hβpos (Nat.cast_pos.mpr hN)]
    linarith
  let M : ℕ := (K - pre) / (2 * d)
  let post : ℕ := (K - pre) % (2 * d)
  have hK_split : pre + 2 * d * M + post = K := by
    have h1 := Nat.div_add_mod (K - pre) (2 * d)
    have h2 : pre ≤ K := by omega
    dsimp only [M, post]; omega
  let tM : ℝ := (M : ℝ) * (β / (N : ℝ))
  have htM_ge : tK / 2 ≤ tM := by
    have hK_le_M : K ≤ 2 * d * (M + 2) := by
      have h1 : post < 2 * d := Nat.mod_lt _ (by positivity)
      have h2 : 2 * d * (M + 2) = 2 * d * M + 4 * d := by ring
      omega
    have hKR : (K : ℝ) ≤ ((2 * d : ℕ) : ℝ) * ((M : ℝ) + 2) := by
      have : (K : ℝ) ≤ ((2 * d * (M + 2) : ℕ) : ℝ) := by exact_mod_cast hK_le_M
      push_cast at this ⊢; linarith
    have htK_le : tK ≤ tM + 2 * (β / (N : ℝ)) := by
      dsimp only [tK, tM]
      have hcast : ((2 * d * N : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_right hKR (show 0 ≤ β / (((2 * d : ℕ) : ℝ) * (N : ℝ)) by positivity)
      have hsimp : ((2 * d : ℕ) : ℝ) * ((M : ℝ) + 2) * (β / (((2 * d : ℕ) : ℝ) * (N : ℝ))) =
          (M : ℝ) * (β / (N : ℝ)) + 2 * (β / (N : ℝ)) := by
        have hne : ((2 * d : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne, (Nat.cast_pos.mpr hN).ne']
      linarith
    linarith
  have htM1 : 1 ≤ tM := by linarith
  have hM_le : M ≤ N_ent * N := by
    have : 2 * d * M ≤ N_ent * (2 * d * N) := by unfold numLayers at hK_le; omega
    have : 2 * d * M ≤ 2 * d * (N_ent * N) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have htM_le : tM ≤ (N_ent : ℝ) * β := by
    dsimp only [tM]
    have hMR : (M : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast hM_le
    calc (M : ℝ) * (β / (N : ℝ)) ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hMR (by positivity)
      _ = (N_ent : ℝ) * β := by field_simp [(Nat.cast_pos.mpr hN).ne']
  have hs1_mod : (cycLayer s₀ pre).val % (2 * d) = 0 := by
    dsimp only [cycLayer, pre]
    have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
    rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, Nat.mod_mod]
    by_cases hm0 : s₀.val % (2 * d) = 0
    · simp [hm0]
    · have hlt : s₀.val % (2 * d) < 2 * d := Nat.mod_lt _ (by positivity)
      have h1 : 2 * d - s₀.val % (2 * d) < 2 * d := by omega
      rw [Nat.mod_eq_of_lt h1, show s₀.val % (2 * d) + (2 * d - s₀.val % (2 * d)) = 2 * d by omega, Nat.mod_self]
  have hmid_bd : ∀ w₁ w₂ : Tor d L,
      rwSegMat (L := L) hd β (cycLayer s₀ pre) (2 * d * M) w₂ w₁ ≤ (2 : ℝ) ^ (s + 1) * tK ^ (-s) := by
    intro w₁ w₂
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_short_diff_lift (L := L) w₁ w₂
    rw [← hx, ← hy]
    have hL_tail_M : 4 * Real.sqrt tM ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htM_le) (by norm_num)).trans hL_tail
    have happrox := rwSegMat_approx_kernel hL hL4 hd hN hβpos (cycLayer s₀ pre) hs1_mod M htM1 hL_tail_M x y hxy
    have hker_le : TothGreen.kernel tM (fun i => y i - x i) ≤ tM ^ (-s) := by
      have hk := TothGreen.kernel_le (d := d) (t := tM) (z := fun i => y i - x i) htM1
      simpa only [s, neg_div] using hk
    have herr_M : (d : ℝ) * (8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt tM))) ≤ tM ^ (-s) := by
      have h1 : 8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 ≤ 8 * (N_ent : ℝ) * β * (β / (N : ℝ)) := by
        have hL1 : 8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 = 8 * tM * (β / (N : ℝ)) := by dsimp only [tM]; ring
        have hR1 : 8 * (N_ent : ℝ) * β * (β / (N : ℝ)) = 8 * ((N_ent : ℝ) * β) * (β / (N : ℝ)) := by ring
        rw [hL1, hR1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htM_le (by norm_num : (0 : ℝ) ≤ 8))
          (div_nonneg hβpos.le (Nat.cast_nonneg N))
      have h2 : Real.exp (-(L : ℝ) / (4 * Real.sqrt tM)) ≤
          Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div]
        have hs1 : 0 < 4 * Real.sqrt tM := by positivity
        have hs2 : 4 * Real.sqrt tM ≤ 4 * Real.sqrt ((N_ent : ℝ) * β) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htM_le) (by norm_num)
        have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg L) hs1 hs2
        linarith
      have h3 : (d : ℝ) * (8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 +
            4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt tM))) ≤
          ((N_ent : ℝ) * β) ^ (-s) :=
        (mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (Nat.cast_nonneg d)).trans herr
      have h4 : ((N_ent : ℝ) * β) ^ (-s) ≤ tM ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) htM_le (by dsimp only [s]; linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
      exact h3.trans h4
    have hrw_le : rwSegMat (L := L) hd β (cycLayer s₀ pre) (2 * d * M) (redT (L := L) y) (redT (L := L) x) ≤
        2 * tM ^ (-s) := by
      have hupper := (abs_le.mp happrox).2
      linarith only [hupper, hker_le, herr_M]
    have htM_pow : tM ^ (-s) ≤ (2 : ℝ) ^ s * tK ^ (-s) := by
      have hneg_s : -s ≤ 0 := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; dsimp only [s]; linarith only [hd_nn]
      have hp := Real.rpow_le_rpow_of_nonpos (by linarith) htM_ge hneg_s
      rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at hp
      exact hp
    calc rwSegMat (L := L) hd β (cycLayer s₀ pre) (2 * d * M) (redT (L := L) y) (redT (L := L) x)
        ≤ 2 * tM ^ (-s) := hrw_le
      _ ≤ 2 * ((2 : ℝ) ^ s * tK ^ (-s)) := mul_le_mul_of_nonneg_left htM_pow (by norm_num)
      _ = (2 : ℝ) ^ (s + 1) * tK ^ (-s) := by
          rw [← mul_assoc, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm (2 : ℝ)]
  conv_lhs => rw [← hK_split]
  exact rwSegMat_mul_entry_le hL hd hN hβpos (by positivity) s₀ pre (2 * d * M) post hmid_bd u v

/-! ## Section 2: `midWalkFrom` and Exact `singleMidMass` Markov Factorizations -/

/-- General unfolded middle walk starting from arbitrary layer `s_st`. -/
def midWalkFrom {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (s_st : Fin (numLayers d N))
    (u : Tor d L) (b : Fin K → Bool) : (t : ℕ) → t ≤ K → Tor d L
  | 0, _ => u
  | t + 1, ht =>
    let v := midWalkFrom hL hd s_st u b t (by omega)
    if b ⟨t, by omega⟩ then mate (layerM hd (cycLayer s_st t)) v else v

lemma midWalk_eq_midWalkFrom {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h < N) (u : Tor d L) (b : Fin K → Bool) (t : ℕ) (ht : t ≤ K) :
    midWalk hL hd hN r_h u b t ht = midWalkFrom hL hd (midLayer hd hN r_h 0) u b t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [midWalk, midWalkFrom, ih (by omega), midLayer_eq_cycLayer hd hN hrN t]

/-- Exact Markov matrix identity for `midWalkFrom` starting at arbitrary `s_st`. -/
lemma sum_singleMidMass_midWalkFrom_eq_rwSegMat {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (β : ℝ) (s_st : Fin (numLayers d N)) (u v : Tor d L) (K : ℕ) :
    ∑ b : Fin K → Bool, (if midWalkFrom hL hd s_st u b K le_rfl = v then singleMidMass β N b else 0) =
      rwSegMat (L := L) hd β s_st K v u := by
  induction K generalizing v with
  | zero =>
    have huniq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext (fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single Fin.elim0 (fun b _ hb => absurd (huniq b) hb) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [midWalkFrom, singleMidMass, Finset.univ_eq_empty, Finset.prod_empty, rwSegMat, Matrix.one_apply]
    by_cases h : u = v <;> simp [h, eq_comm]
  | succ K ih =>
    let eFin : (Fin (K + 1) → Bool) ≃ (Fin K → Bool) × Bool :=
      { toFun := fun b => (fun t => b t.castSucc, b (Fin.last K))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun b => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by ext i <;> simp }
    rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type]
    have hwalk_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool) (t : ℕ) (ht : t ≤ K),
        midWalkFrom hL hd s_st u (Fin.snoc b₀ lastB) t (by omega) = midWalkFrom hL hd s_st u b₀ t ht := by
      intro b₀ lastB t ht; induction t with
      | zero => rfl
      | succ t iht =>
        simp only [midWalkFrom, iht (by omega)]
        have : (⟨t, by omega⟩ : Fin (K + 1)) = (⟨t, by omega⟩ : Fin K).castSucc := rfl
        rw [this, Fin.snoc_castSucc]
    have hmass_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool),
        singleMidMass β N (Fin.snoc b₀ lastB) = singleMidMass β N b₀ * bitW β N lastB := by
      intro b₀ lastB; unfold singleMidMass; rw [Fin.prod_univ_castSucc]; simp
    have hinner : ∀ b₀ : Fin K → Bool,
        ∑ lastB : Bool,
          (if midWalkFrom hL hd s_st u (eFin.symm (b₀, lastB)) (K + 1) le_rfl = v then
            singleMidMass β N (eFin.symm (b₀, lastB)) else 0) =
          singleMidMass β N b₀ *
            rwLayerMat (L := L) hd β (cycLayer s_st K) v (midWalkFrom hL hd s_st u b₀ K le_rfl) := by
      intro b₀
      change ∑ lastB : Bool, (if midWalkFrom hL hd s_st u (Fin.snoc b₀ lastB) (K + 1) le_rfl = v then
        singleMidMass β N (Fin.snoc b₀ lastB) else 0) = _
      have hstep : ∀ lastB : Bool, midWalkFrom hL hd s_st u (Fin.snoc b₀ lastB) (K + 1) le_rfl =
          if lastB then mate (layerM hd (cycLayer s_st K)) (midWalkFrom hL hd s_st u b₀ K le_rfl)
          else midWalkFrom hL hd s_st u b₀ K le_rfl := by
        intro lastB; simp only [midWalkFrom, hwalk_snoc b₀ lastB K le_rfl]
        have : (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K := rfl
        rw [this, Fin.snoc_last]
      simp_rw [hstep, hmass_snoc b₀]
      rw [Fintype.sum_bool]
      set w := midWalkFrom hL hd s_st u b₀ K le_rfl
      set sK := cycLayer s_st K
      change (if (if true then mate (layerM hd sK) w else w) = v then singleMidMass β N b₀ * pEdge β N else 0) +
          (if (if false then mate (layerM hd sK) w else w) = v then singleMidMass β N b₀ * (1 - pEdge β N) else 0) =
        singleMidMass β N b₀ * (if v = w then 1 - pEdge β N else if v = mate (layerM hd sK) w then pEdge β N else 0)
      have hne : mate (layerM hd sK) w ≠ w := mate_ne hL (layerM hd sK) w
      by_cases h1 : v = w
      · subst h1; simp only [ite_true, Bool.false_eq_true, ite_false, hne, eq_comm]; ring
      · by_cases h2 : v = mate (layerM hd sK) w
        · subst h2; simp only [ite_true, Bool.false_eq_true, ite_false, hne.symm, h1]; ring
        · have h2' : mate (layerM hd sK) w ≠ v := fun h => h2 h.symm
          have h1' : w ≠ v := fun h => h1 h.symm
          simp only [ite_true, Bool.false_eq_true, ite_false, h1, h2, h1', h2']; ring
    simp_rw [hinner]
    rw [rwSegMat, Matrix.mul_apply]
    have hgroup : ∑ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (cycLayer s_st K) v (midWalkFrom hL hd s_st u b₀ K le_rfl) =
        ∑ w : Tor d L, rwLayerMat (L := L) hd β (cycLayer s_st K) v w *
          ∑ b₀ : Fin K → Bool, if midWalkFrom hL hd s_st u b₀ K le_rfl = w then singleMidMass β N b₀ else 0 := by
      have hrew : ∀ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (cycLayer s_st K) v (midWalkFrom hL hd s_st u b₀ K le_rfl) =
          ∑ w : Tor d L, rwLayerMat (L := L) hd β (cycLayer s_st K) v w *
            if midWalkFrom hL hd s_st u b₀ K le_rfl = w then singleMidMass β N b₀ else 0 := by
        intro b₀
        rw [Finset.sum_eq_single (midWalkFrom hL hd s_st u b₀ K le_rfl)
          (fun w _ hw => by simp [hw.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [mul_comm]
      simp_rw [hrew]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _; rw [← Finset.mul_sum]
    rw [hgroup]; apply Finset.sum_congr rfl; intro w _; rw [ih w]

/-- Concatenation equivalence `(Fin (K₁ + K₂) → Bool) ≃ (Fin K₁ → Bool) × (Fin K₂ → Bool)`. -/
def bitSplitEquiv (K₁ K₂ : ℕ) : (Fin (K₁ + K₂) → Bool) ≃ (Fin K₁ → Bool) × (Fin K₂ → Bool) where
  toFun := fun b => (fun i => b ⟨i.val, by omega⟩, fun j => b ⟨K₁ + j.val, by omega⟩)
  invFun := fun p t => if h : t.val < K₁ then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - K₁, by omega⟩
  left_inv := fun b => by
    funext t; by_cases h : t.val < K₁
    · simp [h]
    · simp only [h, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv := fun p => by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (K₁ + i.val < K₁) := by omega
      simp only [hnot, dite_false]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

lemma singleMidMass_bitSplitEquiv (β : ℝ) (N K₁ K₂ : ℕ) (b₁ : Fin K₁ → Bool) (b₂ : Fin K₂ → Bool) :
    singleMidMass β N ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) =
      singleMidMass β N b₁ * singleMidMass β N b₂ := by
  unfold singleMidMass
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl; intro i _; simp [bitSplitEquiv, i.isLt]
  · apply Finset.prod_congr rfl; intro j _
    have hnot : ¬ (K₁ + j.val < K₁) := by omega
    simp only [Fin.natAdd, bitSplitEquiv, Equiv.coe_fn_symm_mk, hnot, dite_false]
    exact congrArg (bitW β N) (congrArg b₂ (Fin.ext (by dsimp only; omega)))

lemma midWalkFrom_bitSplit_left {d L N K₁ K₂ : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s_st : Fin (numLayers d N)) (u : Tor d L) (b₁ : Fin K₁ → Bool) (b₂ : Fin K₂ → Bool)
    (t : ℕ) (ht : t ≤ K₁) :
    midWalkFrom hL hd s_st u ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) t (by omega) =
      midWalkFrom hL hd s_st u b₁ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [midWalkFrom]
    rw [ih (by omega)]
    have hlt : t < K₁ := by omega
    simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, hlt, dite_true]

lemma midWalkFrom_bitSplit_right {d L N K₁ K₂ : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s_st : Fin (numLayers d N)) (u : Tor d L) (b₁ : Fin K₁ → Bool) (b₂ : Fin K₂ → Bool)
    (t : ℕ) (ht : t ≤ K₂) :
    midWalkFrom hL hd s_st u ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) (K₁ + t) (by omega) =
      midWalkFrom hL hd (cycLayer s_st K₁) (midWalkFrom hL hd s_st u b₁ K₁ le_rfl) b₂ t ht := by
  induction t with
  | zero => exact midWalkFrom_bitSplit_left hL hd s_st u b₁ b₂ K₁ le_rfl
  | succ t ih =>
    have hnot : ¬ (K₁ + t < K₁) := by omega
    change midWalkFrom hL hd s_st u ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) ((K₁ + t) + 1) (by omega) = _
    simp only [midWalkFrom]
    rw [ih (by omega), cycLayer_add (hd := hd) (hN := hN)]
    simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, hnot, dite_false]
    have hsub : (⟨K₁ + t - K₁, by omega⟩ : Fin K₂) = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub]

/-- Exact general 2-segment Markov split for `midWalkFrom` with initial-segment predicate `P₁`. -/
lemma sum_singleMidMass_split_pred {d L N K₁ K₂ : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s_st : Fin (numLayers d N)) (u w v : Tor d L)
    (P₁ : (Fin K₁ → Bool) → Prop) :
    ∑ b : Fin (K₁ + K₂) → Bool,
      (if midWalkFrom hL hd s_st u b K₁ (by omega) = w ∧
          midWalkFrom hL hd s_st u b (K₁ + K₂) le_rfl = v ∧
          P₁ (fun i => b ⟨i.val, by omega⟩) then singleMidMass β N b else 0) =
    (∑ b₁ : Fin K₁ → Bool, if midWalkFrom hL hd s_st u b₁ K₁ le_rfl = w ∧ P₁ b₁ then singleMidMass β N b₁ else 0) *
      rwSegMat (L := L) hd β (cycLayer s_st K₁) K₂ v w := by
  rw [← Equiv.sum_comp (bitSplitEquiv K₁ K₂).symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b₁ _
  have hterm : ∀ b₂ : Fin K₂ → Bool,
      (if midWalkFrom hL hd s_st u ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) K₁ (by omega) = w ∧
          midWalkFrom hL hd s_st u ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) (K₁ + K₂) le_rfl = v ∧
          P₁ (fun i => (bitSplitEquiv K₁ K₂).symm (b₁, b₂) ⟨i.val, by omega⟩) then
        singleMidMass β N ((bitSplitEquiv K₁ K₂).symm (b₁, b₂)) else 0) =
      (if midWalkFrom hL hd s_st u b₁ K₁ le_rfl = w ∧ P₁ b₁ then singleMidMass β N b₁ else 0) *
        (if midWalkFrom hL hd (cycLayer s_st K₁) w b₂ K₂ le_rfl = v then singleMidMass β N b₂ else 0) := by
    intro b₂
    rw [midWalkFrom_bitSplit_left hL hd s_st u b₁ b₂ K₁ le_rfl,
        midWalkFrom_bitSplit_right hL hd hN s_st u b₁ b₂ K₂ le_rfl,
        singleMidMass_bitSplitEquiv]
    have hp : (fun i : Fin K₁ => (bitSplitEquiv K₁ K₂).symm (b₁, b₂) ⟨i.val, by omega⟩) = b₁ := by
      funext i; simp [bitSplitEquiv, i.isLt]
    rw [hp]
    by_cases h1 : midWalkFrom hL hd s_st u b₁ K₁ le_rfl = w
    · rw [h1]
      by_cases hP : P₁ b₁ <;> by_cases h2 : midWalkFrom hL hd (cycLayer s_st K₁) w b₂ K₂ le_rfl = v <;>
        simp [hP, h2]
    · simp [h1]
  simp_rw [hterm, ← Finset.mul_sum, sum_singleMidMass_midWalkFrom_eq_rwSegMat]

/-- Exact 2-segment Markov split for `midWalk` at intermediate step `t₀ ≤ K`. -/
lemma sum_singleMidMass_at_time {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hrN : r_h < N) (u w v : Tor d L) {t₀ : ℕ} (ht₀ : t₀ ≤ K) :
    ∑ b : Fin K → Bool,
      (if midWalk hL hd hN r_h u b t₀ ht₀ = w ∧ midWalk hL hd hN r_h u b K le_rfl = v then
        singleMidMass β N b else 0) =
    rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ w u *
      rwSegMat (L := L) hd β (midLayer hd hN r_h t₀) (K - t₀) v w := by
  generalize hK2 : K - t₀ = K₂
  have hK : K = t₀ + K₂ := by omega
  subst hK
  have hsp := sum_singleMidMass_split_pred (L := L) (K₂ := K₂) hL hd hN β (midLayer hd hN r_h 0) u w v (fun _ : Fin t₀ → Bool => True)
  refine Eq.trans ?_ (hsp.trans ?_)
  · apply Finset.sum_congr rfl; intro b _
    rw [midWalk_eq_midWalkFrom hL hd hN hrN, midWalk_eq_midWalkFrom hL hd hN hrN]
    by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b t₀ (by omega) = w <;>
    by_cases h2 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₀ + K₂) le_rfl = v <;>
    simp [h1, h2]
  · rw [← midLayer_eq_cycLayer hd hN hrN t₀]
    congr 1
    rw [← sum_singleMidMass_midWalkFrom_eq_rwSegMat hL hd β (midLayer hd hN r_h 0) u w t₀]
    apply Finset.sum_congr rfl; intro b₁ _
    by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b₁ t₀ le_rfl = w <;> simp [h1]

/-- Exact 1-forced-bit Markov split for `midWalk`: forcing `b ⟨t₀, _⟩ = true` and position `w` at `t₀ + 1`. -/
lemma sum_singleMidMass_forced_bit {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hrN : r_h < N) (u w v : Tor d L) {t₀ : ℕ} (ht₀ : t₀ < K) :
    ∑ b : Fin K → Bool,
      (if b ⟨t₀, ht₀⟩ = true ∧ midWalk hL hd hN r_h u b (t₀ + 1) ht₀ = w ∧
          midWalk hL hd hN r_h u b K le_rfl = v then
        singleMidMass β N b else 0) =
    pEdge β N *
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w := by
  generalize hK2 : K - (t₀ + 1) = K₂
  have hK : K = (t₀ + 1) + K₂ := by omega
  subst hK
  have hsp := sum_singleMidMass_split_pred (L := L) (K₂ := K₂) hL hd hN β (midLayer hd hN r_h 0) u w v
    (fun b₁ : Fin (t₀ + 1) → Bool => b₁ ⟨t₀, by omega⟩ = true)
  refine Eq.trans ?_ (hsp.trans ?_)
  · apply Finset.sum_congr rfl; intro b _
    rw [midWalk_eq_midWalkFrom hL hd hN hrN, midWalk_eq_midWalkFrom hL hd hN hrN]
    by_cases hb : b ⟨t₀, ht₀⟩ = true <;>
    by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₀ + 1) (by omega) = w <;>
    by_cases h2 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b ((t₀ + 1) + K₂) le_rfl = v <;>
    simp [hb, h1, h2]
  rw [← midLayer_eq_cycLayer hd hN hrN (t₀ + 1)]
  congr 1
  -- Evaluate initial segment `Fin (t₀ + 1) → Bool` with last bit forced `= true`:
  let eFin : (Fin (t₀ + 1) → Bool) ≃ (Fin t₀ → Bool) × Bool :=
    { toFun := fun b => (fun i => b i.castSucc, b (Fin.last t₀))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun b => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext i <;> simp }
  rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type]
  have hwalk_snoc : ∀ (b₀ : Fin t₀ → Bool) (lastB : Bool) (t : ℕ) (ht : t ≤ t₀),
      midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ lastB) t (by omega) =
        midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t ht := by
    intro b₀ lastB t ht; induction t with
    | zero => rfl
    | succ t iht =>
      simp only [midWalkFrom, iht (by omega)]
      have : (⟨t, by omega⟩ : Fin (t₀ + 1)) = (⟨t, by omega⟩ : Fin t₀).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
  have hmass_snoc : ∀ (b₀ : Fin t₀ → Bool) (lastB : Bool),
      singleMidMass β N (Fin.snoc b₀ lastB) = singleMidMass β N b₀ * bitW β N lastB := by
    intro b₀ lastB; unfold singleMidMass; rw [Fin.prod_univ_castSucc]; simp
  have hinner : ∀ b₀ : Fin t₀ → Bool,
      ∑ lastB : Bool,
        (if midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₀ + 1) le_rfl = w ∧
            (eFin.symm (b₀, lastB)) ⟨t₀, by omega⟩ = true then
          singleMidMass β N (eFin.symm (b₀, lastB)) else 0) =
        pEdge β N * (if midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₀ le_rfl =
            mate (layerM hd (midLayer hd hN r_h t₀)) w then singleMidMass β N b₀ else 0) := by
    intro b₀
    rw [Fintype.sum_bool]
    have hlast : (⟨t₀, by omega⟩ : Fin (t₀ + 1)) = Fin.last t₀ := rfl
    have hfalse : (eFin.symm (b₀, false)) ⟨t₀, by omega⟩ = false := by
      change Fin.snoc (α := fun _ => Bool) b₀ false ⟨t₀, by omega⟩ = false
      rw [hlast, Fin.snoc_last]
    have htrue : (eFin.symm (b₀, true)) ⟨t₀, by omega⟩ = true := by
      change Fin.snoc (α := fun _ => Bool) b₀ true ⟨t₀, by omega⟩ = true
      rw [hlast, Fin.snoc_last]
    rw [hfalse, htrue]
    simp only [Bool.false_eq_true, and_false, ite_false, add_zero, and_true]
    change (if midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ true) (t₀ + 1) le_rfl = w then
      singleMidMass β N (Fin.snoc b₀ true) else 0) = _
    rw [hmass_snoc b₀ true]
    have hstep : midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ true) (t₀ + 1) le_rfl =
        mate (layerM hd (midLayer hd hN r_h t₀)) (midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₀ le_rfl) := by
      simp only [midWalkFrom, hwalk_snoc b₀ true t₀ le_rfl, hlast, Fin.snoc_last, ite_true,
        ← midLayer_eq_cycLayer hd hN hrN t₀]
    rw [hstep]
    have hiff : mate (layerM hd (midLayer hd hN r_h t₀)) (midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₀ le_rfl) = w ↔
        midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₀ le_rfl = mate (layerM hd (midLayer hd hN r_h t₀)) w := by
      constructor <;> intro h
      · rw [← h, mate_invol hL]
      · rw [h, mate_invol hL]
    rw [if_congr hiff rfl rfl]
    unfold bitW; simp only [ite_true]; split_ifs <;> ring
  refine Eq.trans (Finset.sum_congr rfl (fun b₀ _ => (Finset.sum_congr rfl (fun lastB _ => by
      by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₀ + 1) le_rfl = w <;>
      by_cases h2 : (eFin.symm (b₀, lastB)) ⟨t₀, by omega⟩ = true <;> simp [h1, h2])).trans (hinner b₀))) ?_
  rw [← Finset.mul_sum, sum_singleMidMass_midWalkFrom_eq_rwSegMat]

/-- Exact 3-segment Markov split at `t₁ < t₂ < K` forcing `b t₁ = true`, `midWalk (t₁ + 1) = w₁`,
`midWalk (t₂ + 1) = w₂`, and `midWalk K = v`. -/
lemma sum_singleMidMass_two_times_bit1 {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hrN : r_h < N) (u w₁ w₂ v : Tor d L) {t₁ t₂ : ℕ}
    (h12 : t₁ < t₂) (ht₂ : t₂ < K) :
    ∑ b : Fin K → Bool,
      (if b ⟨t₁, by omega⟩ = true ∧
          midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
          midWalk hL hd hN r_h u b (t₂ + 1) ht₂ = w₂ ∧
          midWalk hL hd hN r_h u b K le_rfl = v then
        singleMidMass β N b else 0) =
    pEdge β N *
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₁ (mate (layerM hd (midLayer hd hN r_h t₁)) w₁) u *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - t₁) w₂ w₁ *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ := by
  generalize hK2 : K - (t₂ + 1) = K₂
  have hK : K = (t₂ + 1) + K₂ := by omega
  subst hK
  have hsp := sum_singleMidMass_split_pred (L := L) (K₂ := K₂) hL hd hN β (midLayer hd hN r_h 0) u w₂ v
    (fun b₁ : Fin (t₂ + 1) → Bool => b₁ ⟨t₁, by omega⟩ = true ∧ midWalk hL hd hN r_h u b₁ (t₁ + 1) (by omega) = w₁)
  refine Eq.trans ?_ (hsp.trans ?_)
  · apply Finset.sum_congr rfl; intro b _
    have hpref : midWalk hL hd hN r_h u (fun i : Fin (t₂ + 1) => b ⟨i.val, by omega⟩) (t₁ + 1) (by omega) =
        midWalk hL hd hN r_h u b (t₁ + 1) (by omega) := by
      have haux : ∀ (t : ℕ) (ht : t ≤ t₁ + 1),
          midWalk hL hd hN r_h u (fun i : Fin (t₂ + 1) => b ⟨i.val, by omega⟩) t (by omega) =
            midWalk hL hd hN r_h u b t (by omega) := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht => simp only [midWalk, iht (by omega)]
      exact haux (t₁ + 1) le_rfl
    dsimp only
    rw [hpref, midWalk_eq_midWalkFrom hL hd hN hrN, midWalk_eq_midWalkFrom hL hd hN hrN,
        midWalk_eq_midWalkFrom hL hd hN hrN]
    by_cases hb : b ⟨t₁, by omega⟩ = true <;>
    by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₁ + 1) (by omega) = w₁ <;>
    by_cases h2 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₂ + 1) (by omega) = w₂ <;>
    by_cases h3 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b ((t₂ + 1) + K₂) le_rfl = v <;>
    simp [hb, h1, h2, h3]
  rw [← midLayer_eq_cycLayer hd hN hrN (t₂ + 1)]
  congr 1
  have hres := sum_singleMidMass_forced_bit (K := t₂ + 1) hL hd hN β hrN u w₁ w₂ (t₀ := t₁) (by omega)
  have hsub : t₂ + 1 - (t₁ + 1) = t₂ - t₁ := by omega
  rw [hsub] at hres
  rw [← hres]
  apply Finset.sum_congr rfl; intro b₁ _
  rw [← midWalk_eq_midWalkFrom hL hd hN hrN u b₁ (t₂ + 1) le_rfl]
  by_cases hb : b₁ ⟨t₁, by omega⟩ = true <;>
  by_cases h1 : midWalk hL hd hN r_h u b₁ (t₁ + 1) (by omega) = w₁ <;>
  by_cases h2 : midWalk hL hd hN r_h u b₁ (t₂ + 1) le_rfl = w₂ <;>
  simp [hb, h1, h2]

/-- Exact 3-segment Markov split at `t₁ < t₂ < K` forcing `b t₂ = true`, `midWalk (t₁ + 1) = w₁`,
`midWalk (t₂ + 1) = w₂`, and `midWalk K = v`. -/
lemma sum_singleMidMass_two_times_bit2 {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hrN : r_h < N) (u w₁ w₂ v : Tor d L) {t₁ t₂ : ℕ}
    (h12 : t₁ < t₂) (ht₂ : t₂ < K) :
    ∑ b : Fin K → Bool,
      (if b ⟨t₂, ht₂⟩ = true ∧
          midWalk hL hd hN r_h u b (t₁ + 1) (by omega) = w₁ ∧
          midWalk hL hd hN r_h u b (t₂ + 1) ht₂ = w₂ ∧
          midWalk hL hd hN r_h u b K le_rfl = v then
        singleMidMass β N b else 0) =
    pEdge β N *
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (t₁ + 1) w₁ u *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₁ + 1)) (t₂ - (t₁ + 1))
        (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) w₁ *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₂ + 1)) (K - (t₂ + 1)) v w₂ := by
  generalize hK2 : K - (t₂ + 1) = K₂
  have hK : K = (t₂ + 1) + K₂ := by omega
  subst hK
  have hsp := sum_singleMidMass_split_pred (L := L) (K₂ := K₂) hL hd hN β (midLayer hd hN r_h 0) u w₂ v
    (fun b₁ : Fin (t₂ + 1) → Bool => b₁ ⟨t₂, by omega⟩ = true ∧
      midWalkFrom hL hd (midLayer hd hN r_h 0) u b₁ (t₁ + 1) (by omega) = w₁)
  refine Eq.trans ?_ (hsp.trans ?_)
  · apply Finset.sum_congr rfl; intro b _
    have hpref : midWalkFrom hL hd (midLayer hd hN r_h 0) u (fun i : Fin (t₂ + 1) => b ⟨i.val, by omega⟩) (t₁ + 1) (by omega) =
        midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₁ + 1) (by omega) := by
      have haux : ∀ (t : ℕ) (ht : t ≤ t₁ + 1),
          midWalkFrom hL hd (midLayer hd hN r_h 0) u (fun i : Fin (t₂ + 1) => b ⟨i.val, by omega⟩) t (by omega) =
            midWalkFrom hL hd (midLayer hd hN r_h 0) u b t (by omega) := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht => simp only [midWalkFrom, iht (by omega)]
      exact haux (t₁ + 1) le_rfl
    dsimp only
    rw [hpref, midWalk_eq_midWalkFrom hL hd hN hrN, midWalk_eq_midWalkFrom hL hd hN hrN,
        midWalk_eq_midWalkFrom hL hd hN hrN]
    by_cases hb : b ⟨t₂, ht₂⟩ = true <;>
    by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₁ + 1) (by omega) = w₁ <;>
    by_cases h2 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b (t₂ + 1) (by omega) = w₂ <;>
    by_cases h3 : midWalkFrom hL hd (midLayer hd hN r_h 0) u b ((t₂ + 1) + K₂) le_rfl = v <;>
    simp [hb, h1, h2, h3]
  rw [← midLayer_eq_cycLayer hd hN hrN (t₂ + 1)]
  congr 1
  -- Peel last bit `t₂` of `b₁ : Fin (t₂ + 1) → Bool`, then split at `t₁ + 1 ≤ t₂`:
  let eFin : (Fin (t₂ + 1) → Bool) ≃ (Fin t₂ → Bool) × Bool :=
    { toFun := fun b => (fun i => b i.castSucc, b (Fin.last t₂))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun b => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext i <;> simp }
  rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type]
  have hwalk_snoc : ∀ (b₀ : Fin t₂ → Bool) (lastB : Bool) (t : ℕ) (ht : t ≤ t₂),
      midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ lastB) t (by omega) =
        midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t ht := by
    intro b₀ lastB t ht; induction t with
    | zero => rfl
    | succ t iht =>
      simp only [midWalkFrom, iht (by omega)]
      have : (⟨t, by omega⟩ : Fin (t₂ + 1)) = (⟨t, by omega⟩ : Fin t₂).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
  have hmass_snoc : ∀ (b₀ : Fin t₂ → Bool) (lastB : Bool),
      singleMidMass β N (Fin.snoc b₀ lastB) = singleMidMass β N b₀ * bitW β N lastB := by
    intro b₀ lastB; unfold singleMidMass; rw [Fin.prod_univ_castSucc]; simp
  have hinner : ∀ b₀ : Fin t₂ → Bool,
      ∑ lastB : Bool,
        (if midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₂ + 1) le_rfl = w₂ ∧
            (eFin.symm (b₀, lastB)) ⟨t₂, by omega⟩ = true ∧
            midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₁ + 1) (by omega) = w₁ then
          singleMidMass β N (eFin.symm (b₀, lastB)) else 0) =
        pEdge β N * (if midWalk hL hd hN r_h u b₀ (t₁ + 1) (by omega) = w₁ ∧
            midWalk hL hd hN r_h u b₀ t₂ le_rfl = mate (layerM hd (midLayer hd hN r_h t₂)) w₂ then
          singleMidMass β N b₀ else 0) := by
    intro b₀
    rw [Fintype.sum_bool]
    have hlast : (⟨t₂, by omega⟩ : Fin (t₂ + 1)) = Fin.last t₂ := rfl
    have hfalse : (eFin.symm (b₀, false)) ⟨t₂, by omega⟩ = false := by
      change Fin.snoc (α := fun _ => Bool) b₀ false ⟨t₂, by omega⟩ = false
      rw [hlast, Fin.snoc_last]
    have htrue : (eFin.symm (b₀, true)) ⟨t₂, by omega⟩ = true := by
      change Fin.snoc (α := fun _ => Bool) b₀ true ⟨t₂, by omega⟩ = true
      rw [hlast, Fin.snoc_last]
    rw [hfalse, htrue]
    simp only [Bool.false_eq_true, false_and, and_false, ite_false, add_zero, true_and]
    change (if midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ true) (t₂ + 1) le_rfl = w₂ ∧
        midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ true) (t₁ + 1) (by omega) = w₁ then
      singleMidMass β N (Fin.snoc b₀ true) else 0) = _
    rw [hmass_snoc b₀ true, hwalk_snoc b₀ true (t₁ + 1) (by omega)]
    have hstep : midWalkFrom hL hd (midLayer hd hN r_h 0) u (Fin.snoc b₀ true) (t₂ + 1) le_rfl =
        mate (layerM hd (midLayer hd hN r_h t₂)) (midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₂ le_rfl) := by
      simp only [midWalkFrom, hwalk_snoc b₀ true t₂ le_rfl, hlast, Fin.snoc_last, ite_true,
        ← midLayer_eq_cycLayer hd hN hrN t₂]
    rw [hstep, midWalk_eq_midWalkFrom hL hd hN hrN, midWalk_eq_midWalkFrom hL hd hN hrN]
    have hiff : (mate (layerM hd (midLayer hd hN r_h t₂)) (midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₂ le_rfl) = w₂ ∧
        midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ (t₁ + 1) (by omega) = w₁) ↔
        (midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ (t₁ + 1) (by omega) = w₁ ∧
         midWalkFrom hL hd (midLayer hd hN r_h 0) u b₀ t₂ le_rfl = mate (layerM hd (midLayer hd hN r_h t₂)) w₂) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h1, mate_invol hL]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, mate_invol hL], h1⟩
    rw [if_congr hiff rfl rfl]
    unfold bitW; simp only [ite_true]; split_ifs <;> ring
  refine Eq.trans (Finset.sum_congr rfl (fun b₀ _ => (Finset.sum_congr rfl (fun lastB _ => by
      by_cases h1 : midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₂ + 1) le_rfl = w₂ <;>
      by_cases h2 : (eFin.symm (b₀, lastB)) ⟨t₂, by omega⟩ = true <;>
      by_cases h3 : midWalkFrom hL hd (midLayer hd hN r_h 0) u (eFin.symm (b₀, lastB)) (t₁ + 1) (by omega) = w₁ <;>
      simp [h1, h2, h3])).trans (hinner b₀))) ?_
  rw [← Finset.mul_sum, sum_singleMidMass_at_time hL hd hN β hrN u w₁ (mate (layerM hd (midLayer hd hN r_h t₂)) w₂) (by omega)]
  ring

/-! ## Section 3: Even-Translation Invariance & Exact Time-Reversibility of `midWalkFrom` -/

/-- Coordinatewise parity vector `parT u i = true ↔ (u i).val` is odd. -/
def parT {d L : ℕ} (u : Tor d L) : Fin d → Bool :=
  fun i => decide ((u i).val % 2 = 1)

/-- Canonical parity representative `parRep p i = if p i then 1 else 0`. -/
def parRep {d L : ℕ} (p : Fin d → Bool) : Tor d L :=
  fun i => if p i then 1 else 0

/-- Torus vector with all even coordinate values. -/
def isEvenTor {d L : ℕ} (e : Tor d L) : Prop :=
  ∀ i : Fin d, (e i).val % 2 = 0

lemma sub_parRep_isEvenTor {d L : ℕ} [NeZero L] (hL : Even L) (hL2 : 2 ≤ L) (u : Tor d L) :
    isEvenTor (u - parRep (parT u)) := by
  intro i
  obtain ⟨q, hq⟩ := hL
  dsimp only [Pi.sub_apply, parRep, parT]
  by_cases hodd : (u i).val % 2 = 1
  · simp only [hodd, decide_true, ite_true]
    have hval1 : (1 : ZMod L).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h1 : (u i - 1).val = (u i).val - 1 := by
      have hge1 : 1 ≤ (u i).val := by omega
      have hlt : (u i).val - 1 < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
      have heq : u i - 1 = (((u i).val - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hge1, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [h1]; omega
  · simp only [hodd, decide_false, Bool.false_eq_true, ite_false, sub_zero]
    have hmod2 := Nat.mod_lt (u i).val (by norm_num : 0 < 2)
    omega

lemma add_even_val_mod_two {L : ℕ} [NeZero L] (hL : Even L) (a b : ZMod L) (hb : b.val % 2 = 0) :
    (a + b).val % 2 = a.val % 2 := by
  obtain ⟨q, hq⟩ := hL
  have h1 : (a + b).val = (a.val + b.val) % L := ZMod.val_add a b
  have hdvd : 2 ∣ L := by rw [hq]; exact ⟨q, by ring⟩
  rw [h1, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]

lemma mate_add_even {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d))
    (w e : Tor d L) (he : isEvenTor e) :
    mate m (w + e) = mate m w + e := by
  have hanc : isAnchor m (w + e) = isAnchor m w := by
    unfold isAnchor
    rw [show (w + e) (mdir m) = w (mdir m) + e (mdir m) from rfl, add_even_val_mod_two hL (w (mdir m)) (e (mdir m)) (he (mdir m))]
  unfold mate; rw [hanc]
  split_ifs
  · funext j; unfold stepT; by_cases hj : j = mdir m
    · subst hj; simp only [Function.update_self, Pi.add_apply]; ring
    · simp only [Function.update_of_ne hj, Pi.add_apply]
  · funext j; unfold prevT; by_cases hj : j = mdir m
    · subst hj; simp only [Function.update_self, Pi.add_apply]; ring
    · simp only [Function.update_of_ne hj, Pi.add_apply]

lemma midWalkFrom_add_even {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s_st : Fin (numLayers d N)) (u e : Tor d L) (he : isEvenTor e)
    (b : Fin K → Bool) (t : ℕ) (ht : t ≤ K) :
    midWalkFrom hL hd s_st (u + e) b t ht = midWalkFrom hL hd s_st u b t ht + e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [midWalkFrom, ih (by omega)]
    split_ifs
    · exact mate_add_even hL _ _ e he
    · rfl

/-- Exact reverse of `midWalkFrom`: unwinds the `K` involutive bit-steps from `v` back to `u`. -/
def midWalkRevFrom {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s_st : Fin (numLayers d N)) (v : Tor d L) (b : Fin K → Bool) : (t : ℕ) → t ≤ K → Tor d L
  | 0, _ => v
  | t + 1, ht =>
    let w := midWalkRevFrom hL hd s_st v b t (by omega)
    let idx := K - 1 - t
    if b ⟨idx, by omega⟩ then mate (layerM hd (cycLayer s_st idx)) w else w

lemma midWalkFrom_eq_iff_midWalkRevFrom {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s_st : Fin (numLayers d N)) (u v : Tor d L) (b : Fin K → Bool) :
    midWalkFrom hL hd s_st u b K le_rfl = v ↔
      u = midWalkRevFrom hL hd s_st v b K le_rfl := by
  have hind : ∀ (t : ℕ) (ht : t ≤ K),
      midWalkFrom hL hd s_st u b K le_rfl = v ↔
        midWalkFrom hL hd s_st u b (K - t) (by omega) = midWalkRevFrom hL hd s_st v b t ht := by
    intro t ht; induction t with
    | zero => simp [midWalkRevFrom]
    | succ t ih =>
      rw [ih (by omega)]
      have hsub : K - t = (K - (t + 1)) + 1 := by omega
      have hstep : midWalkFrom hL hd s_st u b (K - t) (by omega) =
          if b ⟨K - 1 - t, by omega⟩ then
            mate (layerM hd (cycLayer s_st (K - 1 - t))) (midWalkFrom hL hd s_st u b (K - (t + 1)) (by omega))
          else midWalkFrom hL hd s_st u b (K - (t + 1)) (by omega) := by
        have haux : ∀ (m : ℕ) (hm : m ≤ K), m = (K - (t + 1)) + 1 →
            midWalkFrom hL hd s_st u b m hm =
            if b ⟨K - 1 - t, by omega⟩ then
              mate (layerM hd (cycLayer s_st (K - 1 - t))) (midWalkFrom hL hd s_st u b (K - (t + 1)) (by omega))
            else midWalkFrom hL hd s_st u b (K - (t + 1)) (by omega) := by
          rintro _ hm rfl
          simp only [midWalkFrom]
          have hidx : (⟨K - (t + 1), by omega⟩ : Fin K) = ⟨K - 1 - t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hcyc : cycLayer s_st (K - (t + 1)) = cycLayer s_st (K - 1 - t) :=
            congrArg (cycLayer s_st) (by omega)
          rw [hidx, hcyc]
        exact haux (K - t) (by omega) hsub
      rw [hstep, midWalkRevFrom]
      split_ifs
      · constructor <;> intro h
        · rw [← h, mate_invol hL]
        · rw [h, mate_invol hL]
      · exact Iff.rfl
  have hres := hind K le_rfl
  have hm0 : midWalkFrom hL hd s_st u b (K - K) (by omega) = u := by
    have haux : ∀ (m : ℕ) (hm : m ≤ K), m = 0 → midWalkFrom hL hd s_st u b m hm = u := by
      rintro _ _ rfl; rfl
    exact haux (K - K) (by omega) (Nat.sub_self K)
  rwa [hm0] at hres

lemma midWalkRevFrom_add_even {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s_st : Fin (numLayers d N)) (v e : Tor d L) (he : isEvenTor e)
    (b : Fin K → Bool) (t : ℕ) (ht : t ≤ K) :
    midWalkRevFrom hL hd s_st (v + e) b t ht = midWalkRevFrom hL hd s_st v b t ht + e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [midWalkRevFrom, ih (by omega)]
    split_ifs
    · exact mate_add_even hL _ _ e he
    · rfl

/-- Elementary cardinality bound `|ballT u 1| ≤ 3^d`. -/
lemma ball1_card_le {d L : ℕ} [NeZero L] (u : Tor d L) :
    ((Finset.univ.filter (fun v : Tor d L => rhoT v u ≤ 1)).card : ℝ) ≤ (3 : ℝ) ^ d := by
  let x₀ : Fin d → ℤ := fun i => ((u i).val : ℤ)
  have hred : redT (L := L) x₀ = u := by funext i; simp [redT, x₀]
  have heq : Finset.univ.filter (fun v : Tor d L => rhoT v u ≤ 1) = boxT (L := L) x₀ 1 := by
    ext v; simp [boxT, hred]
  rw [heq]
  have h := boxT_card_le (L := L) x₀ zero_le_one
  simp only [Nat.floor_one, mul_one] at h
  exact_mod_cast h

/-- Convolution sum bound `∑_{m=1}^{k-1} m^(-s) * (k - m)^(-s) ≤ 2^(s+1) * Z * k^(-s)`. -/
lemma sum_Ioo_rpow_conv_le {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    ∑ m ∈ Finset.Ioo 0 k, ((m : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s)) ≤
      (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s) := by
  intro s Z
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hZ_ge : (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)) ≤ Z := le_max_right _ _
  have hhs : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
  have hpt : ∀ m ∈ Finset.Ioo 0 k,
      (m : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s) ≤
        (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((m : ℝ) ^ (-s) + ((k - m : ℕ) : ℝ) ^ (-s)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ioo.mp hm).1
    have hmk : m < k := (Finset.mem_Ioo.mp hm).2
    have hkm1 : 1 ≤ k - m := by omega
    have hsum : (m : ℝ) + ((k - m : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmk)]; ring
    have hmax : (k : ℝ) / 2 ≤ (m : ℝ) ∨ (k : ℝ) / 2 ≤ ((k - m : ℕ) : ℝ) := by
      by_cases h : (k : ℝ) / 2 ≤ (m : ℝ)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hpow_half : ∀ x : ℝ, (k : ℝ) / 2 ≤ x → x ^ (-s) ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) := by
      intro x hx
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hx (show -s ≤ 0 by linarith only [hs_pos])
      rw [Real.div_rpow hkpos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at hp
      exact hp
    rcases hmax with hm_big | hkm_big
    · have h1 := hpow_half (m : ℝ) hm_big
      have h2 : (m : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s) ≤
          (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h3 : 0 ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * (m : ℝ) ^ (-s) := by positivity
      linarith
    · have h1 := hpow_half ((k - m : ℕ) : ℝ) hkm_big
      have h2 : (m : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s) ≤
          (m : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (k : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h3 : 0 ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s) := by positivity
      linarith
  have hsum_single : ∑ m ∈ Finset.Ioo 0 k, (m : ℝ) ^ (-s) ≤ Z := by
    have hbij : ∑ m ∈ Finset.Ioo 0 k, (m : ℝ) ^ (-s) = ∑ i ∈ Finset.range (k - 1), ((i : ℝ) + 1) ^ (-s) := by
      refine Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hm; omega))
        (fun a ha b hb h => by have := Finset.mem_Ioo.mp ha; have := Finset.mem_Ioo.mp hb; omega)
        (fun i hi => ⟨i + 1, Finset.mem_Ioo.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun m hm => by
          have hm1 : 1 ≤ m := (Finset.mem_Ioo.mp hm).1
          rw [Nat.cast_sub hm1]; push_cast; ring_nf)
    rw [hbij]
    exact (hhs.sum_le_tsum (Finset.range (k - 1)) (fun _ _ => Real.rpow_nonneg (by positivity) _)).trans hZ_ge
  have hsum_rev : ∑ m ∈ Finset.Ioo 0 k, ((k - m : ℕ) : ℝ) ^ (-s) = ∑ m ∈ Finset.Ioo 0 k, (m : ℝ) ^ (-s) := by
    refine Finset.sum_bij (fun m _ => k - m)
      (fun m hm => Finset.mem_Ioo.mpr (by have := Finset.mem_Ioo.mp hm; omega))
      (fun a ha b hb h => by have := Finset.mem_Ioo.mp ha; have := Finset.mem_Ioo.mp hb; omega)
      (fun m hm => ⟨k - m, Finset.mem_Ioo.mpr (by have := Finset.mem_Ioo.mp hm; omega), by
        have := Finset.mem_Ioo.mp hm; omega⟩)
      (fun _ _ => rfl)
  calc ∑ m ∈ Finset.Ioo 0 k, ((m : ℝ) ^ (-s) * ((k - m : ℕ) : ℝ) ^ (-s))
      ≤ ∑ m ∈ Finset.Ioo 0 k, ((2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((m : ℝ) ^ (-s) + ((k - m : ℕ) : ℝ) ^ (-s))) :=
        Finset.sum_le_sum hpt
    _ = (2 : ℝ) ^ s * (k : ℝ) ^ (-s) *
          ((∑ m ∈ Finset.Ioo 0 k, (m : ℝ) ^ (-s)) + (∑ m ∈ Finset.Ioo 0 k, ((k - m : ℕ) : ℝ) ^ (-s))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * (Z + Z) := by
        rw [hsum_rev]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

end
end TothPRG
