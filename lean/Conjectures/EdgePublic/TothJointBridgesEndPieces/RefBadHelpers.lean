import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoParticleNash
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealLoc

/-!
# Helper Lemmas for Reference Bad-Contact Bounds (§16.5)

Provides:
1. Doubly-stochastic, even-shift invariance, and uniform `rwSegMat_le_two_rpow` heat-kernel
   upper bounds for `rwSegMat`.
2. Even-shift parity-convolution bound `parity_convolve_two_particle_le` connecting
   `TwoParticleNash.two_particle_diff_prob_le` to convolved short middle walks.
3. Binomial tail bound `sum_singleMidMass_bad_chunk_le` for middle-walk chunk jump counts
   conditioned on endpoint matching (`MatchEnd`), using step-involution injectivity.
4. Elementary convolution sums `sum_split_rpow_le` and `sum_pairs_rpow_le`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: `rwSegMat` Basic Properties, Even-Shift Invariance & Uniform Kernel Bound -/

lemma rwLayerMat_nonneg {d L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (s : Fin (numLayers d N)) (y x : Tor d L) :
    0 ≤ rwLayerMat (L := L) hd β s y x := by
  unfold rwLayerMat
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := (pEdge_lt_one (β := β) (N := N)).le
  split_ifs <;> linarith

lemma rwLayerMat_symm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s : Fin (numLayers d N)) (y x : Tor d L) :
    rwLayerMat (L := L) hd β s y x = rwLayerMat (L := L) hd β s x y := by
  unfold rwLayerMat
  by_cases h1 : y = x
  · subst h1; simp
  · have h1' : x ≠ y := fun h => h1 h.symm
    simp only [h1, h1', ite_false]
    have hm : y = mate (layerM hd s) x ↔ x = mate (layerM hd s) y := by
      constructor <;> intro h <;> rw [h, mate_invol hL]
    by_cases h2 : y = mate (layerM hd s) x
    · rw [ite_eq_left h2, ite_eq_left (hm.mp h2)]
    · have h2' : x ≠ mate (layerM hd s) y := fun h => h2 (hm.mpr h)
      simp [h2, h2']

lemma rwLayerMat_col_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s : Fin (numLayers d N)) (x : Tor d L) :
    ∑ y : Tor d L, rwLayerMat (L := L) hd β s y x = 1 := by
  have hne : mate (layerM hd s) x ≠ x := mate_ne hL (layerM hd s) x
  have hrew : ∑ y : Tor d L, rwLayerMat (L := L) hd β s y x =
      rwLayerMat (L := L) hd β s x x + rwLayerMat (L := L) hd β s (mate (layerM hd s) x) x := by
    rw [← Finset.sum_subset (s₁ := {x, mate (layerM hd s) x}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne.symm]
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      unfold rwLayerMat; simp [hy.1, hy.2]
  rw [hrew]; unfold rwLayerMat; simp [hne]

lemma rwSegMat_nonneg {d L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (s₀ : Fin (numLayers d N)) (K : ℕ) (y x : Tor d L) :
    0 ≤ rwSegMat (L := L) hd β s₀ K y x := by
  induction K generalizing y with
  | zero =>
    simp only [rwSegMat, Matrix.one_apply]; split_ifs <;> norm_num
  | succ K ih =>
    rw [rwSegMat, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun w _ => mul_nonneg (rwLayerMat_nonneg hd hN hβ _ _ _) (ih w))

lemma rwSegMat_col_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) :
    ∑ y : Tor d L, rwSegMat (L := L) hd β s₀ K y x = 1 := by
  induction K with
  | zero => simp [rwSegMat, Matrix.one_apply]
  | succ K ih =>
    simp_rw [rwSegMat, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ w : Tor d L, ∑ y : Tor d L,
            rwLayerMat (L := L) hd β (cycLayer s₀ K) y w * rwSegMat (L := L) hd β s₀ K w x
        = ∑ w : Tor d L, (∑ y : Tor d L, rwLayerMat (L := L) hd β (cycLayer s₀ K) y w) *
            rwSegMat (L := L) hd β s₀ K w x := by
          apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_mul]
      _ = ∑ w : Tor d L, 1 * rwSegMat (L := L) hd β s₀ K w x := by
          apply Finset.sum_congr rfl; intro w _; rw [rwLayerMat_col_sum hL hd β _ w]
      _ = 1 := by simp only [one_mul]; exact ih

lemma rwSegMat_row_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (K : ℕ) (y : Tor d L) :
    ∑ x : Tor d L, rwSegMat (L := L) hd β s₀ K y x = 1 := by
  induction K generalizing y with
  | zero => simp [rwSegMat, Matrix.one_apply]
  | succ K ih =>
    simp_rw [rwSegMat, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ w : Tor d L, ∑ x : Tor d L,
            rwLayerMat (L := L) hd β (cycLayer s₀ K) y w * rwSegMat (L := L) hd β s₀ K w x
        = ∑ w : Tor d L, rwLayerMat (L := L) hd β (cycLayer s₀ K) y w *
            ∑ x : Tor d L, rwSegMat (L := L) hd β s₀ K w x := by
          apply Finset.sum_congr rfl; intro w _; rw [← Finset.mul_sum]
      _ = ∑ w : Tor d L, rwLayerMat (L := L) hd β (cycLayer s₀ K) y w * 1 := by
          apply Finset.sum_congr rfl; intro w _; rw [ih w]
      _ = ∑ w : Tor d L, rwLayerMat (L := L) hd β (cycLayer s₀ K) w y := by
          apply Finset.sum_congr rfl; intro w _; rw [mul_one, rwLayerMat_symm hL hd β]
      _ = 1 := rwLayerMat_col_sum hL hd β _ y

lemma rwSegMat_le_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s₀ : Fin (numLayers d N)) (K : ℕ) (y x : Tor d L) :
    rwSegMat (L := L) hd β s₀ K y x ≤ 1 := by
  rw [← rwSegMat_col_sum hL hd β s₀ K x]
  exact Finset.single_le_sum (fun w _ => rwSegMat_nonneg hd hN hβ s₀ K w x) (Finset.mem_univ y)

lemma mate_add_even {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d))
    (x z : Tor d L) (hz : ∀ i : Fin d, (z i).val % 2 = 0) :
    mate m (x + z) = mate m x + z := by
  have hp : parityT (x + z) = parityT x := by
    funext i; unfold parityT
    rw [Pi.add_apply, zmod_add_val_mod_two hL, Nat.add_mod, hz i, add_zero, Nat.mod_mod]
  have hsub := mate_sub_self_eq_of_parityT hp m
  calc
    _ = (mate m (x + z) - (x + z)) + (x + z) := by abel
    _ = (mate m x - x) + (x + z) := by rw [hsub]
    _ = mate m x + z := by abel

lemma rwSegMat_even_shift {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (K : ℕ) (y x z : Tor d L)
    (hz : ∀ i : Fin d, (z i).val % 2 = 0) :
    rwSegMat (L := L) hd β s₀ K (y + z) (x + z) = rwSegMat (L := L) hd β s₀ K y x := by
  induction K generalizing y with
  | zero =>
    simp only [rwSegMat, Matrix.one_apply]
    by_cases h : y = x <;> simp [h]
  | succ K ih =>
    simp only [rwSegMat, Matrix.mul_apply]
    let e : Tor d L ≃ Tor d L := Equiv.addRight z
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl; intro w _
    dsimp only [e, Equiv.coe_addRight]
    rw [ih w]
    congr 1
    unfold rwLayerMat
    rw [mate_add_even hL _ w z hz]
    by_cases h1 : y = w
    · subst h1; simp
    · have h1' : y + z ≠ w + z := fun h => h1 (add_right_cancel h)
      simp only [h1, h1', ite_false]
      by_cases h2 : y = mate (layerM hd (cycLayer s₀ K)) w
      · subst h2; simp
      · have h2' : y + z ≠ mate (layerM hd (cycLayer s₀ K)) w + z := fun h => h2 (add_right_cancel h)
        simp [h2, h2']

/-- Uniform `rwSegMat` upper bound `≤ 2 * t^(-s)` for ALL `u, v : Tor d L`, ALL round-aligned
`s₀`, and ALL `M` with `1 ≤ t := M * (β / N) ≤ T_max`, whenever `L, N` satisfy the RW error
threshold `err_RW(T_max) ≤ T_max^(-s)`. -/
theorem rwSegMat_le_two_rpow {d L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    (hd : 0 < d) (hN : 0 < N) {β T_max : ℝ} (hβ : 0 < β) (hTmax : 1 ≤ T_max)
    (hL_tail : 4 * Real.sqrt T_max ≤ (L : ℝ))
    (herr_le : (d : ℝ) * (8 * T_max * (β / (N : ℝ)) +
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt T_max))) ≤ T_max ^ (-((d : ℝ) / 2)))
    (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (ht1 : 1 ≤ (M : ℝ) * (β / (N : ℝ))) (ht_max : (M : ℝ) * (β / (N : ℝ)) ≤ T_max)
    (v u : Tor d L) :
    rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤ 2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
  set t : ℝ := (M : ℝ) * (β / (N : ℝ))
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hTpos : 0 < T_max := lt_of_lt_of_le zero_lt_one hTmax
  let x : Fin d → ℤ := fun i => ((u i).val : ℤ)
  let y : Fin d → ℤ := liftT x v
  have hredx : redT (L := L) x = u := by funext i; simp [redT, x]
  have hredy : redT (L := L) y = v := redT_liftT x v
  have hxy : ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L := by
    intro i
    dsimp only [y, liftT]
    set r := (v i - (x i : ZMod L)).val
    have hr : r < L := ZMod.val_lt _
    split_ifs <;> omega
  have hL_t : 4 * Real.sqrt t ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_max) (by norm_num)).trans hL_tail
  have hap := rwSegMat_approx_kernel hL hL4 hd hN hβ s₀ hs₀ M ht1 hL_t x y hxy
  rw [hredx, hredy] at hap
  have hker : TothGreen.kernel t (fun i => y i - x i) ≤ t ^ (-((d : ℝ) / 2)) := by
    have hk := TothGreen.kernel_le (d := d) ht1 (fun i => y i - x i)
    rwa [neg_div] at hk
  have herr_mono : (d : ℝ) * (8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 +
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt t))) ≤
      (d : ℝ) * (8 * T_max * (β / (N : ℝ)) +
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt T_max))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply add_le_add
    · have h1 : 8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 = 8 * t * (β / (N : ℝ)) := by dsimp only [t]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_max (by norm_num)) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_max) (by norm_num))
  have hpow_le : T_max ^ (-((d : ℝ) / 2)) ≤ t ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos htpos ht_max (neg_nonpos.mpr (by positivity))
  have habs := (abs_le.mp hap).2
  linarith only [habs, hker, herr_mono, herr_le, hpow_le]

/-! ## Section 2: Even-Shift Parity-Convolution Bound for Two-Particle End-Pieces -/

/-- Even-shift parity-convolution bound: if `p(u₁, u₂) ≥ 0` has relative-displacement marginals
`∑ u₁, p(u₁, u₁ - d₀) ≤ M_diff` for all `d₀ : Tor d L`, and `R` is doubly stochastic and
even-shift invariant, then
`∑ u₁ u₂, p(u₁, u₂) * ∑ w, R (w + v) u₁ * R w u₂ ≤ 2^d * M_diff` (and identically with `Rᵀ`). -/
theorem parity_convolve_two_particle_le {d L : ℕ} [NeZero L] (hL : Even L)
    (p : Tor d L → Tor d L → ℝ) (hp_nn : ∀ u₁ u₂, 0 ≤ p u₁ u₂)
    {M_diff : ℝ} (hM_nn : 0 ≤ M_diff)
    (hdiff : ∀ d₀ : Tor d L, ∑ u₁ : Tor d L, p u₁ (u₁ - d₀) ≤ M_diff)
    (R : Tor d L → Tor d L → ℝ)
    (hR_nn : ∀ y x, 0 ≤ R y x)
    (hR_col : ∀ x, ∑ y : Tor d L, R y x = 1)
    (hR_row : ∀ y, ∑ x : Tor d L, R y x = 1)
    (hR_even : ∀ y x z : Tor d L, (∀ i : Fin d, (z i).val % 2 = 0) → R (y + z) (x + z) = R y x)
    (v : Tor d L) :
    ∑ u₁ : Tor d L, ∑ u₂ : Tor d L, p u₁ u₂ * ∑ w : Tor d L, R (w + v) u₁ * R w u₂ ≤
      (2 : ℝ) ^ d * M_diff := by
  -- Re-index `u₂ = u₁ - d₀`:
  have hreidx : ∑ u₁ : Tor d L, ∑ u₂ : Tor d L, p u₁ u₂ * ∑ w : Tor d L, R (w + v) u₁ * R w u₂ =
      ∑ d₀ : Tor d L, ∑ u₁ : Tor d L, p u₁ (u₁ - d₀) *
        ∑ w : Tor d L, R (w + v) u₁ * R w (u₁ - d₀) := by
    rw [Finset.sum_comm]
    have h1 : ∀ u₁ : Tor d L,
        ∑ u₂ : Tor d L, p u₁ u₂ * ∑ w : Tor d L, R (w + v) u₁ * R w u₂ =
        ∑ d₀ : Tor d L, p u₁ (u₁ - d₀) * ∑ w : Tor d L, R (w + v) u₁ * R w (u₁ - d₀) := by
      intro u₁
      let e : Tor d L ≃ Tor d L := Equiv.subLeft u₁
      exact (e.sum_comp (fun u₂ => p u₁ u₂ * ∑ w : Tor d L, R (w + v) u₁ * R w u₂)).symm
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hreidx]
  -- For fixed `u₁` with `parityT u₁ = π₁`, shift by even `z = u₁ - repX π₁`:
  have hshift_sum : ∀ (d₀ u₁ : Tor d L),
      ∑ w : Tor d L, R (w + v) u₁ * R w (u₁ - d₀) =
        ∑ w' : Tor d L, R (w' + v) (repX (parityT u₁)) * R w' (repX (parityT u₁) - d₀) := by
    intro d₀ u₁
    let π₁ := parityT u₁
    let z : Tor d L := u₁ - repX π₁
    have hz : ∀ i : Fin d, (z i).val % 2 = 0 := by
      intro i
      dsimp only [z, Pi.sub_apply]
      rw [zmod_sub_val_mod_two hL]
      have hpar := congrFun (parityT_repX hL π₁) i
      change decide ((repX π₁ i).val % 2 = 1) = decide ((u₁ i).val % 2 = 1) at hpar
      simp only [decide_eq_decide] at hpar
      omega
    let ew : Tor d L ≃ Tor d L := Equiv.addRight z
    rw [← ew.sum_comp]
    apply Finset.sum_congr rfl; intro w' _
    dsimp only [ew, Equiv.coe_addRight]
    have hu1 : u₁ = repX π₁ + z := by dsimp only [z]; abel
    have hu2 : u₁ - d₀ = (repX π₁ - d₀) + z := by dsimp only [z]; abel
    have hwv : (w' + z) + v = (w' + v) + z := by abel
    conv_lhs => rw [hwv, hu2, hu1, hR_even _ _ z hz, hR_even _ _ z hz]
  -- Partition `u₁` by `π₁ : Fin d → Bool`:
  have hpart : ∀ d₀ : Tor d L,
      ∑ u₁ : Tor d L, p u₁ (u₁ - d₀) * ∑ w : Tor d L, R (w + v) u₁ * R w (u₁ - d₀) =
      ∑ π₁ : Fin d → Bool,
        (∑ u₁ : Tor d L, if parityT u₁ = π₁ then p u₁ (u₁ - d₀) else 0) *
        (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀)) := by
    intro d₀
    have hsplit : ∀ u₁ : Tor d L,
        p u₁ (u₁ - d₀) * ∑ w : Tor d L, R (w + v) u₁ * R w (u₁ - d₀) =
        ∑ π₁ : Fin d → Bool,
          (if parityT u₁ = π₁ then p u₁ (u₁ - d₀) else 0) *
          (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀)) := by
      intro u₁
      rw [Finset.sum_eq_single (parityT u₁) (fun π₁ _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true, hshift_sum d₀ u₁]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π₁ _
    rw [← Finset.sum_mul]
  simp_rw [hpart]
  rw [Finset.sum_comm]
  have hper_par : ∀ π₁ : Fin d → Bool,
      ∑ d₀ : Tor d L,
        (∑ u₁ : Tor d L, if parityT u₁ = π₁ then p u₁ (u₁ - d₀) else 0) *
        (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀)) ≤ M_diff := by
    intro π₁
    have hle : ∀ d₀ : Tor d L,
        (∑ u₁ : Tor d L, if parityT u₁ = π₁ then p u₁ (u₁ - d₀) else 0) *
        (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀)) ≤
        M_diff * (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀)) := by
      intro d₀
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun w' _ => mul_nonneg (hR_nn _ _) (hR_nn _ _)))
      refine (Finset.sum_le_sum (fun u₁ _ => ?_)).trans (hdiff d₀)
      split_ifs
      · exact le_rfl
      · exact hp_nn u₁ (u₁ - d₀)
    refine (Finset.sum_le_sum (fun d₀ _ => hle d₀)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ w' : Tor d L, ∑ d₀ : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀) = 1 := by
      have h1 : ∀ w' : Tor d L,
          ∑ d₀ : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀) = R (w' + v) (repX π₁) := by
        intro w'
        rw [← Finset.mul_sum]
        let ed : Tor d L ≃ Tor d L := Equiv.subLeft (repX π₁)
        have he : (∑ i, R w' (repX π₁ - i)) = 1 := (ed.sum_comp (fun x => R w' x)).trans (hR_row w')
        rw [he, mul_one]
      simp_rw [h1]
      let ev : Tor d L ≃ Tor d L := Equiv.addRight v
      exact (ev.sum_comp (fun y => R y (repX π₁))).trans (hR_col (repX π₁))
    rw [hinner, mul_one]
  calc ∑ π₁ : Fin d → Bool, ∑ d₀ : Tor d L,
          (∑ u₁ : Tor d L, if parityT u₁ = π₁ then p u₁ (u₁ - d₀) else 0) *
          (∑ w' : Tor d L, R (w' + v) (repX π₁) * R w' (repX π₁ - d₀))
      ≤ ∑ _ : Fin d → Bool, M_diff := Finset.sum_le_sum (fun π₁ _ => hper_par π₁)
    _ = (2 : ℝ) ^ d * M_diff := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Section 3: Middle-Walk Chunk Jump Tail Bound & Distance-Jump Relation -/

/-- Number of `true` bits of `b : Fin M → Bool` in `[m₁, m₂)`. -/
def chunkTrueCount {M : ℕ} (m₁ m₂ : ℕ) (hm₂ : m₂ ≤ M) (b : Fin M → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (m₂ - m₁))).filter (fun i => b ⟨m₁ + i.val, by omega⟩ = true)).card

/-- Distance moved by `midWalk` between steps `m₁ ≤ m₂` is bounded by `chunkTrueCount m₁ m₂ b`. -/
lemma rhoT_midWalk_sub_le_chunkTrueCount {d L N M : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (u : Tor d L) (b : Fin M → Bool) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ M) :
    rhoT (midWalk hL hd hN r_h u b m₂ hm₂) (midWalk hL hd hN r_h u b m₁ (h12.trans hm₂)) ≤
      (chunkTrueCount m₁ m₂ hm₂ b : ℝ) := by
  have hgen : ∀ k : ℕ, ∀ hk : m₁ + k ≤ M,
      rhoT (midWalk hL hd hN r_h u b (m₁ + k) hk) (midWalk hL hd hN r_h u b m₁ (by omega)) ≤
        (((Finset.univ : Finset (Fin k)).filter (fun i => b ⟨m₁ + i.val, by omega⟩ = true)).card : ℝ) := by
    intro k
    induction k with
    | zero => intro hk; simp [rhoT_self]
    | succ k ih =>
      intro hk
      have hcard : ((Finset.univ : Finset (Fin (k + 1))).filter
            (fun i => b ⟨m₁ + i.val, by omega⟩ = true)).card =
          ((Finset.univ : Finset (Fin k)).filter
            (fun i => b ⟨m₁ + i.val, by omega⟩ = true)).card +
          (if b ⟨m₁ + k, by omega⟩ = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr 1
      rw [hcard, Nat.cast_add]
      have hstep_pos : midWalk hL hd hN r_h u b (m₁ + (k + 1)) hk =
          if b ⟨m₁ + k, by omega⟩ then
            mate (layerM hd (midLayer hd hN r_h (m₁ + k))) (midWalk hL hd hN r_h u b (m₁ + k) (by omega))
          else midWalk hL hd hN r_h u b (m₁ + k) (by omega) := rfl
      rw [hstep_pos]
      have hih := ih (by omega)
      cases hb : b ⟨m₁ + k, by omega⟩
      · simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, add_zero]
        exact hih
      · simp only [ite_true, Nat.cast_one]
        have htri := rhoT_tri
          (mate (layerM hd (midLayer hd hN r_h (m₁ + k))) (midWalk hL hd hN r_h u b (m₁ + k) (by omega)))
          (midWalk hL hd hN r_h u b (m₁ + k) (by omega))
          (midWalk hL hd hN r_h u b m₁ (by omega))
        have h1 := rhoT_mate_le_one (layerM hd (midLayer hd hN r_h (m₁ + k)))
          (midWalk hL hd hN r_h u b (m₁ + k) (by omega))
        linarith only [htri, h1, hih]
  have hsub := hgen (m₂ - m₁) (by omega)
  have heq : m₁ + (m₂ - m₁) = m₂ := Nat.add_sub_cancel' h12
  have hw : midWalk hL hd hN r_h u b (m₁ + (m₂ - m₁)) (by omega) =
      midWalk hL hd hN r_h u b m₂ hm₂ := by congr 1
  rw [hw] at hsub
  exact hsub

lemma shiftedMidWalk_injective {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h s₀ : ℕ) (b : Fin K → Bool) :
    Function.Injective (fun u : Tor d L => shiftedMidWalk hL hd hN r_h s₀ u b K le_rfl) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ K),
      Function.Injective (fun u : Tor d L => shiftedMidWalk hL hd hN r_h s₀ u b k hk) := by
    intro k
    induction k with
    | zero => intro _ u₁ u₂ h; exact h
    | succ k ih =>
      intro hk u₁ u₂ h
      simp only [shiftedMidWalk] at h
      cases hb : b ⟨k, by omega⟩
      · simp only [hb, Bool.false_eq_true, ite_false] at h
        exact ih (by omega) h
      · simp only [hb, ite_true] at h
        have h1 := congrArg (mate (layerM hd (midLayer hd hN r_h (s₀ + k)))) h
        rw [mate_invol hL, mate_invol hL] at h1
        exact ih (by omega) h1
  exact hgen K le_rfl

/-- Binomial exponential tail for `singleMidMass` true-bit count. -/
lemma sum_singleMidMass_trueCount_gt_le {β : ℝ} (hβ : 0 < β) {N K : ℕ} (hN : 0 < N) (R : ℝ) :
    ∑ b : Fin K → Bool,
        (if R < (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) then
          singleMidMass β N b else 0) ≤
      Real.exp (-(R - (Real.exp 1 - 1) * (K : ℝ) * pEdge β N)) := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := (pEdge_lt_one (β := β) (N := N)).le
  have hmarkov : ∀ b : Fin K → Bool,
      (if R < (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) then
        singleMidMass β N b else 0) ≤
      Real.exp (-R) * ∏ i : Fin K, (bitW β N (b i) * if b i = true then Real.exp 1 else 1) := by
    intro b
    have hbm_nn : 0 ≤ singleMidMass β N b := singleMidMass_nonneg hβ hN b
    have hprod_eq : Real.exp (-R) * ∏ i : Fin K, (bitW β N (b i) * if b i = true then Real.exp 1 else 1) =
        Real.exp ((((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) - R) *
          singleMidMass β N b := by
      rw [Finset.prod_mul_distrib]
      have hexp_prod : (∏ i : Fin K, if b i = true then Real.exp 1 else 1) =
          Real.exp (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) := by
        rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul, mul_one]
      rw [hexp_prod, show -R = -R from rfl]
      unfold singleMidMass
      rw [← mul_assoc, mul_comm (Real.exp (-R)), mul_assoc, ← Real.exp_add]
      have : -R + (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) =
          (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) - R := by ring
      rw [this, mul_comm]
    rw [hprod_eq]
    by_cases hgt : R < (((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ)
    · simp only [hgt, ite_true]
      have h1 : (1 : ℝ) ≤ Real.exp ((((Finset.univ : Finset (Fin K)).filter (fun i => b i = true)).card : ℝ) - R) :=
        Real.one_le_exp (by linarith)
      exact le_mul_of_one_le_left hbm_nn h1
    · simp only [hgt, ite_false]
      exact mul_nonneg (Real.exp_pos _).le hbm_nn
  refine (Finset.sum_le_sum (fun b _ => hmarkov b)).trans ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin K) (x : Bool) =>
    bitW β N x * if x = true then Real.exp 1 else 1)]
  have hfactor : ∀ _ : Fin K,
      (∑ x : Bool, bitW β N x * if x = true then Real.exp 1 else 1) ≤
        Real.exp ((Real.exp 1 - 1) * pEdge β N) := by
    intro _
    rw [Fintype.sum_bool]
    simp only [bitW, ite_true, Bool.false_eq_true, ite_false, mul_one]
    have hrew : pEdge β N * Real.exp 1 + (1 - pEdge β N) = (Real.exp 1 - 1) * pEdge β N + 1 := by ring
    rw [hrew]
    exact Real.add_one_le_exp _
  have hprod_le : (∏ _ : Fin K, ∑ x : Bool, bitW β N x * if x = true then Real.exp 1 else 1) ≤
      Real.exp ((Real.exp 1 - 1) * (K : ℝ) * pEdge β N) := by
    calc (∏ _ : Fin K, ∑ x : Bool, bitW β N x * if x = true then Real.exp 1 else 1)
        ≤ ∏ _ : Fin K, Real.exp ((Real.exp 1 - 1) * pEdge β N) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun x _ =>
            mul_nonneg (bitW_nonneg hβ hN x) (by split_ifs <;> positivity)))
            (fun i _ => hfactor i)
      _ = Real.exp ((Real.exp 1 - 1) * pEdge β N) ^ K := by simp
      _ = Real.exp ((K : ℝ) * ((Real.exp 1 - 1) * pEdge β N)) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp ((Real.exp 1 - 1) * (K : ℝ) * pEdge β N) := by congr 1; ring
  calc Real.exp (-R) * ∏ _ : Fin K, ∑ x : Bool, bitW β N x * (if x = true then Real.exp 1 else 1)
      ≤ Real.exp (-R) * Real.exp ((Real.exp 1 - 1) * (K : ℝ) * pEdge β N) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (-(R - (Real.exp 1 - 1) * (K : ℝ) * pEdge β N)) := by
        rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 400000 in
/-- Master middle-walk chunk jump tail bound conditioned on endpoint matching `midWalk u b M = v`:
requires a uniform heat-kernel bound `B_ker` on EITHER the initial segment `[0, m₁)` OR the suffix `[m₂, M)`. -/
theorem sum_singleMidMass_bad_chunk_le {d L N M : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (r_h : ℕ)
    (u v : Tor d L) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ M)
    {B_ker R : ℝ} (hB_nn : 0 ≤ B_ker)
    (hKer : (∀ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) m₁ w u ≤ B_ker) ∨
            (∀ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h m₂) (M - m₂) v w ≤ B_ker)) :
    ∑ b : Fin M → Bool,
        (if midWalk hL hd hN r_h u b M le_rfl = v ∧ R < (chunkTrueCount m₁ m₂ hm₂ b : ℝ) then
          singleMidMass β N b else 0) ≤
      B_ker * Real.exp (-(R - (Real.exp 1 - 1) * ((m₂ - m₁ : ℕ) : ℝ) * pEdge β N)) := by
  set L₂ := m₂ - m₁
  set L₃ := M - m₂
  have hsumM : m₁ + (L₂ + L₃) = M := by omega
  -- Split `Fin M → Bool ≃ (Fin m₁ → Bool) × (Fin L₂ → Bool) × (Fin L₃ → Bool)`:
  let e3 : (Fin M → Bool) ≃ (Fin m₁ → Bool) × (Fin L₂ → Bool) × (Fin L₃ → Bool) :=
    { toFun := fun b =>
        (fun i => b ⟨i.val, by omega⟩,
         fun j => b ⟨m₁ + j.val, by omega⟩,
         fun k => b ⟨m₂ + k.val, by omega⟩)
      invFun := fun p => fun i =>
        if h1 : i.val < m₁ then p.1 ⟨i.val, h1⟩
        else if h2 : i.val < m₂ then p.2.1 ⟨i.val - m₁, by omega⟩
        else p.2.2 ⟨i.val - m₂, by omega⟩
      left_inv := fun b => by
        funext i; by_cases h1 : i.val < m₁
        · simp [h1]
        · by_cases h2 : i.val < m₂
          · simp only [h1, dite_false, h2, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨b₁, b₂, b₃⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext j
          have h1 : ¬ m₁ + j.val < m₁ := by omega
          have h2 : m₁ + j.val < m₂ := by omega
          simp only [h1, dite_false, h2, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
        · funext k
          have h1 : ¬ m₂ + k.val < m₁ := by omega
          have h2 : ¬ m₂ + k.val < m₂ := by omega
          simp only [h1, h2, dite_false]; congr 1; apply Fin.ext; dsimp only; omega }
  have hbits (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool) :
      (∀ i : Fin m₁, e3.symm (b₁, b₂, b₃) ⟨i.val, by omega⟩ = b₁ i) ∧
      (∀ i : Fin L₂, e3.symm (b₁, b₂, b₃) ⟨m₁ + i.val, by omega⟩ = b₂ i) ∧
      (∀ i : Fin L₃, e3.symm (b₁, b₂, b₃) ⟨m₂ + i.val, by omega⟩ = b₃ i) := by
    have he := e3.apply_symm_apply (b₁, b₂, b₃)
    exact ⟨congrFun (congrArg Prod.fst he), congrFun (congrArg (fun p => p.2.1) he),
      congrFun (congrArg (fun p => p.2.2) he)⟩
  have hmass3 : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool),
      singleMidMass β N (e3.symm (b₁, b₂, b₃)) =
        singleMidMass β N b₁ * singleMidMass β N b₂ * singleMidMass β N b₃ := by
    intro b₁ b₂ b₃
    unfold singleMidMass
    let f : ℕ → ℝ := fun t => if ht : t < M then bitW β N (e3.symm (b₁, b₂, b₃) ⟨t, ht⟩) else 1
    have hfull : ∏ i : Fin M, bitW β N (e3.symm (b₁, b₂, b₃) i) = ∏ t ∈ Finset.range M, f t := by
      rw [← Fin.prod_univ_eq_prod_range f M]
      apply Finset.prod_congr rfl; intro i _; simp [f, i.isLt]
    rw [hfull, ← hsumM, Finset.prod_range_add, Finset.prod_range_add, ← mul_assoc]
    obtain ⟨hb₁, hb₂, hb₃⟩ := hbits b₁ b₂ b₃
    congr 1
    · congr 1
      · rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [f]
        rw [dite_eq_left (show i.val < M by omega), hb₁]
      · rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [f]
        rw [dite_eq_left (show m₁ + i.val < M by omega), hb₂]
    · rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl; intro i _
      rw [← add_assoc, show m₁ + L₂ = m₂ by omega]
      dsimp only [f]
      rw [dite_eq_left (show m₂ + i.val < M by omega), hb₃]
  have hcnt3 : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool),
      chunkTrueCount m₁ m₂ hm₂ (e3.symm (b₁, b₂, b₃)) =
        ((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card := by
    intro b₁ b₂ b₃; unfold chunkTrueCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(hbits b₁ b₂ b₃).2.1 i]
  have hwalk1 : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool) (k : ℕ) (hk : k ≤ m₁),
      midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) k (by omega) =
        midWalk hL hd hN r_h u b₁ k hk := by
    intro b₁ b₂ b₃ k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [midWalk, ih (by omega)]
      have h1 : k < m₁ := by omega
      simp [e3, h1]
  have hwalk2 : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool) (k : ℕ) (hk : k ≤ L₂),
      midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) (m₁ + k) (by omega) =
        shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ k hk := by
    intro b₁ b₂ b₃ k hk
    induction k with
    | zero => simp only [Nat.add_zero, shiftedMidWalk]; exact hwalk1 b₁ b₂ b₃ m₁ le_rfl
    | succ k ih =>
      have hbit := (hbits b₁ b₂ b₃).2.1 ⟨k, by omega⟩
      change midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) ((m₁ + k) + 1) (by omega) = _
      rw [midWalk, shiftedMidWalk, ih (by omega)]
      simp only at hbit
      rw [hbit]
  have hwalk3 : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool) (k : ℕ) (hk : k ≤ L₃),
      midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) (m₂ + k) (by omega) =
        shiftedMidWalk hL hd hN r_h m₂
          (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ k hk := by
    intro b₁ b₂ b₃ k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, shiftedMidWalk]
      have heq : m₁ + L₂ = m₂ := by omega
      have h := hwalk2 b₁ b₂ b₃ L₂ le_rfl
      convert h using 2; omega
    | succ k ih =>
      have hbit := (hbits b₁ b₂ b₃).2.2 ⟨k, by omega⟩
      change midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) ((m₂ + k) + 1) (by omega) = _
      rw [midWalk, shiftedMidWalk, ih (by omega)]
      simp only at hbit
      rw [hbit]
  have hwalk_end : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool),
      midWalk hL hd hN r_h u (e3.symm (b₁, b₂, b₃)) M le_rfl =
        shiftedMidWalk hL hd hN r_h m₂
          (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl := by
    intro b₁ b₂ b₃
    have heq : m₂ + L₃ = M := by omega
    have h := hwalk3 b₁ b₂ b₃ L₃ le_rfl
    convert h using 2; omega
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hwalk_end, hcnt3, hmass3]
  rcases hKer with hPre | hSuf
  · -- Case 1: Long initial segment `[0, m₁)` bounded by `B_ker`:
    have hcomm : (∑ b₁ : Fin m₁ → Bool, ∑ b₂ : Fin L₂ → Bool, ∑ b₃ : Fin L₃ → Bool,
          if shiftedMidWalk hL hd hN r_h m₂
              (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v ∧
             R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₁ * singleMidMass β N b₂ * singleMidMass β N b₃ else 0) =
        ∑ b₂ : Fin L₂ → Bool,
          (if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₂ else 0) *
          ∑ b₃ : Fin L₃ → Bool, singleMidMass β N b₃ *
            ∑ b₁ : Fin m₁ → Bool,
              if shiftedMidWalk hL hd hN r_h m₂
                  (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v then
                singleMidMass β N b₁ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b₂ _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₃ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₁ _
      by_cases h1 : R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) <;>
        by_cases h2 : shiftedMidWalk hL hd hN r_h m₂
            (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v <;>
        simp [h1, h2]; ring
    rw [hcomm]
    have hinner_le : ∀ (b₂ : Fin L₂ → Bool) (b₃ : Fin L₃ → Bool),
        (∑ b₁ : Fin m₁ → Bool,
          if shiftedMidWalk hL hd hN r_h m₂
              (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v then
            singleMidMass β N b₁ else 0) ≤ B_ker := by
      intro b₂ b₃
      let T : Tor d L → Tor d L := fun w =>
        shiftedMidWalk hL hd hN r_h m₂ (shiftedMidWalk hL hd hN r_h m₁ w b₂ L₂ le_rfl) b₃ L₃ le_rfl
      have hT_inj : Function.Injective T :=
        (shiftedMidWalk_injective hL hd hN r_h m₂ b₃).comp
          (shiftedMidWalk_injective hL hd hN r_h m₁ b₂)
      change (∑ b₁ : Fin m₁ → Bool, if T (midWalk hL hd hN r_h u b₁ m₁ le_rfl) = v then singleMidMass β N b₁ else 0) ≤ B_ker
      by_cases hex : ∃ w₀ : Tor d L, T w₀ = v
      · obtain ⟨w₀, hw₀⟩ := hex
        have hiff : ∀ b₁ : Fin m₁ → Bool,
            T (midWalk hL hd hN r_h u b₁ m₁ le_rfl) = v ↔ midWalk hL hd hN r_h u b₁ m₁ le_rfl = w₀ :=
          fun b₁ => ⟨fun h => hT_inj (h.trans hw₀.symm), fun h => by rw [h, hw₀]⟩
        simp_rw [show ∀ b₁, (T (midWalk hL hd hN r_h u b₁ m₁ le_rfl) = v) ↔
            (midWalk hL hd hN r_h u b₁ m₁ le_rfl = w₀) from hiff]
        have hrew_sh : ∀ b₁ : Fin m₁ → Bool,
            midWalk hL hd hN r_h u b₁ m₁ le_rfl = shiftedMidWalk hL hd hN r_h 0 u b₁ m₁ le_rfl :=
          fun b₁ => (shiftedMidWalk_zero hL hd hN r_h u b₁ m₁ le_rfl).symm
        simp_rw [hrew_sh]
        rw [sum_singleMidMass_shifted_eq_rwSegMat]
        exact hPre w₀
      · have h0 : (∑ b₁ : Fin m₁ → Bool,
            if T (midWalk hL hd hN r_h u b₁ m₁ le_rfl) = v then singleMidMass β N b₁ else 0) = 0 := by
          apply Finset.sum_eq_zero; intro b₁ _
          have : T (midWalk hL hd hN r_h u b₁ m₁ le_rfl) ≠ v := fun h => hex ⟨_, h⟩
          simp [this]
        rw [h0]; exact hB_nn
    have hstep : ∑ b₂ : Fin L₂ → Bool,
          (if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₂ else 0) *
          ∑ b₃ : Fin L₃ → Bool, singleMidMass β N b₃ *
            (∑ b₁ : Fin m₁ → Bool,
              if shiftedMidWalk hL hd hN r_h m₂
                  (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v then
                singleMidMass β N b₁ else 0) ≤
        B_ker * ∑ b₂ : Fin L₂ → Bool,
          if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₂ else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro b₂ _
      have hb₂_nn : 0 ≤ (if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
          singleMidMass β N b₂ else 0) := by
        split_ifs; exact singleMidMass_nonneg hβ hN _; exact le_rfl
      rw [mul_comm B_ker]
      refine mul_le_mul_of_nonneg_left ?_ hb₂_nn
      calc ∑ b₃ : Fin L₃ → Bool, singleMidMass β N b₃ * _
          ≤ ∑ b₃ : Fin L₃ → Bool, singleMidMass β N b₃ * B_ker :=
            Finset.sum_le_sum (fun b₃ _ => mul_le_mul_of_nonneg_left (hinner_le b₂ b₃)
              (singleMidMass_nonneg hβ hN b₃))
        _ = B_ker := by rw [← Finset.sum_mul, sum_singleMidMass_eq_one, one_mul]
    exact hstep.trans (mul_le_mul_of_nonneg_left (sum_singleMidMass_trueCount_gt_le hβ hN R) hB_nn)
  · -- Case 2: Long suffix `[m₂, M)` bounded by `B_ker`:
    have hinner : ∀ (b₁ : Fin m₁ → Bool) (b₂ : Fin L₂ → Bool),
        (∑ b₃ : Fin L₃ → Bool,
          if shiftedMidWalk hL hd hN r_h m₂
              (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v ∧
             R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₁ * singleMidMass β N b₂ * singleMidMass β N b₃ else 0) ≤
        singleMidMass β N b₁ *
          (if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₂ else 0) * B_ker := by
      intro b₁ b₂
      by_cases hgt : R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ)
      · simp only [hgt, and_true, ite_true]
        have hpull : (∑ b₃ : Fin L₃ → Bool,
            if shiftedMidWalk hL hd hN r_h m₂
                (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v then
              singleMidMass β N b₁ * singleMidMass β N b₂ * singleMidMass β N b₃ else 0) =
            singleMidMass β N b₁ * singleMidMass β N b₂ *
              ∑ b₃ : Fin L₃ → Bool,
                if shiftedMidWalk hL hd hN r_h m₂
                    (shiftedMidWalk hL hd hN r_h m₁ (midWalk hL hd hN r_h u b₁ m₁ le_rfl) b₂ L₂ le_rfl) b₃ L₃ le_rfl = v then
                  singleMidMass β N b₃ else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₃ _; split_ifs <;> ring
        rw [hpull, sum_singleMidMass_shifted_eq_rwSegMat]
        exact mul_le_mul_of_nonneg_left (hSuf _)
          (mul_nonneg (singleMidMass_nonneg hβ hN b₁) (singleMidMass_nonneg hβ hN b₂))
      · simp [hgt]
    have hstep := Finset.sum_le_sum (s := Finset.univ) (fun b₁ _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun b₂ _ => hinner b₁ b₂))
    refine hstep.trans ?_
    have hfac : (∑ b₁ : Fin m₁ → Bool, ∑ b₂ : Fin L₂ → Bool,
          singleMidMass β N b₁ *
            (if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
              singleMidMass β N b₂ else 0) * B_ker) =
        B_ker * ∑ b₂ : Fin L₂ → Bool,
          if R < (((Finset.univ : Finset (Fin L₂)).filter (fun i => b₂ i = true)).card : ℝ) then
            singleMidMass β N b₂ else 0 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_singleMidMass_eq_one, one_mul, mul_comm]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (sum_singleMidMass_trueCount_gt_le hβ hN R) hB_nn

/-! ## Section 4: Elementary Convolution Sums for `l^(-s) * (k - l)^(-s)` -/

/-- `∑_{l=1}^{k-1} l^(-s) * (k - l)^(-s) ≤ 2^(s+1) * Z * k^(-s)` for `s > 1`. -/
lemma sum_split_rpow_le {s : ℝ} (hs : 1 < s) (k : ℕ) :
    let Z := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)
    ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s) := by
  intro Z
  have hsum_all : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
  have hZ_nn : 0 ≤ Z := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  have hpartial : ∀ M : ℕ, ∑ l ∈ Finset.Ico 1 M, (l : ℝ) ^ (-s) ≤ Z := by
    intro M
    have hrew : ∑ l ∈ Finset.Ico 1 M, (l : ℝ) ^ (-s) =
        ∑ n ∈ Finset.range (M - 1), ((n : ℝ) + 1) ^ (-s) := by
      refine Finset.sum_bij (fun l _ => l - 1)
        (fun l hl => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h => by have := Finset.mem_Ico.mp hl₁; have := Finset.mem_Ico.mp hl₂; omega)
        (fun n hn => ⟨n + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩, by omega⟩)
        (fun l hl => by
          have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
          have : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
            rw [Nat.cast_sub hl1, Nat.cast_one]; ring
          rw [this])
    rw [hrew]
    exact hsum_all.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (by positivity) _)
  rcases le_or_gt k 1 with hk1 | hk2
  · have hemp : Finset.Ico 1 k = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) hZ_nn) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Split `l ≤ k / 2` vs `l > k / 2` (in each half, one factor is `≥ k / 2`):
    have hpt : ∀ l ∈ Finset.Ico 1 k,
        (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) ≤
        (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((l : ℝ) ^ (-s) + ((k - l : ℕ) : ℝ) ^ (-s)) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlk : l < k := (Finset.mem_Ico.mp hl).2
      have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
      have hklpos : (0 : ℝ) < ((k - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf : (k : ℝ) / 2 ≤ (l : ℝ) ∨ (k : ℝ) / 2 ≤ ((k - l : ℕ) : ℝ) := by
        have hsum : (l : ℝ) + ((k - l : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.add_sub_cancel' (le_of_lt hlk)
        by_contra! hlt; linarith
      have h2k : ((k : ℝ) / 2) ^ (-s) = (2 : ℝ) ^ s * (k : ℝ) ^ (-s) := by
        rw [Real.div_rpow hkpos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      rcases hhalf with h | h
      · have hle : (l : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) := by
          rw [← h2k]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
        have h1 : (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) ≤
            (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hklpos.le _)
        have hnn : 0 ≤ (l : ℝ) ^ (-s) := Real.rpow_nonneg hlpos.le _
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn) (by positivity))
      · have hle : ((k - l : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) := by
          rw [← h2k]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
        have h1 : (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) ≤
            (l : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (k : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hlpos.le _)
        have hnn : 0 ≤ ((k - l : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg hklpos.le _
        rw [mul_comm _ ((2 : ℝ) ^ s * (k : ℝ) ^ (-s))] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (by positivity))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsym : ∑ l ∈ Finset.Ico 1 k, ((k - l : ℕ) : ℝ) ^ (-s) = ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) := by
      refine Finset.sum_bij (fun l _ => k - l)
        (fun l hl => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hl; omega, by have := Finset.mem_Ico.mp hl; omega⟩)
        (fun l₁ hl₁ l₂ hl₂ h => by have := Finset.mem_Ico.mp hl₁; have := Finset.mem_Ico.mp hl₂; omega)
        (fun m hm => ⟨k - m, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
          by have := Finset.mem_Ico.mp hm; omega⟩, by have := Finset.mem_Ico.mp hm; omega⟩)
        (fun _ _ => rfl)
    rw [hsym]
    have h2Z : ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) + ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) ≤ 2 * Z := by
      linarith [hpartial k]
    calc (2 : ℝ) ^ s * (k : ℝ) ^ (-s) *
            (∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) + ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s))
        ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (-s) * (2 * Z) :=
          mul_le_mul_of_nonneg_left h2Z (by positivity)
      _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ (1 : ℝ)) * Z * (k : ℝ) ^ (-s) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

/-- `∑_{0 ≤ l₁ < l₂ < k} (l₂ - l₁)^(-s) * (k - (l₂ - l₁))^(-s) ≤ 2^(s+1) * Z * k^(1 - s)`. -/
lemma sum_pairs_rpow_le {s : ℝ} (hs : 1 < s) (k : ℕ) :
    let Z := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)
    ∑ l₁ ∈ Finset.range k, ∑ l₂ ∈ Finset.Ioo l₁ k,
        ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) * ((k - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) * (k : ℝ) ^ (-s) := by
  intro Z
  have hinner : ∀ l₁ ∈ Finset.range k,
      ∑ l₂ ∈ Finset.Ioo l₁ k, ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) * ((k - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) ≤
        ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) := by
    intro l₁ hl₁
    have hrew : ∑ l₂ ∈ Finset.Ioo l₁ k, ((l₂ - l₁ : ℕ) : ℝ) ^ (-s) * ((k - (l₂ - l₁) : ℕ) : ℝ) ^ (-s) =
        ∑ l ∈ Finset.Ico 1 (k - l₁), (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_bij (fun l₂ _ => l₂ - l₁)
        (fun l₂ hl₂ => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ioo.mp hl₂; omega,
          by have := Finset.mem_Ioo.mp hl₂; omega⟩)
        (fun a ha b hb h => by have := Finset.mem_Ioo.mp ha; have := Finset.mem_Ioo.mp hb; omega)
        (fun l hl => ⟨l₁ + l, Finset.mem_Ioo.mpr ⟨by have := Finset.mem_Ico.mp hl; omega,
          by have := Finset.mem_Ico.mp hl; omega⟩, by omega⟩)
        (fun _ _ => rfl)
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.sub_le k l₁))
      (fun _ _ _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsp := sum_split_rpow_le hs k
  calc (k : ℝ) * ∑ l ∈ Finset.Ico 1 k, (l : ℝ) ^ (-s) * ((k - l : ℕ) : ℝ) ^ (-s)
      ≤ (k : ℝ) * ((2 : ℝ) ^ (s + 1) * Z * (k : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg k)
    _ = (2 : ℝ) ^ (s + 1) * Z * (k : ℝ) * (k : ℝ) ^ (-s) := by ring

end
end TothJBE
