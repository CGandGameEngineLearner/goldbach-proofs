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

/-!
# Reference Two-Track Bad-Contact Bound (`BadPair`) and Master `ref_bad_contact_bound`

Bounds the 5th and final failure mode of `GoodSysAt` (`BadPair`: two distinct tracks `a₁ ≠ a₂`
share a middle switch) via synchronized lap-layer first-contact + 4 exhaustive position cases
(Cases 1, 2 by single-track Markov splits; Cases 3L, 3R by parity-decomposed even-translation
invariance + `TwoParticleNash.two_particle_diff_prob_le`).

Assembles all 5 failure modes (`BadEarly`, `BadHitQL`, `BadHitQR`, `BadSelf`, `BadPair`)
into the master theorem `ref_bad_contact_bound`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Translation Symmetry of `rhoT` and Single-Bit Marginals -/

lemma rhoT_sub_zero {d L : ℕ} [NeZero L] (x y : Tor d L) :
    rhoT x y = rhoT (x - y) 0 := by
  unfold rhoT deltaL
  congr 1; funext j
  simp only [Pi.sub_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  have hx : (x j).val < L := ZMod.val_lt _
  have hy : (y j).val < L := ZMod.val_lt _
  by_cases hle : (y j).val ≤ (x j).val
  · have hsub : (x j - y j).val = (x j).val - (y j).val := by
      have heq : x j - y j = (((x j).val - (y j).val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have habs : ((x j).val - (y j).val : ℤ).natAbs = (x j).val - (y j).val := by omega
    rw [hsub, habs]
  · have hlt : (x j).val < (y j).val := Nat.lt_of_not_ge hle
    have hsub : (x j - y j).val = L - ((y j).val - (x j).val) := by
      have h1 : (x j - y j) + (((y j).val - (x j).val : ℕ) : ZMod L) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have heq : x j - y j = ((L - ((y j).val - (x j).val) : ℕ) : ZMod L) := by
        have h2 : ((L - ((y j).val - (x j).val) : ℕ) : ZMod L) + (((y j).val - (x j).val : ℕ) : ZMod L) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        linear_combination h1 - h2
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have habs : ((x j).val - (y j).val : ℤ).natAbs = (y j).val - (x j).val := by omega
    have hc1 : ((L - ((y j).val - (x j).val) : ℕ) : ℝ) = (L : ℝ) - ((y j).val - (x j).val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (le_of_lt hlt)]
    rw [hsub, habs, hc1, Nat.cast_sub (le_of_lt hlt), sub_sub_cancel, min_comm]

/-- Marginal probability that a single bit `b i` is `true` under `singleMidMass`. -/
lemma sum_singleMidMass_bit_true {K N : ℕ} (β : ℝ) (i₀ : Fin K) :
    ∑ b : Fin K → Bool, (if b i₀ = true then singleMidMass β N b else 0) = pEdge β N := by
  let f : Fin K → Bool → ℝ := fun i x =>
    if i = i₀ then (if x = true then bitW β N x else 0) else bitW β N x
  have hrew : ∀ b : Fin K → Bool,
      (if b i₀ = true then singleMidMass β N b else 0) = ∏ i : Fin K, f i (b i) := by
    intro b
    by_cases h : b i₀ = true
    · simp only [h, ite_true]; unfold singleMidMass
      apply Finset.prod_congr rfl; intro i _; dsimp only [f]
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [hi]
    · simp only [h]
      symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [f, h]
  simp_rw [hrew]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : ∑ x : Bool, f i₀ x = pEdge β N := by
    rw [Fintype.sum_bool]; simp [f, bitW]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, ∑ x : Bool, f i x = 1 := by
    apply Finset.prod_eq_one; intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rw [Fintype.sum_bool]; simp only [f, hne, ite_false, bitW, ite_true, Bool.false_eq_true]; ring
  rw [h0, hrest, mul_one]

/-- Uniform `rwSegMat` bound with factor `C_s = 2^(s+1) * 8^s` when `q * d * N ≤ 4 * M`. -/
lemma rwSegMat_le_Cs_of_len8 {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {q M : ℕ} (hq1 : 1 ≤ q) (hMle : M ≤ N_ent * numLayers d N)
    (hMge : q * (d * N) ≤ 4 * M) (s₀ : Fin (numLayers d N)) (x y : Tor d L) :
    rwSegMat (L := L) (by omega) β s₀ M y x ≤
      ((2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (8 : ℝ) ^ ((d : ℝ) / 2)) * ((q : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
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
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul]; ring

/-- Uniform `rwSegMat` bound at time scale `h = r_h * (β / N)` when `r_h * d ≤ M` (so time `≥ h / 2 ≥ 2`). -/
lemma rwSegMat_le_Cs_of_h {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h M : ℕ} (hh4 : 4 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hMle : M ≤ N_ent * numLayers d N) (hMge : d * r_h ≤ M)
    (s₀ : Fin (numLayers d N)) (x y : Tor d L) :
    rwSegMat (L := L) (by omega) β s₀ M y x ≤
      ((2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (8 : ℝ) ^ ((d : ℝ) / 2)) *
        ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
  have ht_R : h / 2 ≤ (M : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
    have hMR : ((d * r_h : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge
    have hmul := mul_le_mul_of_nonneg_right hMR (show 0 ≤ β / ((2 * d * N : ℕ) : ℝ) by positivity)
    refine le_trans ?_ hmul
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [h]; push_cast; field_simp [hdne, hNne]; linarith
  have ht2 : 2 ≤ h / 2 := by dsimp only [h]; linarith
  have hbase := rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
    s₀ hMle ht2 ht_R x y
  rw [Real.div_rpow (by dsimp only [h]; linarith) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hbase
  have h2le8 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hh4]
  refine hbase.trans ?_
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le8 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) / 2) + 1)))
    (Real.rpow_nonneg hh_nn (-((d : ℝ) / 2)))
  calc (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (h ^ (-((d : ℝ) / 2)) * (2 : ℝ) ^ ((d : ℝ) / 2))
      = (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-((d : ℝ) / 2)) := by ring
    _ ≤ (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (8 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-((d : ℝ) / 2)) := hmul

/-- Single-track forced-bit endpoint bound: forcing `b t₀ = true` pays `pEdge β N * C_s * (k * β)^(-s)`. -/
lemma sum_singleMidMass_forced_bit_end_le {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k : ℕ} (h4rh : 4 * r_h ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N_ent)
    {t₀ : ℕ} (ht₀ : t₀ < midLen d N r_h k) (u v : Tor d L) :
    (∑ b : Fin (midLen d N r_h k) → Bool,
      if b ⟨t₀, ht₀⟩ = true ∧ midWalk hL (by omega) hN r_h u b (midLen d N r_h k) le_rfl = v then
        singleMidMass β N b else 0) ≤
    pEdge β N * ((2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (8 : ℝ) ^ ((d : ℝ) / 2)) *
      ((k : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  have hβpos : 0 < β := by linarith
  let K := midLen d N r_h k
  have hK_le : K ≤ N_ent * numLayers d N := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN)
  have hsum_w : (∑ b : Fin K → Bool,
      if b ⟨t₀, ht₀⟩ = true ∧ midWalk hL hd hN r_h u b K le_rfl = v then singleMidMass β N b else 0) =
      ∑ w : Tor d L, ∑ b : Fin K → Bool,
        if b ⟨t₀, ht₀⟩ = true ∧ midWalk hL hd hN r_h u b (t₀ + 1) ht₀ = w ∧
           midWalk hL hd hN r_h u b K le_rfl = v then singleMidMass β N b else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b (t₀ + 1) ht₀)]
    · exact ite_congr_iff (by simp only [true_and])
    · intro w _ hw; rw [ite_eq_right (fun hc => hw hc.2.1.symm)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_w]
  have hfb : ∀ w : Tor d L, (∑ b : Fin K → Bool,
      if b ⟨t₀, ht₀⟩ = true ∧ midWalk hL hd hN r_h u b (t₀ + 1) ht₀ = w ∧
         midWalk hL hd hN r_h u b K le_rfl = v then singleMidMass β N b else 0) =
      pEdge β N * (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀
          (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
        rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w) := fun w => by
    rw [sum_singleMidMass_forced_bit hL hd hN β (by omega) u w v ht₀, mul_assoc]
  simp_rw [hfb, ← Finset.mul_sum]
  have hN2 : 2 ≤ N := by
    have h1 : 2 * β ≤ (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2βN (Nat.cast_nonneg N)
      rw [mul_div_assoc', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at this
      exact this
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hK_ge : k * (d * N) ≤ K := by
    dsimp only [K]; unfold midLen numLayers
    have h1 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
    have h2 : d * N ≤ k * (d * N) := Nat.le_mul_of_pos_left _ hk1
    have h3 : k * (2 * d * N) = 2 * (k * (d * N)) := by ring
    omega
  have hdn2 : 2 ≤ k * (d * N) := by
    have : 2 ≤ d * N := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ hk1)
  have hhalf : k * (d * N) ≤ 4 * t₀ ∨ k * (d * N) ≤ 4 * (K - (t₀ + 1)) := by omega
  have hS1 := rwSegMat_doubly_stoch hL hd hN hβpos (midLayer hd hN r_h 0) t₀
  have hS2 := rwSegMat_doubly_stoch hL hd hN hβpos (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1))
  let C_s : ℝ := (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (8 : ℝ) ^ ((d : ℝ) / 2)
  have hsum_le : (∑ w : Tor d L,
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w) ≤
      C_s * ((k : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
    rcases hhalf with hL1 | hR1
    · have h1 : ∀ w : Tor d L,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w ≤
          (C_s * ((k : ℝ) * β) ^ (-((d : ℝ) / 2))) *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w := fun w =>
        mul_le_mul_of_nonneg_right
          (rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1 (by omega) hL1 _ u _)
          (hS2.1 v w)
      refine (Finset.sum_le_sum (fun w _ => h1 w)).trans ?_
      rw [← Finset.mul_sum, hS2.2.1 v, mul_one]
    · have h1 : ∀ w : Tor d L,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (t₀ + 1)) (K - (t₀ + 1)) v w ≤
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ (mate (layerM hd (midLayer hd hN r_h t₀)) w) u *
          (C_s * ((k : ℝ) * β) ^ (-((d : ℝ) / 2))) := fun w =>
        mul_le_mul_of_nonneg_left
          (rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1 ((Nat.sub_le _ _).trans hK_le) hR1 _ w v)
          (hS1.1 _ u)
      refine (Finset.sum_le_sum (fun w _ => h1 w)).trans ?_
      rw [← Finset.sum_mul]
      have hbij : (∑ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀
            (mate (layerM hd (midLayer hd hN r_h t₀)) w) u) =
          ∑ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) t₀ w u :=
        Fintype.sum_bijective (mate (layerM hd (midLayer hd hN r_h t₀)))
          (Function.Involutive.bijective (mate_invol hL _)) _ _ (fun _ => rfl)
      rw [hbij, hS1.2.2 u, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (pEdge_pos hβpos hN).le).trans_eq (by ring)

/-! ## Section 2: Fixed-Layer Pair Collision Bounds (Cases 1, 2, 3L, 3R) -/

/-- Bit-forcing predicate for `mode : Fin 3`:
- `mode = 0`: no forced bit (initial overlap layer `s_lo`).
- `mode = 1`: track 1 jumps at `t₁ - 1` (`1 ≤ t₁`).
- `mode = 2`: track 2 jumps at `t₂ - 1` (`1 ≤ t₂`). -/
def modeBitPred {K₁ K₂ : ℕ} (t₁ t₂ : ℕ) (ht₁ : t₁ ≤ K₁) (ht₂ : t₂ ≤ K₂) (mode : Fin 3)
    (b₁ : Fin K₁ → Bool) (b₂ : Fin K₂ → Bool) : Prop :=
  if mode = 0 then True
  else if mode = 1 then ∃ h1 : 1 ≤ t₁, b₁ ⟨t₁ - 1, by omega⟩ = true
  else ∃ h2 : 1 ≤ t₂, b₂ ⟨t₂ - 1, by omega⟩ = true

def modeWeight (β : ℝ) (N : ℕ) (mode : Fin 3) : ℝ :=
  if mode = 0 then 1 else pEdge β N

/-- Case 1 (`S_h ≤ t₁ ∧ S_h ≤ K₁ - t₁`): track 1 alone absorbs `(k₁ * β)^(-s) * h^(-s)`
uniformly in `(ωL, ωR)` and `b₂`, while track 2 contributes `(k₂ * β)^(-s)`. -/
lemma pair_layer_case1 {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k₁ k₂ : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hh4 : 4 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hk1 : 1 ≤ k₁) (hk1N : k₁ ≤ N_ent) (hk2 : 1 ≤ k₂) (hk2N : k₂ ≤ N_ent)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ midLen d N r_h k₁) (ht₂ : t₂ ≤ midLen d N r_h k₂)
    (ht1_lo : 2 * d * r_h ≤ t₁) (ht1_hi : 2 * d * r_h ≤ midLen d N r_h k₁ - t₁)
    (mode : Fin 3) (u₁ v₁ u₂ v₂ : Tor d L) :
    let s : ℝ := (d : ℝ) / 2
    let C_s : ℝ := (2 : ℝ) ^ (s + 1) * (8 : ℝ) ^ s
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    (∑ b₁ : Fin (midLen d N r_h k₁) → Bool, ∑ b₂ : Fin (midLen d N r_h k₂) → Bool,
      if midWalk hL (by omega) hN r_h u₁ b₁ (midLen d N r_h k₁) le_rfl = v₁ ∧
         midWalk hL (by omega) hN r_h u₂ b₂ (midLen d N r_h k₂) le_rfl = v₂ ∧
         modeBitPred t₁ t₂ ht₁ ht₂ mode b₁ b₂ ∧
         rhoT (midWalk hL (by omega) hN r_h u₁ b₁ t₁ ht₁)
              (midWalk hL (by omega) hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
        singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
    modeWeight β N mode * (3 : ℝ) ^ d * C_s ^ 3 *
      ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s) := by
  intro s C_s h
  have hd : 0 < d := by omega
  have hβpos : 0 < β := by linarith
  let K₁ := midLen d N r_h k₁
  let K₂ := midLen d N r_h k₂
  have hK1_le : K₁ ≤ N_ent * numLayers d N := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hk1N)
  have hK1_ge : k₁ * (d * N) ≤ K₁ := by
    dsimp only [K₁]; unfold midLen numLayers
    have h1 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
    have h2 : d * N ≤ k₁ * (d * N) := Nat.le_mul_of_pos_left _ hk1
    have h3 : k₁ * (2 * d * N) = 2 * (k₁ * (d * N)) := by ring
    omega
  have hN2 : 2 ≤ N := by
    have h1 : 2 * β ≤ (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2βN (Nat.cast_nonneg N)
      rw [mul_div_assoc', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at this
      exact this
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hdn2 : 2 ≤ k₁ * (d * N) := by
    have : 2 ≤ d * N := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ hk1)
  have hSh_ge2 : d * r_h ≤ t₁ - 1 := by
    have h1dr : 1 ≤ d * r_h := Nat.mul_pos hd hr1
    have h2dr : 2 * d * r_h = 2 * (d * r_h) := by ring
    omega
  have hpair_prod_1 : ∀ (a₁ a₂ : ℕ) (ha1 : t₁ - 1 ≤ a₁) (ha1_le : a₁ ≤ t₁) (ha2 : a₂ = K₁ - t₁)
      (s₁ s₂ : Fin (numLayers d N)) (x₁ y₁ x₂ y₂ : Tor d L),
      rwSegMat (L := L) hd β s₁ a₁ y₁ x₁ * rwSegMat (L := L) hd β s₂ a₂ y₂ x₂ ≤
        C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) := by
    intro a₁ a₂ ha1 ha1_le ha2 s₁ s₂ x₁ y₁ x₂ y₂
    have hsum_ge : k₁ * (d * N) ≤ 4 * a₁ ∨ k₁ * (d * N) ≤ 4 * a₂ := by omega
    have hS2_nn := (rwSegMat_doubly_stoch hL hd hN hβpos s₂ a₂).1 y₂ x₂
    have ha2_le : a₂ ≤ N_ent * numLayers d N := by rw [ha2]; exact (Nat.sub_le _ _).trans hK1_le
    have ha2_ge : d * r_h ≤ a₂ := by
      have h2dr : 2 * d * r_h = 2 * (d * r_h) := by ring
      omega
    rcases hsum_ge with hL1 | hR1
    · have hb1 := rwSegMat_le_Cs_of_len8 (M := a₁) hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1 (by omega) hL1 s₁ x₁ y₁
      have hb2 := rwSegMat_le_Cs_of_h (M := a₂) hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hh4
        ha2_le ha2_ge s₂ x₂ y₂
      exact (mul_le_mul hb1 hb2 hS2_nn (by positivity)).trans_eq (by dsimp only [C_s, s, h]; ring)
    · have hb1 := rwSegMat_le_Cs_of_h (M := a₁) hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hh4
        (by omega) (by omega) s₁ x₁ y₁
      have hb2 := rwSegMat_le_Cs_of_len8 (M := a₂) hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1
        ha2_le hR1 s₂ x₂ y₂
      exact (mul_le_mul hb1 hb2 hS2_nn (by positivity)).trans_eq (by dsimp only [C_s, s, h]; ring)
  -- Uniform bound on track 1 for any target `y : Tor d L`:
  have htr1_unforced : ∀ y : Tor d L,
      (∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1 then singleMidMass β N b₁ else 0) ≤
      (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) := by
    intro y
    let ballY := Finset.univ.filter (fun w : Tor d L => rhoT w y ≤ 1)
    have hrew : (∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1 then singleMidMass β N b₁ else 0) =
        ∑ w ∈ ballY, ∑ b₁ : Fin K₁ → Bool,
          if midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ = w ∧ midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ then
            singleMidMass β N b₁ else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b₁ _
      by_cases h1 : midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧ rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1
      · simp only [h1]
        rw [Finset.sum_eq_single (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁)]
        · simp [h1.1]
        · intro w _ hw; rw [ite_eq_right (fun hc => hw hc.1.symm)]
        · intro hnot
          have hmem : midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ ∈ ballY :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
          exact absurd hmem hnot
      · simp only [h1]; symm; apply Finset.sum_eq_zero; intro w hw
        have hnot : ¬ (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ = w ∧ midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁) := by
          rintro ⟨hw_eq, hv⟩; apply h1; exact ⟨hv, hw_eq ▸ (Finset.mem_filter.mp hw).2⟩
        simp [hnot]
    rw [hrew]
    refine (Finset.sum_le_sum (g := fun _ => C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s)) (fun w _ => by
      rw [sum_singleMidMass_at_time hL hd hN β (by omega)]
      exact hpair_prod_1 t₁ (K₁ - t₁) (by omega) le_rfl rfl _ _ u₁ w w v₁)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ball1_card_le y) (by positivity)).trans_eq (by ring)
  have htr1_forced : ∀ (h1 : 1 ≤ t₁) (y : Tor d L),
      (∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           b₁ ⟨t₁ - 1, by omega⟩ = true ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1 then singleMidMass β N b₁ else 0) ≤
      pEdge β N * (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) := by
    intro h1 y
    let ballY := Finset.univ.filter (fun w : Tor d L => rhoT w y ≤ 1)
    have ht1_eq : (t₁ - 1) + 1 = t₁ := by omega
    have hrew : (∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           b₁ ⟨t₁ - 1, by omega⟩ = true ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1 then singleMidMass β N b₁ else 0) =
        ∑ w ∈ ballY, ∑ b₁ : Fin K₁ → Bool,
          if b₁ ⟨t₁ - 1, by omega⟩ = true ∧
             midWalk hL hd hN r_h u₁ b₁ ((t₁ - 1) + 1) (by omega) = w ∧
             midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ then singleMidMass β N b₁ else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b₁ _
      have hw_eq : midWalk hL hd hN r_h u₁ b₁ ((t₁ - 1) + 1) (by omega) =
          midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ := by
        have haux : ∀ (m₁ m₂ : ℕ) (hm1 : m₁ ≤ K₁) (hm2 : m₂ ≤ K₁), m₁ = m₂ →
            midWalk hL hd hN r_h u₁ b₁ m₁ hm1 = midWalk hL hd hN r_h u₁ b₁ m₂ hm2 := by
          rintro _ _ _ _ rfl; rfl
        exact haux _ _ _ _ ht1_eq
      simp_rw [hw_eq]
      by_cases hc : midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧ b₁ ⟨t₁ - 1, by omega⟩ = true ∧
          rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) y ≤ 1
      · simp only [hc]
        rw [Finset.sum_eq_single (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁)]
        · simp [hc.1, hc.2.1]
        · intro w _ hw; rw [ite_eq_right (fun hc' => hw hc'.2.1.symm)]
        · intro hnot
          have hmem : midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ ∈ ballY :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2⟩
          exact absurd hmem hnot
      · simp only [hc]; symm; apply Finset.sum_eq_zero; intro w hw
        have hnot : ¬ (b₁ ⟨t₁ - 1, by omega⟩ = true ∧ midWalk hL hd hN r_h u₁ b₁ t₁ ht₁ = w ∧
            midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁) := by
          rintro ⟨hb, hwe, hv⟩; apply hc; exact ⟨hv, hb, hwe ▸ (Finset.mem_filter.mp hw).2⟩
        simp [hnot]
    rw [hrew]
    refine (Finset.sum_le_sum (g := fun _ => pEdge β N * (C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s))) (fun w _ => by
      rw [sum_singleMidMass_forced_bit hL hd hN β (by omega) u₁ w v₁ (t₀ := t₁ - 1) (by omega), mul_assoc]
      have hp := hpair_prod_1 (t₁ - 1) (K₁ - (t₁ - 1 + 1)) le_rfl (by omega) (by omega)
        (midLayer hd hN r_h 0) (midLayer hd hN r_h (t₁ - 1 + 1)) u₁
        (mate (layerM hd (midLayer hd hN r_h (t₁ - 1))) w) w v₁
      exact mul_le_mul_of_nonneg_left hp (pEdge_pos hβpos hN).le)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ball1_card_le y)
      (mul_nonneg (pEdge_pos hβpos hN).le (by positivity))).trans_eq (by ring)
  -- Track 2 unforced bound (`≤ C_s * (k₂ * β)^(-s)`):
  have htr2_unforced : (∑ b₂ : Fin K₂ → Bool,
      if midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ then singleMidMass β N b₂ else 0) ≤
      C_s * ((k₂ : ℝ) * β) ^ (-s) := by
    rw [sum_singleMidMass_eq_rwSegMat hL hd hN β (by omega)]
    have hK2_ge : k₂ * (d * N) ≤ midLen d N r_h k₂ := by
      unfold midLen numLayers
      have h1 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
      have h2 : d * N ≤ k₂ * (d * N) := Nat.le_mul_of_pos_left _ hk2
      have h3 : k₂ * (2 * d * N) = 2 * (k₂ * (d * N)) := by ring
      omega
    exact rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk2
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hk2N))
      (le_trans hK2_ge (Nat.le_mul_of_pos_left _ (by norm_num))) _ u₂ v₂
  -- Swap `∑ b₁` inside `∑ b₂` and split on `mode`:
  rw [Finset.sum_comm]
  fin_cases mode
  · -- mode = 0:
    change (∑ b₂ : Fin K₂ → Bool, ∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
           modeBitPred t₁ t₂ ht₁ ht₂ (0 : Fin 3) b₁ b₂ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
      modeWeight β N (0 : Fin 3) * (3 : ℝ) ^ d * C_s ^ 3 *
        ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s)
    have hper : ∀ b₂ : Fin K₂ → Bool,
        (∑ b₁ : Fin K₁ → Bool,
          if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
             midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ 0 b₁ b₂ ∧
             rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
            singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
        ((3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s)) *
          (if midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ then singleMidMass β N b₂ else 0) := by
      intro b₂
      by_cases hv2 : midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂
      · simp only [hv2, ite_true]
        have hrew : (∑ b₁ : Fin K₁ → Bool,
            if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧ True ∧
               modeBitPred t₁ t₂ ht₁ ht₂ 0 b₁ b₂ ∧
               rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
            (∑ b₁ : Fin K₁ → Bool,
              if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                 rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
                singleMidMass β N b₁ else 0) * singleMidMass β N b₂ := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
          dsimp only [modeBitPred]; simp only [ite_true, true_and]
          split_ifs <;> ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (htr1_unforced _) (singleMidMass_nonneg hβpos hN b₂)
      · simp only [hv2, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero, le_rfl]
    refine (Finset.sum_le_sum (fun b₂ _ => hper b₂)).trans ?_
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htr2_unforced
      (show 0 ≤ (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) by positivity)
    refine hmul.trans_eq ?_; dsimp only [modeWeight]; rw [ite_eq_left rfl]; ring
  · -- mode = 1:
    change (∑ b₂ : Fin K₂ → Bool, ∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
           modeBitPred t₁ t₂ ht₁ ht₂ (1 : Fin 3) b₁ b₂ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
      modeWeight β N (1 : Fin 3) * (3 : ℝ) ^ d * C_s ^ 3 *
        ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s)
    have h1_ge : 1 ≤ t₁ := by
      have h2dr : 1 ≤ 2 * d * r_h := Nat.mul_pos (by omega) hr1
      omega
    have hper : ∀ b₂ : Fin K₂ → Bool,
        (∑ b₁ : Fin K₁ → Bool,
          if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
             midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ 1 b₁ b₂ ∧
             rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
            singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
        (pEdge β N * (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s)) *
          (if midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ then singleMidMass β N b₂ else 0) := by
      intro b₂
      by_cases hv2 : midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂
      · simp only [hv2, ite_true]
        have hrew : (∑ b₁ : Fin K₁ → Bool,
            if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧ True ∧
               modeBitPred t₁ t₂ ht₁ ht₂ 1 b₁ b₂ ∧
               rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
            (∑ b₁ : Fin K₁ → Bool,
              if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                 b₁ ⟨t₁ - 1, by omega⟩ = true ∧
                 rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
                singleMidMass β N b₁ else 0) * singleMidMass β N b₂ := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
          dsimp only [modeBitPred]
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          simp only [h10, ite_false, ite_true, true_and]
          by_cases h1 : midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ <;>
          by_cases hb : b₁ ⟨t₁ - 1, by omega⟩ = true <;>
          by_cases hr : rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 <;>
          simp [h1, hb, hr, h1_ge]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (htr1_forced h1_ge _) (singleMidMass_nonneg hβpos hN b₂)
      · simp only [hv2, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero, le_rfl]
    refine (Finset.sum_le_sum (fun b₂ _ => hper b₂)).trans ?_
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htr2_unforced
      (show 0 ≤ pEdge β N * (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) from
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le (by positivity))
          (by positivity)) (by positivity)) (by positivity))
    refine hmul.trans_eq ?_
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    dsimp only [modeWeight]; rw [ite_eq_right h10]; ring
  · -- mode = 2:
    change (∑ b₂ : Fin K₂ → Bool, ∑ b₁ : Fin K₁ → Bool,
        if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
           midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
           modeBitPred t₁ t₂ ht₁ ht₂ (2 : Fin 3) b₁ b₂ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
      modeWeight β N (2 : Fin 3) * (3 : ℝ) ^ d * C_s ^ 3 *
        ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) * h ^ (-s)
    by_cases h2_ge : 1 ≤ t₂
    · have hper : ∀ b₂ : Fin K₂ → Bool,
          (∑ b₁ : Fin K₁ → Bool,
            if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
               midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
               modeBitPred t₁ t₂ ht₁ ht₂ 2 b₁ b₂ ∧
               rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) ≤
          ((3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s)) *
            (if b₂ ⟨t₂ - 1, by omega⟩ = true ∧ midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ then
              singleMidMass β N b₂ else 0) := by
        intro b₂
        by_cases h2 : b₂ ⟨t₂ - 1, by omega⟩ = true ∧ midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂
        · rw [ite_eq_left h2]
          have hrew : (∑ b₁ : Fin K₁ → Bool,
              if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                 midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
                 modeBitPred t₁ t₂ ht₁ ht₂ 2 b₁ b₂ ∧
                 rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
                singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
              (∑ b₁ : Fin K₁ → Bool,
                if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                   rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
                  singleMidMass β N b₁ else 0) * singleMidMass β N b₂ := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
            dsimp only [modeBitPred]
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            simp only [h20, h21, ite_false, h2.1, h2.2, h2_ge, exists_const, true_and]
            split_ifs <;> ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (htr1_unforced _) (singleMidMass_nonneg hβpos hN b₂)
        · rw [ite_eq_right h2, mul_zero]
          have h0 : (∑ b₁ : Fin K₁ → Bool,
              if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                 midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
                 modeBitPred t₁ t₂ ht₁ ht₂ 2 b₁ b₂ ∧
                 rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
                singleMidMass β N b₁ * singleMidMass β N b₂ else 0) = 0 := by
            apply Finset.sum_eq_zero; intro b₁ _
            have hnot : ¬ (midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
                midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
                modeBitPred t₁ t₂ ht₁ ht₂ 2 b₁ b₂ ∧
                rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1) := by
              rintro ⟨_, hv2, hm2, _⟩; dsimp only [modeBitPred] at hm2
              have h20 : (2 : Fin 3) ≠ 0 := by decide
              have h21 : (2 : Fin 3) ≠ 1 := by decide
              simp only [h20, h21, ite_false] at hm2
              obtain ⟨_, hb2⟩ := hm2; exact h2 ⟨hb2, hv2⟩
            simp [hnot]
          rw [h0]
      refine (Finset.sum_le_sum (fun b₂ _ => hper b₂)).trans ?_
      rw [← Finset.mul_sum]
      have htr2 := sum_singleMidMass_forced_bit_end_le hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr
        h4rh hk2 hk2N (t₀ := t₂ - 1) (by omega) u₂ v₂
      have hmul := mul_le_mul_of_nonneg_left htr2
        (show 0 ≤ (3 : ℝ) ^ d * C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * h ^ (-s) by positivity)
      refine hmul.trans_eq ?_
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      dsimp only [modeWeight, C_s, s]; simp only [h20, ite_false]; ring
    · have h0 : (∑ b₂ : Fin K₂ → Bool, ∑ b₁ : Fin K₁ → Bool,
          if midWalk hL hd hN r_h u₁ b₁ K₁ le_rfl = v₁ ∧
             midWalk hL hd hN r_h u₂ b₂ K₂ le_rfl = v₂ ∧
             modeBitPred t₁ t₂ ht₁ ht₂ 2 b₁ b₂ ∧
             rhoT (midWalk hL hd hN r_h u₁ b₁ t₁ ht₁) (midWalk hL hd hN r_h u₂ b₂ t₂ ht₂) ≤ 1 then
            singleMidMass β N b₁ * singleMidMass β N b₂ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b₂ _; apply Finset.sum_eq_zero; intro b₁ _
        dsimp only [modeBitPred]
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [h20, h21, ite_false]
        have hnot : ¬ (∃ _ : 1 ≤ t₂, b₂ ⟨t₂ - 1, by omega⟩ = true) := fun ⟨h, _⟩ => h2_ge h
        simp [hnot]
      rw [h0]
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      dsimp only [modeWeight]; simp only [h20, ite_false]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pEdge_pos hβpos hN).le
        (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)

/-- Case 3L (`t₁ < S_h ∧ t₂ < S_h`): both suffixes have length `≥ k_i * d * N / 4`, and the
initial Band-L separation `uEnd ωL a₁ - uEnd ωL a₂` absorbs `h^(-s)` via parity-decomposed
even-translation invariance + `TwoParticleNash.two_particle_diff_prob_le`! -/
lemma pair_layer_case3L {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β C_2p : ℝ} (hβ16 : 16 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k₁ k₂ : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hk1 : 1 ≤ k₁) (hk1N : k₁ ≤ N_ent) (hk2 : 1 ≤ k₂) (hk2N : k₂ ≤ N_ent)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ midLen d N r_h k₁) (ht₂ : t₂ ≤ midLen d N r_h k₂)
    (ht1_lt : t₁ < 2 * d * r_h) (ht2_lt : t₂ < 2 * d * r_h)
    (mode : Fin 3) (a₁ a₂ y₁ y₂ : Tor d L)
    (h2p : ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωL => uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ = v) ≤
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
    have hnn := edgeProb_nonneg hβpos hN (fun ωL => uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ = 0)
    have hp : 0 < h ^ (-s) := Real.rpow_pos_of_pos (by dsimp only [h]; positivity) _
    nlinarith only [h0, hnn, hp]
  let K₁ := midLen d N r_h k₁
  let K₂ := midLen d N r_h k₂
  let R₁ := K₁ - t₁
  let R₂ := K₂ - t₂
  have hK1_eq : K₁ = t₁ + R₁ := by omega
  have hK2_eq : K₂ = t₂ + R₂ := by omega
  have hR_ge : ∀ (k t : ℕ), 1 ≤ k → t < 2 * d * r_h → k * (d * N) ≤ 4 * (midLen d N r_h k - t) := by
    intro k t hk ht
    unfold midLen numLayers
    have h4 : 4 * (2 * (2 * d * r_h) + 2 * d * r_h) ≤ 6 * (d * N) := by nlinarith only [h4rh]
    have h6 : 6 * (d * N) + k * (d * N) ≤ 7 * (k * (d * N)) := by
      have : d * N ≤ k * (d * N) := Nat.le_mul_of_pos_left _ hk; nlinarith only [this]
    have h7 : 4 * (k * (2 * d * N)) = 8 * (k * (d * N)) := by ring
    omega
  -- Split `b₁` at `t₁` and `b₂` at `t₂`, bounding both suffixes uniformly in `(ωL, ωR)`:
  have hsuf_bd : ∀ (k t : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N_ent) (ht : t ≤ midLen d N r_h k)
      (ht_lt : t < 2 * d * r_h) (w v : Tor d L),
      rwSegMat (L := L) hd β (cycLayer (midLayer hd hN r_h 0) t) (midLen d N r_h k - t) v w ≤
        C_s * ((k : ℝ) * β) ^ (-s) := by
    intro k t hk1' hkN' ht' ht_lt' w v
    exact rwSegMat_le_Cs_of_len8 hd3 hL hL4 hN hNent1 hβ16 h2βN hL_tail herr hk1'
      ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN')))
      (hR_ge k t hk1' ht_lt') _ w v
  -- Step 1: Bound the `(b₁, b₂)` sum for fixed `(ωL, ωR)` by `C_s^2 * (k₁*β)^(-s) * (k₂*β)^(-s)` times initial-segment sum:
  let Ppre : (Fin t₁ → Bool) → (Fin t₂ → Bool) → Prop := fun b₁p b₂p =>
    if mode = 0 then True
    else if mode = 1 then ∃ h1 : 1 ≤ t₁, b₁p ⟨t₁ - 1, by omega⟩ = true
    else ∃ h2 : 1 ≤ t₂, b₂p ⟨t₂ - 1, by omega⟩ = true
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
      (C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
        ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
          if Ppre b₁p b₂p ∧
             rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                  (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0 := by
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
    -- Helper relating `e1.symm (b₁p, b₁s)` to `bitSplitEquiv.symm`:
    have he_walk : ∀ {K t R : ℕ} (hK : K = t + R) (u : Tor d L)
        (bp : Fin t → Bool) (bs : Fin R → Bool),
        let e : (Fin K → Bool) ≃ (Fin t → Bool) × (Fin R → Bool) :=
          (Equiv.arrowCongr (finCongr hK) (Equiv.refl Bool)).trans (bitSplitEquiv t R)
        midWalk hL hd hN r_h u (e.symm (bp, bs)) t (by omega) =
          midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl ∧
        midWalk hL hd hN r_h u (e.symm (bp, bs)) K le_rfl =
          midWalkFrom hL hd (cycLayer (midLayer hd hN r_h 0) t)
            (midWalkFrom hL hd (midLayer hd hN r_h 0) u bp t le_rfl) bs R le_rfl ∧
        singleMidMass β N (e.symm (bp, bs)) = singleMidMass β N bp * singleMidMass β N bs ∧
        ∀ (i : ℕ) (hi : i < t), e.symm (bp, bs) ⟨i, by omega⟩ = bp ⟨i, hi⟩ := by
      intro K t R hK u bp bs e
      subst hK
      have he_eq : e.symm (bp, bs) = (bitSplitEquiv t R).symm (bp, bs) := by
        funext i; simp [e, Equiv.arrowCongr, finCongr]
      rw [he_eq, midWalk_eq_midWalkFrom hL hd hN (by omega), midWalk_eq_midWalkFrom hL hd hN (by omega),
          midWalkFrom_bitSplit_left hL hd (midLayer hd hN r_h 0) u bp bs t le_rfl,
          midWalkFrom_bitSplit_right hL hd hN (midLayer hd hN r_h 0) u bp bs R le_rfl, singleMidMass_bitSplitEquiv]
      exact ⟨rfl, rfl, rfl, fun i hi => by simp [bitSplitEquiv, hi]⟩
    -- Swap `∑ b₁s` inside `∑ b₂p` so `(b₁p, b₂p)` are outer and `(b₁s, b₂s)` are inner:
    have hswap : (∑ b₁p : Fin t₁ → Bool, ∑ b₁s : Fin R₁ → Bool, ∑ b₂p : Fin t₂ → Bool, ∑ b₂s : Fin R₂ → Bool,
        if midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) K₁ le_rfl = v₁ ∧
           midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) K₂ le_rfl = v₂ ∧
           modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ∧
           rhoT (midWalk hL hd hN r_h u₁ (e1.symm (b₁p, b₁s)) t₁ ht₁)
                (midWalk hL hd hN r_h u₂ (e2.symm (b₂p, b₂s)) t₂ ht₂) ≤ 1 then
          singleMidMass β N (e1.symm (b₁p, b₁s)) * singleMidMass β N (e2.symm (b₂p, b₂s)) else 0) =
        ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
          (if Ppre b₁p b₂p ∧
              rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl)
                   (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) ≤ 1 then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0) *
          (rwSegMat (L := L) hd β (cycLayer (midLayer hd hN r_h 0) t₁) R₁ v₁
              (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl) *
           rwSegMat (L := L) hd β (cycLayer (midLayer hd hN r_h 0) t₂) R₂ v₂
              (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl)) := by
      apply Finset.sum_congr rfl; intro b₁p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b₂p _
      rw [← sum_singleMidMass_midWalkFrom_eq_rwSegMat hL hd β _ _ v₁ R₁,
          ← sum_singleMidMass_midWalkFrom_eq_rwSegMat hL hd β _ _ v₂ R₂,
          Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₁s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₂s _
      obtain ⟨hw1, hend1, hm1, hb1⟩ := he_walk hK1_eq u₁ b₁p b₁s
      obtain ⟨hw2, hend2, hm2, hb2⟩ := he_walk hK2_eq u₂ b₂p b₂s
      rw [hw1, hend1, hm1, hw2, hend2, hm2]
      have hmode : modeBitPred t₁ t₂ ht₁ ht₂ mode (e1.symm (b₁p, b₁s)) (e2.symm (b₂p, b₂s)) ↔
          Ppre b₁p b₂p := by
        dsimp only [modeBitPred, Ppre]
        split_ifs
        · exact Iff.rfl
        · constructor
          · rintro ⟨h1, h⟩; exact ⟨h1, by rw [← hb1 (t₁ - 1) (by omega)]; exact h⟩
          · rintro ⟨h1, h⟩; exact ⟨h1, by rw [hb1 (t₁ - 1) (by omega)]; exact h⟩
        · constructor
          · rintro ⟨h2, h⟩; exact ⟨h2, by rw [← hb2 (t₂ - 1) (by omega)]; exact h⟩
          · rintro ⟨h2, h⟩; exact ⟨h2, by rw [hb2 (t₂ - 1) (by omega)]; exact h⟩
      by_cases h1 : midWalkFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₁)
          (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl) b₁s R₁ le_rfl = v₁ <;>
      by_cases h2 : midWalkFrom hL hd (cycLayer (midLayer hd hN r_h 0) t₂)
          (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) b₂s R₂ le_rfl = v₂ <;>
      by_cases hP : Ppre b₁p b₂p <;>
      by_cases hr : rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl)
          (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) ≤ 1 <;>
      simp [h1, h2, hmode, hP, hr]; ring
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_le_sum; intro b₁p _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b₂p _
    have hprod_le : rwSegMat (L := L) hd β (cycLayer (midLayer hd hN r_h 0) t₁) R₁ v₁
          (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl) *
        rwSegMat (L := L) hd β (cycLayer (midLayer hd hN r_h 0) t₂) R₂ v₂
          (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) ≤
        C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s) := by
      have hb1 := hsuf_bd k₁ t₁ hk1 hk1N ht₁ ht1_lt (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl) v₁
      have hb2 := hsuf_bd k₂ t₂ hk2 hk2N ht₂ ht2_lt (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) v₂
      exact (mul_le_mul hb1 hb2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v₂ _) (by positivity)).trans_eq (by ring)
    have hpre_nn : 0 ≤ if Ppre b₁p b₂p ∧
        rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl)
             (midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl) ≤ 1 then
      singleMidMass β N b₁p * singleMidMass β N b₂p else 0 := by
      split_ifs
      · exact mul_nonneg (singleMidMass_nonneg hβpos hN _) (singleMidMass_nonneg hβpos hN _)
      · exact le_rfl
    exact (mul_le_mul_of_nonneg_left hprod_le hpre_nn).trans_eq (mul_comm _ _)
  -- Step 2: Average over `(ωL, ωR)`, collapse `ωR`, then parity-decompose `(uEnd ωL a₁, uEnd ωL a₂)`:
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
      (C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
        ∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
          ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
            if Ppre b₁p b₂p ∧
               rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                    (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
              singleMidMass β N b₁p * singleMidMass β N b₂p else 0 := by
    refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
      mul_le_mul_of_nonneg_left (hfixed_ω ωL ωR)
        (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))).trans_eq ?_
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ωL _
    have hrew : ∀ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ((C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) *
            ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
              if Ppre b₁p b₂p ∧
                 rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                      (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0) =
        edgeMass β ωR *
          ((C_s ^ 2 * ((k₁ : ℝ) * β) ^ (-s) * ((k₂ : ℝ) * β) ^ (-s)) * (edgeMass β ωL *
            ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
              if Ppre b₁p b₂p ∧
                 rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                      (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0)) := fun ωR => by ring
    simp_rw [hrew, ← Finset.sum_mul, sum_edgeMass_eq_one (L := L), one_mul]
  -- Step 3: Parity-decompose `(uEnd ωL a₁, uEnd ωL a₂)` and apply `h2p`:
  let ball0 : Finset (Tor d L) := Finset.univ.filter (fun δ : Tor d L => rhoT δ 0 ≤ 1)
  have havg_L : (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
        ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
          if Ppre b₁p b₂p ∧
             rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                  (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0) ≤
      modeWeight β N mode * (12 : ℝ) ^ d * C_2p * h ^ (-s) := by
    have hpt : ∀ (ωL : EdgeCfg d L N hd) (b₁p : Fin t₁ → Bool) (b₂p : Fin t₂ → Bool),
        (if Ppre b₁p b₂p ∧
            rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                 (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
          singleMidMass β N b₁p * singleMidMass β N b₂p else 0) ≤
        ∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
          if Ppre b₁p b₂p ∧
             uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ =
               (parRep p₁ - parRep p₂) + δ -
                 (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
                  midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl) then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0 := by
      intro ωL b₁p b₂p
      have hnn := mul_nonneg (singleMidMass_nonneg hβpos hN b₁p) (singleMidMass_nonneg hβpos hN b₂p)
      by_cases hc : Ppre b₁p b₂p ∧
          rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
               (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1
      · rw [ite_eq_left hc]
        let u₁ := uEnd hL hd hN r_h ωL a₁
        let u₂ := uEnd hL hd hN r_h ωL a₂
        let p₁ := parT u₁
        let p₂ := parT u₂
        let e₁ := u₁ - parRep p₁
        let e₂ := u₂ - parRep p₂
        have he1 : isEvenTor e₁ := sub_parRep_isEvenTor hL (by omega) u₁
        have he2 : isEvenTor e₂ := sub_parRep_isEvenTor hL (by omega) u₂
        have hu1 : u₁ = parRep p₁ + e₁ := by simp [e₁]
        have hu2 : u₂ = parRep p₂ + e₂ := by simp [e₂]
        let w₁ := midWalkFrom hL hd (midLayer hd hN r_h 0) u₁ b₁p t₁ le_rfl
        let w₂ := midWalkFrom hL hd (midLayer hd hN r_h 0) u₂ b₂p t₂ le_rfl
        let δ₀ := w₁ - w₂
        have hδ₀ : δ₀ ∈ ball0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← rhoT_sub_zero w₁ w₂]; exact hc.2⟩
        have hw1_eq : w₁ = midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl + e₁ := by
          dsimp only [w₁]; conv_lhs => rw [hu1]
          exact midWalkFrom_add_even hL hd _ _ _ he1 b₁p t₁ le_rfl
        have hw2_eq : w₂ = midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl + e₂ := by
          dsimp only [w₂]; conv_lhs => rw [hu2]
          exact midWalkFrom_add_even hL hd _ _ _ he2 b₂p t₂ le_rfl
        have hdiff_eq : u₁ - u₂ = (parRep p₁ - parRep p₂) + δ₀ -
            (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
             midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl) := by
          have : δ₀ = (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
              midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl) + (e₁ - e₂) := by
            dsimp only [δ₀]; rw [hw1_eq, hw2_eq]; abel
          have he12 : e₁ - e₂ = (u₁ - u₂) - (parRep p₁ - parRep p₂) := by dsimp only [e₁, e₂]; abel
          rw [this, he12]; abel
        have h3 := Finset.single_le_sum (f := fun δ : Tor d L =>
          if Ppre b₁p b₂p ∧ u₁ - u₂ = (parRep p₁ - parRep p₂) + δ -
              (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
               midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl) then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0)
          (fun _ _ => by split_ifs; exact hnn; exact le_rfl) hδ₀
        rw [ite_eq_left ⟨hc.1, hdiff_eq⟩] at h3
        have h2 := Finset.single_le_sum (f := fun p₂' : Fin d → Bool => ∑ δ ∈ ball0,
          if Ppre b₁p b₂p ∧ u₁ - u₂ = (parRep p₁ - parRep p₂') + δ -
              (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
               midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂') b₂p t₂ le_rfl) then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl))
          (Finset.mem_univ p₂)
        have h1 := Finset.single_le_sum (f := fun p₁' : Fin d → Bool => ∑ p₂' : Fin d → Bool, ∑ δ ∈ ball0,
          if Ppre b₁p b₂p ∧ u₁ - u₂ = (parRep p₁' - parRep p₂') + δ -
              (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁') b₁p t₁ le_rfl -
               midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂') b₂p t₂ le_rfl) then
            singleMidMass β N b₁p * singleMidMass β N b₂p else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)))
          (Finset.mem_univ p₁)
        exact h3.trans (h2.trans h1)
      · rw [ite_eq_right hc]
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          split_ifs; exact hnn; exact le_rfl)))
    have hswap1 : (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
          ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
            if Ppre b₁p b₂p ∧
               rhoT (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₁) b₁p t₁ le_rfl)
                    (midWalkFrom hL hd (midLayer hd hN r_h 0) (uEnd hL hd hN r_h ωL a₂) b₂p t₂ le_rfl) ≤ 1 then
              singleMidMass β N b₁p * singleMidMass β N b₂p else 0) ≤
        ∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
          (if Ppre b₁p b₂p then singleMidMass β N b₁p * singleMidMass β N b₂p else 0) *
          ∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
            edgeProb (L := L) (N := N) (hd := hd) β (fun ωL =>
              uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ =
                (parRep p₁ - parRep p₂) + δ -
                  (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
                   midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl)) := by
      refine (Finset.sum_le_sum (fun ωL _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun b₁p _ => Finset.sum_le_sum (fun b₂p _ => hpt ωL b₁p b₂p)))
        (edgeMass_nonneg hβpos hN ωL))).trans_eq ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₁p _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₂p _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₂ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro δ _
      unfold edgeProb; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωL _
      by_cases hP : Ppre b₁p b₂p <;>
      by_cases heq : uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ =
        (parRep p₁ - parRep p₂) + δ -
          (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
           midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl) <;>
      simp [hP, heq]; ring
    refine hswap1.trans ?_
    have hinner_bd : ∀ (b₁p : Fin t₁ → Bool) (b₂p : Fin t₂ → Bool),
        (∑ p₁ : Fin d → Bool, ∑ p₂ : Fin d → Bool, ∑ δ ∈ ball0,
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωL =>
            uEnd hL hd hN r_h ωL a₁ - uEnd hL hd hN r_h ωL a₂ =
              (parRep p₁ - parRep p₂) + δ -
                (midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₁) b₁p t₁ le_rfl -
                 midWalkFrom hL hd (midLayer hd hN r_h 0) (parRep p₂) b₂p t₂ le_rfl))) ≤
        (12 : ℝ) ^ d * C_2p * h ^ (-s) := by
      intro b₁p b₂p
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
    have hpre_sum_le : (∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
        if Ppre b₁p b₂p then singleMidMass β N b₁p * singleMidMass β N b₂p else 0) ≤
        modeWeight β N mode := by
      fin_cases mode
      · dsimp only [Ppre, modeWeight]
        have h00 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        simp only [h00, ite_true]
        simp_rw [← Finset.mul_sum, sum_singleMidMass_eq_one, mul_one]
        rw [sum_singleMidMass_eq_one]
      · dsimp only [Ppre, modeWeight]
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h11 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        simp only [h11, h10, ite_false, ite_true]
        by_cases h1 : 1 ≤ t₁
        · have hrew : ∀ b₁p : Fin t₁ → Bool, (∑ b₂p : Fin t₂ → Bool,
              if (∃ _ : 1 ≤ t₁, b₁p ⟨t₁ - 1, by omega⟩ = true) then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0) =
              if b₁p ⟨t₁ - 1, by omega⟩ = true then singleMidMass β N b₁p else 0 := by
            intro b₁p
            by_cases hb : b₁p ⟨t₁ - 1, by omega⟩ = true
            · simp only [h1, hb, exists_const, ite_true, ← Finset.mul_sum, sum_singleMidMass_eq_one, mul_one]
            · simp [h1, hb]
          simp_rw [hrew, sum_singleMidMass_bit_true]; exact le_rfl
        · have h0 : (∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
              if (∃ _ : 1 ≤ t₁, b₁p ⟨t₁ - 1, by omega⟩ = true) then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0) = 0 := by
            apply Finset.sum_eq_zero; intro b₁p _; apply Finset.sum_eq_zero; intro b₂p _
            have hnot : ¬ (∃ _ : 1 ≤ t₁, b₁p ⟨t₁ - 1, by omega⟩ = true) := fun ⟨h, _⟩ => h1 h
            simp [hnot]
          rw [h0]; exact (pEdge_pos hβpos hN).le
      · dsimp only [Ppre, modeWeight]
        have h20 : (⟨2, by decide⟩ : Fin 3) ≠ 0 := by decide
        have h21 : (⟨2, by decide⟩ : Fin 3) ≠ 1 := by decide
        simp only [h20, h21, ite_false]
        by_cases h2 : 1 ≤ t₂
        · rw [Finset.sum_comm]
          have hrew : ∀ b₂p : Fin t₂ → Bool, (∑ b₁p : Fin t₁ → Bool,
              if (∃ _ : 1 ≤ t₂, b₂p ⟨t₂ - 1, by omega⟩ = true) then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0) =
              if b₂p ⟨t₂ - 1, by omega⟩ = true then singleMidMass β N b₂p else 0 := by
            intro b₂p
            by_cases hb : b₂p ⟨t₂ - 1, by omega⟩ = true
            · simp only [h2, hb, exists_const, ite_true, ← Finset.sum_mul, sum_singleMidMass_eq_one, one_mul]
            · simp [h2, hb]
          simp_rw [hrew, sum_singleMidMass_bit_true]; exact le_rfl
        · have h0 : (∑ b₁p : Fin t₁ → Bool, ∑ b₂p : Fin t₂ → Bool,
              if (∃ _ : 1 ≤ t₂, b₂p ⟨t₂ - 1, by omega⟩ = true) then
                singleMidMass β N b₁p * singleMidMass β N b₂p else 0) = 0 := by
            apply Finset.sum_eq_zero; intro b₁p _; apply Finset.sum_eq_zero; intro b₂p _
            have hnot : ¬ (∃ _ : 1 ≤ t₂, b₂p ⟨t₂ - 1, by omega⟩ = true) := fun ⟨h, _⟩ => h2 h
            simp [hnot]
          rw [h0]; exact (pEdge_pos hβpos hN).le
    refine (Finset.sum_le_sum (fun b₁p _ => Finset.sum_le_sum (fun b₂p _ =>
      mul_le_mul_of_nonneg_left (hinner_bd b₁p b₂p)
        (show 0 ≤ (if Ppre b₁p b₂p then singleMidMass β N b₁p * singleMidMass β N b₂p else 0) by
          split_ifs
          · exact mul_nonneg (singleMidMass_nonneg hβpos hN _) (singleMidMass_nonneg hβpos hN _)
          · exact le_rfl)))).trans ?_
    simp_rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hpre_sum_le (mul_nonneg (mul_nonneg (by positivity) hC2p_nn) (by positivity))).trans_eq
      (by ring)
  refine havg1.trans ((mul_le_mul_of_nonneg_left havg_L (by positivity)).trans_eq (by ring))

end
end TothPRG
