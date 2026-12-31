import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefWalkBounds

/-!
# Reference Single-Track Bad-Contact Bounds (`BadEarly`, `BadHitQL`, `BadHitQR`, `BadSelf`)

For a fixed lap tuple `j ∈ lapTuples A₀ N_ent`, bounds the reference probability under
`(ωL, ωR, B)` of `MatchEnd ∧ P` for the 4 single-track failure modes of `GoodSysAt`:
1. `BadEarly`: some middle track hits `T₀` at an intermediate seam `1 ≤ m < j a`.
2. `BadHitQL`: some middle track touches a switch in `Q_L_all A₀ ωL`.
3. `BadHitQR`: some middle track touches a switch in `Q_R_all A₀ φ₀ ωR`.
4. `BadSelf`: some middle track revisits one of its own switches (`t₁ < t₂`).

Also exports the reusable single-track and two-track `MidBits` factorization lemmas
(`refBadMass_single_track_le`, `refBadMass_two_track_le`) used in `RefBadContact.lean`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Uniform `rwSegMat` Wrappers, `MidBits` Peeling, and Switch Proximity -/

/-- Pointwise `if` congruence for differing `Decidable` instances (avoids unfolding outer `Finset.univ` sums). -/
lemma ite_dec_irrel {α : Type*} {p : Prop} {d₁ d₂ : Decidable p} {a b : α} :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Pointwise `if` congruence from `p ↔ q` with implicit `Decidable` instances (zero typeclass re-synthesis). -/
lemma ite_congr_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b : α}
    (h : p ↔ q) : @ite α p dp a b = @ite α q dq a b := by
  have heq : p = q := propext h
  subst heq
  exact ite_dec_irrel

/-- Wrapper around `rwSegMat_entry_le_of_len` when `2 ≤ t ≤ K * β / (2 * d * N)`. -/
lemma rwSegMat_entry_le_of_time_ge {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ1 : 1 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    (s₀ : Fin (numLayers d N)) {K : ℕ} (hK_le : K ≤ N_ent * numLayers d N)
    {t : ℝ} (ht2 : 2 ≤ t) (ht_le : t ≤ (K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)))
    (u v : Tor d L) :
    rwSegMat (L := L) (by omega) β s₀ K v u ≤ (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * t ^ (-((d : ℝ) / 2)) := by
  have hbase := rwSegMat_entry_le_of_len hd3 hL hL4 hN hNent1 hβ1 h2βN hL_tail herr s₀ hK_le
    (ht2.trans ht_le) u v
  have hpow : ((K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ))) ^ (-((d : ℝ) / 2)) ≤ t ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ht_le (by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Uniform upper bound for a full middle track of `k` laps (`1 ≤ k ≤ N_ent`). -/
lemma rwSegMat_midLen_le {d L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h k : ℕ} (h4rh : 4 * r_h ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N_ent)
    (s₀ : Fin (numLayers d N)) (u v : Tor d L) :
    rwSegMat (L := L) (by omega) β s₀ (midLen d N r_h k) v u ≤
      (2 : ℝ) ^ ((d : ℝ) + 1) * ((k : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  have hK_le : midLen d N r_h k ≤ N_ent * numLayers d N := by
    unfold midLen; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hkN)
  have hK_ge : k * (d * N) ≤ midLen d N r_h k := by
    unfold midLen numLayers
    have h0 : 2 * (2 * d * r_h) = 4 * d * r_h := by ring
    have h1 : 4 * d * r_h ≤ d * N := by nlinarith
    have h2 : d * N ≤ k * (d * N) := Nat.le_mul_of_pos_left _ hk1
    have h3 : k * (2 * d * N) = 2 * (k * (d * N)) := by ring
    omega
  have ht_ge : ((k : ℝ) * β) / 2 ≤ (midLen d N r_h k : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
    have hKR : ((k * (d * N) : ℕ) : ℝ) ≤ (midLen d N r_h k : ℝ) := by exact_mod_cast hK_ge
    have hmul := mul_le_mul_of_nonneg_right hKR (show 0 ≤ β / ((2 * d * N : ℕ) : ℝ) by positivity)
    refine le_trans ?_ hmul
    have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
    push_cast; field_simp [hdn.ne']; linarith
  have ht2 : (2 : ℝ) ≤ ((k : ℝ) * β) / 2 := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hbase := rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
    s₀ hK_le ht2 ht_ge u v
  refine hbase.trans_eq ?_
  have hβpos : 0 < β := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h2p : (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (2 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) + 1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, ← h2p]; ring

/-- Factor out a single track `a : ↥A₀` from `MidBits`, uniformly bounding all other tracks `c ≠ a`. -/
lemma refBadMass_single_track_le {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) (a : ↥A₀)
    (Q : EdgeCfg d L N hd → EdgeCfg d L N hd →
      (Fin (midLen d N r_h (j a)) → Bool) → Prop) :
    let s : ℝ := (d : ℝ) / 2
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ Q ωL ωR (B a) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b
                (midLen d N r_h (j a)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
              singleMidMass β N b else 0 := by
  intro s C_tr
  have hβpos : 0 < β := by linarith
  have hC_ge1 : 1 ≤ C_tr := by
    dsimp only [C_tr]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro ωL _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro ωR _
  -- Factor the `B` sum across coordinates via `Fintype.prod_sum`:
  let fB : (c : ↥A₀) → (Fin (midLen d N r_h (j c)) → Bool) → ℝ := fun c b =>
    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1) b (midLen d N r_h (j c)) le_rfl =
        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1) ∧
        (∀ hca : c = a, Q ωL ωR (hca ▸ b)) then
      singleMidMass β N b else 0
  have hinner_eq : (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ Q ωL ωR (B a) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
      edgeMass β ωL * edgeMass β ωR *
        ∏ c : ↥A₀, ∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b := by
    have hprod_sum : (∏ c : ↥A₀, ∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b) =
        ∑ B : MidBits d L N r_h A₀ j, ∏ c : ↥A₀, fB c (B c) :=
      Fintype.prod_sum fB
    rw [hprod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro B _
    by_cases hcond : MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ Q ωL ωR (B a)
    · rw [ite_eq_left hcond]
      congr 1; unfold midBitMass
      apply Finset.prod_congr rfl; intro c _
      dsimp only [fB]
      have hc_ok : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1) (B c) (midLen d N r_h (j c)) le_rfl =
          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1) ∧ ∀ hca : c = a, Q ωL ωR (hca ▸ B c) :=
        ⟨hcond.1 c, fun hca => by subst hca; exact hcond.2⟩
      simp [hc_ok]
    · rw [ite_eq_right hcond]
      have hex : ∃ c : ↥A₀, fB c (B c) = 0 := by
        by_contra hall; push Not at hall
        apply hcond; refine ⟨fun c => ?_, ?_⟩
        · have hne := hall c; dsimp only [fB] at hne
          by_contra hm; exact hne (by simp [hm])
        · have hne := hall a; dsimp only [fB] at hne
          by_contra hQ; apply hne; rw [ite_eq_right]
          intro h; exact hQ (h.2 rfl)
      obtain ⟨c₀, hc₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ c₀) hc₀, mul_zero]
  rw [hinner_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have ha_eq : (∑ b : Fin (midLen d N r_h (j a)) → Bool, fB a b) =
      ∑ b : Fin (midLen d N r_h (j a)) → Bool,
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
          singleMidMass β N b else 0 := by
    apply Finset.sum_congr rfl; intro b _
    dsimp only [fB]
    by_cases h1 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
        vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) <;>
    by_cases h2 : Q ωL ωR b <;> simp [h1, h2]
  have hother_le : (∏ c ∈ Finset.univ.erase a, ∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b) ≤
      C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) := by
    have hterm_le : ∀ c ∈ Finset.univ.erase a,
        (∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b) ≤ C_tr * ((j c : ℝ) * β) ^ (-s) := by
      intro c hc
      have hne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hsum_eq : (∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b) =
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j c))
            (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1)) (uEnd hL hd hN r_h ωL c.1) := by
        rw [← sum_singleMidMass_eq_rwSegMat hL hd hN β (by omega)]
        apply Finset.sum_congr rfl; intro b _
        dsimp only [fB]
        have hvac : ∀ hca : c = a, Q ωL ωR (hca ▸ b) := fun hca => absurd hca hne
        simp [hvac]
      rw [hsum_eq]
      have hjc := (mem_lapTuples.mp hj).1 c
      exact rwSegMat_midLen_le hd3 hL hL4 hN hNent1 hβ4 h2βN hL_tail herr h4rh hjc.1 hjc.2 _ _ _
    have hprod_le : (∏ c ∈ Finset.univ.erase a, ∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b) ≤
        ∏ c ∈ Finset.univ.erase a, (C_tr * ((j c : ℝ) * β) ^ (-s)) :=
      Finset.prod_le_prod₀ (fun c _ => Finset.sum_nonneg (fun b _ => by
        dsimp only [fB]; split_ifs
        · exact singleMidMass_nonneg hβpos hN b
        · exact le_rfl)) hterm_le
    refine hprod_le.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard_le : (Finset.univ.erase a).card ≤ m :=
      (Finset.card_erase_le).trans (by simpa using hAm)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 hcard_le)
      (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
  rw [ha_eq]
  have ha_nn : 0 ≤ ∑ b : Fin (midLen d N r_h (j a)) → Bool,
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
        singleMidMass β N b else 0 :=
    Finset.sum_nonneg (fun b _ => by split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl)
  have he_nn : 0 ≤ edgeMass β ωL * edgeMass β ωR :=
    mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _)
  calc edgeMass β ωL * edgeMass β ωR *
        ((∑ b : Fin (midLen d N r_h (j a)) → Bool,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
            singleMidMass β N b else 0) *
          ∏ c ∈ Finset.univ.erase a, ∑ b : Fin (midLen d N r_h (j c)) → Bool, fB c b)
      ≤ edgeMass β ωL * edgeMass β ωR *
        ((∑ b : Fin (midLen d N r_h (j a)) → Bool,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
              vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
            singleMidMass β N b else 0) *
          (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hother_le ha_nn) he_nn
    _ = (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
        (edgeMass β ωL * edgeMass β ωR *
          ∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧ Q ωL ωR b then
              singleMidMass β N b else 0) := by ring

/-- Factor out two distinct tracks `a₁ ≠ a₂ : ↥A₀` from `MidBits`, uniformly bounding all other tracks. -/
lemma refBadMass_two_track_le {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) {a₁ a₂ : ↥A₀} (hne : a₁ ≠ a₂)
    (Q : EdgeCfg d L N hd → EdgeCfg d L N hd →
      (Fin (midLen d N r_h (j a₁)) → Bool) → (Fin (midLen d N r_h (j a₂)) → Bool) → Prop) :
    let s : ℝ := (d : ℝ) / 2
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧ Q ωL ωR (B a₁) (B a₂) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    (C_tr ^ m * ∏ c ∈ (Finset.univ.erase a₁).erase a₂, ((j c : ℝ) * β) ^ (-s)) *
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁
                (midLen d N r_h (j a₁)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂
                (midLen d N r_h (j a₂)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧ Q ωL ωR b₁ b₂ then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0 := by
  intro s C_tr
  have hβpos : 0 < β := by linarith
  have hC_ge1 : 1 ≤ C_tr := Real.one_le_rpow (by norm_num) (by positivity)
  let Rest : Finset ↥A₀ := (Finset.univ.erase a₁).erase a₂
  let eSplit : MidBits d L N r_h A₀ j ≃
      ((Fin (midLen d N r_h (j a₁)) → Bool) × (Fin (midLen d N r_h (j a₂)) → Bool)) ×
      ((c : ↥Rest) → Fin (midLen d N r_h (j c.1)) → Bool) :=
    { toFun := fun B => ((B a₁, B a₂), fun c => B c.1)
      invFun := fun p c =>
        if h1 : c = a₁ then h1 ▸ p.1.1
        else if h2 : c = a₂ then h2 ▸ p.1.2
        else p.2 ⟨c, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c⟩⟩⟩
      left_inv := fun B => by
        funext c; by_cases h1 : c = a₁
        · subst h1; simp
        · by_cases h2 : c = a₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun p => by
        rcases p with ⟨⟨b₁, b₂⟩, Br⟩
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [hne.symm]
        · funext c
          have hc2 : c.1 ≠ a₂ := (Finset.mem_erase.mp c.2).1
          have hc1 : c.1 ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp c.2).2).1
          simp [hc1, hc2] }
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro ωL _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro ωR _
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Evaluate the inner sum over `Br` for fixed `(b₁, b₂)`:
  have hinner : ∀ (b₁ : Fin (midLen d N r_h (j a₁)) → Bool)
      (b₂ : Fin (midLen d N r_h (j a₂)) → Bool),
      (∑ Br : (c : ↥Rest) → Fin (midLen d N r_h (j c.1)) → Bool,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR (eSplit.symm ((b₁, b₂), Br)) ∧
            Q ωL ωR (eSplit.symm ((b₁, b₂), Br) a₁) (eSplit.symm ((b₁, b₂), Br) a₂) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j (eSplit.symm ((b₁, b₂), Br))
        else 0) =
      (edgeMass β ωL * edgeMass β ωR *
        (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧ Q ωL ωR b₁ b₂ then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0)) *
      ∏ c ∈ Rest, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j c))
        (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1)) (uEnd hL hd hN r_h ωL c.1) := by
    intro b₁ b₂
    have ha1_ev : ∀ Br, eSplit.symm ((b₁, b₂), Br) a₁ = b₁ := fun _ => by simp [eSplit]
    have ha2_ev : ∀ Br, eSplit.symm ((b₁, b₂), Br) a₂ = b₂ := fun Br => by simp [eSplit, hne.symm]
    have hrest_ev : ∀ (Br) (c : ↥Rest), eSplit.symm ((b₁, b₂), Br) c.1 = Br c := fun Br c => by
      have hc2 : c.1 ≠ a₂ := (Finset.mem_erase.mp c.2).1
      have hc1 : c.1 ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp c.2).2).1
      simp [eSplit, hc1, hc2]
    have hmass_eq : ∀ Br, midBitMass β r_h A₀ j (eSplit.symm ((b₁, b₂), Br)) =
        (singleMidMass β N b₁ * singleMidMass β N b₂) * ∏ c : ↥Rest, singleMidMass β N (Br c) := by
      intro Br; unfold midBitMass
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₁),
          ← Finset.mul_prod_erase (Finset.univ.erase a₁) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩)]
      rw [ha1_ev Br, ha2_ev Br, ← mul_assoc]
      congr 1
      rw [← Finset.prod_coe_sort Rest]
      exact Finset.prod_congr rfl (fun c _ => by rw [hrest_ev Br c])
    have hrest_sum : (∑ Br : (c : ↥Rest) → Fin (midLen d N r_h (j c.1)) → Bool,
          if ∀ c : ↥Rest, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) (Br c)
              (midLen d N r_h (j c.1)) le_rfl = vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1) then
            ∏ c : ↥Rest, singleMidMass β N (Br c) else 0) =
        ∏ c ∈ Rest, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j c))
          (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1)) (uEnd hL hd hN r_h ωL c.1) := by
      rw [← Finset.prod_coe_sort Rest]
      let gR : (c : ↥Rest) → (Fin (midLen d N r_h (j c.1)) → Bool) → ℝ := fun c b =>
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) b (midLen d N r_h (j c.1)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1) then
          singleMidMass β N b else 0
      have hrew : ∀ Br : (c : ↥Rest) → Fin (midLen d N r_h (j c.1)) → Bool,
          (if ∀ c : ↥Rest, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) (Br c)
              (midLen d N r_h (j c.1)) le_rfl = vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1) then
            ∏ c : ↥Rest, singleMidMass β N (Br c) else 0) =
          ∏ c : ↥Rest, gR c (Br c) := by
        intro Br; by_cases h : ∀ c : ↥Rest, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) (Br c)
            (midLen d N r_h (j c.1)) le_rfl = vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1)
        · rw [ite_eq_left h]; exact Finset.prod_congr rfl (fun c _ => by dsimp only [gR]; rw [ite_eq_left (h c)])
        · rw [ite_eq_right h]; push Not at h; obtain ⟨c₀, hc₀⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ c₀) (by dsimp only [gR]; rw [ite_eq_right hc₀])).symm
      simp_rw [hrew]
      rw [← Fintype.prod_sum gR]
      apply Finset.prod_congr rfl; intro c _
      exact sum_singleMidMass_eq_rwSegMat hL hd hN β (by omega) _ _ _
    rw [← hrest_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Br _
    have hm_iff : (MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR (eSplit.symm ((b₁, b₂), Br)) ∧
        Q ωL ωR (eSplit.symm ((b₁, b₂), Br) a₁) (eSplit.symm ((b₁, b₂), Br) a₂)) ↔
        ((midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧ Q ωL ωR b₁ b₂) ∧
         (∀ c : ↥Rest, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) (Br c)
            (midLen d N r_h (j c.1)) le_rfl = vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1))) := by
      rw [ha1_ev Br, ha2_ev Br]
      constructor
      · rintro ⟨hm, hQ⟩
        refine ⟨⟨?_, ?_, hQ⟩, fun c => ?_⟩
        · have := hm a₁; rwa [ha1_ev Br] at this
        · have := hm a₂; rwa [ha2_ev Br] at this
        · have := hm c.1; rwa [hrest_ev Br c] at this
      · rintro ⟨⟨hm1, hm2, hQ⟩, hmr⟩
        refine ⟨fun c => ?_, hQ⟩
        by_cases hc1 : c = a₁
        · subst hc1; rwa [ha1_ev Br]
        · by_cases hc2 : c = a₂
          · subst hc2; rwa [ha2_ev Br]
          · have hcR : c ∈ Rest := Finset.mem_erase.mpr ⟨hc2, Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ c⟩⟩
            have := hmr ⟨c, hcR⟩
            rwa [hrest_ev Br ⟨c, hcR⟩]
    rw [if_congr hm_iff rfl rfl, hmass_eq Br]
    by_cases hA : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
          vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧ Q ωL ωR b₁ b₂ <;>
    by_cases hR : ∀ c : ↥Rest, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL c.1.1) (Br c)
          (midLen d N r_h (j c.1)) le_rfl = vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1.1)
    · rw [ite_eq_left ⟨hA, hR⟩, ite_eq_left hA, ite_eq_left hR]; ring
    · rw [ite_eq_right (fun h => hR h.2), ite_eq_left hA, ite_eq_right hR, mul_zero]
    · rw [ite_eq_right (fun h => hA h.1), ite_eq_right hA, mul_zero, zero_mul]
    · rw [ite_eq_right (fun h => hA h.1), ite_eq_right hA, mul_zero, zero_mul]
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  have hrest_le : (∏ c ∈ Rest, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j c))
        (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1)) (uEnd hL hd hN r_h ωL c.1)) ≤
      C_tr ^ m * ∏ c ∈ Rest, ((j c : ℝ) * β) ^ (-s) := by
    have hprod_le : (∏ c ∈ Rest, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j c))
          (vEnd hL hd hN r_h hr1 hrN ωR (φ₀ c.1)) (uEnd hL hd hN r_h ωL c.1)) ≤
        ∏ c ∈ Rest, (C_tr * ((j c : ℝ) * β) ^ (-s)) :=
      Finset.prod_le_prod₀ (fun c _ => (rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 _ _) (fun c _ => by
        have hjc := (mem_lapTuples.mp hj).1 c
        exact rwSegMat_midLen_le hd3 hL hL4 hN hNent1 hβ4 h2βN hL_tail herr h4rh hjc.1 hjc.2 _ _ _)
    refine hprod_le.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard_le : Rest.card ≤ m :=
      Finset.card_erase_le.trans (Finset.card_erase_le.trans (by simpa using hAm))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 hcard_le)
      (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
  have hpair_nn : 0 ≤ edgeMass β ωL * edgeMass β ωR *
      ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₁.1) ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
            vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a₂.1) ∧ Q ωL ωR b₁ b₂ then
          singleMidMass β N b₁ * singleMidMass β N b₂ else 0 :=
    mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (singleMidMass_nonneg hβpos hN _) (singleMidMass_nonneg hβpos hN _)
        · exact le_rfl)))
  exact (mul_le_mul_of_nonneg_left hrest_le hpair_nn).trans_eq (mul_comm _ _)

/-- Equal edge switches force equal layers and torus distance `≤ 1`. -/
lemma edgeSwOf_eq_imp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {s₁ s₂ : Fin (numLayers d N)} {u v : Tor d L}
    (h : edgeSwOf hL hd s₁ u = edgeSwOf hL hd s₂ v) :
    s₁ = s₂ ∧ rhoT u v ≤ 1 := by
  have hs : s₁ = s₂ := by
    have := congrArg (fun e : EdgeSw d L N hd => e.1.1) h
    simpa [edgeSwOf_layer] using this
  subst hs
  refine ⟨rfl, ?_⟩
  have hv : (edgeSwOf hL hd s₁ u).1.2 = (edgeSwOf hL hd s₁ v).1.2 :=
    congrArg (fun e : EdgeSw d L N hd => e.1.2) h
  unfold edgeSwOf at hv
  split_ifs at hv with hu hvv
  · dsimp only at hv; rw [hv, rhoT_self]; norm_num
  · dsimp only at hv
    have hm : prevT v (mdir (layerM hd s₁)) = mate (layerM hd s₁) v := by
      unfold mate; simp [hvv]
    rw [hv, hm]; exact rhoT_mate_le_one (layerM hd s₁) v
  · dsimp only at hv
    have hm : prevT u (mdir (layerM hd s₁)) = mate (layerM hd s₁) u := by
      unfold mate; simp [hu]
    rw [hm] at hv
    rw [← hv, rhoT_symm]; exact rhoT_mate_le_one (layerM hd s₁) u
  · dsimp only at hv
    have hstep := congrArg (fun x => stepT x (mdir (layerM hd s₁))) hv
    rw [stepT_prevT, stepT_prevT] at hstep
    rw [hstep, rhoT_self]; norm_num

/-- `seqJumps` expressed as a sum of per-step jump indicators. -/
lemma seqJumps_eq_sum_indicators {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    (seqJumps hL hd ωe seq x k hk : ℝ) =
      ∑ t : Fin k, if ωe (edgeSwOf hL hd (seq ⟨t.val, by omega⟩)
          (seqWalk hL hd ωe seq x t.val (by omega))) then (1 : ℝ) else 0 := by
  induction k with
  | zero => simp [seqJumps]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega)]
    simp only [seqJumps, Nat.cast_add]
    split_ifs <;> simp

/-! ## Section 2: `BadEarly` Bound -/

/-- Bound on `MatchEnd ∧ ∃ a, ¬ midNoEarlyHit ...` at a fixed lap tuple `j`. -/
lemma refBad_early_at_j {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h2rh : 2 * r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    {T₀ A₀ : Finset (Tor d L)} (hTm : T₀.card ≤ m) (hAT : A₀ ⊆ T₀) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h h2rh T₀
                (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    ((m : ℝ) ^ 2 * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * β ^ (-s) := by
  intro s Z C_tr
  have hβpos : 0 < β := by linarith
  have hAm : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  -- Union bound over `a : ↥A₀`:
  have hunion_a : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h h2rh T₀
                (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ∑ a : ↥A₀, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωL _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωR _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro B _
    split_ifs with h
    · obtain ⟨hm, hnot⟩ := h; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
      have hterm : (edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B) =
          (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a₀.1) (j a₀) (B a₀) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) := by simp [hm, ha₀]
      conv_lhs => rw [hterm]
      exact Finset.single_le_sum (f := fun a : ↥A₀ =>
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
              (midBitMass_nonneg hβpos hN _ _ _ _)
          · exact le_rfl) (Finset.mem_univ a₀)
    · exact Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
            (midBitMass_nonneg hβpos hN _ _ _ _)
        · exact le_rfl)
  -- Per-track bound for fixed `a : ↥A₀`:
  have hper_a : ∀ a : ↥A₀,
      (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ((m : ℝ) * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * β ^ (-s) := by
    intro a
    have hja := (mem_lapTuples.mp hj).1 a
    have hpeel := refBadMass_single_track_le hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h4rh
      hAm φ₀ hj a (fun ωL _ b => ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) b)
    -- Bound the inner `b`-sum uniformly over `(ωL, ωR)`:
    have hinner_u : ∀ (u v : Tor d L),
        (∑ b : Fin (midLen d N r_h (j a)) → Bool,
          if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
              ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ u (j a) b then
            singleMidMass β N b else 0) ≤
        (m : ℝ) * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s) := by
      intro u v
      have hidx_le : ∀ {k : ℕ}, k < j a → k * numLayers d N - 2 * d * r_h ≤ midLen d N r_h (j a) := by
        intro k hkj; unfold midLen numLayers
        have h1 : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith only [h4rh]
        have h2 : k * (2 * d * N) + 2 * d * N ≤ j a * (2 * d * N) := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) hkj
        omega
      have hsub : (∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ u (j a) b then
              singleMidMass β N b else 0) ≤
          ∑ k ∈ Finset.Ioo 0 (j a), ∑ w ∈ T₀,
            ∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if hkj : k < j a then
                if midWalk hL hd hN r_h u b (k * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                   midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                  singleMidMass β N b else 0
              else 0 := by
        conv_rhs =>
          arg 2; ext k; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro b _
        have hnn := singleMidMass_nonneg hβpos hN b
        split_ifs with h
        · obtain ⟨hvend, hnot⟩ := h
          unfold midNoEarlyHit at hnot; push Not at hnot
          obtain ⟨k₀, hk0_pos, hk0_lt, hmemT⟩ := hnot
          set w₀ := midWalk hL hd hN r_h u b (k₀ * numLayers d N - 2 * d * r_h) (hidx_le hk0_lt)
          have h1 : singleMidMass β N b ≤ ∑ w ∈ T₀,
              if hkj : k₀ < j a then
                if midWalk hL hd hN r_h u b (k₀ * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                   midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                  singleMidMass β N b else 0
              else 0 := by
            have hpt := Finset.single_le_sum (f := fun w =>
              if hkj : k₀ < j a then
                if midWalk hL hd hN r_h u b (k₀ * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                   midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                  singleMidMass β N b else 0
              else 0) (fun _ _ => by split_ifs <;> first | exact hnn | exact le_rfl) hmemT
            simpa [hk0_lt, w₀, hvend] using hpt
          exact h1.trans (Finset.single_le_sum
            (f := fun k => ∑ w ∈ T₀,
              if hkj : k < j a then
                if midWalk hL hd hN r_h u b (k * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                   midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                  singleMidMass β N b else 0
              else 0)
            (fun k _ => Finset.sum_nonneg (fun w _ => by
              split_ifs <;> first | exact hnn | exact le_rfl))
            (Finset.mem_Ioo.mpr ⟨hk0_pos, hk0_lt⟩))
        · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
            split_ifs <;> first | exact hnn | exact le_rfl))
      refine hsub.trans ?_
      have hterm_k : ∀ k ∈ Finset.Ioo 0 (j a),
          (∑ w ∈ T₀, ∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if hkj : k < j a then
              if midWalk hL hd hN r_h u b (k * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                 midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                singleMidMass β N b else 0
            else 0) ≤
          (m : ℝ) * C_tr ^ 2 * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j a - k : ℕ) : ℝ) ^ (-s)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ioo.mp hk).1
        have hkj : k < j a := (Finset.mem_Ioo.mp hk).2
        have hjk1 : 1 ≤ j a - k := by omega
        simp only [hkj, dite_true]
        have hper_w : ∀ w ∈ T₀,
            (∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h u b (k * numLayers d N - 2 * d * r_h) (hidx_le hkj) = w ∧
                 midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v then
                singleMidMass β N b else 0) ≤
            C_tr ^ 2 * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j a - k : ℕ) : ℝ) ^ (-s)) := by
          intro w _
          rw [sum_singleMidMass_at_time hL hd hN β (by omega)]
          have ht1_le : k * numLayers d N - 2 * d * r_h ≤ N_ent * numLayers d N :=
            (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by omega))
          have ht1_ge : k * (d * N) ≤ k * numLayers d N - 2 * d * r_h := by
            unfold numLayers; have : 2 * d * r_h ≤ d * N := by nlinarith only [h4rh]
            have : d * N ≤ k * (d * N) := Nat.le_mul_of_pos_left _ hk1
            have : k * (2 * d * N) = 2 * (k * (d * N)) := by ring
            omega
          have ht2_eq : midLen d N r_h (j a) - (k * numLayers d N - 2 * d * r_h) =
              (j a - k) * numLayers d N - 2 * d * r_h := by
            unfold midLen numLayers
            have h1a : 2 * d * r_h ≤ 2 * d * N := by nlinarith only [h4rh]
            have h1 : 2 * d * r_h ≤ k * (2 * d * N) := h1a.trans (Nat.le_mul_of_pos_left _ hk1)
            have h2 : k * (2 * d * N) + (j a - k) * (2 * d * N) = j a * (2 * d * N) := by
              rw [← add_mul, Nat.add_sub_of_le (le_of_lt hkj)]
            have h3a : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith only [h4rh]
            have h3 : 2 * (2 * d * r_h) ≤ (j a - k) * (2 * d * N) := h3a.trans (Nat.le_mul_of_pos_left _ hjk1)
            omega
          have ht2_le : (j a - k) * numLayers d N - 2 * d * r_h ≤ N_ent * numLayers d N :=
            (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by omega))
          have ht2_ge : (j a - k) * (d * N) ≤ (j a - k) * numLayers d N - 2 * d * r_h := by
            unfold numLayers; have : 2 * d * r_h ≤ d * N := by nlinarith only [h4rh]
            have : d * N ≤ (j a - k) * (d * N) := Nat.le_mul_of_pos_left _ hjk1
            have : (j a - k) * (2 * d * N) = 2 * ((j a - k) * (d * N)) := by ring
            omega
          have hbd_len : ∀ (q K : ℕ) (hq1 : 1 ≤ q) (hKle : K ≤ N_ent * numLayers d N)
              (hKge : q * (d * N) ≤ K) (s₀ : Fin (numLayers d N)) (x y : Tor d L),
              rwSegMat (L := L) hd β s₀ K y x ≤ C_tr * ((q : ℝ) * β) ^ (-s) := by
            intro q K hq1 hKle hKge s₀ x y
            have htq : ((q : ℝ) * β) / 2 ≤ (K : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
              have hKR : ((q * (d * N) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge
              refine le_trans ?_ (mul_le_mul_of_nonneg_right hKR (by positivity))
              have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
              push_cast; field_simp [hdn.ne']; linarith
            have htq2 : (2 : ℝ) ≤ ((q : ℝ) * β) / 2 := by
              have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              nlinarith only [hqR, hβ4]
            have h := rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
              s₀ hKle htq2 htq x y
            refine h.trans_eq ?_
            rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
            dsimp only [C_tr, s]
            have h2p : (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (2 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) + 1) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            calc (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (((q : ℝ) * β) ^ (-((d : ℝ) / 2)) * (2 : ℝ) ^ ((d : ℝ) / 2))
                = ((2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (2 : ℝ) ^ ((d : ℝ) / 2)) * ((q : ℝ) * β) ^ (-((d : ℝ) / 2)) := by ring
              _ = (2 : ℝ) ^ ((d : ℝ) + 1) * ((q : ℝ) * β) ^ (-((d : ℝ) / 2)) := by rw [h2p]
          have hb1 := hbd_len k (k * numLayers d N - 2 * d * r_h) hk1 ht1_le ht1_ge
            (midLayer hd hN r_h 0) u w
          have hb2 := hbd_len (j a - k) (midLen d N r_h (j a) - (k * numLayers d N - 2 * d * r_h))
            hjk1 (by rw [ht2_eq]; exact ht2_le) (by rw [ht2_eq]; exact ht2_ge)
            (midLayer hd hN r_h (k * numLayers d N - 2 * d * r_h)) w v
          have hmul := mul_le_mul hb1 hb2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v w) (by positivity)
          refine hmul.trans_eq ?_
          rw [Real.mul_rpow (Nat.cast_nonneg k) hβpos.le,
              Real.mul_rpow (Nat.cast_nonneg (j a - k)) hβpos.le]
          have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by
            rw [← Real.rpow_add hβpos]; congr 1; ring
          calc C_tr * ((k : ℝ) ^ (-s) * β ^ (-s)) * (C_tr * (((j a - k : ℕ) : ℝ) ^ (-s) * β ^ (-s)))
              = C_tr ^ 2 * (β ^ (-s) * β ^ (-s)) * ((k : ℝ) ^ (-s) * ((j a - k : ℕ) : ℝ) ^ (-s)) := by ring
            _ = C_tr ^ 2 * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j a - k : ℕ) : ℝ) ^ (-s)) := by rw [hβ2]
        refine (Finset.sum_le_sum hper_w).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hTmR : (T₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
        exact (mul_le_mul_of_nonneg_right hTmR (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hterm_k).trans ?_
      rw [← Finset.mul_sum]
      have hconv := sum_Ioo_rpow_conv_le hd3 (j a) hja.1
      refine (mul_le_mul_of_nonneg_left hconv (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (Nat.cast_nonneg (j a)) hβpos.le]
      have hβ2 : β ^ (-2 * s) = β ^ (-s) * β ^ (-s) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      rw [hβ2]; ring
    dsimp only at hpeel
    have hpeel_clean : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) b then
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
                 ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) b then
                singleMidMass β N b else 0) ≤
        (m : ℝ) * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s) := by
      have h1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   ¬ midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) b then
                  singleMidMass β N b else 0) ≤
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ((m : ℝ) * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) :=
        Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
          mul_le_mul_of_nonneg_left (hinner_u _ _)
            (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))))
      refine h1.trans_eq ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
      rw [sum_edgeMass_eq_one (L := L), one_mul]
    have hprod_nn : 0 ≤ C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    refine (mul_le_mul_of_nonneg_left havg hprod_nn).trans_eq ?_
    have hprod_a : ((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) =
        ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) :=
      Finset.mul_prod_erase Finset.univ (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s)) (Finset.mem_univ a)
    have hCpow : C_tr ^ m * C_tr ^ 2 = C_tr ^ (m + 2) := (pow_add C_tr m 2).symm
    calc C_tr ^ m * (∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ((m : ℝ) * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s))
        = ((m : ℝ) * (C_tr ^ m * C_tr ^ 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) * β ^ (-s) := by ring
      _ = ((m : ℝ) * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * β ^ (-s) := by rw [hCpow, hprod_a]
  refine hunion_a.trans ((Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  exact (mul_le_mul_of_nonneg_right hAmR (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))) (by positivity))).trans_eq (by ring)

/-! ## Section 3: `BadHitQL` and `BadHitQR` Bounds -/

/-- General single-track window-collision bound against a deterministic trajectory `Y : Fin K_w → Tor d L`
and its jump indicator `yJump : Fin K_w → Bool`, over window `[t₀, t₀ + K_w)` inside `Fin K`. -/
lemma single_track_window_collision_le {d L N N_ent K K_w : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hrN : r_h < N) (u v : Tor d L)
    {t₀ : ℕ} (ht_end : t₀ + K_w ≤ K) (hK_le : K ≤ N_ent * numLayers d N)
    {t_pre t_suf : ℝ} (hpre2 : 2 ≤ t_pre) (hsuf2 : 2 ≤ t_suf)
    (hpre_le : t_pre ≤ (t₀ : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)))
    (hsuf_le : t_suf ≤ ((K - (t₀ + K_w) : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)))
    (Y : Fin K_w → Tor d L) (yJump : Fin K_w → Bool)
    (hy_step : ∀ (k : ℕ) (hk : k + 1 < K_w),
      Y ⟨k + 1, hk⟩ ≠ Y ⟨k, by omega⟩ → yJump ⟨k, by omega⟩ = true) :
    let s : ℝ := (d : ℝ) / 2
    let C_0 : ℝ := (2 : ℝ) ^ (s + 1)
    (∑ b : Fin K → Bool,
      if midWalk hL (by omega) hN r_h u b K le_rfl = v ∧
          ∃ k : Fin K_w, rhoT (midWalk hL (by omega) hN r_h u b (t₀ + k.val) (by omega)) (Y k) ≤ 1 then
        singleMidMass β N b else 0) ≤
    (3 : ℝ) ^ d * C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) *
      (1 + (K_w : ℝ) * pEdge β N + ∑ k : Fin K_w, if yJump k then (1 : ℝ) else 0) := by
  intro s C_0
  have hd : 0 < d := by omega
  have hβpos : 0 < β := by linarith
  by_cases hKw0 : K_w = 0
  · subst hKw0
    have h0 : (∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ k : Fin 0, rhoT (midWalk hL hd hN r_h u b (t₀ + k.val) (by omega)) (Y k) ≤ 1 then
          singleMidMass β N b else 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _; simp
    rw [h0]; have := (pEdge_pos hβpos hN).le; positivity
  -- Helper: uniform `rwSegMat` upper bound for initial segment `≥ t₀` and suffix `≥ K - (t₀ + K_w)`:
  have hbd_pre : ∀ (t : ℕ) (ht_ge : t₀ ≤ t) (ht_le : t ≤ K) (s₀ : Fin (numLayers d N)) (x y : Tor d L),
      rwSegMat (L := L) hd β s₀ t y x ≤ C_0 * t_pre ^ (-s) := by
    intro t ht_ge ht_le s₀ x y
    have ht_R : t_pre ≤ (t : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) :=
      hpre_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht_ge) (by positivity))
    exact rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
      s₀ (ht_le.trans hK_le) hpre2 ht_R x y
  have hbd_suf : ∀ (t : ℕ) (ht_le : t ≤ t₀ + K_w) (s₀ : Fin (numLayers d N)) (x y : Tor d L),
      rwSegMat (L := L) hd β s₀ (K - t) y x ≤ C_0 * t_suf ^ (-s) := by
    intro t ht_le s₀ x y
    have hge : K - (t₀ + K_w) ≤ K - t := Nat.sub_le_sub_left ht_le K
    have ht_R : t_suf ≤ ((K - t : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) :=
      hsuf_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (by positivity))
    exact rwSegMat_entry_le_of_time_ge hd3 hL hL4 hN hNent1 (by linarith) h2βN hL_tail herr
      s₀ ((Nat.sub_le _ _).trans hK_le) hsuf2 ht_R x y
  -- First-contact decomposition (`k₀ = 0`, or `k₀ = k' + 1` with either `b (t₀ + k') = true` or `yJump k' = true`):
  let B0 : (Fin K → Bool) → Prop := fun b =>
    midWalk hL hd hN r_h u b K le_rfl = v ∧
      rhoT (midWalk hL hd hN r_h u b t₀ (by omega)) (Y ⟨0, by omega⟩) ≤ 1
  let Bb : Fin K_w → (Fin K → Bool) → Prop := fun k b =>
    ∃ hkl : k.val + 1 < K_w, b ⟨t₀ + k.val, by omega⟩ = true ∧
      midWalk hL hd hN r_h u b K le_rfl = v ∧
      rhoT (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega)) (Y ⟨k.val + 1, hkl⟩) ≤ 1
  let By : Fin K_w → (Fin K → Bool) → Prop := fun k b =>
    ∃ hkl : k.val + 1 < K_w, yJump k = true ∧
      midWalk hL hd hN r_h u b K le_rfl = v ∧
      rhoT (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega)) (Y ⟨k.val + 1, hkl⟩) ≤ 1
  have hfirst : ∀ b : Fin K → Bool,
      midWalk hL hd hN r_h u b K le_rfl = v ∧
        (∃ k : Fin K_w, rhoT (midWalk hL hd hN r_h u b (t₀ + k.val) (by omega)) (Y k) ≤ 1) →
      B0 b ∨ (∃ k : Fin K_w, Bb k b) ∨ (∃ k : Fin K_w, By k b) := by
    rintro b ⟨hvend, k, hk⟩
    have hex : ∃ n : ℕ, ∃ hn : n < K_w, rhoT (midWalk hL hd hN r_h u b (t₀ + n) (by omega)) (Y ⟨n, hn⟩) ≤ 1 :=
      ⟨k.val, k.isLt, hk⟩
    have hspec := Nat.find_spec hex
    generalize hk0_def : Nat.find hex = k₀ at hspec
    obtain ⟨hk0_lt, hk0_rho⟩ := hspec
    cases k₀ with
    | zero =>
      left; simp only [Nat.add_zero] at hk0_rho
      exact ⟨hvend, hk0_rho⟩
    | succ k' =>
      have hk'_lt : k' < K_w := by omega
      have hnot_prev : ¬ (rhoT (midWalk hL hd hN r_h u b (t₀ + k') (by omega)) (Y ⟨k', hk'_lt⟩) ≤ 1) := by
        intro hprev
        have hle := Nat.find_min' hex ⟨hk'_lt, hprev⟩
        omega
      have hwalk_assoc : midWalk hL hd hN r_h u b (t₀ + (k' + 1)) (by omega) =
          midWalk hL hd hN r_h u b (t₀ + k' + 1) (by omega) := by
        have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K) (h2 : m₂ ≤ K), m₁ = m₂ →
            midWalk hL hd hN r_h u b m₁ h1 = midWalk hL hd hN r_h u b m₂ h2 := by
          rintro _ _ _ _ rfl; rfl
        exact haux _ _ _ _ (Nat.add_assoc t₀ k' 1).symm
      rw [hwalk_assoc] at hk0_rho
      by_cases hb : b ⟨t₀ + k', by omega⟩ = true
      · right; left
        exact ⟨⟨k', hk'_lt⟩, hk0_lt, hb, hvend, hk0_rho⟩
      · right; right
        have hbf : b ⟨t₀ + k', by omega⟩ = false := Bool.eq_false_iff.mpr hb
        have hwalk_same : midWalk hL hd hN r_h u b (t₀ + k' + 1) (by omega) =
            midWalk hL hd hN r_h u b (t₀ + k') (by omega) := by
          simp only [midWalk, hbf, Bool.false_eq_true, ite_false]
        have hy_ne : Y ⟨k' + 1, hk0_lt⟩ ≠ Y ⟨k', hk'_lt⟩ := by
          intro hyeq; apply hnot_prev
          rw [← hwalk_same, ← hyeq]
          exact hk0_rho
        exact ⟨⟨k', hk'_lt⟩, hk0_lt, hy_step k' hk0_lt hy_ne, hvend, hk0_rho⟩
  have hsplit : (∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b K le_rfl = v ∧
            ∃ k : Fin K_w, rhoT (midWalk hL hd hN r_h u b (t₀ + k.val) (by omega)) (Y k) ≤ 1 then
          singleMidMass β N b else 0) ≤
      (∑ b : Fin K → Bool, if B0 b then singleMidMass β N b else 0) +
      (∑ k : Fin K_w, ∑ b : Fin K → Bool, if Bb k b then singleMidMass β N b else 0) +
      (∑ k : Fin K_w, ∑ b : Fin K → Bool, if By k b then singleMidMass β N b else 0) := by
    conv_rhs =>
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k b => if Bb k b then singleMidMass β N b else 0),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k b => if By k b then singleMidMass β N b else 0),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _
    have hnn := singleMidMass_nonneg hβpos hN b
    have hs1_nn : 0 ≤ ∑ k : Fin K_w, if Bb k b then singleMidMass β N b else 0 :=
      Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)
    have hs2_nn : 0 ≤ ∑ k : Fin K_w, if By k b then singleMidMass β N b else 0 :=
      Finset.sum_nonneg (fun _ _ => by split_ifs; exact hnn; exact le_rfl)
    have h0_nn : 0 ≤ if B0 b then singleMidMass β N b else 0 := by split_ifs; exact hnn; exact le_rfl
    by_cases h : midWalk hL hd hN r_h u b K le_rfl = v ∧
        ∃ k : Fin K_w, rhoT (midWalk hL hd hN r_h u b (t₀ + k.val) (by omega)) (Y k) ≤ 1
    · rw [ite_eq_left h]
      rcases hfirst b h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [ite_eq_left h0]; linarith
      · have hle : singleMidMass β N b ≤ ∑ k : Fin K_w, if Bb k b then singleMidMass β N b else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin K_w => if Bb k b then singleMidMass β N b else 0)
            (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ k)
          rwa [ite_eq_left hk] at this
        linarith
      · have hle : singleMidMass β N b ≤ ∑ k : Fin K_w, if By k b then singleMidMass β N b else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin K_w => if By k b then singleMidMass β N b else 0)
            (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ k)
          rwa [ite_eq_left hk] at this
        linarith
    · rw [ite_eq_right h]; linarith
  -- Bound Part 0 (`B0`):
  have hpart0 : (∑ b : Fin K → Bool, if B0 b then singleMidMass β N b else 0) ≤
      (3 : ℝ) ^ d * C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) := by
    let ball0 := Finset.univ.filter (fun w : Tor d L => rhoT w (Y ⟨0, by omega⟩) ≤ 1)
    have hsum_w : (∑ b : Fin K → Bool, if B0 b then singleMidMass β N b else 0) =
        ∑ w ∈ ball0, ∑ b : Fin K → Bool,
          if midWalk hL hd hN r_h u b t₀ (by omega) = w ∧ midWalk hL hd hN r_h u b K le_rfl = v then
            singleMidMass β N b else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
      by_cases h : B0 b
      · simp only [h, ite_true]
        rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b t₀ (by omega))]
        · simp [h.1]
        · intro w _ hw; simp [hw.symm]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (midWalk hL hd hN r_h u b t₀ (by omega)), h.2⟩) hnot
      · simp only [h, ite_false]; symm; apply Finset.sum_eq_zero; intro w hw
        have hnot : ¬ (midWalk hL hd hN r_h u b t₀ (by omega) = w ∧ midWalk hL hd hN r_h u b K le_rfl = v) := by
          rintro ⟨hw_eq, hvend⟩; apply h; exact ⟨hvend, hw_eq ▸ (Finset.mem_filter.mp hw).2⟩
        simp [hnot]
    rw [hsum_w]
    have hpt : ∀ w ∈ ball0, (∑ b : Fin K → Bool,
        if midWalk hL hd hN r_h u b t₀ (by omega) = w ∧ midWalk hL hd hN r_h u b K le_rfl = v then
          singleMidMass β N b else 0) ≤ C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) := by
      intro w _
      rw [sum_singleMidMass_at_time hL hd hN β hrN]
      have h1 := hbd_pre t₀ le_rfl (by omega) (midLayer hd hN r_h 0) u w
      have h2 := hbd_suf t₀ (by omega) (midLayer hd hN r_h t₀) w v
      exact (mul_le_mul h1 h2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v w) (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ball1_card_le _) (by positivity)).trans_eq (by ring)
  -- Bound Part b (`Bb k`):
  have hpartb : (∑ k : Fin K_w, ∑ b : Fin K → Bool, if Bb k b then singleMidMass β N b else 0) ≤
      (3 : ℝ) ^ d * C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) * ((K_w : ℝ) * pEdge β N) := by
    have hper_k : ∀ k : Fin K_w,
        (∑ b : Fin K → Bool, if Bb k b then singleMidMass β N b else 0) ≤
        (3 : ℝ) ^ d * C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) * pEdge β N := by
      intro k
      by_cases hkl : k.val + 1 < K_w
      · let ballk := Finset.univ.filter (fun w : Tor d L => rhoT w (Y ⟨k.val + 1, hkl⟩) ≤ 1)
        have hsum_w : (∑ b : Fin K → Bool, if Bb k b then singleMidMass β N b else 0) =
            ∑ w ∈ ballk, ∑ b : Fin K → Bool,
              if b ⟨t₀ + k.val, by omega⟩ = true ∧
                 midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
                 midWalk hL hd hN r_h u b K le_rfl = v then
                singleMidMass β N b else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
          by_cases h : Bb k b
          · simp only [h, ite_true]
            obtain ⟨_, hb, hvend, hrho⟩ := h
            rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega))]
            · simp [hb, hvend]
            · intro w _ hw; simp [hw.symm]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega)), hrho⟩) hnot
          · simp only [h, ite_false]; symm; apply Finset.sum_eq_zero; intro w hw
            have hnot : ¬ (b ⟨t₀ + k.val, by omega⟩ = true ∧
                midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
                midWalk hL hd hN r_h u b K le_rfl = v) := by
              rintro ⟨hb, hw_eq, hvend⟩; apply h
              exact ⟨hkl, hb, hvend, hw_eq ▸ (Finset.mem_filter.mp hw).2⟩
            simp [hnot]
        rw [hsum_w]
        have hpt : ∀ w ∈ ballk, (∑ b : Fin K → Bool,
            if b ⟨t₀ + k.val, by omega⟩ = true ∧
               midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
               midWalk hL hd hN r_h u b K le_rfl = v then
              singleMidMass β N b else 0) ≤
            pEdge β N * (C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s)) := by
          intro w _
          rw [sum_singleMidMass_forced_bit hL hd hN β hrN u w v (t₀ := t₀ + k.val) (by omega)]
          have h1 := hbd_pre (t₀ + k.val) (by omega) (by omega) (midLayer hd hN r_h 0) u
            (mate (layerM hd (midLayer hd hN r_h (t₀ + k.val))) w)
          have h2 := hbd_suf (t₀ + k.val + 1) (by omega) (midLayer hd hN r_h (t₀ + k.val + 1)) w v
          have hp_nn : 0 ≤ pEdge β N := (pEdge_pos hβpos hN).le
          have h12 := mul_le_mul h1 h2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v w) (by positivity)
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left h12 hp_nn).trans_eq (by ring)
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (ball1_card_le _) (mul_nonneg (pEdge_pos hβpos hN).le (by positivity))).trans_eq (by ring)
      · have h0 : (∑ b : Fin K → Bool, if Bb k b then singleMidMass β N b else 0) = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [Bb, hkl]
        rw [h0]; exact mul_nonneg (by positivity) (pEdge_pos hβpos hN).le
    refine (Finset.sum_le_sum (fun k _ => hper_k k)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
  -- Bound Part y (`By k`):
  have hparty : (∑ k : Fin K_w, ∑ b : Fin K → Bool, if By k b then singleMidMass β N b else 0) ≤
      (3 : ℝ) ^ d * C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) *
        ∑ k : Fin K_w, if yJump k then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hy : yJump k = true
    · simp only [hy, ite_true, mul_one]
      by_cases hkl : k.val + 1 < K_w
      · let ballk := Finset.univ.filter (fun w : Tor d L => rhoT w (Y ⟨k.val + 1, hkl⟩) ≤ 1)
        have hsum_w : (∑ b : Fin K → Bool, if By k b then singleMidMass β N b else 0) =
            ∑ w ∈ ballk, ∑ b : Fin K → Bool,
              if midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
                 midWalk hL hd hN r_h u b K le_rfl = v then
                singleMidMass β N b else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
          by_cases h : By k b
          · simp only [h, ite_true]
            obtain ⟨_, _, hvend, hrho⟩ := h
            rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega))]
            · simp [hvend]
            · intro w _ hw; simp [hw.symm]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega)), hrho⟩) hnot
          · simp only [h, ite_false]; symm; apply Finset.sum_eq_zero; intro w hw
            have hnot : ¬ (midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
                midWalk hL hd hN r_h u b K le_rfl = v) := by
              rintro ⟨hw_eq, hvend⟩; apply h
              exact ⟨hkl, hy, hvend, hw_eq ▸ (Finset.mem_filter.mp hw).2⟩
            simp [hnot]
        rw [hsum_w]
        have hpt : ∀ w ∈ ballk, (∑ b : Fin K → Bool,
            if midWalk hL hd hN r_h u b (t₀ + k.val + 1) (by omega) = w ∧
               midWalk hL hd hN r_h u b K le_rfl = v then
              singleMidMass β N b else 0) ≤ C_0 ^ 2 * t_pre ^ (-s) * t_suf ^ (-s) := by
          intro w _
          rw [sum_singleMidMass_at_time hL hd hN β hrN u w v (t₀ := t₀ + k.val + 1) (by omega)]
          have h1 := hbd_pre (t₀ + k.val + 1) (by omega) (by omega) (midLayer hd hN r_h 0) u w
          have h2 := hbd_suf (t₀ + k.val + 1) (by omega) (midLayer hd hN r_h (t₀ + k.val + 1)) w v
          exact (mul_le_mul h1 h2 ((rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 v w) (by positivity)).trans_eq (by ring)
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (ball1_card_le _) (by positivity)).trans_eq (by ring)
      · have h0 : (∑ b : Fin K → Bool, if By k b then singleMidMass β N b else 0) = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [By, hkl]
        rw [h0]; have := (pEdge_pos hβpos hN).le; positivity
    · have h0 : (∑ b : Fin K → Bool, if By k b then singleMidMass β N b else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _; simp [By, hy]
      rw [h0]; simp [hy]
  have hcomb := hsplit.trans (add_le_add (add_le_add hpart0 hpartb) hparty)
  exact hcomb.trans_eq (by ring)

end
end TothPRG
