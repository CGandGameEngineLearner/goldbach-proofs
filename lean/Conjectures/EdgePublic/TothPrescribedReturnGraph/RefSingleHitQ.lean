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

lemma refBad_hitQL_at_j {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉
                  Q_L_all hL hd hN r_h A₀ ωL) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    ((m : ℝ) ^ 2 * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by
  intro s Z C_tr h
  have hβpos : 0 < β := by linarith
  let K_w := 2 * d * r_h
  have hqL_end : ∀ {a : ↥A₀} {q : ℕ}, q < j a → (q * numLayers d N - K_w) + K_w ≤ midLen d N r_h (j a) := by
    intro a q hqj; unfold midLen numLayers; dsimp only [K_w]
    have h1 : 3 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith only [h4rh]
    have hja1 : 1 ≤ j a := ((mem_lapTuples.mp hj).1 a).1
    have hjaS : 2 * d * N ≤ j a * (2 * d * N) := Nat.le_mul_of_pos_left _ hja1
    have h2 : q * (2 * d * N) + 2 * d * N ≤ j a * (2 * d * N) := by
      simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) hqj
    omega
  have hqL_le : ∀ {a : ↥A₀} {q : ℕ}, q < j a → ∀ k : Fin K_w,
      (q * numLayers d N - K_w) + k.val ≤ midLen d N r_h (j a) :=
    fun hqj k => le_trans (Nat.add_le_add_left (le_of_lt k.isLt) _) (hqL_end hqj)
  -- Union bound over `(a : ↥A₀, a₂ ∈ A₀, q ∈ Ioo 0 (j a))`:
  have hdecomp : ∀ (ωL : EdgeCfg d L N hd) (a : ↥A₀) (b : Fin (midLen d N r_h (j a)) → Bool),
      (∃ t : Fin (midLen d N r_h (j a)),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL) →
      ∃ a₂ ∈ A₀, ∃ q ∈ Finset.Ioo 0 (j a), ∃ hqj : q < j a, ∃ k : Fin K_w,
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b
            ((q * numLayers d N - K_w) + k.val) (hqL_le hqj k))
          (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂ k.val (le_of_lt k.isLt)) ≤ 1 := by
    intro ωL a b ⟨t, ht⟩
    obtain ⟨a₂, ha₂, hmem⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hlay, hrho⟩ := edgeSwOf_eq_imp hL hd heq.symm
    have hmod : (K_w + t.val) % numLayers d N = k.val := by
      have hv := congrArg Fin.val hlay
      rw [fwdEndSeq_val hd hN (by omega) k] at hv
      simpa only [midLayer, K_w] using hv
    let q := (K_w + t.val) / numLayers d N
    have hdiv := Nat.div_add_mod (K_w + t.val) (numLayers d N)
    rw [hmod] at hdiv
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
      change numLayers d N * q + k.val = K_w + t.val at hdiv
      rw [hq_eq, mul_zero, zero_add] at hdiv
      have := k.isLt; omega
    have hq_lt : q < j a := by
      have ht_lt : t.val < j a * numLayers d N - 2 * K_w := t.isLt
      have hsum_lt : K_w + t.val < j a * numLayers d N := by
        have h1 : 2 * K_w ≤ j a * numLayers d N :=
          (show 2 * K_w ≤ numLayers d N by unfold numLayers; dsimp only [K_w]; nlinarith only [h4rh]).trans
            (Nat.le_mul_of_pos_left _ ((mem_lapTuples.mp hj).1 a).1)
        omega
      have : q * numLayers d N < j a * numLayers d N := by
        calc q * numLayers d N ≤ numLayers d N * q + k.val := by rw [mul_comm]; exact Nat.le_add_right _ _
          _ = K_w + t.val := hdiv
          _ < j a * numLayers d N := hsum_lt
      exact Nat.lt_of_mul_lt_mul_right this
    have ht_eq : t.val = (q * numLayers d N - K_w) + k.val := by
      have hKw_le : K_w ≤ q * numLayers d N :=
        (show K_w ≤ numLayers d N by unfold numLayers; dsimp only [K_w]; nlinarith only [h4rh]).trans
          (Nat.le_mul_of_pos_left _ hq_pos)
      have hdiv' : q * numLayers d N + k.val = K_w + t.val := by rw [mul_comm]; exact hdiv
      omega
    refine ⟨a₂, ha₂, q, Finset.mem_Ioo.mpr ⟨hq_pos, hq_lt⟩, hq_lt, k, ?_⟩
    have hwalk_eq : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b ((q * numLayers d N - K_w) + k.val) (hqL_le hq_lt k) =
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t.val (le_of_lt t.isLt) := by
      have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ midLen d N r_h (j a)) (h2 : m₂ ≤ midLen d N r_h (j a)),
          m₁ = m₂ → midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b m₁ h1 =
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b m₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      exact haux _ _ _ _ ht_eq.symm
    rw [hwalk_eq]; exact hrho
  -- Union bound over `a : ↥A₀`:
  have hunion_a : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉ Q_L_all hL hd hN r_h A₀ ωL) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ∑ a : ↥A₀, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            (∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωL _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωR _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro B _
    split_ifs with h1
    · obtain ⟨hm, hnot⟩ := h1; push Not at hnot; obtain ⟨a₀, t₀, ht₀⟩ := hnot
      have hterm := Finset.single_le_sum (f := fun a : ↥A₀ =>
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_L_all hL hd hN r_h A₀ ωL then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
              (midBitMass_nonneg hβpos hN _ _ _ _)
          · exact le_rfl) (Finset.mem_univ a₀)
      simpa [hm, show ∃ t, midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) t ∈
        Q_L_all hL hd hN r_h A₀ ωL from ⟨t₀, ht₀⟩] using hterm
    · exact Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
            (midBitMass_nonneg hβpos hN _ _ _ _)
        · exact le_rfl)
  -- Per-track bound for fixed `a : ↥A₀`:
  have hper_a : ∀ a : ↥A₀,
      (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            (∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by
    intro a
    have hja := (mem_lapTuples.mp hj).1 a
    have hpeel := refBadMass_single_track_le hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h4rh
      hAm φ₀ hj a (fun ωL _ b => ∃ t : Fin (midLen d N r_h (j a)),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL)
    -- Bound inner `ωL, ωR, b` sum via `single_track_window_collision_le` + `edgeExp_seqJumps`:
    have hinner_avg : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR *
            ∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                  vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                 (∃ t : Fin (midLen d N r_h (j a)),
                   midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
                singleMidMass β N b else 0) ≤
        ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
          ((j a : ℝ) * β) ^ (-s) * (h * β ^ (-s)) := by
      -- For fixed `(ωL, ωR)`, bound the `b`-sum by summing over `a₂ ∈ A₀` and `q ∈ Ioo 0 (j a)`:
      have hpt_ω : ∀ ωL ωR : EdgeCfg d L N hd,
          (∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
               (∃ t : Fin (midLen d N r_h (j a)),
                 midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
              singleMidMass β N b else 0) ≤
          ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) := by
        intro ωL ωR
        let u := uEnd hL hd hN r_h ωL a.1
        let v := vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1)
        have hsub : (∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 (∃ t : Fin (midLen d N r_h (j a)),
                   midSw hL hd hN r_h u b t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
                singleMidMass β N b else 0) ≤
            ∑ a₂ ∈ A₀, ∑ q ∈ Finset.Ioo 0 (j a),
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hqj : q < j a, ∃ k : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q * numLayers d N - K_w) + k.val) (hqL_le hqj k))
                     (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂ k.val (le_of_lt k.isLt)) ≤ 1 then
                  singleMidMass β N b else 0 := by
          conv_rhs =>
            arg 2; ext a₂; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro b _
          by_cases h1 : midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
              ∃ t : Fin (midLen d N r_h (j a)), midSw hL hd hN r_h u b t ∈ Q_L_all hL hd hN r_h A₀ ωL
          · rw [ite_eq_left h1]
            obtain ⟨a₂, ha₂, q, hq, hqj, k, hk⟩ := hdecomp ωL a b h1.2
            have h1' : singleMidMass β N b ≤ ∑ q' ∈ Finset.Ioo 0 (j a),
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - K_w) + k'.val) (hqL_le hq'j k'))
                     (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂ k'.val (le_of_lt k'.isLt)) ≤ 1 then
                  singleMidMass β N b else 0 := by
              have hter := Finset.single_le_sum (f := fun q' =>
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - K_w) + k'.val) (hqL_le hq'j k'))
                     (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂ k'.val (le_of_lt k'.isLt)) ≤ 1 then
                  singleMidMass β N b else 0)
                (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl) hq
              rw [ite_eq_left ⟨h1.1, ⟨hqj, k, hk⟩⟩] at hter
              exact hter
            exact h1'.trans (Finset.single_le_sum (f := fun a₂' => ∑ q' ∈ Finset.Ioo 0 (j a),
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                   rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - K_w) + k'.val) (hqL_le hq'j k'))
                   (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂' k'.val (le_of_lt k'.isLt)) ≤ 1 then
                singleMidMass β N b else 0)
              (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl)) ha₂)
          · rw [ite_eq_right h1]
            exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
              split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl))
        refine hsub.trans (Finset.sum_le_sum (fun a₂ _ => ?_))
        let Y : Fin K_w → Tor d L := fun k => seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a₂ k.val (le_of_lt k.isLt)
        let yJump : Fin K_w → Bool := fun k => ωL (edgeSwOf hL hd (fwdEndSeq hd hN r_h k) (Y k))
        have hy_step : ∀ (k : ℕ) (hk : k + 1 < K_w),
            Y ⟨k + 1, hk⟩ ≠ Y ⟨k, by omega⟩ → yJump ⟨k, by omega⟩ = true := by
          intro k hk hne
          by_contra hbf
          have hfalse : yJump ⟨k, by omega⟩ = false := Bool.eq_false_iff.mpr hbf
          dsimp only [yJump] at hfalse
          apply hne
          change layerPermE hL hd ωL (fwdEndSeq hd hN r_h ⟨k, by omega⟩) (Y ⟨k, by omega⟩) = Y ⟨k, by omega⟩
          rw [layerPermE_apply, hfalse]; simp
        have hsum_ind : (∑ k : Fin K_w, if yJump k then (1 : ℝ) else 0) =
            (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ) :=
          (seqJumps_eq_sum_indicators hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl).symm
        have hper_q : ∀ q ∈ Finset.Ioo 0 (j a),
            (∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 ∃ hqj : q < j a, ∃ k : Fin K_w,
                   rhoT (midWalk hL hd hN r_h u b ((q * numLayers d N - K_w) + k.val) (hqL_le hqj k))
                   (Y k) ≤ 1 then
                singleMidMass β N b else 0) ≤
            (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
              (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) *
              ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Ioo.mp hq).1
          have hqj : q < j a := (Finset.mem_Ioo.mp hq).2
          have hjq1 : 1 ≤ j a - q := by omega
          have ht_end : (q * numLayers d N - K_w) + K_w ≤ midLen d N r_h (j a) := hqL_end hqj
          have hK_le : midLen d N r_h (j a) ≤ N_ent * numLayers d N :=
            (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hja.2)
          have hpre_ge : q * (d * N) ≤ q * numLayers d N - K_w := by
            unfold numLayers; dsimp only [K_w]
            have : 2 * d * r_h ≤ d * N := by nlinarith only [h4rh]
            have : d * N ≤ q * (d * N) := Nat.le_mul_of_pos_left _ hq1
            have : q * (2 * d * N) = 2 * (q * (d * N)) := by ring
            omega
          have hsuf_ge : (j a - q) * (d * N) ≤ midLen d N r_h (j a) - ((q * numLayers d N - K_w) + K_w) := by
            unfold midLen numLayers; dsimp only [K_w]
            have h1a : 2 * d * r_h ≤ 2 * d * N := by nlinarith only [h4rh]
            have h1 : 2 * d * r_h ≤ q * (2 * d * N) := h1a.trans (Nat.le_mul_of_pos_left _ hq1)
            have h2 : q * (2 * d * N) + (j a - q) * (2 * d * N) = j a * (2 * d * N) := by
              rw [← add_mul, Nat.add_sub_of_le (le_of_lt hqj)]
            have h3 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
            have h4 : d * N ≤ (j a - q) * (d * N) := Nat.le_mul_of_pos_left _ hjq1
            have h5 : (j a - q) * (2 * d * N) = 2 * ((j a - q) * (d * N)) := by ring
            omega
          have hpre_R : ((q : ℝ) * β) / 2 ≤ ((q * numLayers d N - K_w : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
            have hKR : ((q * (d * N) : ℕ) : ℝ) ≤ ((q * numLayers d N - K_w : ℕ) : ℝ) := by exact_mod_cast hpre_ge
            refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKR (by positivity))
            have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
            push_cast; field_simp [hdn.ne']
          have hsuf_R : (((j a - q : ℕ) : ℝ) * β) / 2 ≤
              ((midLen d N r_h (j a) - ((q * numLayers d N - K_w) + K_w) : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
            have hKR : (((j a - q) * (d * N) : ℕ) : ℝ) ≤
                ((midLen d N r_h (j a) - ((q * numLayers d N - K_w) + K_w) : ℕ) : ℝ) := Nat.cast_le.mpr hsuf_ge
            refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKR (by positivity))
            have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
            push_cast; field_simp [hdn.ne']
          have hpre2 : (2 : ℝ) ≤ ((q : ℝ) * β) / 2 := by
            have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            nlinarith only [hqR, hβ4]
          have hsuf2 : (2 : ℝ) ≤ (((j a - q : ℕ) : ℝ) * β) / 2 := by
            have hjqR : (1 : ℝ) ≤ ((j a - q : ℕ) : ℝ) := by exact_mod_cast hjq1
            nlinarith only [hjqR, hβ4]
          have hwc := single_track_window_collision_le (r_h := r_h) hd3 hL hL4 hN hNent1 hβ4 h2βN hL_tail herr
            (by omega) u v ht_end hK_le hpre2 hsuf2 hpre_R hsuf_R Y yJump hy_step
          dsimp only at hwc
          rw [hsum_ind] at hwc
          refine le_trans (le_of_eq ?_) (hwc.trans_eq ?_)
          · exact Finset.sum_congr rfl fun b _ => ite_congr_iff (by simp only [hqj, exists_true_left])
          rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
              Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, div_inv_eq_mul,
              Real.mul_rpow (Nat.cast_nonneg q) hβpos.le,
              Real.mul_rpow (Nat.cast_nonneg (j a - q)) hβpos.le]
          have h2p : ((2 : ℝ) ^ (s + 1)) ^ 2 * (2 : ℝ) ^ s * (2 : ℝ) ^ s = C_tr ^ 2 := by
            dsimp only [C_tr, s]
            rw [sq, sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by
            rw [← Real.rpow_add hβpos]; congr 1; ring
          calc (3 : ℝ) ^ d * ((2 : ℝ) ^ (s + 1)) ^ 2 * ((q : ℝ) ^ (-s) * β ^ (-s) * (2 : ℝ) ^ s) *
                (((j a - q : ℕ) : ℝ) ^ (-s) * β ^ (-s) * (2 : ℝ) ^ s) *
                (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))
              = (3 : ℝ) ^ d * (((2 : ℝ) ^ (s + 1)) ^ 2 * (2 : ℝ) ^ s * (2 : ℝ) ^ s) *
                (β ^ (-s) * β ^ (-s)) *
                (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) *
                ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by ring
            _ = (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
                (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) *
                ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by rw [h2p, hβ2]
        refine (Finset.sum_le_sum hper_q).trans ?_
        rw [← Finset.mul_sum]
        have hconv := sum_Ioo_rpow_conv_le hd3 (j a) hja.1
        have hcoeff_nn : 0 ≤ (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
            (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) :=
          mul_nonneg (by positivity) (add_nonneg (add_nonneg zero_le_one
            (mul_nonneg (Nat.cast_nonneg _) (pEdge_pos hβpos hN).le)) (Nat.cast_nonneg _))
        refine (mul_le_mul_of_nonneg_left hconv hcoeff_nn).trans_eq ?_
        rw [Real.mul_rpow (Nat.cast_nonneg (j a)) hβpos.le]
        have hβ2 : β ^ (-2 * s) = β ^ (-s) * β ^ (-s) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        rw [hβ2]; ring
      -- Average over `(ωL, ωR)` using `edgeExp_seqJumps`:
      have h1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   (∃ t : Fin (midLen d N r_h (j a)),
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
                  singleMidMass β N b else 0) ≤
          ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N +
              edgeExp β (fun ωL => (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) := by
        refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
          mul_le_mul_of_nonneg_left (hpt_ω ωL ωR)
            (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))).trans_eq ?_
        -- Collapse `∑ ωR, edgeMass ωR = 1` and swap `∑ a₂` outside `∑ ωL`:
        have hR : ∀ ωL : EdgeCfg d L N hd,
            (∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
              ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) =
            ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
              (edgeMass β ωL * (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) := by
          intro ωL
          have hrew : ∀ ωR : EdgeCfg d L N hd,
              edgeMass β ωL * edgeMass β ωR *
                (∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                  (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) =
              edgeMass β ωR *
                (∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                  (edgeMass β ωL * (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)))) := by
            intro ωR; rw [Finset.mul_sum]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a₂ _; ring
          simp_rw [hrew, ← Finset.sum_mul, sum_edgeMass_eq_one (L := L), one_mul]
        simp_rw [hR]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a₂ _
        rw [← Finset.mul_sum]
        congr 1
        have hsp : (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
            (1 + (K_w : ℝ) * pEdge β N + (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) =
            (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL) * (1 + (K_w : ℝ) * pEdge β N) +
            edgeExp β (fun ωL => (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ)) := by
          unfold edgeExp; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro ωL _; ring
        rw [hsp, sum_edgeMass_eq_one (L := L), one_mul]
      refine h1.trans ?_
      have hKp_le : (K_w : ℝ) * pEdge β N ≤ 2 * (d : ℝ) * h := by
        have hp : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
        have h1 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K_w)
        refine h1.trans_eq ?_; dsimp only [K_w, h]; push_cast; ring
      have hper_a2 : ∀ a₂ ∈ A₀,
          ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N +
              edgeExp β (fun ωL => (seqJumps hL hd ωL (fwdEndSeq hd hN r_h) a₂ K_w le_rfl : ℝ))) ≤
          ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (5 * (d : ℝ) * h) := by
        intro a₂ _
        dsimp only [fwdEndSeq]
        rw [edgeExp_seqJumps hL hd β (fwdRoundSeq_injective (by omega)) a₂ K_w le_rfl]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hsum_le : 1 + (K_w : ℝ) * pEdge β N + (K_w : ℝ) * pEdge β N ≤ 5 * (d : ℝ) * h := by
          have : 1 ≤ (d : ℝ) * h := one_le_mul_of_one_le_of_one_le hd1 hh1
          linarith only [this, hKp_le]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      refine (Finset.sum_le_sum hper_a2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
      exact (mul_le_mul_of_nonneg_right hAmR (by positivity)).trans_eq (by ring)
    dsimp only at hpeel
    have hpeel_clean : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              (∃ t : Fin (midLen d N r_h (j a)),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   (∃ t : Fin (midLen d N r_h (j a)),
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈ Q_L_all hL hd hN r_h A₀ ωL) then
                  singleMidMass β N b else 0 := by
      refine le_trans (le_of_eq ?_) (hpeel.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          Finset.sum_congr rfl fun B _ => ite_dec_irrel
      · refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          congrArg _ (Finset.sum_congr rfl fun b _ => ite_dec_irrel))
    refine hpeel_clean.trans ?_
    have hprod_nn : 0 ≤ C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    refine (mul_le_mul_of_nonneg_left hinner_avg hprod_nn).trans_eq ?_
    have hprod_a : ((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) =
        ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) :=
      Finset.mul_prod_erase Finset.univ (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s)) (Finset.mem_univ a)
    have hCpow : C_tr ^ m * C_tr ^ 2 = C_tr ^ (m + 2) := (pow_add C_tr m 2).symm
    calc C_tr ^ m * (∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          (((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
            ((j a : ℝ) * β) ^ (-s) * (h * β ^ (-s)))
        = ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * (C_tr ^ m * C_tr ^ 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by ring
      _ = ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by rw [hCpow, hprod_a]
  refine hunion_a.trans ((Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  exact (mul_le_mul_of_nonneg_right hAmR (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))) (by positivity))).trans_eq (by ring)

/-- Bound on `MatchEnd ∧ ∃ a t, midSw a t ∈ Q_R_all A₀ φ₀ ωR` at fixed `j ∈ lapTuples A₀ N_ent`. -/
lemma refBad_hitQR_at_j {d m L N N_ent : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N) (hNent1 : 1 ≤ N_ent)
    {β : ℝ} (hβ4 : 4 ≤ β) (h2βN : 2 * (β / (N : ℝ)) ≤ 1)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (herr : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
      ((N_ent : ℝ) * β) ^ (-((d : ℝ) / 2)))
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    {A₀ : Finset (Tor d L)} (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s))
    let C_tr : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1)
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      ∑ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉
                  Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
    ((m : ℝ) ^ 2 * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
      (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by
  intro s Z C_tr h
  have hβpos : 0 < β := by linarith
  let K_w := 2 * d * r_h
  have hKw_pos : 0 < K_w := by dsimp only [K_w]; positivity
  have hqR_end : ∀ {a : ↥A₀} {q : ℕ}, q < j a → (q * numLayers d N - 2 * K_w) + K_w ≤ midLen d N r_h (j a) := by
    intro a q hqj; unfold midLen numLayers; dsimp only [K_w]
    have h1 : 3 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith only [h4rh]
    have hja1 : 1 ≤ j a := ((mem_lapTuples.mp hj).1 a).1
    have hjaS : 2 * d * N ≤ j a * (2 * d * N) := Nat.le_mul_of_pos_left _ hja1
    have h2 : q * (2 * d * N) + 2 * d * N ≤ j a * (2 * d * N) := by
      simpa [add_mul, one_mul] using Nat.mul_le_mul_right (2 * d * N) hqj
    omega
  have hqR_le : ∀ {a : ↥A₀} {q : ℕ}, q < j a → ∀ k : Fin K_w,
      (q * numLayers d N - 2 * K_w) + k.val ≤ midLen d N r_h (j a) :=
    fun hqj k => le_trans (Nat.add_le_add_left (le_of_lt k.isLt) _) (hqR_end hqj)
  -- Forward-indexed Band-R trajectory `Y_R ωR a₂ k = seqWalk ωR (bwdEndSeq) (φ₀ a₂) (K_w - 1 - k)`:
  let YR : EdgeCfg d L N hd → Tor d L → Fin K_w → Tor d L := fun ωR a₂ k =>
    seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) (K_w - 1 - k.val) (by omega)
  let yJumpR : EdgeCfg d L N hd → Tor d L → Fin K_w → Bool := fun ωR a₂ k =>
    if hk : k.val + 1 < K_w then
      ωR (edgeSwOf hL hd (bwdEndSeq hd hN r_h hr1 hrN ⟨K_w - 1 - (k.val + 1), by omega⟩)
        (YR ωR a₂ ⟨k.val + 1, hk⟩))
    else false
  have hdecomp : ∀ (ωL ωR : EdgeCfg d L N hd) (a : ↥A₀) (b : Fin (midLen d N r_h (j a)) → Bool),
      (∃ t : Fin (midLen d N r_h (j a)),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
          Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) →
      ∃ a₂ ∈ A₀, ∃ q ∈ Finset.Ioo 0 (j a), ∃ hqj : q < j a, ∃ k : Fin K_w,
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b
            ((q * numLayers d N - 2 * K_w) + k.val) (hqR_le hqj k))
          (YR ωR a₂ k) ≤ 1 := by
    intro ωL ωR a b ⟨t, ht⟩
    obtain ⟨a₂, ha₂, hmem⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨idx, _, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hlay, hrho⟩ := edgeSwOf_eq_imp hL hd heq.symm
    let k : Fin K_w := ⟨K_w - 1 - idx.val, by have := idx.isLt; omega⟩
    have hidx_eq : K_w - 1 - k.val = idx.val := by dsimp only [k]; have := idx.isLt; omega
    have hmod : (K_w + t.val) % numLayers d N = numLayers d N - K_w + k.val := by
      have hv := congrArg Fin.val hlay
      rw [bwdEndSeq_val hd hN hr1 (by omega) idx] at hv
      have hKw_leS : K_w ≤ numLayers d N := by unfold numLayers; dsimp only [K_w]; nlinarith only [h4rh]
      have hidx_lt := idx.isLt
      simp only [midLayer] at hv
      dsimp only [K_w] at hKw_leS ⊢
      unfold numLayers at hv hKw_leS ⊢
      dsimp only [k]; omega
    let q0 := (K_w + t.val) / numLayers d N
    have hdiv := Nat.div_add_mod (K_w + t.val) (numLayers d N)
    rw [hmod] at hdiv
    let q := q0 + 1
    have hq_pos : 0 < q := Nat.succ_pos q0
    have hq_lt : q < j a := by
      have ht_lt : t.val < j a * numLayers d N - 2 * K_w := t.isLt
      have hKw_leS : 2 * K_w ≤ numLayers d N := by unfold numLayers; dsimp only [K_w]; nlinarith only [h4rh]
      have hja1 := ((mem_lapTuples.mp hj).1 a).1
      have h2Kw_le : 2 * K_w ≤ j a * numLayers d N := hKw_leS.trans (Nat.le_mul_of_pos_left _ hja1)
      have hqS_ge : 2 * K_w ≤ q * numLayers d N := hKw_leS.trans (Nat.le_mul_of_pos_left _ hq_pos)
      have hmul_eq : numLayers d N * q0 + (numLayers d N - K_w) = q * numLayers d N - K_w := by
        dsimp only [q]
        have : numLayers d N * q0 + numLayers d N = (q0 + 1) * numLayers d N := by ring
        omega
      have hqt : q * numLayers d N - 2 * K_w ≤ t.val := by
        change numLayers d N * q0 + (numLayers d N - K_w + k.val) = K_w + t.val at hdiv
        omega
      have hstrict : q * numLayers d N < j a * numLayers d N := by omega
      exact Nat.lt_of_mul_lt_mul_right hstrict
    have ht_eq : t.val = (q * numLayers d N - 2 * K_w) + k.val := by
      have hKw_leS : 2 * K_w ≤ numLayers d N := by unfold numLayers; dsimp only [K_w]; nlinarith only [h4rh]
      have h2Kw_q : 2 * K_w ≤ q * numLayers d N := hKw_leS.trans (Nat.le_mul_of_pos_left _ hq_pos)
      have hmul_eq : numLayers d N * q0 + (numLayers d N - K_w) = q * numLayers d N - K_w := by
        dsimp only [q]
        have : numLayers d N * q0 + numLayers d N = (q0 + 1) * numLayers d N := by ring
        omega
      change numLayers d N * q0 + (numLayers d N - K_w + k.val) = K_w + t.val at hdiv
      omega
    refine ⟨a₂, ha₂, q, Finset.mem_Ioo.mpr ⟨hq_pos, hq_lt⟩, hq_lt, k, ?_⟩
    have hwalk_eq : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b ((q * numLayers d N - 2 * K_w) + k.val) (hqR_le hq_lt k) =
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t.val (le_of_lt t.isLt) := by
      have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ midLen d N r_h (j a)) (h2 : m₂ ≤ midLen d N r_h (j a)),
          m₁ = m₂ → midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b m₁ h1 =
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b m₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      exact haux _ _ _ _ ht_eq.symm
    have hYR_eq : YR ωR a₂ k = seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) idx.val (le_of_lt idx.isLt) := by
      dsimp only [YR]
      have haux : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ K_w) (h2 : m₂ ≤ K_w), m₁ = m₂ →
          seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) m₁ h1 =
            seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) m₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      exact haux _ _ _ _ hidx_eq
    rw [hwalk_eq, hYR_eq]; exact hrho
  -- Union bound over `a : ↥A₀`:
  have hunion_a : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ¬ (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉
                  Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ∑ a : ↥A₀, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            (∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈
                Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωL _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ωR _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro B _
    split_ifs with h1
    · obtain ⟨hm, hnot⟩ := h1; push Not at hnot; obtain ⟨a₀, t₀, ht₀⟩ := hnot
      have hterm := Finset.single_le_sum (f := fun a : ↥A₀ =>
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            ∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈
                Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0)
        (fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
              (midBitMass_nonneg hβpos hN _ _ _ _)
          · exact le_rfl) (Finset.mem_univ a₀)
      simpa [hm, show ∃ t, midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) t ∈
        Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR from ⟨t₀, ht₀⟩] using hterm
    · exact Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
            (midBitMass_nonneg hβpos hN _ _ _ _)
        · exact le_rfl)
  -- Per-track bound for fixed `a : ↥A₀`:
  have hper_a : ∀ a : ↥A₀,
      (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
            (∃ t : Fin (midLen d N r_h (j a)),
              midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈
                Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
      ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
        (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by
    intro a
    have hja := (mem_lapTuples.mp hj).1 a
    have hpeel := refBadMass_single_track_le hd3 hd hL hL4 hN hNent1 hβ4 h2βN hL_tail herr hr1 hrN h4rh
      hAm φ₀ hj a (fun ωL ωR b => ∃ t : Fin (midLen d N r_h (j a)),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
          Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR)
    have hsum_yJumpR_le : ∀ (ωR : EdgeCfg d L N hd) (a₂ : Tor d L),
        (∑ k : Fin K_w, if yJumpR ωR a₂ k then (1 : ℝ) else 0) ≤
        (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ) := by
      intro ωR a₂
      rw [seqJumps_eq_sum_indicators hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl]
      let f_ind : Fin K_w → ℝ := fun idx =>
        if ωR (edgeSwOf hL hd (bwdEndSeq hd hN r_h hr1 hrN idx)
          (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) idx.val (le_of_lt idx.isLt))) then 1 else 0
      have hle_sum : (∑ k : Fin K_w, if yJumpR ωR a₂ k then (1 : ℝ) else 0) ≤
          ∑ k : Fin K_w, if k.val + 1 < K_w then f_ind ⟨K_w - 1 - (k.val + 1), by omega⟩ else 0 := by
        apply Finset.sum_le_sum; intro k _
        dsimp only [yJumpR, f_ind, YR]
        by_cases hkl : k.val + 1 < K_w
        · simp only [hkl, dite_true, ite_true, le_rfl]
        · simp only [hkl, dite_false, ite_false, Bool.false_eq_true, le_rfl]
      refine hle_sum.trans ?_
      -- Reindex injective map `k ↦ K_w - 1 - (k + 1)` on `{k | k + 1 < K_w}` into `Fin K_w`:
      rw [← Finset.sum_filter]
      let g : Fin K_w → Fin K_w := fun k => ⟨K_w - 1 - (k.val + 1), by omega⟩
      have hg_inj : Set.InjOn g (Finset.univ.filter (fun k : Fin K_w => k.val + 1 < K_w)) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁.val + 1 < K_w := (Finset.mem_filter.mp hk₁).2
        have h2 : k₂.val + 1 < K_w := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val heq; dsimp only [g] at hv
        exact Fin.ext (by omega)
      have hsum_img : ∑ k ∈ Finset.univ.filter (fun k : Fin K_w => k.val + 1 < K_w), f_ind (g k) =
          ∑ idx ∈ (Finset.univ.filter (fun k : Fin K_w => k.val + 1 < K_w)).image g, f_ind idx :=
        (Finset.sum_image (fun x hx y hy h => hg_inj hx hy h)).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun idx _ _ => by dsimp only [f_ind]; split_ifs <;> norm_num)
    have hinner_avg : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR *
            ∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                  vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                 (∃ t : Fin (midLen d N r_h (j a)),
                   midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
                     Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
                singleMidMass β N b else 0) ≤
        ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
          ((j a : ℝ) * β) ^ (-s) * (h * β ^ (-s)) := by
      have hpt_ω : ∀ ωL ωR : EdgeCfg d L N hd,
          (∑ b : Fin (midLen d N r_h (j a)) → Bool,
            if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
               (∃ t : Fin (midLen d N r_h (j a)),
                 midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
                   Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
              singleMidMass β N b else 0) ≤
          ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N +
              (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) := by
        intro ωL ωR
        let u := uEnd hL hd hN r_h ωL a.1
        let v := vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1)
        have hsub : (∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 (∃ t : Fin (midLen d N r_h (j a)),
                   midSw hL hd hN r_h u b t ∈ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
                singleMidMass β N b else 0) ≤
            ∑ a₂ ∈ A₀, ∑ q ∈ Finset.Ioo 0 (j a),
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hqj : q < j a, ∃ k : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q * numLayers d N - 2 * K_w) + k.val) (hqR_le hqj k))
                     (YR ωR a₂ k) ≤ 1 then
                  singleMidMass β N b else 0 := by
          conv_rhs =>
            arg 2; ext a₂; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro b _
          by_cases h1 : midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
              ∃ t : Fin (midLen d N r_h (j a)), midSw hL hd hN r_h u b t ∈ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR
          · rw [ite_eq_left h1]
            obtain ⟨a₂, ha₂, q, hq, hqj, k, hk⟩ := hdecomp ωL ωR a b h1.2
            have h1' : singleMidMass β N b ≤ ∑ q' ∈ Finset.Ioo 0 (j a),
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - 2 * K_w) + k'.val) (hqR_le hq'j k'))
                     (YR ωR a₂ k') ≤ 1 then
                  singleMidMass β N b else 0 := by
              have hter := Finset.single_le_sum (f := fun q' =>
                if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                   ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                     rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - 2 * K_w) + k'.val) (hqR_le hq'j k'))
                     (YR ωR a₂ k') ≤ 1 then
                  singleMidMass β N b else 0)
                (fun _ _ => by split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl) hq
              rw [ite_eq_left ⟨h1.1, ⟨hqj, k, hk⟩⟩] at hter
              exact hter
            exact h1'.trans (Finset.single_le_sum (f := fun a₂' => ∑ q' ∈ Finset.Ioo 0 (j a),
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 ∃ hq'j : q' < j a, ∃ k' : Fin K_w,
                   rhoT (midWalk hL hd hN r_h u b ((q' * numLayers d N - 2 * K_w) + k'.val) (hqR_le hq'j k'))
                   (YR ωR a₂' k') ≤ 1 then
                singleMidMass β N b else 0)
              (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl)) ha₂)
          · rw [ite_eq_right h1]
            exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
              split_ifs; exact singleMidMass_nonneg hβpos hN b; exact le_rfl))
        refine hsub.trans (Finset.sum_le_sum (fun a₂ _ => ?_))
        have hy_step : ∀ (k : ℕ) (hk : k + 1 < K_w),
            YR ωR a₂ ⟨k + 1, hk⟩ ≠ YR ωR a₂ ⟨k, by omega⟩ → yJumpR ωR a₂ ⟨k, by omega⟩ = true := by
          intro k hk hne
          by_contra hbf
          have hfalse : yJumpR ωR a₂ ⟨k, by omega⟩ = false := Bool.eq_false_iff.mpr hbf
          dsimp only [yJumpR] at hfalse
          simp only [hk, dite_true] at hfalse
          apply hne; symm
          have hstep_eq : K_w - 1 - k = (K_w - 1 - (k + 1)) + 1 := by omega
          have haux : ∀ (m : ℕ) (hm : m ≤ K_w), m = (K_w - 1 - (k + 1)) + 1 →
              seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) m hm =
              layerPermE hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN ⟨K_w - 1 - (k + 1), by omega⟩)
                (YR ωR a₂ ⟨k + 1, hk⟩) := by
            rintro _ hm rfl; rfl
          rw [show YR ωR a₂ ⟨k, by omega⟩ = seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂)
              (K_w - 1 - k) (by omega) from rfl, haux _ _ hstep_eq, layerPermE_apply, hfalse]
          simp
        have hper_q : ∀ q ∈ Finset.Ioo 0 (j a),
            (∑ b : Fin (midLen d N r_h (j a)) → Bool,
              if midWalk hL hd hN r_h u b (midLen d N r_h (j a)) le_rfl = v ∧
                 ∃ hqj : q < j a, ∃ k : Fin K_w,
                   rhoT (midWalk hL hd hN r_h u b ((q * numLayers d N - 2 * K_w) + k.val) (hqR_le hqj k))
                   (YR ωR a₂ k) ≤ 1 then
                singleMidMass β N b else 0) ≤
            (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
              (1 + (K_w : ℝ) * pEdge β N +
                (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) *
              ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Ioo.mp hq).1
          have hqj : q < j a := (Finset.mem_Ioo.mp hq).2
          have hjq1 : 1 ≤ j a - q := by omega
          have ht_end : (q * numLayers d N - 2 * K_w) + K_w ≤ midLen d N r_h (j a) := hqR_end hqj
          have hK_le : midLen d N r_h (j a) ≤ N_ent * numLayers d N :=
            (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hja.2)
          have hpre_ge : q * (d * N) ≤ q * numLayers d N - 2 * K_w := by
            unfold numLayers; dsimp only [K_w]
            have : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
            have : d * N ≤ q * (d * N) := Nat.le_mul_of_pos_left _ hq1
            have : q * (2 * d * N) = 2 * (q * (d * N)) := by ring
            omega
          have hsuf_ge : (j a - q) * (d * N) ≤ midLen d N r_h (j a) - ((q * numLayers d N - 2 * K_w) + K_w) := by
            unfold midLen numLayers; dsimp only [K_w]
            have h1a : 2 * (2 * d * r_h) ≤ 2 * d * N := by nlinarith only [h4rh]
            have h1 : 2 * (2 * d * r_h) ≤ q * (2 * d * N) := h1a.trans (Nat.le_mul_of_pos_left _ hq1)
            have h2 : q * (2 * d * N) + (j a - q) * (2 * d * N) = j a * (2 * d * N) := by
              rw [← add_mul, Nat.add_sub_of_le (le_of_lt hqj)]
            have h3 : 2 * (2 * d * r_h) ≤ d * N := by nlinarith only [h4rh]
            have h4 : d * N ≤ (j a - q) * (d * N) := Nat.le_mul_of_pos_left _ hjq1
            have h5 : (j a - q) * (2 * d * N) = 2 * ((j a - q) * (d * N)) := by ring
            omega
          have hpre_R : ((q : ℝ) * β) / 2 ≤ ((q * numLayers d N - 2 * K_w : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
            have hKR : ((q * (d * N) : ℕ) : ℝ) ≤ ((q * numLayers d N - 2 * K_w : ℕ) : ℝ) := Nat.cast_le.mpr hpre_ge
            refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKR (by positivity))
            have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
            push_cast; field_simp [hdn.ne']
          have hsuf_R : (((j a - q : ℕ) : ℝ) * β) / 2 ≤
              ((midLen d N r_h (j a) - ((q * numLayers d N - 2 * K_w) + K_w) : ℕ) : ℝ) * (β / ((2 * d * N : ℕ) : ℝ)) := by
            have hKR : (((j a - q) * (d * N) : ℕ) : ℝ) ≤
                ((midLen d N r_h (j a) - ((q * numLayers d N - 2 * K_w) + K_w) : ℕ) : ℝ) := Nat.cast_le.mpr hsuf_ge
            refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKR (by positivity))
            have hdn : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
            push_cast; field_simp [hdn.ne']
          have hpre2 : (2 : ℝ) ≤ ((q : ℝ) * β) / 2 := by
            have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            nlinarith only [hqR, hβ4]
          have hsuf2 : (2 : ℝ) ≤ (((j a - q : ℕ) : ℝ) * β) / 2 := by
            have hjqR : (1 : ℝ) ≤ ((j a - q : ℕ) : ℝ) := by exact_mod_cast hjq1
            nlinarith only [hjqR, hβ4]
          have hwc := single_track_window_collision_le (r_h := r_h) hd3 hL hL4 hN hNent1 hβ4 h2βN hL_tail herr
            (by omega) u v ht_end hK_le hpre2 hsuf2 hpre_R hsuf_R (YR ωR a₂) (yJumpR ωR a₂) hy_step
          dsimp only at hwc
          have hwc2 := hwc.trans (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (hsum_yJumpR_le ωR a₂)) (by positivity))
          refine le_trans (le_of_eq ?_) (hwc2.trans_eq ?_)
          · exact Finset.sum_congr rfl fun b _ => ite_congr_iff (by simp only [hqj, exists_true_left])
          rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
              Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, div_inv_eq_mul,
              Real.mul_rpow (Nat.cast_nonneg q) hβpos.le,
              Real.mul_rpow (Nat.cast_nonneg (j a - q)) hβpos.le]
          have h2p : ((2 : ℝ) ^ (s + 1)) ^ 2 * (2 : ℝ) ^ s * (2 : ℝ) ^ s = C_tr ^ 2 := by
            dsimp only [C_tr, s]
            rw [sq, sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by
            rw [← Real.rpow_add hβpos]; congr 1; ring
          calc (3 : ℝ) ^ d * ((2 : ℝ) ^ (s + 1)) ^ 2 * ((q : ℝ) ^ (-s) * β ^ (-s) * (2 : ℝ) ^ s) *
                (((j a - q : ℕ) : ℝ) ^ (-s) * β ^ (-s) * (2 : ℝ) ^ s) *
                (1 + (K_w : ℝ) * pEdge β N +
                  (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))
              = (3 : ℝ) ^ d * (((2 : ℝ) ^ (s + 1)) ^ 2 * (2 : ℝ) ^ s * (2 : ℝ) ^ s) *
                (β ^ (-s) * β ^ (-s)) *
                (1 + (K_w : ℝ) * pEdge β N +
                  (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) *
                ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by ring
            _ = (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
                (1 + (K_w : ℝ) * pEdge β N +
                  (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) *
                ((q : ℝ) ^ (-s) * ((j a - q : ℕ) : ℝ) ^ (-s)) := by rw [h2p, hβ2]
        refine (Finset.sum_le_sum hper_q).trans ?_
        rw [← Finset.mul_sum]
        have hconv := sum_Ioo_rpow_conv_le hd3 (j a) hja.1
        have hcoeff_nn : 0 ≤ (3 : ℝ) ^ d * C_tr ^ 2 * β ^ (-2 * s) *
            (1 + (K_w : ℝ) * pEdge β N +
              (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) :=
          mul_nonneg (by positivity) (add_nonneg (add_nonneg zero_le_one
            (mul_nonneg (Nat.cast_nonneg _) (pEdge_pos hβpos hN).le)) (Nat.cast_nonneg _))
        refine (mul_le_mul_of_nonneg_left hconv hcoeff_nn).trans_eq ?_
        rw [Real.mul_rpow (Nat.cast_nonneg (j a)) hβpos.le]
        have hβ2 : β ^ (-2 * s) = β ^ (-s) * β ^ (-s) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        rw [hβ2]; ring
      -- Average over `(ωL, ωR)` (collapse `∑ ωL, edgeMass ωL = 1`, use `edgeExp_seqJumps` on `ωR`):
      have h1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   (∃ t : Fin (midLen d N r_h (j a)),
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
                       Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
                  singleMidMass β N b else 0) ≤
          ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N +
              edgeExp β (fun ωR => (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) := by
        refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
          mul_le_mul_of_nonneg_left (hpt_ω ωL ωR)
            (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))).trans_eq ?_
        rw [Finset.sum_comm]
        have hL_col : ∀ ωR : EdgeCfg d L N hd,
            (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
              ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                (1 + (K_w : ℝ) * pEdge β N +
                  (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) =
            ∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
              (edgeMass β ωR * (1 + (K_w : ℝ) * pEdge β N +
                (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) := by
          intro ωR
          have hrew : ∀ ωL : EdgeCfg d L N hd,
              edgeMass β ωL * edgeMass β ωR *
                (∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                  (1 + (K_w : ℝ) * pEdge β N +
                    (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) =
              edgeMass β ωL *
                (∑ a₂ ∈ A₀, ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
                  (edgeMass β ωR * (1 + (K_w : ℝ) * pEdge β N +
                    (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)))) := by
            intro ωL; rw [Finset.mul_sum]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a₂ _; ring
          simp_rw [hrew, ← Finset.sum_mul, sum_edgeMass_eq_one (L := L), one_mul]
        simp_rw [hL_col]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a₂ _
        rw [← Finset.mul_sum]
        congr 1
        have hsp : (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
            (1 + (K_w : ℝ) * pEdge β N +
              (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) =
            (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR) * (1 + (K_w : ℝ) * pEdge β N) +
            edgeExp β (fun ωR => (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ)) := by
          unfold edgeExp; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro ωR _; ring
        rw [hsp, sum_edgeMass_eq_one (L := L), one_mul]
      refine h1.trans ?_
      have hKp_le : (K_w : ℝ) * pEdge β N ≤ 2 * (d : ℝ) * h := by
        have hp : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
        have h1 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K_w)
        refine h1.trans_eq ?_; dsimp only [K_w, h]; push_cast; ring
      have hper_a2 : ∀ a₂ ∈ A₀,
          ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (1 + (K_w : ℝ) * pEdge β N +
              edgeExp β (fun ωR => (seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) K_w le_rfl : ℝ))) ≤
          ((3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z * ((j a : ℝ) * β) ^ (-s) * β ^ (-s)) *
            (5 * (d : ℝ) * h) := by
        intro a₂ _
        dsimp only [bwdEndSeq]
        rw [edgeExp_seqJumps hL hd β (bwdRoundSeq_injective (by omega)) (φ₀ a₂) K_w le_rfl]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hsum_le : 1 + (K_w : ℝ) * pEdge β N + (K_w : ℝ) * pEdge β N ≤ 5 * (d : ℝ) * h := by
          have : 1 ≤ (d : ℝ) * h := one_le_mul_of_one_le_of_one_le hd1 hh1
          linarith only [this, hKp_le]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      refine (Finset.sum_le_sum hper_a2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
      exact (mul_le_mul_of_nonneg_right hAmR (by positivity)).trans_eq (by ring)
    dsimp only at hpeel
    have hpeel_clean : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B ∧
              (∃ t : Fin (midLen d N r_h (j a)),
                midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈
                  Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
            edgeMass β ωL * edgeMass β ωR *
              ∑ b : Fin (midLen d N r_h (j a)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
                    vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1) ∧
                   (∃ t : Fin (midLen d N r_h (j a)),
                     midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b t ∈
                       Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) then
                  singleMidMass β N b else 0 := by
      refine le_trans (le_of_eq ?_) (hpeel.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          Finset.sum_congr rfl fun B _ => ite_dec_irrel
      · refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun ωL _ => Finset.sum_congr rfl fun ωR _ =>
          congrArg _ (Finset.sum_congr rfl fun b _ => ite_dec_irrel))
    refine hpeel_clean.trans ?_
    have hprod_nn : 0 ≤ C_tr ^ m * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    refine (mul_le_mul_of_nonneg_left hinner_avg hprod_nn).trans_eq ?_
    have hprod_a : ((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s) =
        ∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s) :=
      Finset.mul_prod_erase Finset.univ (fun c : ↥A₀ => ((j c : ℝ) * β) ^ (-s)) (Finset.mem_univ a)
    have hCpow : C_tr ^ m * C_tr ^ 2 = C_tr ^ (m + 2) := (pow_add C_tr m 2).symm
    calc C_tr ^ m * (∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) *
          (((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ 2 * (2 : ℝ) ^ (s + 1) * Z) *
            ((j a : ℝ) * β) ^ (-s) * (h * β ^ (-s)))
        = ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * (C_tr ^ m * C_tr ^ 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (((j a : ℝ) * β) ^ (-s) * ∏ c ∈ Finset.univ.erase a, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by ring
      _ = ((m : ℝ) * 5 * (d : ℝ) * (3 : ℝ) ^ d * C_tr ^ (m + 2) * (2 : ℝ) ^ (s + 1) * Z) *
          (∏ c : ↥A₀, ((j c : ℝ) * β) ^ (-s)) * (h * β ^ (-s)) := by rw [hCpow, hprod_a]
  refine hunion_a.trans ((Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  exact (mul_le_mul_of_nonneg_right hAmR (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))) (by positivity))).trans_eq (by ring)


end
end TothPRG
