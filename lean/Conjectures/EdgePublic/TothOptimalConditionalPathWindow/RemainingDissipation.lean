import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingBox

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

set_option maxHeartbeats 700000 in
/-- Discrete Nash `L²` decay over `R` rounds given at least `G > 0` good rounds. -/
private lemma rem_discrete_nash_l2_decay {d : ℕ} (hd3 : 3 ≤ d) {C_nash : ℝ} (hCn : 0 < C_nash)
    {β : ℝ} (hβ : 0 < β) {N R : ℕ} (hN : 0 < N)
    (h : Fin (R + 1) → ℝ) (good : Fin R → Prop)
    (hnn : ∀ r : Fin (R + 1), 0 ≤ h r)
    (hdec : ∀ r : Fin R, h r.succ ≤ h r.castSucc)
    (hgood_step : ∀ r : Fin R, good r →
      (β / (2 * C_nash * (N : ℝ))) * (h r.castSucc) ^ (1 + 2 / (d : ℝ)) ≤ h r.castSucc - h r.succ)
    (G : ℕ) (hG_pos : 0 < G) (hG : G ≤ (Finset.univ.filter (fun r : Fin R => good r)).card) :
    h ⟨R, by omega⟩ ≤
      (((d : ℝ) * C_nash) ^ ((d : ℝ) / 2)) * (((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  set p : ℝ := 2 / (d : ℝ)
  have hp : 0 < p := by unfold p; positivity
  by_cases hEnd : 0 < h ⟨R, by omega⟩
  · have hall_pos : ∀ r : Fin (R + 1), 0 < h r := by
      intro r
      have hmono : ∀ (a b : Fin (R + 1)), a.val ≤ b.val → h b ≤ h a := by
        intro a b hab
        have hstep_ind : ∀ m : ℕ, (hm : a.val + m ≤ R) → h ⟨a.val + m, by omega⟩ ≤ h a := by
          intro m
          induction m with
          | zero => intro _; exact le_of_eq (congrArg h (Fin.ext (by simp)))
          | succ m ih =>
            intro hm
            have h1 := hdec ⟨a.val + m, by omega⟩
            have h2 : (⟨a.val + m, by omega⟩ : Fin R).succ = ⟨a.val + (m + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            have h3 : (⟨a.val + m, by omega⟩ : Fin R).castSucc = ⟨a.val + m, by omega⟩ :=
              Fin.ext (by simp)
            rw [h2, h3] at h1
            exact h1.trans (ih (by omega))
        have hba : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
        have hres := hstep_ind (b.val - a.val) (by omega)
        have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (R + 1)) = b := Fin.ext hba
        rwa [hb_eq] at hres
      exact lt_of_lt_of_le hEnd (hmono r ⟨R, by omega⟩ (Nat.le_of_lt_succ r.isLt))
    have htele : h ⟨R, by omega⟩ ^ (-p) - h 0 ^ (-p) =
        ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
      have ht := sum_sub_tele (fun i : Fin (R + 1) => -(h i ^ (-p)))
      simp only [neg_sub_neg] at ht
      exact ht.symm
    have hgain : (p * (β / (2 * C_nash * (N : ℝ)))) * (G : ℝ) ≤ h ⟨R, by omega⟩ ^ (-p) := by
      have h0_nn : 0 ≤ h 0 ^ (-p) := Real.rpow_nonneg (hnn 0) _
      have hsum_ge : ∑ r : Fin R, (if good r then p * (β / (2 * C_nash * (N : ℝ))) else 0) ≤
          ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hg : good r
        · simp only [hg, ite_true]
          exact rpow_neg_step_lower (hall_pos r.succ) (hdec r) hp (hgood_step r hg)
        · simp only [hg, ite_false, sub_nonneg]
          exact Real.rpow_le_rpow_of_nonpos (hall_pos r.succ) (hdec r) (neg_nonpos.mpr hp.le)
      have hconst : ∑ r : Fin R, (if good r then p * (β / (2 * C_nash * (N : ℝ))) else 0) =
          ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) *
            (p * (β / (2 * C_nash * (N : ℝ)))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hG_cast : (G : ℝ) ≤ ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) := by
        exact_mod_cast hG
      have hmul_le : (p * (β / (2 * C_nash * (N : ℝ)))) * (G : ℝ) ≤
          ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) *
            (p * (β / (2 * C_nash * (N : ℝ)))) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hG_cast (by positivity)
      linarith
    have hsimp : p * (β / (2 * C_nash * (N : ℝ))) * (G : ℝ) =
        ((G : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_nash) := by
      unfold p; field_simp
    rw [hsimp] at hgain
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hgain
      (show -(d : ℝ) / 2 ≤ 0 by linarith)
    rw [← Real.rpow_mul (hnn _), show (-p) * (-(d : ℝ) / 2) = 1 by unfold p; field_simp,
      Real.rpow_one] at hpow
    have hdiv_pow : (((G : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_nash)) ^ (-(d : ℝ) / 2) =
        ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
      ring
    linarith
  · have h0 : h ⟨R, by omega⟩ ≤ 0 := le_of_not_gt hEnd
    exact h0.trans (by positivity)

set_option maxHeartbeats 700000 in
/-- Pointwise Nash decay for `remSegBoxSeq` on ANY non-seam-crossing interval `[s_start, s_start + 2*d*R]`
(`s_start.val + 2 * d * R < numLayers d N`, `2 ≤ R`, at most `R / 10` rounds failing `RemJumpFreeRound ∧ nashSparseT`). -/
theorem remSegBox_pointwise_nash {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (M_nash : ℕ) (A₀ C_pt : ℝ), 20 * d + 20 < M_nash ∧ 1 ≤ A₀ ∧ 0 < C_pt ∧
      ∀ {L N j : ℕ} [NeZero L] {hL : Even L} {hN : 0 < N} {x y : Tor d L} {M' K_jump : ℕ}
        (γ : GoodTraj d L N j hL (by omega) hN x y M' K_jump)
        {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (P : Finset (VNet d L N)) {ω : SwCfg d L N (by omega)} (hω : γ.isRemCfg ω)
        (x₀ : Fin d → ℤ) {A : ℝ} (hA : A₀ ≤ A) {R_lift : ℕ}
        (hRA : A + 2 ≤ (R_lift : ℝ)) (hRL : (R_lift : ℝ) < (L : ℝ) / 2)
        (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 2 ≤ R)
        (hno_seam : s_start.val + 2 * d * R < numLayers d N),
        let B_at := fun s : Fin (numLayers d N) =>
          γ.occAt s ∪ remBlockedAtLayer hL (by omega) hN (Equiv.swap x y) P s ω
        let good := fun r : Fin R =>
          γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) ∧
          nashSparseT (B_at (cycLayer s_start (2 * d * r.val))) x₀ A M_nash R_lift
        ((Finset.univ.filter (fun r : Fin R => ¬ good r)).card : ℝ) ≤ (R : ℝ) / 10 →
        ∀ u ∈ boxT x₀ A, ∀ v ∈ boxT x₀ A,
          u ∉ B_at s_start →
          v ∉ B_at ⟨s_start.val + 2 * d * R, hno_seam⟩ →
          γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R) v u ≤
            C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  have hd : 0 < d := by omega
  obtain ⟨M_nash, A₀, C_nash, hM_gt, hA₀_ge, hCn_pos, _, hNash⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd3
  refine ⟨M_nash, A₀, (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2), hM_gt, hA₀_ge, by positivity, ?_⟩
  intro L N j _ hL hN x y M' K_jump γ β hβ hN_big P ω hω x₀ A hA R_lift hRA hRL s_start R hR hno_seam
    B_at good hbad u hu v hv hu_nb hv_nb
  have hA0 : 0 ≤ A := by linarith only [hA₀_ge,hA]
  let R₁ : ℕ := R / 2; let R₂ : ℕ := R - R₁
  have hR_sum : R₁ + R₂ = R := Nat.add_sub_of_le (Nat.div_le_self R 2)
  have hR1_ge : 1 ≤ R₁ := by omega
  have hR2_ge : 1 ≤ R₂ := by omega
  let δu : Tor d L → ℝ := fun z => if z = u then 1 else 0
  let δv : Tor d L → ℝ := fun z => if z = v then 1 else 0
  let uu : Tor d L → ℝ := γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R₁) *ᵥ δu
  let ww : Tor d L → ℝ := (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * R₁))) (2 * d * R₂))ᵀ *ᵥ δv
  have hsplit_entry : γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R) v u = ipT ww uu := by
    have hmul : 2 * d * R = 2 * d * R₁ + 2 * d * R₂ := by rw [← Nat.mul_add, hR_sum]
    rw [hmul, γ.remSegBoxSeq_add]
    have h1 : (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * R₁))) (2 * d * R₂) *
        γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R₁)) v u =
        ipT δv ((γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * R₁))) (2 * d * R₂) *
          γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R₁)) *ᵥ δu) := by
      unfold ipT δv; rw [Finset.sum_eq_single v]
      · simp [Matrix.mulVec, dotProduct, δu]
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [h1, ← Matrix.mulVec_mulVec, ipT_mulVec]; rfl
  have hnash_step : ∀ (B : Finset (Tor d L)) (f : Tor d L → ℝ),
      nashSparseT B x₀ A M_nash R_lift →
      (∀ z, z ∉ boxT x₀ A → f z = 0) → (∀ z ∈ B, f z = 0) → (∑ z : Tor d L, |f z|) ≤ 1 →
      (normSqT f) ^ (1 + 2 / (d : ℝ)) ≤ C_nash * dirAll B f := by
    intro B f hsp hf_supp hf_blk hf_l1
    have hsupp' : ∀ z : Tor d L, A < rhoT z (redT x₀) → f z = 0 := fun z hz =>
      hf_supp z (fun h => not_le_of_gt hz (Finset.mem_filter.mp h).2)
    obtain ⟨hfin, hL2, hL1, hDir⟩ := dirAll_lift_eq x₀ hA0 hRA hRL B f hsupp'
    set B_lift := (cubeZ x₀ R_lift).filter (fun z => redT z ∈ B)
    set f_lift : (Fin d → ℤ) → ℝ := fun z => if rhoZ z x₀ ≤ A then f (redT z) else 0
    have hNres := (hNash B_lift x₀ A f_lift hA hsp hfin
      (fun z hz => by unfold f_lift; split_ifs <;> [exact hf_blk _ (Finset.mem_filter.mp hz).2; rfl])
      (fun z hz => ite_eq_right (not_le_of_gt hz))).2
    dsimp only at hNres; rw [hL2, hL1, hDir] at hNres
    have hl1_pow : (∑ z : Tor d L, |f z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _) hf_l1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) / (d : ℝ))
    calc (normSqT f) ^ (1 + 2 / (d : ℝ)) ≤ C_nash * dirAll B f * (∑ z : Tor d L, |f z|) ^ ((4 : ℝ) / (d : ℝ)) := hNres
      _ ≤ C_nash * dirAll B f * 1 := mul_le_mul_of_nonneg_left hl1_pow (mul_nonneg hCn_pos.le (dirAll_nonneg B f))
      _ = C_nash * dirAll B f := mul_one _
  let badSet := Finset.univ.filter (fun r : Fin R => ¬ good r)
  let G₁ : ℕ := (Finset.univ.filter (fun r : Fin R₁ => good ⟨r.val, by omega⟩)).card
  let G₂ : ℕ := (Finset.univ.filter (fun r : Fin R₂ => good ⟨R₁ + r.val, by omega⟩)).card
  have hG1_ge : (R : ℝ) / 4 ≤ (G₁ : ℝ) := by
    have hbad1 : (Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card ≤ badSet.card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin R₁ => (⟨r.val, by omega⟩ : Fin R)) ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro a _ b _ h; exact Fin.ext (congrArg (fun r : Fin R => r.val) h)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R₁)))
      (p := fun r : Fin R₁ => good ⟨r.val, by omega⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hR1_lb : (R : ℝ) / 2 - 1 / 2 ≤ (R₁ : ℝ) := by
      have : R ≤ 2 * R₁ + 1 := by omega
      have : (R : ℝ) ≤ 2 * (R₁ : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    have hbad1R : ((Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card : ℝ) ≤ (R : ℝ) / 10 :=
      (Nat.cast_le.mpr hbad1).trans hbad
    have hpartR : (G₁ : ℝ) + ((Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card : ℝ) = (R₁ : ℝ) := by
      exact_mod_cast hpart
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hx : 10 * (Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card ≤ R := by
      exact_mod_cast (show 10 * ((Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card : ℝ) ≤ (R : ℝ) by linarith only [hbad1R])
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    have hr : R ≤ G₁ * 4 := by unfold G₁; omega
    exact_mod_cast hr
  have hG2_ge : (R : ℝ) / 4 ≤ (G₂ : ℝ) := by
    have hbad2 : (Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card ≤ badSet.card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin R₂ => (⟨R₁ + r.val, by omega⟩ : Fin R)) ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R₂)))
      (p := fun r : Fin R₂ => good ⟨R₁ + r.val, by omega⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hR2_lb : (R : ℝ) / 2 ≤ (R₂ : ℝ) := by
      have : R ≤ 2 * R₂ := by omega
      have : (R : ℝ) ≤ 2 * (R₂ : ℝ) := by exact_mod_cast this
      linarith only [this]
    have hbad2R : ((Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card : ℝ) ≤ (R : ℝ) / 10 :=
      (Nat.cast_le.mpr hbad2).trans hbad
    have hpartR : (G₂ : ℝ) + ((Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card : ℝ) = (R₂ : ℝ) := by
      exact_mod_cast hpart
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith only [hR2_lb,hpartR,hbad2R,hR2]
  have hG1_pos : 0 < G₁ := by
    by_contra h0; push Not at h0; have : (G₁ : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h0
    linarith only [this, hG1_ge, show (2 : ℝ) ≤ R by exact_mod_cast hR]
  have hG2_pos : 0 < G₂ := by
    by_contra h0; push Not at h0; have : (G₂ : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h0
    linarith only [this, hG2_ge, show (2 : ℝ) ≤ R by exact_mod_cast hR]
  -- Forward half `normSqT uu`:
  have hu_bound : normSqT uu ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    let uf : Fin (R₁ + 1) → Tor d L → ℝ := fun r =>
      γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * r.val) *ᵥ δu
    have hδu_supp : ∀ z, z ∉ boxT x₀ A → δu z = 0 := fun z hz => ite_eq_right (by rintro rfl; exact hz hu)
    have hδu_blk : ∀ z ∈ B_at s_start, δu z = 0 := fun z hz => ite_eq_right (by rintro rfl; exact hu_nb hz)
    have huf_l1 : ∀ r : Fin (R₁ + 1), ∑ z : Tor d L, |uf r z| ≤ 1 := fun r => by
      have hnn := (γ.remSegBoxSeq_nonneg_and_le hβ P ω x₀ A (cycLayer s_start) (2 * d * r.val))
      have hpt : ∀ z, |uf r z| = γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * r.val) z u := fun z => by
        have hv1 : uf r z = γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * r.val) z u := by
          dsimp only [uf]; simp only [Matrix.mulVec, dotProduct, δu]
          simp
        rw [hv1, abs_of_nonneg (hnn.1 z u)]
      simp_rw [hpt]
      exact (Finset.sum_le_sum (fun z _ => hnn.2 z u)).trans_eq
        ((γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer s_start) (2 * d * r.val)).2.2 u)
    exact rem_discrete_nash_l2_decay hd3 hCn_pos hβ hN (fun r => normSqT (uf r))
      (fun r : Fin R₁ => good ⟨r.val, by omega⟩) (fun r => normSqT_nonneg _)
      (fun r => by
        have hstep : uf r.succ = γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * r.val))) (2 * d) *ᵥ uf r.castSucc := by
          simp only [uf, Fin.val_succ, Fin.val_castSucc]; rw [show 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d by ring, γ.remSegBoxSeq_add, ← Matrix.mulVec_mulVec]
        rw [hstep]
        exact (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ (2 * d) (uf r.castSucc)
          (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ (2 * d * r.val) δu hδu_supp).2).1)
      (fun r hg => by
        have hstep : uf r.succ = γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * r.val))) (2 * d) *ᵥ uf r.castSucc := by
          simp only [uf, Fin.val_succ, Fin.val_castSucc]; rw [show 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d by ring, γ.remSegBoxSeq_add, ← Matrix.mulVec_mulVec]
        rw [hstep]
        have hdiss := (γ.one_round_dissipation_remSegBox hβ hN_big P hω x₀ A hg.1 (uf r.castSucc)
          (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ (2 * d * r.val) δu hδu_supp).2).1
        have hmulr : 2*d*r.val ≤ 2*d*R := Nat.mul_le_mul_left _ (by omega)
        have hcy : cycLayer s_start (2 * d * r.val) = ⟨s_start.val + 2 * d * r.val, by have := r.isLt; omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by have := r.isLt; omega))
        have hblk := γ.remSegBoxSeq_mulVec_zero_on_B β P hω x₀ A (s := s_start) (k := 2 * d * r.val)
          (by have := r.isLt; omega) δu hδu_blk (by have := r.isLt; omega)
        have hns := hnash_step _ (uf r.castSucc) hg.2
          (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ (2 * d * r.val) δu hδu_supp).2
          (by rw [hcy]; exact hblk) (huf_l1 r.castSucc)
        have hmul_div : (β / (2 * C_nash * (N : ℝ))) * (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) ≤
            (β / (2 * (N : ℝ))) * dirAll (B_at (cycLayer s_start (2 * d * r.val))) (uf r.castSucc) := by
          have h1 : (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash ≤
              dirAll (B_at (cycLayer s_start (2 * d * r.val))) (uf r.castSucc) := (div_le_iff₀ hCn_pos).mpr (by linarith only [hns])
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β / (2 * (N : ℝ)) by positivity)
          have heq : β / (2 * (N : ℝ)) * ((normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash) =
              β / (2 * C_nash * (N : ℝ)) * (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) := by ring
          linarith only [h2,heq]
        linarith only [hmul_div,hdiss])
      G₁ hG1_pos (by apply le_of_eq; dsimp only [G₁]; congr 1; ext r; simp)
  -- Backward half `normSqT ww`:
  have hw_bound : normSqT ww ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G₂ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    let wf : Fin (R₂ + 1) → Tor d L → ℝ := fun r =>
      (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val))ᵀ *ᵥ δv
    have hδv_supp : ∀ z, z ∉ boxT x₀ A → δv z = 0 := fun z hz => ite_eq_right (by rintro rfl; exact hz hv)
    have hδv_blk : ∀ z ∈ B_at ⟨s_start.val + 2 * d * R, hno_seam⟩, δv z = 0 :=
      fun z hz => ite_eq_right (by rintro rfl; exact hv_nb hz)
    have hwf_l1 : ∀ r : Fin (R₂ + 1), ∑ z : Tor d L, |wf r z| ≤ 1 := fun r => by
      have hnn := γ.remSegBoxSeq_nonneg_and_le hβ P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val)
      have hpt : ∀ z, |wf r z| = γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val) v z := fun z => by
        have hv1 : wf r z = γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val) v z := by
          dsimp only [wf]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, δv]
          simp
        rw [hv1, abs_of_nonneg (hnn.1 v z)]
      simp_rw [hpt]
      exact (Finset.sum_le_sum (fun z _ => hnn.2 v z)).trans_eq
        ((γ.remSegMatSeq_doubly_stoch hβ P ω _ (2 * d * r.val)).2.1 v)
    have hwf_step : ∀ r : Fin R₂, wf r.succ =
        (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val)))) (2 * d))ᵀ *ᵥ wf r.castSucc := fun r => by
      dsimp only [wf]
      have hsub : R - (r.val + 1) = R - 1 - r.val := by omega
      have hmul : 2 * d * (r.val + 1) = 2 * d + 2 * d * r.val := by ring
      have hcy : cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val))) (2 * d) =
          cycLayer s_start (2 * d * (R - r.val)) := by
        apply Fin.ext; simp only [cycLayer]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; have : R - r.val = (R - 1 - r.val) + 1 := by have := r.isLt; omega
        rw [this]; ring
      change (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s_start (2 * d * (R - (r.val + 1))))) (2 * d * (r.val + 1)))ᵀ *ᵥ δv = _
      rw [hsub, hmul, γ.remSegBoxSeq_add, hcy, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl
    have hG2_eq : (Finset.univ.filter (fun r : Fin R₂ => good ⟨R - 1 - r.val, by omega⟩)).card = G₂ := by
      refine Finset.card_bij (fun r _ => (⟨R₂ - 1 - r.val, by omega⟩ : Fin R₂)) ?_ ?_ ?_
      · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hi : (⟨R₁ + (R₂ - 1 - r.val), by omega⟩ : Fin R) = ⟨R - 1 - r.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi]; exact (Finset.mem_filter.mp hr).2
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro b hb; refine ⟨⟨R₂ - 1 - b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
        have hi : (⟨R - 1 - (R₂ - 1 - b.val), by omega⟩ : Fin R) = ⟨R₁ + b.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi]; exact (Finset.mem_filter.mp hb).2
    have hres := rem_discrete_nash_l2_decay hd3 hCn_pos hβ hN (fun r => normSqT (wf r))
      (fun r : Fin R₂ => good ⟨R - 1 - r.val, by omega⟩) (fun r => normSqT_nonneg _)
      (fun r => by
        rw [hwf_step r]
        exact (γ.remSegBoxSeq_transpose_normSq_le hβ P ω x₀ A _ (2 * d) (wf r.castSucc)
          (γ.remSegBoxSeq_transpose_normSq_le hβ P ω x₀ A _ _ δv hδv_supp).2).1)
      (fun r hg => by
        rw [hwf_step r]
        have hdiss := (γ.one_round_dissipation_remSegBox hβ hN_big P hω x₀ A hg.1 (wf r.castSucc)
          (γ.remSegBoxSeq_transpose_normSq_le hβ P ω x₀ A _ _ δv hδv_supp).2).2
        have hmulr : 2*d*(R-r.val) ≤ 2*d*R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hmulr1 : 2*d*(R-1-r.val) + 2*d = 2*d*(R-r.val) := by
          rw [show R - r.val = R-1-r.val+1 by omega, Nat.mul_add, mul_one]
        have hcy_r : cycLayer s_start (2 * d * (R - r.val)) = ⟨s_start.val + 2 * d * (R - r.val), by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hcy_r1 : cycLayer s_start (2 * d * (R - 1 - r.val)) = ⟨s_start.val + 2 * d * (R - 1 - r.val), by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hB_same : B_at (cycLayer s_start (2 * d * (R - r.val))) = B_at (cycLayer s_start (2 * d * (R - 1 - r.val))) := by
          have ht : (cycLayer s_start (2*d*(R-1-r.val))).val + 2*d < numLayers d N := by
            rw [hcy_r1]; dsimp only; omega
          have he : cycLayer s_start (2*d*(R-r.val)) =
              ⟨(cycLayer s_start (2*d*(R-1-r.val))).val + 2*d, ht⟩ := by
            apply Fin.ext; dsimp only; rw [hcy_r,hcy_r1]; dsimp only; omega
          rw [he]; exact γ.remBlocked_union_const_through_round P hω hg.1 _ le_rfl ht
        have hblk_r : ∀ z ∈ B_at (cycLayer s_start (2 * d * (R - r.val))), wf r.castSucc z = 0 := by
          have hk_end : (cycLayer s_start (2 * d * (R - r.val))).val + 2 * d * r.val = s_start.val + 2 * d * R := by
            rw [hcy_r]; dsimp only
            have : 2 * d * (R - r.val) + 2 * d * r.val = 2 * d * R := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by have := r.isLt; omega)]
            omega
          have hfin_end : (⟨(cycLayer s_start (2 * d * (R - r.val))).val + 2 * d * r.val, by omega⟩ : Fin (numLayers d N)) =
              ⟨s_start.val + 2 * d * R, hno_seam⟩ := Fin.ext hk_end
          exact γ.remSegBoxSeq_transpose_mulVec_zero_on_B β P hω x₀ A
            (s := cycLayer s_start (2 * d * (R - r.val))) (k := 2 * d * r.val) (by omega) δv
            (by rw [hfin_end]; exact hδv_blk)
        have hns := hnash_step _ (wf r.castSucc) hg.2
          (γ.remSegBoxSeq_transpose_normSq_le hβ P ω x₀ A _ _ δv hδv_supp).2
          (by rw [← hB_same]; exact hblk_r) (hwf_l1 r.castSucc)
        have hmul_div : (β / (2 * C_nash * (N : ℝ))) * (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) ≤
            (β / (2 * (N : ℝ))) * dirAll (B_at (cycLayer s_start (2 * d * (R - 1 - r.val)))) (wf r.castSucc) := by
          have h1 : (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash ≤
              dirAll (B_at (cycLayer s_start (2 * d * (R - 1 - r.val)))) (wf r.castSucc) :=
            (div_le_iff₀ hCn_pos).mpr (by linarith only [hns])
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β / (2 * (N : ℝ)) by positivity)
          have heq : β / (2 * (N : ℝ)) * ((normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash) =
              β / (2 * C_nash * (N : ℝ)) * (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) := by ring
          linarith only [h2,heq]
        linarith only [hmul_div,hdiss])
      G₂ hG2_pos (by rw [← hG2_eq]; apply le_of_eq; congr 1; ext r; simp)
    have hwf_end : wf ⟨R₂, by omega⟩ = ww := by dsimp only [wf, ww]; rw [show R - R₂ = R₁ by omega]
    rw [hwf_end] at hres; exact hres
  -- Combine by Cauchy-Schwarz:
  have hpow_le : ∀ G : ℕ, (R : ℝ) / 4 ≤ (G : ℝ) →
      ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) ≤
      (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    intro G hG
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
    have h1 : ((R : ℝ) * β / (N : ℝ)) / 4 ≤ (G : ℝ) * β / (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hG (show 0 ≤ β / (N : ℝ) by positivity)
      have heq1 : (R : ℝ) / 4 * (β / (N : ℝ)) = ((R : ℝ) * β / (N : ℝ)) / 4 := by ring
      have heq2 : (G : ℝ) * (β / (N : ℝ)) = (G : ℝ) * β / (N : ℝ) := by ring
      linarith only [this,heq1,heq2]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(d : ℝ) / 2 ≤ 0 by linarith only [Nat.cast_nonneg (α := ℝ) d])
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv _ ((4 : ℝ) ^ (-(d : ℝ) / 2)),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring] at h2
    calc ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
        ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) * 4 ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 ^ ((d : ℝ) / 2) * ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2)) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by ring
      _ = (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  have hu' := hu_bound.trans (hpow_le G₁ hG1_ge)
  have hw' := hw_bound.trans (hpow_le G₂ hG2_ge)
  set B_val := (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
  rw [hsplit_entry]
  have hcs_sq : (ipT ww uu) ^ 2 ≤ normSqT ww * normSqT uu := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ww uu
  have hle_sq : (ipT ww uu) ^ 2 ≤ B_val ^ 2 := by
    rw [sq B_val]; exact hcs_sq.trans (mul_le_mul hw' hu' (normSqT_nonneg _) (by positivity))
  have hB_nn : 0 ≤ B_val := by positivity
  exact le_of_sq_le_sq hle_sq hB_nn

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Interval Eq. `(7)` (forward & backward): summing `dirAll` over jump-free rounds inside ANY
non-seam-crossing interval `[s_start, s_start + 2*d*R]` (`s_start.val + 2*d*R ≤ numLayers d N`). -/
theorem rem_sum_dirAll_interval_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (s_start : Fin (numLayers d N)) {R : ℕ} (hno_seam : s_start.val + 2 * d * R ≤ numLayers d N)
    (g : Tor d L → ℝ) :
    let B_at := fun s : Fin (numLayers d N) =>
      γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
    ((β / (2 * (N : ℝ))) * (∑ r : Fin R,
      if γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) then
        dirAll (B_at (cycLayer s_start (2 * d * r.val)))
          (γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * r.val) *ᵥ g)
      else 0) ≤
      normSqT g - normSqT (γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * R) *ᵥ g)) ∧
    ((β / (2 * (N : ℝ))) * (∑ r : Fin R,
      if γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * (R - 1 - r.val))) then
        dirAll (B_at (cycLayer s_start (2 * d * (R - 1 - r.val))))
          ((γ.remSegMatSeq β P ω (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val))ᵀ *ᵥ g)
      else 0) ≤
      normSqT g - normSqT ((γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * R))ᵀ *ᵥ g)) := by
  intro B_at
  constructor
  · let Y : Fin (R + 1) → Tor d L → ℝ := fun r => γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * r.val) *ᵥ g
    have htele := (sum_sub_tele (fun i : Fin (R + 1) => normSqT (Y i))).symm
    have hY0 : Y 0 = g := by simp [Y, remSegMatSeq]
    rw [show normSqT g - normSqT (γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * R) *ᵥ g) =
        normSqT (Y 0) - normSqT (Y ⟨R, by omega⟩) by rw [hY0], htele, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r _
    have hstep : Y r.succ = γ.remSegMatSeq β P ω (cycLayer (cycLayer s_start (2 * d * r.val))) (2 * d) *ᵥ Y r.castSucc := by
      simp only [Y, Fin.val_succ, Fin.val_castSucc]; rw [show 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d by ring, γ.remSegMatSeq_add, ← Matrix.mulVec_mulVec]
    rw [hstep]
    by_cases hjf : γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val))
    · simp only [hjf, ite_true]
      exact (γ.one_round_dissipation_remSegMat hβ hN_big P hω hjf (Y r.castSucc)).1
    · simp only [hjf, ite_false, mul_zero, sub_nonneg]
      exact γ.remSegMatSeq_normSq_le hβ P ω _ (2 * d) (Y r.castSucc)
  · let Z : Fin (R + 1) → Tor d L → ℝ := fun r =>
      (γ.remSegMatSeq β P ω (cycLayer (cycLayer s_start (2 * d * (R - r.val)))) (2 * d * r.val))ᵀ *ᵥ g
    have htele := (sum_sub_tele (fun i : Fin (R + 1) => normSqT (Z i))).symm
    have hZ0 : Z 0 = g := by simp [Z, remSegMatSeq]
    have hZR : Z ⟨R, by omega⟩ = (γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * R))ᵀ *ᵥ g := by
      dsimp only [Z]; rw [Nat.sub_self, mul_zero, cycLayer_zero]
    rw [show normSqT g - normSqT ((γ.remSegMatSeq β P ω (cycLayer s_start) (2 * d * R))ᵀ *ᵥ g) =
        normSqT (Z 0) - normSqT (Z ⟨R, by omega⟩) by rw [hZ0, hZR], htele, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r _
    have hstep : Z r.succ =
        (γ.remSegMatSeq β P ω (cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val)))) (2 * d))ᵀ *ᵥ Z r.castSucc := by
      dsimp only [Z]
      have hsub : R - (r.val + 1) = R - 1 - r.val := by omega
      have hmul : 2 * d * (r.val + 1) = 2 * d + 2 * d * r.val := by ring
      have hcy : cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val))) (2 * d) =
          cycLayer s_start (2 * d * (R - r.val)) := by
        apply Fin.ext; simp only [cycLayer]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; have : R - r.val = (R - 1 - r.val) + 1 := by have := r.isLt; omega
        rw [this]; ring
      change (γ.remSegMatSeq β P ω (cycLayer (cycLayer s_start (2 * d * (R - (r.val + 1))))) (2 * d * (r.val + 1)))ᵀ *ᵥ g = _
      rw [hsub, hmul, γ.remSegMatSeq_add, hcy, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl
    rw [hstep]
    by_cases hjf : γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * (R - 1 - r.val)))
    · simp only [hjf, ite_true]
      exact (γ.one_round_dissipation_remSegMat hβ hN_big P hω hjf (Z r.castSucc)).2
    · simp only [hjf, ite_false, mul_zero, sub_nonneg]
      exact γ.remSegMatSeq_transpose_normSq_le hβ P ω _ (2 * d) (Z r.castSucc)

end GoodTraj

end
end TothOCW
