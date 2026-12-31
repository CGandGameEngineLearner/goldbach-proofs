import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRegularity
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRateScales

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

section

variable {d L N j M K : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
    {x y : Tor d L} (γ : GoodTraj d L N j hL hd hN x y M K)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)

include hβ hq0 hq1 in
set_option maxHeartbeats 1500000 in
private lemma rem_prob_cover {α : Type} (I : Finset α) (P : SwCfg d L N hd → Prop)
    (Q : α → SwCfg d L N hd → Prop) (hc : ∀ ω, P ω → ∃ a ∈ I, Q a ω) :
    γ.remProb β q P ≤ ∑ a ∈ I, γ.remProb β q (Q a) := by
  unfold remProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  let f := fun a => if Q a ω then γ.remMass β q ω else 0
  have hf : ∀ a ∈ I, 0 ≤ f a := by
    intro a _
    by_cases h : Q a ω <;> simp [f,h,γ.remMass_nonneg hβ hq0 hq1 ω]
  by_cases h : P ω
  · obtain ⟨a,ha,hq⟩ := hc ω h
    rw [if_pos h]
    exact (show γ.remMass β q ω = f a by simp [f,hq]).trans_le (Finset.single_le_sum hf ha)
  · rw [if_neg h]
    exact Finset.sum_nonneg hf

include hβ hq0 hq1 in
set_option maxHeartbeats 1500000 in
private lemma rem_prob_cover_two {α δ : Type} (I : Finset α) (J : α → Finset δ)
    (P : SwCfg d L N hd → Prop) (Q : α → δ → SwCfg d L N hd → Prop)
    (hc : ∀ ω, P ω → ∃ a ∈ I, ∃ b ∈ J a, Q a b ω) :
    γ.remProb β q P ≤ ∑ a ∈ I, ∑ b ∈ J a, γ.remProb β q (Q a b) := by
  refine (γ.rem_prob_cover hβ hq0 hq1 I P (fun a ω => ∃ b ∈ J a, Q a b ω) hc).trans ?_
  exact Finset.sum_le_sum fun a _ => γ.rem_prob_cover hβ hq0 hq1 (J a) _ (Q a) (fun _ h => h)

end

/-! ## Section 3: Master Remaining-Network Slice Regularity & Adaptive Flow Package -/

set_option maxHeartbeats 1500000 in
/-- Master remaining-network single-slice theorem: combines the `halfZ` component tail, direct
`(2*d - 1)`-subset local sparsity, and adaptive multisource flow duality for `B_tot = occAt ∪ B_rem`. -/
theorem exists_remSliceFlow_package {d : ℕ} (hd3 : 3 ≤ d) (M_nash_in : ℕ) (hMn_gt : 20 * d + 20 < M_nash_in)
    (C₀_in : ℝ) (hC₀_ge : 1 ≤ C₀_in) :
    ∃ rf : RemFlowConsts d, rf.M_nash = M_nash_in ∧ rf.C₀_rem = C₀_in ∧
      ∀ {L N j : ℕ} [NeZero L] {hL : Even L} {hN : 0 < N} {x_pt y_pt : Tor d L} {M' K_jump : ℕ}
        (γ : GoodTraj d L N j hL (by omega) hN x_pt y_pt M' K_jump)
        (hM'_ge : rf.M_sep ≤ M')
        {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
        {A s p' : ℝ} (hA : rf.A₀_rem ≤ A) (hs1 : 1 ≤ s) (hsA : s ≤ A)
        (hLA : 100 * (A + 1) ≤ (L : ℝ)) (hp'0 : 0 ≤ p') (hp'_le : p' ≤ rf.p₀_rem)
        (s_mid : Fin (numLayers d N))
        (B_rem : SwCfg d L N (by omega) → Finset (Tor d L))
        (hB_sub : ∀ ω, B_rem ω ⊆ γ.remBlockedEAt s_mid ω)
        (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (6 * (rf.M_sp : ℝ)) F →
          γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_mid ω) ≤ p' ^ F.card)
        {m : ℕ} (x : Fin m → (Fin d → ℤ))
        (sourceMass : SwCfg d L N (by omega) → Fin m → (Fin d → ℤ) → ℝ)
        (hsrc_reg : ∀ ω i y, sourceMass ω i y ≠ 0 →
          regSliceZ rf.Mstar (liftBlocked (L := L) (x i) (γ.occAt s_mid ∪ B_rem ω)) (x i) A ∧
          rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ γ.occAt s_mid ∪ B_rem ω)
        (hsrc_bounds : ∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
          (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ rf.C₀_rem * s ^ (-(d : ℝ))) ∧
          (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1)
        (Y : SwCfg d L N (by omega) → Tor d L → ℝ),
        let B_tot := fun ω => γ.occAt s_mid ∪ B_rem ω
        let Λ := fun (ω : SwCfg d L N (by omega)) (i : Fin m) (v : Tor d L) =>
          ∑' y : Fin d → ℤ, if redT (L := L) y = v then sourceMass ω i y else 0
        -- (1) Regular-slice failure probability with sharp `(p')^(2*d - 1)` local term!
        (∀ i : Fin m,
          γ.remProb β q (fun ω => ¬ regSliceZ rf.Mstar (liftBlocked (L := L) (x i) (B_tot ω)) (x i) A) ≤
          rf.C_rem * A ^ d * p' ^ (2 * d - 1) + rf.C_rem * Real.exp (-rf.c_rem * A ^ rf.ξ_rem)) ∧
        -- (2) General-`m` energy pairing bound:
        (γ.remExp β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt ((m : ℝ) ^ 2 * rf.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
            γ.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ.remExp β q (fun ω => normSqT (Y ω)))) ∧
        -- (3) Sharp sparse-anchor energy pairing bound (near at scale `s` + far dyadic shells, paper.md L2754):
        (Function.Injective (fun i => redT (L := L) (x i)) →
          (∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
            ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card : ℝ) ≤
              (6 * (rf.M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
          γ.remExp β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt (200 * rf.C_dual * (6 * (rf.M_sp : ℝ)) * (m : ℝ) *
            (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
             A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
             A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) *
            γ.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ.remExp β q (fun ω => normSqT (Y ω)))) := by
  have hd : 0 < d := by omega
  obtain ⟨⟨M_obs, C_obs, A₀_obs, hMobs_gt, hCobs1, hCobsA, hObsDet⟩, hObsProb⟩ :=
    Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion d hd3
  let Mstar := max M_nash_in M_obs
  have hMstar_pos : 1 ≤ Mstar := by omega
  obtain ⟨M_sp, b_sp, p₀_sp, c_sp, C_sp, γ_sp, ξ_sp, _, hMsp_ge, _, _, hp0_pos, hp0_lt1, hc_sp, hC_sp, hγ_sp, hξ_sp, _, hSparse⟩ :=
    Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices d hd3 Mstar 1 hMstar_pos
  -- Stretched-exponential constants for the `halfZ` component tail:
  let c_comp : ℝ := c_sp * (1 / 4 : ℝ) ^ γ_sp
  have hc_comp : 0 < c_comp := by dsimp only [c_comp]; positivity
  let C_comp : ℝ := max (Real.exp (c_comp * (35 : ℝ) ^ γ_sp)) ((17 : ℝ) ^ d * C_sp)
  have hC_comp : 0 < C_comp := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  -- Shell-sum constant for `∑_{r ≥ 0} (2*r + 3)^d * exp(-(c_comp / 2) * (1 + r)^ξ_rem)`:
  let ξ_rem : ℝ := γ_sp / (100 * (d : ℝ))
  have hξ_rem : 0 < ξ_rem := by dsimp only [ξ_rem]; positivity
  let c_reg : ℝ := c_comp / 2
  have hc_reg : 0 < c_reg := by dsimp only [c_reg]; positivity
  obtain ⟨C_sh, hC_sh_pos, hC_sh_bd⟩ := exists_C_exp_neg_rpow_le hc_reg hξ_rem (show (0 : ℝ) ≤ (d : ℝ) + 2 by positivity)
  let C_loc : ℝ := (25 : ℝ) ^ d * ((2 * (Mstar : ℝ) + 1) ^ d) ^ (2 * d - 1)
  let C_tail_tot : ℝ := C_comp * (3 : ℝ) ^ d * C_sh * 2
  let C_rem : ℝ := max C_loc C_tail_tot
  have hC_rem : 0 < C_rem := lt_of_lt_of_le (by dsimp only [C_loc]; positivity) (le_max_left _ _)
  obtain ⟨C_cong, _, _, hCcong, _, _, hCongProb⟩ := hObsProb C_comp c_comp γ_sp hC_comp hc_comp hγ_sp
  obtain ⟨_, hOrthFlow⟩ := Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence d hd3
  obtain ⟨K_flow, hKflow_pos, hFlowDet⟩ := hOrthFlow C_obs hCobs1
  let C₁_flow : ℝ := max 1 (max K_flow C_cong)
  have hC₁_ge : 1 ≤ C₁_flow := le_max_left _ _
  obtain ⟨C_dual, A₀_dual, hCdual_pos, hA₀dual_ge, hDual⟩ :=
    Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality d hd3 C₀_in C₁_flow hC₀_ge hC₁_ge
  let A₀_rem : ℝ := max (max A₀_obs A₀_dual) ((Mstar : ℝ) + 2)
  have hA₀_ge1 : 1 ≤ A₀_rem := le_trans hA₀dual_ge (le_trans (le_max_right _ _) (le_max_left _ _))
  let p₀_rem : ℝ := p₀_sp / (2 : ℝ) ^ d
  have hp₀_pos : 0 < p₀_rem := by dsimp only [p₀_rem]; positivity
  have hp₀_lt1 : p₀_rem < 1 := by
    dsimp only [p₀_rem]
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    exact (div_le_self hp0_pos.le h2d).trans_lt hp0_lt1
  let rf : RemFlowConsts d :=
    { M_nash := M_nash_in, M_obs := M_obs, Mstar := Mstar, M_sp := M_sp,
      M_sep := 2 * Mstar + 32, p₀_rem := p₀_rem, c_rem := c_reg, C_rem := C_rem,
      γ_rem := γ_sp, ξ_rem := ξ_rem, A₀_rem := A₀_rem, C₀_rem := C₀_in, C_dual := C_dual,
      hM_nash := hMn_gt, hM_obs := hMobs_gt, hMstar_nash := le_max_left _ _, hMstar_obs := le_max_right _ _,
      hM_sp := hMsp_ge, hM_sep := le_rfl, hp₀_pos := hp₀_pos, hp₀_lt1 := hp₀_lt1,
      hc_rem := hc_reg, hC_rem := hC_rem, hγ_rem := hγ_sp, hξ_rem := hξ_rem,
      hA₀_rem := hA₀_ge1, hC₀_rem := hC₀_ge, hC_dual := hCdual_pos }
  refine ⟨rf, rfl, rfl, ?_⟩
  intro L N j _ hL hN x_pt y_pt M' K_jump γ hM'_ge β q hβ hq0 hq1 A s p' hA hs1 hsA hLA hp'0 hp'_le
    s_mid B_rem hB_sub hBoot m x sourceMass hsrc_reg hsrc_bounds Y B_tot Λ
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  let μ := γ.remMeasure β q
  have : MeasureTheory.IsProbabilityMeasure μ := γ.remMeasure_isProb hβ hq0 hq1
  have hMsep : 2 * Mstar + 32 ≤ M' := hM'_ge
  have hA_obs : A₀_obs ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA_dual : A₀_dual ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA_Mstar : (Mstar : ℝ) + 2 ≤ A := (le_max_right _ _).trans hA
  have hA1 : 1 ≤ A := hA₀_ge1.trans hA
  have hL100 : 100 ≤ L := by
    have h100 : (100 : ℝ) ≤ (L : ℝ) := by linarith only [hLA,hA1]
    exact_mod_cast h100
  have hp_half_le : (2 : ℝ) ^ d * p' ≤ p₀_sp := by
    have h1 := mul_le_mul_of_nonneg_left hp'_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
    simpa [rf, p₀_rem, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)] using h1
  -- Step 1: For each anchor `i`, prove `B_Z i ω = K_Z i ∪ R_Z i ω` has `K_Z i` separated by `> M'`
  -- and component tail `≤ C_comp * exp(-c_comp * h^γ_sp)` + regular-slice bound!
  let K_Z : Fin m → Finset (Fin d → ℤ) := fun i => liftBlocked (L := L) (x i) (γ.occAt s_mid)
  let R_Z : Fin m → SwCfg d L N hd → Finset (Fin d → ℤ) := fun i ω => liftBlocked (L := L) (x i) (B_rem ω)
  let B_Z : Fin m → SwCfg d L N hd → Finset (Fin d → ℤ) := fun i ω => liftBlocked (L := L) (x i) (B_tot ω)
  have hB_eq_union : ∀ i ω, B_Z i ω = K_Z i ∪ R_Z i ω := fun i ω => by
    ext u; simp [B_Z, K_Z, R_Z, liftBlocked, B_tot, and_or_left]
  have hK_sep : ∀ i, ∀ a ∈ K_Z i, ∀ b ∈ K_Z i, a ≠ b → (M' : ℝ) < rhoZ a b := by
    intro i a ha b hb hab
    have h1 := Finset.mem_filter.mp ha; have h2 := Finset.mem_filter.mp hb
    have hL4 : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
      have hdiv : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hdivR : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiv
      have hL100R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
      push_cast; linarith only [hdivR,hL100R]
    have hlt_a : rhoZ a (x i) < (L : ℝ) / 2 := (mem_cubeZ_iff_rhoZ_le.mp h1.1).trans_lt hL4
    have hlt_b : rhoZ b (x i) < (L : ℝ) / 2 := (mem_cubeZ_iff_rhoZ_le.mp h2.1).trans_lt hL4
    have hred_ne : redT (L := L) a ≠ redT (L := L) b := fun heq => hab (by
      have h1' := liftT_redT (x₀ := x i) hlt_a; have h2' := liftT_redT (x₀ := x i) hlt_b
      rw [← h1', ← h2', heq])
    rcases Finset.mem_image.mp h1.2 with ⟨sa, _, hsa⟩
    rcases Finset.mem_image.mp h2.2 with ⟨sb, _, hsb⟩
    have hsab : sa ≠ sb := fun heq => hred_ne (by rw [← hsa, ← hsb, heq])
    have hsepT := γ.hsep s_mid.castSucc sa sb hsab
    rw [hsa, hsb] at hsepT
    exact hsepT.trans_le (rhoT_redT_le_rhoZ a b)
  -- Pointwise component tail for `B_Z i` via `halfZ` + `hSparse`:
  have hComp_i : ∀ (i : Fin m) (z : Fin d → ℤ) (h : ℝ), 1 ≤ h →
      (μ {ω | z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
        Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
        h ≤ rhoZ w z}).toReal ≤ C_comp * Real.exp (-c_comp * h ^ γ_sp) := by
    intro i z h hh
    by_cases hh35 : h < 35
    · rw [γ.remMeasure_toReal_set hβ hq0 hq1]
      refine (γ.remProb_le_one hβ hq0 hq1 _).trans ?_
      have hexp_ge : 1 ≤ C_comp * Real.exp (-c_comp * h ^ γ_sp) := by
        have hpow : h ^ γ_sp ≤ (35 : ℝ) ^ γ_sp := Real.rpow_le_rpow (zero_le_one.trans hh) hh35.le hγ_sp.le
        have h2 : Real.exp (-c_comp * (35 : ℝ) ^ γ_sp) ≤ Real.exp (-c_comp * h ^ γ_sp) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc_comp.le))
        calc (1 : ℝ) = Real.exp (c_comp * (35 : ℝ) ^ γ_sp) * Real.exp (-c_comp * (35 : ℝ) ^ γ_sp) := by
              rw [← Real.exp_add]; simp
          _ ≤ C_comp * Real.exp (-c_comp * h ^ γ_sp) :=
              mul_le_mul (le_max_left _ _) h2 (Real.exp_pos _).le hC_comp.le
      exact hexp_ge
    · push Not at hh35
      let H_Z : SwCfg d L N hd → Finset (Fin d → ℤ) := fun ω => (R_Z i ω).image halfZ
      have hH_sp := (hSparse (SwCfg d L N hd) μ H_Z ((2 : ℝ) ^ d * p') (fun _ => trivial) (by positivity) hp_half_le
        (fun F hF => by
          rw [γ.remMeasure_toReal_set hβ hq0 hq1]
          exact γ.remProb_halfZ_subset_le hβ hq0 hq1 hp'0 hL100 s_mid B_rem hB_sub hMsp_ge hBoot (x i) F hF)).1
      rw [γ.remMeasure_toReal_set hβ hq0 hq1]
      have hcov : ∀ ω : SwCfg d L N hd,
          (z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
            Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧ h ≤ rhoZ w z) →
          ∃ u₀ ∈ cubeZ z 8, halfZ u₀ ∈ H_Z ω ∧ ∃ w' ∈ H_Z ω,
            Relation.ReflTransGen (fun a b => a ∈ H_Z ω ∧ b ∈ H_Z ω ∧ rhoZ a b ≤ 8) (halfZ u₀) w' ∧
            h / 4 ≤ rhoZ w' (halfZ u₀) := by
        intro ω ⟨_, w, _, hpath, hhw⟩
        rw [hB_eq_union i ω] at hpath
        have hsep8 : ∀ a ∈ K_Z i, ∀ b ∈ K_Z i, a ≠ b → (8 : ℝ) < rhoZ a b := fun a ha b hb hab =>
          lt_of_lt_of_le (by exact_mod_cast (show 8 < M' by omega))
            (hK_sep i a ha b hb hab).le
        rcases step8_union_to_halfZ hsep8 hpath with rfl | ⟨u₀, hu0, u₁, hu1, hd0, hd1, hhp⟩
        · rw [rhoZ_self] at hhw; linarith only [hh35,hhw]
        · refine ⟨u₀, mem_cubeZ_iff_rhoZ_le.mpr (by exact_mod_cast hd0), Finset.mem_image.mpr ⟨u₀, hu0, rfl⟩,
            halfZ u₁, Finset.mem_image.mpr ⟨u₁, hu1, rfl⟩, hhp, ?_⟩
          have ht1 := rhoZ_tri w u₁ u₀; have ht2 := rhoZ_tri w u₀ z
          have hdist : h - 16 ≤ rhoZ u₁ u₀ := by
            have := rhoZ_symm u₁ w; have := rhoZ_symm u₀ z; linarith only [hd0,hd1,ht1,ht2,hhw,rhoZ_symm u₁ w,rhoZ_symm u₀ z]
          have h2h := rhoZ_le_two_halfZ_add_one u₁ u₀
          linarith only [hh35,hdist,h2h]
      calc γ.remProb β q _ ≤ ∑ u₀ ∈ cubeZ z 8, γ.remProb β q (fun ω => halfZ u₀ ∈ H_Z ω ∧ ∃ w' ∈ H_Z ω,
              Relation.ReflTransGen (fun a b => a ∈ H_Z ω ∧ b ∈ H_Z ω ∧ rhoZ a b ≤ 8) (halfZ u₀) w' ∧
              h / 4 ≤ rhoZ w' (halfZ u₀)) := by
            exact γ.rem_prob_cover hβ hq0 hq1 _ _ _ hcov
        _ ≤ ∑ _u₀ ∈ cubeZ z 8, C_sp * Real.exp (-c_sp * (h / 4) ^ γ_sp) := Finset.sum_le_sum fun u₀ _ => by
            rw [← γ.remMeasure_toReal_set hβ hq0 hq1]; exact hH_sp (halfZ u₀) (h / 4) (by linarith only [hh35])
        _ = ((cubeZ z 8).card : ℝ) * (C_sp * Real.exp (-c_sp * (h / 4) ^ γ_sp)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((17 : ℝ) ^ d * C_sp) * Real.exp (-c_comp * h ^ γ_sp) := by
            rw [card_cubeZ]; push_cast
            have hdiv : (h / 4) ^ γ_sp = (1 / 4 : ℝ) ^ γ_sp * h ^ γ_sp := by
              rw [show h / 4 = (1 / 4 : ℝ) * h by ring, Real.mul_rpow (by norm_num) (zero_le_one.trans hh)]
            rw [hdiv]; dsimp only [c_comp]; ring_nf
        _ ≤ C_comp * Real.exp (-c_comp * h ^ γ_sp) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Regular-slice failure probability for each anchor `i`:
  have hReg_i : ∀ i : Fin m,
      γ.remProb β q (fun ω => ¬ regSliceZ Mstar (B_Z i ω) (x i) A) ≤
      C_rem * A ^ d * p' ^ (2 * d - 1) + C_rem * Real.exp (-c_reg * A ^ ξ_rem) := by
    intro i
    -- Split into local-sparsity failure + far-component failure:
    have hsplit : γ.remProb β q (fun ω => ¬ regSliceZ Mstar (B_Z i ω) (x i) A) ≤
        γ.remProb β q (fun ω => ∃ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A ∧
          2 * d ≤ ((B_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card) +
        γ.remProb β q (fun ω => ∃ z ∈ B_Z i ω, 10 * A < rhoZ z (x i) ∧ ∃ w ∈ B_Z i ω,
          Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
          (1 + rhoZ z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) := by
      unfold remProb; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro ω _
      have hm := γ.remMass_nonneg hβ hq0 hq1 ω
      by_cases hr : regSliceZ Mstar (B_Z i ω) (x i) A
      · simp only [hr, not_true_eq_false, ite_false]; split_ifs <;> linarith
      · simp only [hr, not_false_eq_true, ite_true]
        unfold regSliceZ at hr; push Not at hr
        by_cases h1 : ∃ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A ∧
            2 * d ≤ ((B_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card
        · simp only [h1, ite_true]; split_ifs <;> linarith
        · have h2 : ∃ z ∈ B_Z i ω, 10 * A < rhoZ z (x i) ∧ ∃ w ∈ B_Z i ω,
              Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
              (1 + rhoZ z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z := by
            push Not at h1; exact hr (fun z hz => h1 z hz)
          simp only [h1, h2, ite_false, ite_true, zero_add, le_rfl]
    -- Part A: Local sparsity via direct `(2*d - 1)`-subset union bound!
    have hLoc : γ.remProb β q (fun ω => ∃ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A ∧
          2 * d ≤ ((B_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card) ≤
        C_loc * A ^ d * p' ^ (2 * d - 1) := by
      set R_loc : ℕ := Nat.ceil (11 * A)
      have hK_atmost1 : ∀ z : Fin d → ℤ, ((K_Z i).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card ≤ 1 := by
        intro z; rw [Finset.card_le_one]; intro a ha b hb
        by_contra hab
        have h1 := (Finset.mem_filter.mp ha); have h2 := (Finset.mem_filter.mp hb)
        have htri := rhoZ_tri a z b; rw [rhoZ_symm z b] at htri
        have hsep := hK_sep i a h1.1 b h2.1 hab
        have hM2 : (2 * (Mstar : ℝ)) < (M' : ℝ) := by have := rf.hM_sep; exact_mod_cast (show 2 * Mstar < M' by omega)
        linarith only [htri,hsep,h1.2,h2.2,hM2]
      have hcov_loc : ∀ ω, (∃ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A ∧
            2 * d ≤ ((B_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card) →
          ∃ z ∈ cubeZ (x i) R_loc, ∃ F ∈ (cubeZ z Mstar).powersetCard (2 * d - 1),
            F ⊆ R_Z i ω := by
        intro ω ⟨z, hzA, hcard⟩
        have hz_cube : z ∈ cubeZ (x i) R_loc := mem_cubeZ_iff_rhoZ_le.mpr (hzA.trans (Nat.le_ceil _))
        have hRcard : 2 * d - 1 ≤ ((R_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card := by
          have hun : (B_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ)) =
              (K_Z i).filter (fun w => rhoZ w z ≤ (Mstar : ℝ)) ∪
              (R_Z i ω).filter (fun w => rhoZ w z ≤ (Mstar : ℝ)) := by rw [hB_eq_union, Finset.filter_union]
          rw [hun] at hcard
          have hle := hcard.trans (Finset.card_union_le _ _)
          have := hK_atmost1 z; omega
        obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hRcard
        refine ⟨z, hz_cube, F, Finset.mem_powersetCard.mpr ⟨fun w hw => mem_cubeZ_iff_rhoZ_le.mpr (Finset.mem_filter.mp (hFsub hw)).2, hFcard⟩,
          fun w hw => (Finset.mem_filter.mp (hFsub hw)).1⟩
      have hF_prob : ∀ z ∈ cubeZ (x i) R_loc, ∀ F ∈ (cubeZ z Mstar).powersetCard (2 * d - 1),
          γ.remProb β q (fun ω => F ⊆ R_Z i ω) ≤ p' ^ (2 * d - 1) := by
        intro z hz F hF
        obtain ⟨hFsub, hFcard⟩ := Finset.mem_powersetCard.mp hF
        have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
        have hF_in_big : F ⊆ cubeZ (x i) (L / 4 + 2) := by
          intro w hw; rw [mem_cubeZ_iff_rhoZ_le]
          have h1 := mem_cubeZ_iff_rhoZ_le.mp (hFsub hw)
          have h2 := mem_cubeZ_iff_rhoZ_le.mp hz
          have htri := rhoZ_tri w z (x i)
          have hRloc : (R_loc : ℝ) ≤ 11 * A + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have hL4 : (L : ℝ) / 4 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
            have : L < 4 * (L / 4 + 1) := by omega
            have : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at this ⊢; linarith only [this]
          linarith only [h1,h2,htri,hRloc,hL4,hLA,hA1,hA_Mstar]
        have hF_sp : ∀ u : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
            ((F.filter (fun w => rhoZ w u ≤ r)).card : ℝ) ≤ (2 * (M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100) := by
          intro u r hr
          have h1 : ((F.filter (fun w => rhoZ w u ≤ r)).card : ℝ) ≤ (2 * d - 1 : ℕ) := by
            rw [← hFcard]; exact_mod_cast Finset.card_filter_le F _
          have h2 : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (M_sp : ℝ) := by exact_mod_cast (show 2 * d - 1 ≤ 2 * M_sp by omega)
          have h3 : 1 ≤ (1 + r) ^ ((1 : ℝ) / 100) := Real.one_le_rpow (by linarith only [hr]) (by norm_num)
          nlinarith only [h1, h2, h3]
        obtain ⟨hcard_eq, hspT⟩ := sparseT_image_of_sparseZ hL100 (x i) (by positivity : (0 : ℝ) ≤ 2 * (M_sp : ℝ)) F hF_in_big hF_sp
        have hspT' : sparseT (6 * (M_sp : ℝ)) (F.image (redT (L := L))) := fun u r hr => by
          simpa [show 3 * (2 * (M_sp : ℝ)) = 6 * (M_sp : ℝ) by ring] using hspT u r hr
        have hmono := γ.remProb_mono hβ hq0 hq1 (P := fun ω => F ⊆ R_Z i ω) (fun ω hω => show F.image (redT (L := L)) ⊆ γ.remBlockedEAt s_mid ω from
          fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩; exact hB_sub ω (Finset.mem_filter.mp (hω hw)).2)
        exact hmono.trans (by rw [← hFcard, ← hcard_eq]; exact hBoot _ (hFne.image _) hspT')
      have hcard_Rloc : ((cubeZ (x i) R_loc).card : ℝ) ≤ (25 : ℝ) ^ d * A ^ d := by
        rw [card_cubeZ]; push_cast
        have h1 : (2 * (R_loc : ℝ) + 1) ≤ 25 * A := by
          have : (R_loc : ℝ) ≤ 11 * A + 1 := (Nat.ceil_lt_add_one (by positivity)).le; linarith only [this,hA1]
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 d
      have hcard_pow : ∀ z : Fin d → ℤ, (((cubeZ z Mstar).powersetCard (2 * d - 1)).card : ℝ) ≤
          ((2 * (Mstar : ℝ) + 1) ^ d) ^ (2 * d - 1) := fun z => by
        rw [Finset.card_powersetCard, card_cubeZ]
        have hch : Nat.choose ((2 * Mstar + 1) ^ d) (2 * d - 1) ≤ ((2 * Mstar + 1) ^ d) ^ (2 * d - 1) :=
          Nat.choose_le_pow _ _
        exact_mod_cast hch
      calc γ.remProb β q _ ≤ ∑ z ∈ cubeZ (x i) R_loc, ∑ F ∈ (cubeZ z Mstar).powersetCard (2 * d - 1),
              γ.remProb β q (fun ω => F ⊆ R_Z i ω) := by
            exact γ.rem_prob_cover_two hβ hq0 hq1 _ _ _ _ hcov_loc
        _ ≤ ∑ z ∈ cubeZ (x i) R_loc, ∑ _F ∈ (cubeZ z Mstar).powersetCard (2 * d - 1), p' ^ (2 * d - 1) :=
            Finset.sum_le_sum (fun z hz => Finset.sum_le_sum (fun F hF => hF_prob z hz F hF))
        _ ≤ ∑ _z ∈ cubeZ (x i) R_loc, ((2 * (Mstar : ℝ) + 1) ^ d) ^ (2 * d - 1) * p' ^ (2 * d - 1) :=
            Finset.sum_le_sum (fun z _ => by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcard_pow z) (pow_nonneg hp'0 _))
        _ = ((cubeZ (x i) R_loc).card : ℝ) * (((2 * (Mstar : ℝ) + 1) ^ d) ^ (2 * d - 1) * p' ^ (2 * d - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((25 : ℝ) ^ d * A ^ d) * (((2 * (Mstar : ℝ) + 1) ^ d) ^ (2 * d - 1) * p' ^ (2 * d - 1)) :=
            mul_le_mul_of_nonneg_right hcard_Rloc (by positivity)
        _ = C_loc * A ^ d * p' ^ (2 * d - 1) := by dsimp only [C_loc]; ring
    -- Part B: Far-component failure via shell sum over `r ∈ [⌊10*A⌋, L/4 + 2]`, independent of `L`!
    have hFar : γ.remProb β q (fun ω => ∃ z ∈ B_Z i ω, 10 * A < rhoZ z (x i) ∧ ∃ w ∈ B_Z i ω,
          Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
          (1 + rhoZ z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) ≤
        C_tail_tot * Real.exp (-c_reg * A ^ ξ_rem) := by
      set r_min : ℕ := Nat.floor (10 * A)
      set r_max : ℕ := L / 4 + 2
      have hcov_far : ∀ ω, (∃ z ∈ B_Z i ω, 10 * A < rhoZ z (x i) ∧ ∃ w ∈ B_Z i ω,
            Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
            (1 + rhoZ z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) →
          ∃ r ∈ Finset.Icc r_min r_max, ∃ z ∈ cubeZ (x i) (r + 1),
            z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
              Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
              (1 + (r : ℝ)) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z := by
        intro ω ⟨z, hzB, hz10, w, hwB, hpath, hgt⟩
        have hz_cube := (Finset.mem_filter.mp hzB).1
        have hz_le := mem_cubeZ_iff_rhoZ_le.mp hz_cube
        set r := Nat.floor (rhoZ z (x i))
        have hr_min : r_min ≤ r := Nat.floor_mono hz10.le
        have hr_max : r ≤ r_max := Nat.floor_le_of_le hz_le
        have hrz_ge : (r : ℝ) ≤ rhoZ z (x i) := Nat.floor_le (rhoZ_nonneg _ _)
        have hrz_lt : rhoZ z (x i) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
        refine ⟨r, Finset.mem_Icc.mpr ⟨hr_min, hr_max⟩, z,
          mem_cubeZ_iff_rhoZ_le.mpr (by push_cast; exact hrz_lt.le), hzB, w, hwB, hpath, ?_⟩
        exact (Real.rpow_le_rpow (by positivity) (by linarith only [hrz_ge]) (by positivity)).trans hgt.le
      have hshell_le : ∀ r ∈ Finset.Icc r_min r_max,
          (∑ z ∈ cubeZ (x i) (r + 1), γ.remProb β q (fun ω => z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
            Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
            (1 + (r : ℝ)) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z)) ≤
          C_comp * (3 : ℝ) ^ d * C_sh * Real.exp (-c_reg * A ^ ξ_rem) * ((r : ℝ) + 1) ^ (-(2 : ℝ)) := by
        intro r hr
        have hr_ge : A ≤ (r : ℝ) + 1 := by
          have h1 : (r_min : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          have h2 : 10 * A < (r_min : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith only [h1,h2,hA1]
        have hh1 : 1 ≤ (1 + (r : ℝ)) ^ ((1 : ℝ) / (100 * (d : ℝ))) :=
          Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
        have hpow_eq : ((1 + (r : ℝ)) ^ ((1 : ℝ) / (100 * (d : ℝ)))) ^ γ_sp = ((r : ℝ) + 1) ^ ξ_rem := by
          rw [← Real.rpow_mul (by positivity), show (1 : ℝ) / (100 * (d : ℝ)) * γ_sp = ξ_rem by dsimp only [ξ_rem]; ring,
            show (1 : ℝ) + (r : ℝ) = (r : ℝ) + 1 by ring]
        have hexp_split : Real.exp (-c_comp * ((r : ℝ) + 1) ^ ξ_rem) ≤
            Real.exp (-c_reg * A ^ ξ_rem) * (C_sh * ((r : ℝ) + 1) ^ (-((d : ℝ) + 2))) := by
          have h1 : Real.exp (-c_comp * ((r : ℝ) + 1) ^ ξ_rem) =
              Real.exp (-c_reg * ((r : ℝ) + 1) ^ ξ_rem) * Real.exp (-c_reg * ((r : ℝ) + 1) ^ ξ_rem) := by
            rw [← Real.exp_add]; congr 1; dsimp only [c_reg]; ring
          rw [h1]
          apply mul_le_mul
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (Real.rpow_le_rpow (zero_le_one.trans hA1) hr_ge hξ_rem.le) (neg_nonpos.mpr hc_reg.le))
          · exact hC_sh_bd ((r : ℝ) + 1) (by linarith only [Nat.cast_nonneg (α := ℝ) r])
          · exact (Real.exp_pos _).le
          · exact (Real.exp_pos _).le
        have hcard_le : ((cubeZ (x i) (r + 1)).card : ℝ) ≤ (3 : ℝ) ^ d * ((r : ℝ) + 1) ^ d := by
          rw [card_cubeZ]; push_cast; rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) r]) d
        calc ∑ z ∈ cubeZ (x i) (r + 1), _
            ≤ ∑ _z ∈ cubeZ (x i) (r + 1), C_comp * Real.exp (-c_comp * ((r : ℝ) + 1) ^ ξ_rem) :=
              Finset.sum_le_sum fun z _ => by
                rw [← γ.remMeasure_toReal_set hβ hq0 hq1, ← hpow_eq]; exact hComp_i i z _ hh1
          _ = ((cubeZ (x i) (r + 1)).card : ℝ) * (C_comp * Real.exp (-c_comp * ((r : ℝ) + 1) ^ ξ_rem)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((3 : ℝ) ^ d * ((r : ℝ) + 1) ^ d) * (C_comp * (Real.exp (-c_reg * A ^ ξ_rem) *
                (C_sh * ((r : ℝ) + 1) ^ (-((d : ℝ) + 2))))) :=
              mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hexp_split hC_comp.le) (by positivity) (by positivity)
          _ = C_comp * (3 : ℝ) ^ d * C_sh * Real.exp (-c_reg * A ^ ξ_rem) *
                (((r : ℝ) + 1) ^ d * ((r : ℝ) + 1) ^ (-((d : ℝ) + 2))) := by ring
          _ = _ := by
              congr 1; rw [← Real.rpow_natCast ((r : ℝ) + 1) d, ← Real.rpow_add (by positivity)]
              congr 1; ring
      -- Bound `∑_{r ∈ Icc r_min r_max} (r + 1)^(-2) ≤ 2`:
      have hinv2_sum : ∑ r ∈ Finset.Icc r_min r_max, ((r : ℝ) + 1) ^ (-(2 : ℝ)) ≤ 2 := by
        have hsub : Finset.Icc r_min r_max ⊆ Finset.range (r_max + 1) := fun r hr =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
        have htele : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ (-(2 : ℝ)) ≤ 2 - 2 / ((n : ℝ) + 1) := by
          intro n; induction n with
          | zero => norm_num
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hterm : ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ 2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
              rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
              have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              push_cast
              rw [inv_eq_one_div, show (n : ℝ) + 1 + 1 = n + 2 by ring]
              field_simp
              nlinarith only [h1, Nat.cast_nonneg (α := ℝ) n]
            linarith only [ih, hterm]
        exact (htele (r_max + 1)).trans (sub_le_self _ (by positivity))
      calc γ.remProb β q _ ≤ ∑ r ∈ Finset.Icc r_min r_max, ∑ z ∈ cubeZ (x i) (r + 1),
              γ.remProb β q (fun ω => z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
                Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
                (1 + (r : ℝ)) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z) := by
            exact γ.rem_prob_cover_two hβ hq0 hq1 _ _ _ _ hcov_far
        _ ≤ ∑ r ∈ Finset.Icc r_min r_max, C_comp * (3 : ℝ) ^ d * C_sh * Real.exp (-c_reg * A ^ ξ_rem) * ((r : ℝ) + 1) ^ (-(2 : ℝ)) :=
            Finset.sum_le_sum hshell_le
        _ = C_comp * (3 : ℝ) ^ d * C_sh * Real.exp (-c_reg * A ^ ξ_rem) * ∑ r ∈ Finset.Icc r_min r_max, ((r : ℝ) + 1) ^ (-(2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_comp * (3 : ℝ) ^ d * C_sh * Real.exp (-c_reg * A ^ ξ_rem) * 2 :=
            mul_le_mul_of_nonneg_left hinv2_sum (by positivity)
        _ = C_tail_tot * Real.exp (-c_reg * A ^ ξ_rem) := by dsimp only [C_tail_tot]; ring
    calc γ.remProb β q (fun ω => ¬ regSliceZ Mstar (B_Z i ω) (x i) A)
        ≤ C_loc * A ^ d * p' ^ (2 * d - 1) + C_tail_tot * Real.exp (-c_reg * A ^ ξ_rem) :=
          hsplit.trans (sum_mono_pair hLoc hFar)
      _ ≤ C_rem * A ^ d * p' ^ (2 * d - 1) + C_rem * Real.exp (-c_reg * A ^ ξ_rem) :=
          sum_mono_pair (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  -- Step 2: Deterministic obstacle routing + `TothFilledObstaclesAndDetourCongestion` + `TothAdaptiveMultisourceFlowsAndDuality`!
  let E := (Fin d → ℤ) × Fin d
  let edgeTip : E → (Fin d → ℤ) := fun e => Function.update e.1 e.2 (e.1 e.2 + 1)
  let nnZ : (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun u v => ∑ k : Fin d, (u k - v k).natAbs = 1
  let compZ : Finset (Fin d → ℤ) → (Fin d → ℤ) → Set (Fin d → ℤ) := fun B z =>
    {w : Fin d → ℤ | w ∈ B ∧ Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ rhoZ u v ≤ 8) z w}
  let connZ : Set (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun S =>
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ nnZ u v)
  let fillDZ : Finset (Fin d → ℤ) → (Fin d → ℤ) → Set (Fin d → ℤ) := fun B z =>
    let D := {w : Fin d → ℤ | ∃ u ∈ compZ B z, rhoZ w u ≤ 4}
    D ∪ {w : Fin d → ℤ | w ∉ D ∧ Set.Finite {v : Fin d → ℤ | v ∉ D ∧ connZ Dᶜ w v}}
  let maxFamZ : Finset (Fin d → ℤ) → Set (Set (Fin d → ℤ)) := fun B =>
    {H ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ B, H = fillDZ B z} |
      ∀ K ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ B, H = fillDZ B z}, H ⊆ K → K ⊆ H}
  let uses_fn : (E → ℕ) → (E → ℕ → Fin d → ℤ) → E → E → Prop := fun n r e a =>
    ∃ k < n a, (r a k = e.1 ∧ r a (k + 1) = edgeTip e) ∨ (r a k = edgeTip e ∧ r a (k + 1) = e.1)
  have hDet_ex : ∀ B : Finset (Fin d → ℤ),
      ∃ (ψ : (Fin d → ℤ) → (Fin d → ℤ)) (n : E → ℕ) (r : E → ℕ → Fin d → ℤ),
        (∀ y : Fin d → ℤ, (∀ H ∈ maxFamZ B, y ∉ H) → ψ y = y) ∧
        (∀ e : E, r e 0 = ψ e.1 ∧ r e (n e) = ψ (edgeTip e) ∧
          (∀ k ≤ n e, r e k ∉ B) ∧ (∀ k < n e, nnZ (r e k) (r e (k + 1))) ∧ Set.InjOn (r e) (Set.Iic (n e))) ∧
        (∀ a : E, ∀ k ≤ n a, r a k = a.1 ∨ r a k = edgeTip a ∨
          ∃ H ∈ maxFamZ B, (a.1 ∈ H ∨ edgeTip a ∈ H) ∧ ∃ z ∈ H, rhoZ (r a k) z ≤ 2) ∧
        (∀ e : E, Set.Finite {a : E | uses_fn n r e a}) ∧
        (∀ (x₀ : Fin d → ℤ) (A' : ℝ), A₀_obs ≤ A' →
          (∀ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A' → (B.filter (fun w => rhoZ w z ≤ (M_obs : ℝ))).card < 2 * d) →
          (∀ z ∈ B, 10 * A' < rhoZ z x₀ → ∀ w ∈ compZ B z, rhoZ w z ≤ (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ)))) →
          (∀ y ∉ B, rhoZ y x₀ ≤ A' → ∃ l : ℕ, ∃ f : ℕ → Fin d → ℤ,
            f 0 = y ∧ f l = ψ y ∧ (l : ℝ) ≤ C_obs ∧
            (∀ k ≤ l, f k ∉ B ∧ rhoZ (f k) y ≤ C_obs) ∧ ∀ k < l, nnZ (f k) (f (k + 1))) ∧
          (∀ e : E, rhoZ e.1 x₀ ≤ 4 * A' → (Nat.card {a : E // uses_fn n r e a} : ℝ) ≤ C_obs) ∧
          ∀ (e a : E) (y : Fin d → ℤ), uses_fn n r e a → rhoZ y x₀ ≤ A' →
            (rhoZ e.1 x₀ ≤ 4 * A' → 1 + rhoZ e.1 y ≤ C_obs * (1 + rhoZ a.1 y)) ∧
            (4 * A' < rhoZ e.1 x₀ → 1 + rhoZ e.1 x₀ ≤ C_obs * (1 + rhoZ a.1 y))) := fun B => by
    obtain ⟨_, _, _, ψ, n, r, _, _, hψ_id, _, hr_prop, hnear, hfin_u, hreg_d⟩ := hObsDet B
    exact ⟨ψ, n, r, hψ_id, hr_prop, hnear, hfin_u, hreg_d⟩
  let detB := fun B : Finset (Fin d → ℤ) => Classical.choose (hDet_ex B)
  let detN := fun B : Finset (Fin d → ℤ) => Classical.choose (Classical.choose_spec (hDet_ex B))
  let detR := fun B : Finset (Fin d → ℤ) => Classical.choose (Classical.choose_spec (Classical.choose_spec (hDet_ex B)))
  have hDetB := fun B : Finset (Fin d → ℤ) => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hDet_ex B)))
  let ψ_f : Fin m → SwCfg d L N hd → (Fin d → ℤ) → (Fin d → ℤ) := fun i ω => detB (B_Z i ω)
  let n_f : Fin m → SwCfg d L N hd → E → ℕ := fun i ω => detN (B_Z i ω)
  let r_f : Fin m → SwCfg d L N hd → E → ℕ → Fin d → ℤ := fun i ω => detR (B_Z i ω)
  let Z_cong : SwCfg d L N hd → Fin m → E → ℝ := fun ω i e => 1 + (Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} : ℝ)
  have hZ_bound : ∀ (i : Fin m) (e : E),
      MeasureTheory.Integrable (fun ω => (Z_cong ω i e) ^ 2) μ ∧
      (∀ ω, 0 ≤ Z_cong ω i e) ∧ (∫ ω, (Z_cong ω i e) ^ 2 ∂μ) ≤ C₁_flow := by
    intro i e
    have hcp := (hCongProb (SwCfg d L N hd) μ (B_Z i) (n_f i) (r_f i) (fun _ => trivial) (fun _ _ => trivial)
      (fun z h hh => by
        have hset : {ω | z ∈ B_Z i ω ∧ ∃ w ∈ compZ (B_Z i ω) z, h ≤ rhoZ w z} =
            {ω | z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
              Relation.ReflTransGen (fun u v => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧ h ≤ rhoZ w z} := by
          ext ω; simp [compZ, and_assoc]
        change (μ {ω | z ∈ B_Z i ω ∧ ∃ w ∈ compZ (B_Z i ω) z, h ≤ rhoZ w z}).toReal ≤ _
        rw [hset]; exact hComp_i i z h hh)
      (fun ω => (hDetB (B_Z i ω)).2.2.1)
      (fun ω e' => ((hDetB (B_Z i ω)).2.1 e').2.2.2.2)
      (fun ω e' => ((hDetB (B_Z i ω)).2.1 e').2.2.2.1)
      (fun ω e' => by
        by_cases hH : ∃ H ∈ maxFamZ (B_Z i ω), e'.1 ∈ H
        · exact Or.inr hH
        · exact Or.inl (((hDetB (B_Z i ω)).2.1 e').1.trans ((hDetB (B_Z i ω)).1 e'.1 (fun H hHm heH => hH ⟨H, hHm, heH⟩))))
      (fun ω e' => by
        by_cases hH : ∃ H ∈ maxFamZ (B_Z i ω), edgeTip e' ∈ H
        · exact Or.inr hH
        · exact Or.inl (((hDetB (B_Z i ω)).2.1 e').2.1.trans ((hDetB (B_Z i ω)).1 (edgeTip e') (fun H hHm heH => hH ⟨H, hHm, heH⟩))))).2 e
    exact ⟨γ.remMeasure_integrable hβ hq0 hq1 _, fun ω => by unfold Z_cong; positivity,
      hcp.2.2.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  let sign_fn : E → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun e u v =>
    if u = e.1 ∧ v = edgeTip e then 1 else if v = e.1 ∧ u = edgeTip e then -1 else 0
  let signedUse_fn : (E → ℕ) → (E → ℕ → Fin d → ℤ) → E → E → ℝ := fun n r e b =>
    ∑ k ∈ Finset.range (n b), sign_fn e (r b k) (r b (k + 1))
  let F_orth : (Fin d → ℤ) → E → ℝ := fun y e =>
    if ∀ k, y k ≤ e.1 k then
      let n := ∑ k, (e.1 k - y k).toNat
      (((e.1 e.2 - y e.2).toNat + 1 : ℕ) : ℝ) / ((n + d : ℕ) : ℝ) / ((Nat.choose (n + d - 1) (d - 1) : ℕ) : ℝ)
    else 0
  have hK_exists : ∀ (ω : SwCfg d L N hd) (i : Fin m) (y : Fin d → ℤ),
      sourceMass ω i y ≠ 0 →
      ∃ K : E → ℝ,
        (∀ z : Fin d → ℤ, (∑ k : Fin d, (K (z, k) - K (Function.update z k (z k - 1), k))) = if z = y then 1 else 0) ∧
        (∀ e : E, rhoZ e.1 (x i) ≤ 4 * A → |K e| ≤ C₁_flow * (1 + rhoZ e.1 y) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : E, 4 * A < rhoZ e.1 (x i) → |K e| ≤ C₁_flow * Z_cong ω i e * (1 + rhoZ e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : E, ‖fun k : Fin d => ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)‖ ≤ (L : ℝ) / 4 →
          redT (L := L) e.1 ∈ B_tot ω ∨ redT (L := L) (edgeTip e) ∈ B_tot ω → K e = 0) := by
    intro ω i y hy_nz
    obtain ⟨hreg, hyA, hy_nb⟩ := hsrc_reg ω i y hy_nz
    have hsp_Mobs : ∀ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A →
        ((B_Z i ω).filter (fun w => rhoZ w z ≤ (M_obs : ℝ))).card < 2 * d := fun z hz =>
      lt_of_le_of_lt (Finset.card_le_card fun w hw => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans (by exact_mod_cast (le_max_right M_nash_in M_obs))⟩)
        (hreg.1 z hz)
    have hRegDet := (hDetB (B_Z i ω)).2.2.2.2 (x i) A hA_obs hsp_Mobs (fun z hz hgt w hw => hreg.2 z hz hgt w hw.1 hw.2)
    have hy_notBZ : y ∉ B_Z i ω := fun h => hy_nb (Finset.mem_filter.mp h).2
    obtain ⟨l, b_path, hb0, hbl, hlC, hb_in, hb_nn⟩ := hRegDet.1 y hy_notBZ hyA
    have hsigned_imp_uses : ∀ e a : E, signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0 → uses_fn (n_f i ω) (r_f i ω) e a := by
      intro e a hne; by_contra hnu; apply hne; apply Finset.sum_eq_zero; intro k hk
      have hno : ¬ ((r_f i ω a k = e.1 ∧ r_f i ω a (k + 1) = edgeTip e) ∨ (r_f i ω a k = edgeTip e ∧ r_f i ω a (k + 1) = e.1)) :=
        fun h => hnu ⟨k, Finset.mem_range.mp hk, h⟩
      rw [not_or] at hno; simp [sign_fn, hno.1, show ¬ (r_f i ω a (k + 1) = e.1 ∧ r_f i ω a k = edgeTip e) from fun h => hno.2 ⟨h.2, h.1⟩]
    have hcard_signed_le : ∀ e : E,
        Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} ≤ Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} := by
      intro e; have : Finite {a : E // uses_fn (n_f i ω) (r_f i ω) e a} := Set.Finite.to_subtype ((hDetB (B_Z i ω)).2.2.2.1 e)
      exact Nat.card_le_card_of_injective
        (fun a : {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} => ⟨a.1, hsigned_imp_uses e a.1 a.2⟩)
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hψ_fin : ∀ z : Fin d → ℤ, Set.Finite {w : Fin d → ℤ | ψ_f i ω w = z} := fun z =>
      ((Set.finite_singleton z).union ((B_Z i ω).finite_toSet.biUnion (fun u hu => ((hObsDet (B_Z i ω)).1 u hu).2.1))).subset fun w hw => by
        by_cases hzw : w = z; · exact Or.inl hzw
        · right; by_contra hnone; apply (show ψ_f i ω w ≠ w from fun h => hzw (h.symm.trans hw))
          exact (hDetB (B_Z i ω)).1 w (fun H hHm hwH => by obtain ⟨⟨u, hu, rfl⟩, _⟩ := hHm; exact hnone (Set.mem_biUnion hu hwH))
    have hFlow := hFlowDet (B_Z i ω) (x i) y A (ψ_f i ω) (n_f i ω) (r_f i ω) l b_path
      (hCobsA.trans hA_obs) hyA hy_notBZ hψ_fin (hDetB (B_Z i ω)).2.1
      (fun e => ((hDetB (B_Z i ω)).2.2.2.1 e).subset (fun a ha => hsigned_imp_uses e a ha))
      hb0 hbl hlC hb_in hb_nn
      (fun e he => (Nat.cast_le.mpr (hcard_signed_le e)).trans (hRegDet.2.1 e he))
      (fun e a ha => hRegDet.2.2 e a y (hsigned_imp_uses e a ha) hyA)
    let K : E → ℝ := fun e => (∑' a : E, F_orth y a * signedUse_fn (n_f i ω) (r_f i ω) e a) +
      ∑ k ∈ Finset.range l, sign_fn e (b_path k) (b_path (k + 1))
    refine ⟨K, hFlow.1, ?_, ?_, ?_⟩
    · intro e he; exact (hFlow.2.2.1 e he).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith only [norm_nonneg (fun k : Fin d => (e.1 k : ℝ) - (y k : ℝ))]) _))
    · intro e he
      have hZ_le : 1 + (Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} : ℝ) ≤ Z_cong ω i e := by
        unfold Z_cong; have : (Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} : ℝ) ≤
            (Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} : ℝ) := Nat.cast_le.mpr (hcard_signed_le e)
        linarith only [this]
      exact (hFlow.2.2.2 e he).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hZ_le (by positivity) (by positivity))
        (Real.rpow_nonneg (by linarith only [norm_nonneg (fun k : Fin d => (e.1 k : ℝ) - (x i k : ℝ))]) _))
    · intro e hmid hblk
      have hend : ∀ u : Fin d → ℤ, (∀ k, |(u k : ℝ) - ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2| ≤ 1 / 2) → u ∈ cubeZ (x i) (L / 4 + 2) := by
        intro u hu; rw [mem_cubeZ_iff_rhoZ_le]; unfold rhoZ; rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]; intro k
        have hm := norm_le_pi_norm (fun t : Fin d => ((e.1 t : ℝ) + (edgeTip e t : ℝ)) / 2 - (x i t : ℝ)) k
        rw [Real.norm_eq_abs] at hm ⊢
        have htri : |(u k : ℝ) - (x i k : ℝ)| ≤ |(u k : ℝ) - ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2| +
            |((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)| := by
          have : (u k : ℝ) - (x i k : ℝ) = ((u k : ℝ) - ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2) +
              (((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)) := by ring
          rw [this]; exact abs_add_le _ _
        have hdiv : (L : ℝ) / 4 ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
          have : L < 4 * (L / 4 + 1) := by omega
          have : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [this]
        have hcast2 : ((L / 4 + 1 : ℕ) : ℝ) + 1 = ((L / 4 + 2 : ℕ) : ℝ) := by push_cast; ring
        linarith only [hu k,hm,htri,hmid,hdiv,hcast2]
      have he1 : e.1 ∈ cubeZ (x i) (L / 4 + 2) := hend e.1 fun k => by
        unfold edgeTip; by_cases hk : k = e.2
        · subst hk; simp only [Function.update_self, Int.cast_add, Int.cast_one]; ring_nf; norm_num
        · simp [hk]
      have he2 : edgeTip e ∈ cubeZ (x i) (L / 4 + 2) := hend (edgeTip e) fun k => by
        unfold edgeTip; by_cases hk : k = e.2
        · subst hk; simp only [Function.update_self, Int.cast_add, Int.cast_one]; ring_nf; norm_num
        · simp [hk]
      apply hFlow.2.1 e
      rcases hblk with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨he1, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he2, h2⟩)
  let K_flow_fn : SwCfg d L N hd → Fin m → (Fin d → ℤ) → E → ℝ := fun ω i y =>
    if h : sourceMass ω i y ≠ 0 then (hK_exists ω i y h).choose else 0
  have hDualRes := hDual L m A s hA_dual hs1 hsA hLA (SwCfg d L N hd) μ x B_tot sourceMass K_flow_fn Z_cong
    (fun _ => trivial) (fun _ _ => measurable_of_finite _) (fun _ _ _ => measurable_of_finite _)
    hZ_bound hsrc_bounds
    (fun ω i y hy_nz => by
      obtain ⟨_, hyA, hy_nb⟩ := hsrc_reg ω i y hy_nz
      have hspec := (hK_exists ω i y hy_nz).choose_spec
      have hKeq : K_flow_fn ω i y = (hK_exists ω i y hy_nz).choose := by
        simp [K_flow_fn, hy_nz]
      rw [hKeq]
      exact ⟨hyA, hy_nb, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩)
  have hPair := hDualRes.2.2.1 Y (fun _ => measurable_of_finite _) (γ.remMeasure_integrable hβ hq0 hq1 _)
  have hLHS_pair : (∫ ω, |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v| ∂μ) =
      γ.remExp β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) := γ.remMeasure_integral hβ hq0 hq1 _
  have hD_eq : (∫ ω, (∑ e : Tor d L × Fin d,
      if e.1 ∉ B_tot ω ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B_tot ω then
        (Y ω (Function.update e.1 e.2 (e.1 e.2 + 1)) - Y ω e.1) ^ 2 else 0) ∂μ) =
      γ.remExp β q (fun ω => dirAll (B_tot ω) (Y ω)) := by
    rw [γ.remMeasure_integral hβ hq0 hq1]; unfold remExp
    apply Finset.sum_congr rfl; intro ω _; congr 1; exact (dirAll_eq_prod_sum (B_tot ω) (Y ω)).symm
  have hY2_eq : (∫ ω, ∑ v : Tor d L, (Y ω v) ^ 2 ∂μ) = γ.remExp β q (fun ω => normSqT (Y ω)) :=
    γ.remMeasure_integral hβ hq0 hq1 _
  have hPair' : γ.remExp β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
      √((∫ ω, ∑ e : Tor d L × Fin d,
        (∑ i : Fin m, ∑' a : E, if redT (L := L) a.1 = e.1 ∧ a.2 = e.2 then
          max 0 (min 1 (2 - 10 * ‖fun j : Fin d => ((a.1 j : ℝ) + (edgeTip a j : ℝ)) / 2 - (x i j : ℝ)‖ / (L : ℝ))) *
          (∑' y : Fin d → ℤ, sourceMass ω i y * K_flow_fn ω i y a) else 0) ^ 2 ∂μ) *
        γ.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
      C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        √(γ.remExp β q (fun ω => normSqT (Y ω))) := by
    rw [← hLHS_pair, ← hD_eq, ← hY2_eq]
    exact hPair
  have hD_nn : 0 ≤ γ.remExp β q (fun ω => dirAll (B_tot ω) (Y ω)) :=
    γ.remExp_nonneg hβ hq0 hq1 (fun ω _ => dirAll_nonneg _ _)
  refine ⟨hReg_i, ?_, ?_⟩
  · set cut := fun (i : Fin m) (e : E) =>
      max 0 (min 1 (2 - 10 * ‖fun k : Fin d => ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)‖ / (L : ℝ)))
    set J := fun (ω : SwCfg d L N hd) (i : Fin m) (e : Tor d L × Fin d) =>
      ∑' a : E, if redT (L := L) a.1 = e.1 ∧ a.2 = e.2 then
        cut i a * (∑' y : Fin d → ℤ, sourceMass ω i y * K_flow_fn ω i y a) else 0
    have hE_tot : (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) ≤
        (m : ℝ) ^ 2 * C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by
      have hpt : ∀ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 := fun ω => by
        rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_le_sum; intro e _
        simpa [Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin m => J ω i e)
      calc (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ)
          ≤ ∫ ω, (m : ℝ) * ∑ i : Fin m, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ :=
            MeasureTheory.integral_mono (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _) hpt
        _ = (m : ℝ) * ∑ i : Fin m, ∫ ω, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ := by
            rw [MeasureTheory.integral_const_mul]; congr 1
            have hint : ∀ (S : Finset (Fin m)), (∫ ω, ∑ i ∈ S, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ) =
                ∑ i ∈ S, ∫ ω, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ := fun S => by
              induction S using Finset.induction_on with
              | empty => simp
              | insert i S hi ih =>
                simp only [Finset.sum_insert hi]
                rw [MeasureTheory.integral_add (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _), ih]
            exact hint Finset.univ
        _ ≤ (m : ℝ) * ∑ _i : Fin m, C_dual * s ^ ((2 : ℝ) - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hDualRes.1 i).2.1)) (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 * C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by simp; ring
    exact hPair'.trans (sum_mono_pair (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE_tot hD_nn)) le_rfl)
  · intro hinj_x hsp_x
    set cut := fun (i : Fin m) (e : E) =>
      max 0 (min 1 (2 - 10 * ‖fun k : Fin d => ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)‖ / (L : ℝ)))
    set J := fun (ω : SwCfg d L N hd) (i : Fin m) (e : Tor d L × Fin d) =>
      ∑' a : E, if redT (L := L) a.1 = e.1 ∧ a.2 = e.2 then
        cut i a * (∑' y : Fin d → ℤ, sourceMass ω i y * K_flow_fn ω i y a) else 0
    set M := 6 * (M_sp : ℝ)
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hApos : 0 < A := by linarith only [hA1]
    -- Expand `∑_e (∑_i J ω i e)^2 ≤ ∑_i ∑_j |∑_e J ω i e * J ω j e|` and split into near (`≤ 12*A`) and far (`> 12*A`)!
    have hexp_sq : ∀ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| := by
      intro ω
      have h1 : ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, ∑ e : Tor d L × Fin d, J ω i e * J ω j e := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
      rw [h1]
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => le_abs_self _))
    have hint_fin : ∀ {α : Type} [Fintype α] (S : Finset α) (g : α → SwCfg d L N hd → ℝ),
        (∫ ω, ∑ a ∈ S, g a ω ∂μ) = ∑ a ∈ S, ∫ ω, g a ω ∂μ := by
      intro α _ S g; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _), ih]
    -- Near-pair bound: `|⟨J_i, J_j⟩| ≤ (‖J_i‖² + ‖J_j‖²) / 2` gives `∫ ≤ C_dual * s^(2-d)`!
    have hnear_ij : ∀ i j : Fin m, (∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
        C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by
      intro i j
      have hpt : ∀ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ≤
          (1 / 2 : ℝ) * (∑ e : Tor d L × Fin d, (J ω i e) ^ 2) +
          (1 / 2 : ℝ) * (∑ e : Tor d L × Fin d, (J ω j e) ^ 2) := fun ω => by
        calc |∑ e : Tor d L × Fin d, J ω i e * J ω j e|
            ≤ ∑ e : Tor d L × Fin d, |J ω i e * J ω j e| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e : Tor d L × Fin d, ((1 / 2 : ℝ) * (J ω i e) ^ 2 + (1 / 2 : ℝ) * (J ω j e) ^ 2) :=
              Finset.sum_le_sum (fun e _ => by
                rw [abs_mul]; nlinarith only [sq_nonneg (|J ω i e| - |J ω j e|), sq_abs (J ω i e), sq_abs (J ω j e)])
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc (∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ)
          ≤ ∫ ω, ((1 / 2 : ℝ) * (∑ e : Tor d L × Fin d, (J ω i e) ^ 2) +
              (1 / 2 : ℝ) * (∑ e : Tor d L × Fin d, (J ω j e) ^ 2)) ∂μ :=
            MeasureTheory.integral_mono (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _) hpt
        _ = (1 / 2 : ℝ) * (∫ ω, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ) +
            (1 / 2 : ℝ) * (∫ ω, ∑ e : Tor d L × Fin d, (J ω j e) ^ 2 ∂μ) := by
            rw [MeasureTheory.integral_add (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * (C_dual * s ^ ((2 : ℝ) - (d : ℝ))) + (1 / 2 : ℝ) * (C_dual * s ^ ((2 : ℝ) - (d : ℝ))) :=
            sum_mono_pair (mul_le_mul_of_nonneg_left (hDualRes.1 i).2.1 (by norm_num))
              (mul_le_mul_of_nonneg_left (hDualRes.1 j).2.1 (by norm_num))
        _ = C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by ring
    -- Row sum bound for each anchor `i : Fin m`:
    have hrow_i : ∀ i : Fin m,
        (∑ j : Fin m, ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
        200 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
          A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A)]
      -- Near part:
      have hnear_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin m => rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A),
            ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
          13 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ))) := by
        have hcard := hsp_x (redT (L := L) (x i)) (12 * A) (by positivity)
        have h13 : (1 + 12 * A) ^ ((1 : ℝ) / 100) ≤ 13 * A ^ ((1 : ℝ) / 100) := by
          calc (1 + 12 * A) ^ ((1 : ℝ) / 100) ≤ (13 * A) ^ ((1 : ℝ) / 100) :=
                Real.rpow_le_rpow (by positivity) (by linarith only [hA1]) (by norm_num)
            _ = (13 : ℝ) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100) := Real.mul_rpow (by norm_num) hApos.le
            _ ≤ 13 * A ^ ((1 : ℝ) / 100) := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) (by norm_num)).trans_eq (Real.rpow_one 13))
                (by positivity)
        calc ∑ j ∈ _, _ ≤ ∑ _j ∈ _, C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := Finset.sum_le_sum (fun j _ => hnear_ij i j)
          _ = (((Finset.univ.filter (fun j : Fin m => rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A)).card : ℝ)) *
                (C_dual * s ^ ((2 : ℝ) - (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M * (13 * A ^ ((1 : ℝ) / 100))) * (C_dual * s ^ ((2 : ℝ) - (d : ℝ))) :=
              mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left h13 hM0))
                (mul_nonneg hCdual_pos.le (Real.rpow_nonneg (zero_le_one.trans hs1) _))
          _ = 13 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ))) := by ring
      -- Far part via dyadic shells `12 * A * 2^k ≤ u < 12 * A * 2^(k + 1)`:
      have hfar_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A),
            ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
          100 * C_dual * M * (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
        set K_sh : ℕ := Nat.log 2 L + 2
        let Sh : ℕ → Finset (Fin m) := fun k => Finset.univ.filter (fun j : Fin m =>
          12 * A < rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ∧
          12 * A * (2 : ℝ) ^ k ≤ rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ∧
          rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) < 12 * A * (2 : ℝ) ^ (k + 1))
        have hcov_sh : Finset.univ.filter (fun j : Fin m => ¬ rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A) ⊆
            (Finset.range K_sh).biUnion Sh := by
          intro j hj
          have hgt : 12 * A < rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) := lt_of_not_ge (Finset.mem_filter.mp hj).2
          set u := rhoT (redT (L := L) (x j)) (redT (L := L) (x i))
          set qn : ℕ := Nat.floor (u / (12 * A))
          have hqn1 : 1 ≤ qn := (Nat.one_le_floor_iff _).mpr ((one_le_div (by positivity)).mpr hgt.le)
          have hqn_le : qn ≤ L := by
            have huL : u ≤ (L : ℝ) := rhoT_le_L _ _
            have hdivL : u / (12 * A) ≤ (L : ℝ) := (div_le_self (rhoT_nonneg _ _) (by linarith only [hA1])).trans huL
            exact Nat.floor_le_of_le hdivL
          set k : ℕ := Nat.log 2 qn
          have hk_lt : k < K_sh := Nat.lt_of_le_of_lt (Nat.log_mono_right hqn_le) (by dsimp [K_sh]; omega)
          have hk_lo : (2 : ℝ) ^ k ≤ (qn : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : qn ≠ 0)
          have hk_hi : (qn : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
            have : qn < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) qn
            exact_mod_cast this
          have hlo : 12 * A * (2 : ℝ) ^ k ≤ u := by
            have h1 : (qn : ℝ) ≤ u / (12 * A) := Nat.floor_le (div_nonneg (rhoT_nonneg _ _) (by positivity))
            exact (le_div_iff₀' (by positivity)).mp (hk_lo.trans h1)
          have hhi : u < 12 * A * (2 : ℝ) ^ (k + 1) := by
            have h1 : u / (12 * A) < (qn : ℝ) + 1 := Nat.lt_floor_add_one _
            exact (div_lt_iff₀' (by positivity)).mp (h1.trans_le hk_hi)
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hlo, hhi⟩⟩
        have h2half : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 / 4 := by
          have hsq : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          nlinarith only [hsq, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 : ℝ) / 2)]
        have hsh_le : ∀ k : ℕ, (∑ j ∈ Sh k, ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
            25 * C_dual * M * ((3 / 4 : ℝ) ^ k) *
              (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
          intro k
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hcard_sh : ((Sh k).card : ℝ) ≤ 25 * M * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100) := by
            have hsub_sp : Sh k ⊆ Finset.univ.filter (fun j : Fin m =>
                rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A * (2 : ℝ) ^ (k + 1)) := fun j hj =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2.2.le⟩
            have h1 : ((Sh k).card : ℝ) ≤ M * (1 + 12 * A * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 100) :=
              (Nat.cast_le.mpr (Finset.card_le_card hsub_sp)).trans (hsp_x _ _ (by positivity))
            have hbase : 1 + 12 * A * (2 : ℝ) ^ (k + 1) ≤ 25 * ((2 : ℝ) ^ k * A) := by
              rw [pow_succ]; nlinarith only [hA1, h2k_ge1]
            have hpow : (1 + 12 * A * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 100) ≤
                25 * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100) := by
              calc (1 + 12 * A * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 100)
                  ≤ (25 * ((2 : ℝ) ^ k * A)) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
                _ = (25 : ℝ) ^ ((1 : ℝ) / 100) * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100) := by
                    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow h2k_pos.le hApos.le, mul_assoc]
                _ ≤ 25 * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 25) (by norm_num)).trans_eq (Real.rpow_one 25)
            calc ((Sh k).card : ℝ) ≤ M * (25 * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100)) :=
                  h1.trans (mul_le_mul_of_nonneg_left hpow hM0)
              _ = _ := by ring
          have hpair_sh : ∀ j ∈ Sh k, (∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ) ≤
              C_dual * (((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ)) * A ^ ((2 : ℝ) - (d : ℝ)) +
                ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ) / 2)) := by
            intro j hj
            have hlo := (Finset.mem_filter.mp hj).2.2.1
            have hu_gt : 12 * A < rhoT (redT (L := L) (x i)) (redT (L := L) (x j)) := by
              rw [rhoT_symm]; exact (Finset.mem_filter.mp hj).2.1
            have hcr := hDualRes.2.1 i j hu_gt
            have hu_ge : (2 : ℝ) ^ k * A ≤ rhoT (redT (L := L) (x i)) (redT (L := L) (x j)) := by
              rw [rhoT_symm]; nlinarith only [hlo, h2k_pos,hApos]
            have h1 : (rhoT (redT (L := L) (x i)) (redT (L := L) (x j))) ^ ((2 : ℝ) - (d : ℝ)) ≤
                ((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ)) * A ^ ((2 : ℝ) - (d : ℝ)) := by
              rw [← Real.mul_rpow h2k_pos.le hApos.le]
              exact Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith only [hdR])
            have h2 : A ^ ((d : ℝ) / 2) * (rhoT (redT (L := L) (x i)) (redT (L := L) (x j))) ^ ((1 : ℝ) - (d : ℝ)) ≤
                ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ) / 2) := by
              have h2' : (rhoT (redT (L := L) (x i)) (redT (L := L) (x j))) ^ ((1 : ℝ) - (d : ℝ)) ≤
                  ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ)) := by
                rw [← Real.mul_rpow h2k_pos.le hApos.le]
                exact Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith only [hdR])
              calc A ^ ((d : ℝ) / 2) * _ ≤ A ^ ((d : ℝ) / 2) * (((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ))) :=
                    mul_le_mul_of_nonneg_left h2' (by positivity)
                _ = ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * (A ^ ((d : ℝ) / 2) * A ^ ((1 : ℝ) - (d : ℝ))) := by ring
                _ = ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ) / 2) := by
                    rw [← Real.rpow_add hApos]; congr 2; ring
            exact hcr.trans (mul_le_mul_of_nonneg_left (sum_mono_pair h1 h2) hCdual_pos.le)
          have h34_1 : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * ((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ)) ≤ (3 / 4 : ℝ) ^ k := by
            rw [← Real.rpow_add h2k_pos]
            calc ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100 + ((2 : ℝ) - (d : ℝ)))
                ≤ ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h2k_ge1 (by linarith only [hdR])
              _ = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k := by
                  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ k,
                    ← Real.rpow_mul (by norm_num)]; congr 1; ring
              _ ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2half k
          have h34_2 : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) ≤ (3 / 4 : ℝ) ^ k := by
            rw [← Real.rpow_add h2k_pos]
            calc ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100 + ((1 : ℝ) - (d : ℝ)))
                ≤ ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h2k_ge1 (by linarith only [hdR])
              _ = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k := by
                  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ k,
                    ← Real.rpow_mul (by norm_num)]; congr 1; ring
              _ ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2half k
          calc ∑ j ∈ Sh k, _ ≤ ((Sh k).card : ℝ) * (C_dual * (((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ)) * A ^ ((2 : ℝ) - (d : ℝ)) +
                  ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ) / 2))) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpair_sh
            _ ≤ (25 * M * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) / 100)) *
                  (C_dual * (((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ)) * A ^ ((2 : ℝ) - (d : ℝ)) +
                    ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ)) * A ^ ((1 : ℝ) - (d : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_right hcard_sh (by positivity)
            _ = 25 * C_dual * M *
                  ((((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * ((2 : ℝ) ^ k) ^ ((2 : ℝ) - (d : ℝ))) *
                    (A ^ ((1 : ℝ) / 100) * A ^ ((2 : ℝ) - (d : ℝ))) +
                   (((2 : ℝ) ^ k) ^ ((1 : ℝ) / 100) * ((2 : ℝ) ^ k) ^ ((1 : ℝ) - (d : ℝ))) *
                    (A ^ ((1 : ℝ) / 100) * A ^ ((1 : ℝ) - (d : ℝ) / 2))) := by ring
            _ ≤ 25 * C_dual * M * ((3 / 4 : ℝ) ^ k * A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
                  (3 / 4 : ℝ) ^ k * A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
                rw [← Real.rpow_add hApos, ← Real.rpow_add hApos,
                  show (1 : ℝ) / 100 + ((2 : ℝ) - (d : ℝ)) = (2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100 by ring,
                  show (1 : ℝ) / 100 + ((1 : ℝ) - (d : ℝ) / 2) = (1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100 by ring]
                exact mul_le_mul_of_nonneg_left (sum_mono_pair
                  (mul_le_mul_of_nonneg_right h34_1 (by positivity))
                  (mul_le_mul_of_nonneg_right h34_2 (by positivity))) (by positivity)
            _ = _ := by ring
        have hdisj_sh : Set.PairwiseDisjoint (↑(Finset.range K_sh) : Set ℕ) Sh := by
          intro a _ b _ hab; apply Finset.disjoint_left.mpr; intro j hja hjb
          have ha := (Finset.mem_filter.mp hja).2.2; have hb := (Finset.mem_filter.mp hjb).2.2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hlt
            linarith only [ha.1,ha.2,hb.1,hb.2,mul_le_mul_of_nonneg_left this (show 0 ≤ 12 * A by positivity)]
          · have : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hgt
            linarith only [ha.1,ha.2,hb.1,hb.2,mul_le_mul_of_nonneg_left this (show 0 ≤ 12 * A by positivity)]
        have hgeom : ∑ k ∈ Finset.range K_sh, (3 / 4 : ℝ) ^ k ≤ 4 := by
          rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (3 / 4 : ℝ) ^ K_sh := by positivity
          rw [show ((3 / 4 : ℝ) ^ K_sh - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ K_sh by ring]
          linarith only [hnn]
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ rhoT (redT (L := L) (x j)) (redT (L := L) (x i)) ≤ 12 * A), _
            ≤ ∑ j ∈ (Finset.range K_sh).biUnion Sh, ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov_sh (fun _ _ _ => MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))
          _ = ∑ k ∈ Finset.range K_sh, ∑ j ∈ Sh k, ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ :=
              Finset.sum_biUnion hdisj_sh
          _ ≤ ∑ k ∈ Finset.range K_sh, 25 * C_dual * M * ((3 / 4 : ℝ) ^ k) *
                (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) :=
              Finset.sum_le_sum (fun k _ => hsh_le k)
          _ = 25 * C_dual * M * (∑ k ∈ Finset.range K_sh, (3 / 4 : ℝ) ^ k) *
                (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ 25 * C_dual * M * 4 *
                (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by positivity)
          _ = 100 * C_dual * M * _ := by ring
      have h13 : 13 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ))) ≤
          200 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ))) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hCdual_pos, hM0]) (by positivity)
      have h100 : 100 * C_dual * M * (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) ≤
          200 * C_dual * M * (A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hCdual_pos, hM0]) (by positivity)
      linarith only [hnear_sum, hfar_sum, h13, h100]
    have hE_sp : (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) ≤
        200 * C_dual * M * (m : ℝ) *
          (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
           A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
           A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) := by
      calc (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ)
          ≤ ∫ ω, ∑ i : Fin m, ∑ j : Fin m, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ :=
            MeasureTheory.integral_mono (γ.remMeasure_integrable hβ hq0 hq1 _) (γ.remMeasure_integrable hβ hq0 hq1 _) hexp_sq
        _ = ∑ i : Fin m, ∑ j : Fin m, ∫ ω, |∑ e : Tor d L × Fin d, J ω i e * J ω j e| ∂μ := by
            refine (hint_fin Finset.univ (fun (i : Fin m) ω =>
              ∑ j : Fin m, |∑ e : Tor d L × Fin d, J ω i e * J ω j e|)).trans ?_
            exact Finset.sum_congr rfl (fun i _ => hint_fin Finset.univ (fun (j : Fin m) ω =>
              |∑ e : Tor d L × Fin d, J ω i e * J ω j e|))
        _ ≤ ∑ _i : Fin m, 200 * C_dual * M * (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
              A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) + A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) :=
            Finset.sum_le_sum (fun i _ => hrow_i i)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hPair'.trans (sum_mono_pair (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE_sp hD_nn)) le_rfl)

end GoodTraj

end
end TothOCW
