import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingExitKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSchur
import Conjectures.EdgePublic.TothReturnEnergyAbsorption
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingEndpoint
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingPairing
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceSelection
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSecondKernel

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

namespace GoodTraj

private lemma abs_transpose_mulVec_bound {d L : ℕ} [NeZero L]
    {H : Matrix (Tor d L) (Tor d L) ℝ}
    (hn : ∀ v u, 0 ≤ H v u) (hs : ∀ u, ∑ v, H v u ≤ 1)
    {g : Tor d L → ℝ} (hg : ∀ w, |g w| ≤ 1) (v : Tor d L) :
    |(Hᵀ *ᵥ g) v| ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (hs v))
  intro w _
  rw [abs_mul, abs_of_nonneg (hn w v)]
  exact mul_le_of_le_one_right (hn w v) (hg w)

set_option maxHeartbeats 2000000 in
/-- A sparse avoidance bound on every slice controls the second return rate.
The three error terms come from confinement and regularity, diffusion, and the finite torus. -/
lemma rem_step2_bound_of_step1 {d : ℕ} (hd3 : 3 ≤ d) (M_nash : ℕ) (A₀_nash C_pt : ℝ)
    (_hMn : 20 * d + 20 < M_nash) (hA0n : 1 ≤ A₀_nash) (hCpt : 0 < C_pt)
    (hNash : RemNash hd3 M_nash A₀_nash C_pt)
    (rf : RemFlowConsts d) (hrf_M : rf.M_nash = M_nash)
    (hrf_C : rf.C₀_rem = max 1 (C_pt * (12 : ℝ) ^ ((d : ℝ) / 2)))
    (hFlow : RemFlow hd3 rf)
    {C_A : ℝ} (hCA1 : max A₀_nash rf.A₀_rem ≤ C_A) :
    ∃ K_s2 : ℝ, 0 < K_s2 ∧
      ∀ {L N j : ℕ} [NeZero L] {hL : Even L} {hN : 0 < N} {x y : Tor d L} {M' K_jump : ℕ}
        (γ : GoodTraj d L N j hL (by omega) hN x y M' K_jump),
        rf.M_sep ≤ M' → 12 ∣ N → 12 ≤ N →
        ∀ {β q p' : ℝ}, 1 ≤ β → 0 < q → q < 1 →
        8 * (d : ℝ) * β ≤ (N : ℝ) →
        (K_jump : ℝ) ≤ (N : ℝ) / 240 →
        let s_dim : ℝ := (d : ℝ) / 2
        let A : ℝ := C_A * β ^ s_dim
        100 * (A + 1) ≤ (L : ℝ) →
        0 ≤ p' → p' ≤ rf.p₀_rem →
        (∀ (s_m : Fin (numLayers d N)) (F : Finset (Tor d L)), F.Nonempty → sparseT (6 * (rf.M_sp : ℝ)) F →
          γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_m ω) ≤ p' ^ F.card) →
        let Δ_ex := (2 : ℝ) ^ K_jump * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K_jump : ℝ) - A)
        let Δ_reg := rf.C_rem * A ^ d * p' ^ (2 * d - 1) + rf.C_rem * Real.exp (-rf.c_rem * A ^ rf.ξ_rem)
        let δ := Δ_ex + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg
        γ.remReturnRateStep2 β q ≤ K_s2 * (δ + β ^ (-s_dim) + (L : ℝ) ^ (-(d : ℝ)) / q) := by
  have hd : 0 < d := by omega
  let C_abs : ℝ := max 1 (max 22 (max rf.C_dual rf.C₀_rem))
  have hCabs1 : 1 ≤ C_abs := le_max_left _ _
  obtain ⟨K_abs, hKabs, hAbs⟩ := Conjectures.EdgePublic.TothReturnEnergyAbsorption C_abs hCabs1
  refine ⟨K_abs * (1 + 8 * rf.C_dual), by have := rf.hC_dual; positivity, ?_⟩
  intro L N j _ hL hN x y M' K_jump γ hM'_ge hN12 hN_ge12 β q p' hβ1 hq0 hq1 hN_big hK_N s_dim A hLA hp'0 hp'_le hBoot_all Δ_ex Δ_reg δ
  have hβpos : 0 < β := by linarith only [hβ1]
  have hCA_ge1 : 1 ≤ C_A := (le_trans hA0n (le_max_left _ _)).trans hCA1
  have hA_ge_all : max A₀_nash rf.A₀_rem ≤ A := by
    have h1 : 1 ≤ β ^ s_dim := Real.one_le_rpow hβ1 (by dsimp [s_dim]; positivity)
    calc max A₀_nash rf.A₀_rem ≤ C_A * 1 := by linarith only [hCA1]
      _ ≤ C_A * β ^ s_dim := mul_le_mul_of_nonneg_left h1 (by linarith only [hCA_ge1])
  have hA_nash : A₀_nash ≤ A := (le_max_left _ _).trans hA_ge_all
  have hA_rem : rf.A₀_rem ≤ A := (le_max_right _ _).trans hA_ge_all
  have hA1 : 1 ≤ A := rf.hA₀_rem.trans hA_rem
  have hA_sqβ : Real.sqrt β ≤ A := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have h1 : Real.sqrt β ≤ β ^ s_dim := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by dsimp [s_dim]; linarith only [hd'])
    exact h1.trans (le_mul_of_one_le_left (by positivity) hCA_ge1)
  have hSpos : 0 < numLayers d N := numLayers_pos hd hN
  set s₀ : Fin (numLayers d N) := ⟨0, hSpos⟩
  set P := γ.remPinP false s₀ {y}
  have hP_eq : P = γ.step1BasePins := by
    ext v; simp [P, remPinP, step1BasePins, testPins, s₀]
  have hT_disj : Disjoint (testPins s₀ {y}) (softPins d L N) := (disjoint_softPins_testPins s₀ {y}).symm
  -- Apply the energy identity (6) to the singleton at the seam.
  have hEq6 := γ.rem_energy_identity_eq6 false hβpos hq0 hq1 s₀ {y} hT_disj
  simp only [Finset.sum_singleton] at hEq6
  have hr2_eq : γ.remReturnRateStep2 β q = γ.remProb β q (fun ω =>
      remNextPinV hL hd hN (Equiv.swap x y) P ω (Sum.inl (s₀, y)) ∈ testPins s₀ {y}) := by
    unfold remReturnRateStep2; rw [hP_eq]; unfold remProb; apply Finset.sum_congr rfl; intro ω _
    refine ite_eq_ite_of_iff ?_ (fun _ => rfl) (fun _ => rfl)
    simp [testPins, s₀]
  let U : SwCfg d L N hd → Matrix (Tor d L) (Tor d L) ℝ := fun ω => γ.remU false β q s₀ {y} ω
  let f : SwCfg d L N hd → Tor d L → ℝ := fun ω => γ.remKilledF false hβpos hq0 hq1 s₀ {y} ω
  let g : SwCfg d L N hd → Tor d L → ℝ := fun ω => f ω - etaT {y}
  have hg_bd : ∀ ω z, |g ω z| ≤ 1 := fun ω z => by
    have hf := (γ.remKilledF_spec false hβpos hq0 hq1 s₀ {y} ω).2.1 z
    unfold g f etaT; simp only [Pi.sub_apply]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hf.1,hf.2]
  set D := γ.remExp β q (fun ω => remDirichlet (U ω) (g ω))
  set N_norm := γ.remExp β q (fun ω => normSqT (g ω))
  set direct := γ.remExp β q (fun ω => ipT (U ω *ᵥ etaT {y}) (etaT {y}))
  have hD_nn : 0 ≤ D := γ.remExp_nonneg hβpos hq0.le hq1.le fun ω _ =>
    le_trans (mul_nonneg hq0.le (normSqT_nonneg _)) ((γ.remKilledF_spec false hβpos hq0 hq1 s₀ {y} ω).1 (g ω))
  have hN_nn : 0 ≤ N_norm := γ.remExp_nonneg hβpos hq0.le hq1.le (fun ω _ => normSqT_nonneg _)
  have hqN_le_D : q * N_norm ≤ D := by
    rw [← γ.remExp_const_mul]; exact γ.remExp_mono hβpos hq0.le hq1.le (fun ω _ => (γ.remKilledF_spec false hβpos hq0 hq1 s₀ {y} ω).1 (g ω))
  have hδ_nn : 0 ≤ δ := by
    have h1 : 0 ≤ Δ_ex := by dsimp [Δ_ex]; positivity
    have h2 : 0 ≤ Δ_reg := by dsimp [Δ_reg]; have := rf.hC_rem; positivity
    dsimp [δ]; positivity
  have hB_eq_E : ∀ s_m ω, remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_m ω = γ.remBlockedEAt s_m ω := fun s_m ω => by
    unfold remBlockedEAt; rw [hP_eq]
  -- Bound the probability of irregularity uniformly over slices and anchors.
  have hreg_any : ∀ (s_m : Fin (numLayers d N)) (x₀ : Fin d → ℤ),
      γ.remProb β q (fun ω => ¬ regSliceZ rf.Mstar
        (liftBlocked (L := L) x₀ (γ.occAt s_m ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_m ω)) x₀ A) ≤ Δ_reg := by
    intro s_m x₀
    have hF1 := (hFlow γ hM'_ge hβpos hq0.le hq1.le hA_rem (by rw [Real.le_sqrt (by norm_num) hβpos.le]; linarith) hA_sqβ hLA hp'0 hp'_le
      s_m (fun ω => remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_m ω) (fun ω => by rw [hB_eq_E]) (hBoot_all s_m)
      (fun _ : Fin 1 => x₀) (fun _ _ _ => 0)
      (fun _ _ _ h => absurd rfl h) (fun _ _ => ⟨by simp, fun _ => ⟨le_rfl, by have := rf.hC₀_rem; positivity⟩, by simp⟩)
      (fun _ _ => 0)).1 0
    exact hF1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hLA,hA1]
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hdiv : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
    have hdivR : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiv
    push_cast; linarith only [hLA,hA1,hdivR]
  have hA_lt_RL : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith only [hLA,hA1,this]
  have hpins : softPins d L N ⊆ P := Finset.subset_union_left
  have hy_free (ω) : y ∉ γ.cutObstacles P ω s₀ := by
    simp only [cutObstacles, Finset.mem_union, not_or]
    refine ⟨γ.y_not_mem_occAfter, fun hmem => ?_⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2 0
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_singleton_self y, rfl⟩))
  have hforward (r : ℕ) (hr : 2 ≤ r) (hr' : N ≤ 12*r) (hrn : r < N)
      (ω) (hω : γ.isRemCfg ω) (hg : γ.remNashGood P (liftT 0 y) A M_nash s₀ r ω) (v : Tor d L) :
      γ.remSegBoxSeq β P ω (liftT 0 y) A (cycLayer s₀) (2*d*r) v y ≤
        rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ)) := by
    have hn : RemNash hd3 rf.M_nash A₀_nash C_pt := by rw [hrf_M]; exact hNash
    have hs : s₀.val + 2*d*r < numLayers d N := by
      simp only [s₀, Nat.zero_add, numLayers]
      exact Nat.mul_lt_mul_of_pos_left hrn (by omega)
    have he := γ.cut_nash_peak (hd3 := hd3) hn hCpt hrf_C hβpos hq0.le hq1.le hN_big
      hA_nash hA1 hLA hpins hω s₀ 0 r 0 hr hr' (by rw [cycLayer_zero]; exact hs)
      (liftT 0 y) (by rw [cycLayer_zero,hrf_M]; exact hg) v y (Or.inl (hy_free ω))
    rw [Nat.zero_add, Nat.add_zero, γ.cutBox_inner β q P ω _ _ hs] at he
    exact he
  set K0 : SwCfg d L N hd → Matrix (Tor d L) (Tor d L) ℝ := fun ω => γ.remSegMatSeq β P ω (cycLayer s₀) (2 * d * N)
  have hU_eq : ∀ ω, U ω = γ.remSeamMat false q * K0 ω := fun ω => by unfold U remU K0; simp [P, s₀, remSegMatSeq, numLayers]
  have hDirect : direct ≤ C_abs * 1 * (δ + 1 * β ^ (-s_dim)) := by
    have hstop : s₀.val + 2*d*(N-1) < numLayers d N := by
      simp only [s₀, Nat.zero_add, numLayers]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hng_bd : γ.remProb β q (fun ω => ¬ γ.remNashGood P (liftT 0 y) A M_nash s₀ (N - 1) ω) ≤
        20 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) :=
      γ.remProb_not_remNashGood_le hβpos hq0.le hq1.le P (liftT 0 y) A (M_nash := M_nash) (Mstar := rf.Mstar) (by rw [← hrf_M]; exact rf.hMstar_nash) s₀ (by omega)
        hstop.le
        (by
          have h2 : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show N ≤ 2 * (N - 1) by omega)
          linarith only [h2,hK_N,Nat.cast_nonneg (α := ℝ) N])

        (fun r => hreg_any _ _)
    have hs := γ.second_direct hβpos hq0.le hq1.le P (show 0 ≤ A by linarith only [hA1])
      s₀ hstop (t := 2*d) (by rw [← Nat.mul_succ,show (N - 1).succ = N by omega])
      (γ.remNashGood P (liftT 0 y) A M_nash s₀ (N-1))
      (c := rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ))) (by have := rf.hC₀_rem; positivity)
      hng_bd (hforward (N-1) (by omega) (by omega) (by omega))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le,
      show ((1 : ℝ) / 2) * -(d : ℝ) = -s_dim by unfold s_dim; ring] at hs
    unfold direct
    simp_rw [hU_eq]
    refine hs.trans ?_
    have hC20 : (20 : ℝ) ≤ C_abs := by have h22 : (22 : ℝ) ≤ C_abs := le_trans (le_max_left _ _) (le_max_right _ _); linarith only [h22]
    have hCpt2 : rf.C₀_rem ≤ C_abs :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : Δ_ex + 20 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) ≤ C_abs * δ := by
      dsimp [δ]; have h1' : 0 ≤ Δ_ex := by dsimp [Δ_ex]; positivity
      have h2' : 0 ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by positivity
      have h3' : 0 ≤ Δ_reg := by dsimp [Δ_reg]; have := rf.hC_rem; positivity
      have h := mul_le_mul_of_nonneg_right hC20 hδ_nn
      dsimp only [δ] at h
      linarith only [h,h1']
    rw [mul_one, one_mul, mul_add C_abs]
    exact sum_mono_pair h1 (mul_le_mul_of_nonneg_right hCpt2 (Real.rpow_nonneg hβpos.le _))
  -- Average the cross terms over the middle third of the rounds.
  let M3 : ℕ := N / 3
  have hM3_pos : 0 < M3 := by omega
  have h3M3 : 3 * M3 = N := by obtain ⟨k, rfl⟩ := hN12; dsimp [M3]; omega
  let : MeasurableSpace (Fin M3) := ⊤
  let ν := finProbMeasure M3
  have : MeasureTheory.IsProbabilityMeasure ν := finProbMeasure_isProb hM3_pos
  let g_fwd : SwCfg d L N hd → Tor d L → ℝ := fun ω => (γ.remSeamMat false q)ᵀ *ᵥ g ω
  let F : Bool → Fin M3 → ℝ := fun back _ =>
    if back then γ.remExp β q (fun ω => ipT ((U ω)ᵀ *ᵥ etaT {y}) (g ω))
    else γ.remExp β q (fun ω => ipT (U ω *ᵥ etaT {y}) (g ω))
  let E_raw : Bool → Fin M3 → ℝ := fun back u =>
    γ.remExp β q (γ.secondDir β q P s₀ g back (M3 + u.val))
  let E : Bool → Fin M3 → ℝ := fun back u => E_raw back u / 4
  have hE_nn : ∀ back u, 0 ≤ E back u := by
    intro back u
    refine div_nonneg (γ.remExp_nonneg hβpos hq0.le hq1.le ?_) (by norm_num)
    intro ω _
    unfold secondDir
    split_ifs <;> first | exact dirAll_nonneg _ _ | exact le_rfl
  have hE_avg : ∀ back, (∫ u, E back u ∂ν) ≤ 3 * D / β := by
    intro back; rw [finProbMeasure_integral hM3_pos]
    have hM3R : (M3 : ℝ) = (N : ℝ) / 3 := by
      have : 3 * (M3 : ℝ) = (N : ℝ) := by exact_mod_cast h3M3
      linarith only [this]
    have hsum_le : ∑ u : Fin M3, E_raw back u ≤ 4 * (N : ℝ) / β * D := by
      have hh := γ.second_sum hM3_pos h3M3 hβpos hq0.le hq1.le hN_big P s₀ rfl g back
      unfold D
      simp_rw [hU_eq]
      exact hh
    have hEsum : (∑ u : Fin M3, E back u) / (M3 : ℝ) = (∑ u : Fin M3, E_raw back u) / (4 * (M3 : ℝ)) := by
      dsimp only [E]; rw [← Finset.sum_div, div_div]
    rw [hEsum, hM3R]
    calc (∑ u : Fin M3, E_raw back u) / (4 * ((N : ℝ) / 3))
        ≤ (4 * (N : ℝ) / β * D) / (4 * ((N : ℝ) / 3)) := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = 3 * D / β := by have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; field_simp
  -- Estimate both orientations on slices without deterministic jumps.
  set J_s2 : ℝ := 4 * rf.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))
  let jfIndex : Bool → Fin M3 → ℕ := fun back u =>
    if back then M3 + u.val else N - 1 - (N - (M3 + u.val))
  let Jumps := Finset.univ.filter γ.isJumpLayer
  let bad : Bool → Finset (Fin M3) := fun back =>
    Finset.univ.filter (fun u => ∃ t ∈ Jumps,
      2 * d * jfIndex back u ≤ t.val ∧ t.val < 2 * d * (jfIndex back u + 1))
  have hbadCard (back : Bool) : 2 * (bad back).card ≤ M3 := by
    have hi : Function.Injective (jfIndex back) := by
      intro u v he
      apply Fin.ext
      cases back <;> simp only [jfIndex, Bool.false_eq_true, ite_false, ite_true] at he <;> omega
    have hcard : (bad back).card ≤ K_jump :=
      (rounds_meeting_card_le (2 * d) _ hi Jumps).trans γ.card_isJumpLayer_le
    have hK : (K_jump : ℝ) * 240 ≤ (N : ℝ) := by linarith only [hK_N]
    have : K_jump * 240 ≤ N := by exact_mod_cast hK
    omega
  let εjump := (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ)
  let εbad := εjump + (20 * (εjump + Δ_reg) + Δ_reg)
  have hbadSum : Δ_ex + εbad ≤ C_abs * 1 * δ := by
    have h22 : (22 : ℝ) ≤ C_abs := le_trans (le_max_left _ _) (le_max_right _ _)
    have hex : 0 ≤ Δ_ex := by unfold Δ_ex; positivity
    have hreg : 0 ≤ Δ_reg := by unfold Δ_reg; have := rf.hC_rem; positivity
    have hjp : 0 ≤ εjump := by unfold εjump; positivity
    have h := mul_le_mul_of_nonneg_right h22 hδ_nn
    change 22 * (Δ_ex + εjump + Δ_reg) ≤ C_abs * δ at h
    unfold εbad
    linarith only [h, hex, hreg, hjp]
  have hfinish (back : Bool) (u : Fin M3) (Ns : ℝ) (hNs : Ns ≤ N_norm)
      (h : F back u ≤ Δ_ex + εbad +
        Real.sqrt (rf.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) * E_raw back u) +
        rf.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt Ns) :
      F back u ≤ C_abs * 1 * δ + Real.sqrt (J_s2 * E back u) +
        C_abs * 1 * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
    have hC : rf.C_dual ≤ C_abs := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have hJ : J_s2 * E back u = rf.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) * E_raw back u := by
      unfold J_s2 E; ring
    rw [hJ]
    refine h.trans (sum_mono_pair (sum_mono_pair hbadSum le_rfl) ?_)
    rw [mul_one]
    have := rf.hC_dual
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) (Real.sqrt_le_sqrt hNs)
      (Real.sqrt_nonneg _) (by positivity)
  have hF_bd : ∀ back, ∀ u : Fin M3, u ∉ bad back →
      F back u ≤ C_abs * 1 * δ + Real.sqrt (J_s2 * E back u) +
        C_abs * 1 * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
    intro back u hu
    have hjf_prob :
        γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω (cycLayer s₀ (2 * d * jfIndex back u))) ≤ εjump := by
      have hjlt : jfIndex back u < N := by unfold jfIndex; split <;> omega
      have hmul := Nat.mul_le_mul_left (2 * d) (show jfIndex back u + 1 ≤ N from hjlt)
      have hcy : (cycLayer s₀ (2 * d * jfIndex back u)).val = 2 * d * jfIndex back u := by
        simp only [cycLayer, s₀, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hjlt (by omega))
      have hsle : (cycLayer s₀ (2 * d * jfIndex back u)).val + 2 * d ≤ numLayers d N := by
        rw [hcy, ← Nat.mul_succ]; exact hmul
      apply γ.remProb_not_remJumpFreeRound_le hβpos hq0.le hq1.le P hsle
      intro k hk
      apply hu
      refine mem_filter.mpr ⟨mem_univ _, ⟨⟨_, _⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, ?_, ?_⟩⟩
      · dsimp; rw [hcy]; omega
      · dsimp; rw [hcy, Nat.mul_succ]; omega
    have hng_prob (z : Tor d L) (s : Fin (numLayers d N)) {R : ℕ}
        (hr : M3 / 2 ≤ R) (hs : s.val + 2 * d * R ≤ numLayers d N) :
        γ.remProb β q (fun ω => ¬ γ.remNashGood P (liftT 0 z) A M_nash s R ω) ≤ 20 * (εjump + Δ_reg) := by
      refine γ.remProb_not_remNashGood_le hβpos hq0.le hq1.le P (liftT 0 z) A
        (M_nash := M_nash) (Mstar := rf.Mstar) (by rw [← hrf_M]; exact rf.hMstar_nash) s (by omega) hs ?_ (fun i => hreg_any _ _)
      have hR : (N : ℝ) ≤ 12 * (R : ℝ) := by exact_mod_cast (show N ≤ 12 * R by omega)
      linarith only [hK_N, hR]
    have hscale : ∀ (R : ℕ), M3 / 2 ≤ R →
        C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ)) := by
      intro R hR
      have hR_ge : (N : ℝ) ≤ 12 * (R : ℝ) := by exact_mod_cast (show N ≤ 12 * R by omega)
      have hrat : β / 12 ≤ (R : ℝ) * β / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hN)]
        linarith only [mul_le_mul_of_nonneg_left hR_ge hβpos.le]
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrat
        (show -(d : ℝ) / 2 ≤ 0 by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 12), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12), div_inv_eq_mul] at hpow
      rw [neg_div, Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le,
        show ((1 : ℝ) / 2) * -(d : ℝ) = -((d : ℝ) / 2) by ring]
      have hC : C_pt * (12 : ℝ) ^ ((d : ℝ) / 2) ≤ rf.C₀_rem := by rw [hrf_C]; exact le_max_right _ _
      exact (mul_le_mul_of_nonneg_left hpow hCpt.le).trans (by
        rw [mul_comm (β ^ _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC (by positivity))
    cases back
    · -- Forward cross term: `ipT (U *ᵥ etaT {y}) g = ipT (K0[0 → 2dr] *ᵥ etaT {y}) (K0[2dr → 2dN]ᵀ *ᵥ g_fwd)`!
      set r := M3 + u.val
      set s_mid := cycLayer s₀ (2 * d * r)
      set s_jf := cycLayer s₀ (2 * d * (N - 1 - (N - r)))
      have hs : s₀.val + 2*d*r < numLayers d N := by
        simp only [s₀, Nat.zero_add, numLayers]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hsm_val : s_mid.val = 2*d*r := by
        simp only [s_mid, cycLayer, s₀, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      have hsjf_val : s_jf.val = 2 * d * (r - 1) := by
        have hsub : N - 1 - (N - r) = r - 1 := by omega
        rw [show s_jf = cycLayer s₀ (2 * d * (r - 1)) by dsimp [s_jf]; rw [hsub]]
        simp only [cycLayer, s₀, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      -- The obstacles stay fixed during the jump-free round ending at the middle slice.
      have hB_jf_eq : ∀ ω, γ.isRemCfg ω → γ.RemJumpFreeRound P ω s_jf →
          γ.occAt s_mid ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω =
          γ.occAt s_jf ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_jf ω := by
        intro ω hω hjf
        have hstep : s_jf.val + 2 * d = s_mid.val := by
          rw [hsjf_val, hsm_val, ← Nat.mul_succ, show (r-1).succ = r by omega]
        have hi : s_jf.val + 2 * d < numLayers d N := hstep.trans_lt s_mid.isLt
        have heq : (⟨s_jf.val + 2 * d, hi⟩ : Fin (numLayers d N)) = s_mid := Fin.ext hstep
        have he := γ.remBlocked_union_const_through_round P hω hjf (2 * d) le_rfl hi
        rwa [heq] at he
      set M_seg := fun ω => γ.remSegMatSeq β P ω (cycLayer s₀) (2 * d * r)
      set M_box := fun ω (_ : Tor d L) => γ.remSegBoxSeq β P ω (liftT 0 y) A (cycLayer s₀) (2 * d * r)
      set Y_raw := fun ω => (γ.remSegMatSeq β P ω (cycLayer s_mid) (2 * d * (N - r)))ᵀ *ᵥ g_fwd ω
      have hF_eq : F false u = γ.remExp β q (fun ω => ipT (M_seg ω *ᵥ etaT {y}) (Y_raw ω)) := by
        simp only [F, Bool.false_eq_true, ite_false]; apply congrArg (γ.remExp β q); funext ω
        rw [hU_eq ω, ← Matrix.mulVec_mulVec, ipT_mulVec]
        have hK0_sp : K0 ω = γ.remSegMatSeq β P ω (cycLayer s_mid) (2 * d * (N - r)) * M_seg ω := by
          unfold K0 M_seg s_mid
          rw [show 2 * d * N = 2 * d * r + 2 * d * (N - r) by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)],
            γ.remSegMatSeq_add]
        rw [hK0_sp, ← Matrix.mulVec_mulVec, ipT_mulVec]
      have hY_bd : ∀ ω, γ.isRemCfg ω → ∀ v, |Y_raw ω v| ≤ 1 := fun ω _ v => by
        have hz := γ.remSegMatSeq_doubly_stoch hβpos P ω (cycLayer s_mid) (2*d*(N-r))
        have ht := γ.remSeamMat_substoch false hq1.le
        have hf : ∀ z, |g_fwd ω z| ≤ 1 := abs_transpose_mulVec_bound ht.1
          (fun z => (ht.2.2 z).trans (sub_le_self 1 hq0.le)) (hg_bd ω)
        exact abs_transpose_mulVec_bound hz.1 (fun w => (hz.2.2 w).le) hf v

      let Good : SwCfg d L N hd → Tor d L → Prop := fun ω _ =>
        γ.RemJumpFreeRound P ω s_jf ∧ γ.remNashGood P (liftT 0 y) A M_nash s₀ r ω ∧
        regSliceZ rf.Mstar (liftBlocked (L := L) (liftT 0 y) (γ.occAt s_mid ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω)) (liftT 0 y) A
      have hExit : γ.remExp β q (fun ω => ∑ v, (M_seg ω v y - M_box ω y v y)) ≤ Δ_ex :=
        γ.second_exit hβpos hq0.le hq1.le P y (by linarith only [hA1]) s₀ hs
      have hBad : γ.remProb β q (fun ω => ¬ Good ω y) ≤ εbad := by
        have hj : γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω s_jf) ≤ εjump := hjf_prob
        have hng := hng_prob y s₀ (R := r) (by omega) hs.le
        exact (γ.remProb_not_and_le hβpos hq0.le hq1.le _ _).trans
          (sum_mono_pair hj ((γ.remProb_not_and_le hβpos hq0.le hq1.le _ _).trans
            (sum_mono_pair hng (hreg_any s_mid (liftT 0 y)))))
      have hCross := (remExp_cross_slice_le (hd3 := hd3) γ rf hFlow hM'_ge hβ1 hq0.le hq1.le hA_rem hA_sqβ hLA hp'0 hp'_le
        s_mid (fun ω => remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω) (fun ω => by rw [hB_eq_E]) (hBoot_all s_mid)
        {y} M_seg (fun ω _ v w => (γ.remSegMatSeq_doubly_stoch hβpos P ω _ _).1 v w)
        (fun ω _ w _ => ((γ.remSegMatSeq_doubly_stoch hβpos P ω _ _).2.2 w).le)
        M_box (fun ω _ _ _ v => (γ.remSegBoxSeq_nonneg_and_le hβpos P ω _ _ _ _).1 v _)
        (fun ω _ _ _ v => (γ.remSegBoxSeq_nonneg_and_le hβpos P ω _ _ _ _).2 v _)
        (fun ω _ w hw v hv => by
          rw [mem_singleton.mp hw] at hv ⊢
          unfold M_box
          rw [← γ.cutBox_inner β q P ω _ _ hs]
          by_contra hh
          have hr : 0 < r := by omega
          exact hv (γ.cutBox_inside (k := 2*d*r) (by positivity) hh).1)
        (fun ω hω w hw v hv => by
          rw [mem_singleton.mp hw]
          unfold M_box
          rw [← γ.cutBox_inner β q P ω _ _ hs]
          by_contra hh
          exact hy_free ω ((γ.cutBox_support hpins hω hh).mp hv))
        Good (fun ω => γ.RemJumpFreeRound P ω s_jf)
        (fun ω hω w hw hG => by
          rw [mem_singleton.mp hw]
          exact ⟨hG.1, hG.2.2, hforward r (by omega) (by omega) (by omega) ω hω hG.2.1⟩)
        Y_raw hY_bd (exitBound := Δ_ex) (badBound := εbad)
        (fun w hw => by rw [mem_singleton.mp hw]; exact hExit)
        (fun w hw => by rw [mem_singleton.mp hw]; exact hBad)).1
      have hNs : γ.remExp β q (fun ω => normSqT (Y_raw ω)) ≤ N_norm :=
        γ.remExp_mono hβpos hq0.le hq1.le (fun ω _ =>
          (γ.remSegMatSeq_transpose_normSq_le hβpos P ω (cycLayer s_mid)
            (2 * d * (N - r)) (g_fwd ω)).trans (γ.remSeamMat_normSq_le false hq0.le hq1.le (g ω)).2)
      have hDir : γ.remExp β q (fun ω => if γ.RemJumpFreeRound P ω s_jf then
          dirAll (γ.occAt s_mid ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω) (Y_raw ω)
          else 0) = E_raw false u := by
        change _ = γ.remExp β q (fun ω => if γ.RemJumpFreeRound P ω s_jf then
          dirAll (γ.occAt s_jf ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_jf ω) (Y_raw ω)
          else 0)
        apply Finset.sum_congr rfl
        intro ω _
        dsimp only
        by_cases hω : γ.isRemCfg ω
        · split_ifs with hj
          · rw [hB_jf_eq ω hω hj]
          · rfl
        · simp [remMass, hω]
      refine hfinish false u _ hNs ?_
      rw [hF_eq, ← hDir]
      simpa only [Finset.card_singleton, Nat.cast_one, one_pow, one_mul, mul_one] using hCross
    · -- Reverse propagation starts at x on the input side of the seam.
      let r := M3 + u.val
      let s_mid := cycLayer s₀ (2 * d * r)
      let R := N - r - 1
      let k := 2 * d * (N - r)
      have hsm_val : s_mid.val = 2 * d * r := by
        simp only [s_mid, cycLayer, s₀, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      have hk : s_mid.val + k = numLayers d N := by
        rw [hsm_val]; unfold k numLayers
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      have hk' : k = 2 * d * R + 2 * d := by
        rw [← Nat.mul_succ]; unfold k R; rw [show (N - r - 1).succ = N - r by omega]
      have hpre : s_mid.val + 2 * d * R < numLayers d N := by omega
      let M_seg := fun ω => (γ.remSegMatSeq β P ω (cycLayer s_mid) k)ᵀ
      let M_box := fun ω (_ : Tor d L) => (γ.remSegBoxSeq β P ω (liftT 0 x) A (cycLayer s_mid) k)ᵀ
      let Y_raw := fun ω => γ.remSegMatSeq β P ω (cycLayer s₀) (2 * d * r) *ᵥ g ω
      have hx_in : x ∈ boxT (liftT 0 x) A := by simp [boxT, redT_liftT, rhoT_self, show 0 ≤ A by linarith only [hA1]]
      have hsupp (ω) (v : Tor d L) (hv : v ∉ boxT (liftT 0 x) A) : M_box ω x v x = 0 := by
        have h := (γ.remSegBoxSeq_transpose_normSq_le hβpos P ω (liftT 0 x) A (cycLayer s_mid) k
          (etaT {x}) (fun z hz => by simp [etaT, show z ≠ x from fun h => hz (h.symm ▸ hx_in)])).2 v hv
        simpa [Matrix.mulVec, dotProduct, etaT, M_box] using h
      have hF_eq : F true u = (1 - q) * γ.remExp β q (fun ω => ipT (M_seg ω *ᵥ etaT {x}) (Y_raw ω)) := by
        rw [← γ.remExp_const_mul]
        simp only [F, ite_true]
        apply congrArg (γ.remExp β q)
        funext ω

        have hSeam : (γ.remSeamMat false q)ᵀ *ᵥ etaT {y} = (1 - q) • etaT {x} := by
          funext w; rw [γ.remSeamMat_false_transpose_mulVec_single_y]
          simp [etaT, mul_ite]
        have hK0_sp : K0 ω = γ.remSegMatSeq β P ω (cycLayer s_mid) k *
            γ.remSegMatSeq β P ω (cycLayer s₀) (2 * d * r) := by
          unfold K0
          rw [show 2 * d * N = 2 * d * r + k by
            unfold k; rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)], γ.remSegMatSeq_add]
        rw [hU_eq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hSeam, hK0_sp, Matrix.transpose_mul,
          ← Matrix.mulVec_mulVec, ipT_mulVec, Matrix.transpose_transpose, Matrix.mulVec_smul]
        simp only [ipT, M_seg, Y_raw, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      have hY_bd : ∀ ω, γ.isRemCfg ω → ∀ v, |Y_raw ω v| ≤ 1 := by
        intro ω _ v
        have hst := γ.remSegMatSeq_doubly_stoch hβpos P ω (cycLayer s₀) (2 * d * r)
        simp only [Y_raw, Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans_eq (hst.2.1 v))
        intro z _
        rw [abs_mul, abs_of_nonneg (hst.1 v z)]
        exact mul_le_of_le_one_right (hst.1 v z) (hg_bd ω z)
      let Good : SwCfg d L N hd → Tor d L → Prop := fun ω _ =>
        γ.RemJumpFreeRound P ω s_mid ∧ γ.remNashGood P (liftT 0 x) A M_nash s_mid R ω ∧
        regSliceZ rf.Mstar (liftBlocked (L := L) (liftT 0 x)
          (γ.occAt s_mid ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω)) (liftT 0 x) A
      have hpoint (ω) (hω : γ.isRemCfg ω) (hG : Good ω x) (v : Tor d L) :
          M_box ω x v x ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ)) := by
        have hC := rf.hC₀_rem
        by_cases hv : v ∈ boxT (liftT 0 x) A
        · by_cases hn : v ∈ γ.occAt s_mid ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω
          · have hz : M_box ω x v x = 0 := γ.box_entry_zero_to_seam β hP_eq hω (liftT 0 x) A s_mid hk v hn
            rw [hz]; positivity
          · change γ.remSegBoxSeq β P ω (liftT 0 x) A (cycLayer s_mid) k x v ≤ _
            rw [hk']
            apply γ.box_entry_continue_le hβpos P hω (liftT 0 x) A s_mid hpre (2 * d) v hv hn (by positivity)
            intro w hw hnw
            have h := hNash γ hβpos hN_big P hω (liftT 0 x) hA_nash hA_lt_RL hRL_lt s_mid
              (R := R) (by omega) hpre hG.2.1 v hv w hw hn hnw
            exact h.trans (hscale R (by omega))
        · rw [hsupp ω v hv]; positivity
      have hExit : γ.remExp β q (fun ω => ∑ v, (M_seg ω v x - M_box ω x v x)) ≤ Δ_ex := by
        let lay := fun t => cycLayer s_mid (k - 1 - t)
        have hi : ∀ a < k, ∀ b < k, lay a = lay b → a = b := by
          intro a ha b hb he
          have h := congrArg Fin.val he
          simp only [lay, cycLayer] at h
          rw [Nat.mod_eq_of_lt (by omega : s_mid.val + (k - 1 - a) < numLayers d N),
              Nat.mod_eq_of_lt (by omega : s_mid.val + (k - 1 - b) < numLayers d N)] at h
          omega
        refine γ.cut_exit_bound hβpos hq0.le hq1.le P x (A := A) (by linarith only [hA1])
          lay (k := k) (by omega) hi (fun ω v => M_seg ω v x - M_box ω x v x) ?_
        intro ω v
        unfold lay
        rw [γ.remSegMatSeq_rev_eq_transpose, γ.remSegBoxSeq_rev_eq_transpose]

      have hBad : γ.remProb β q (fun ω => ¬ Good ω x) ≤ εbad := by
        have hj : γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω s_mid) ≤ εjump := hjf_prob
        have hng := hng_prob x s_mid (R := R) (by omega) hpre.le
        exact (γ.remProb_not_and_le hβpos hq0.le hq1.le _ _).trans
          (sum_mono_pair hj ((γ.remProb_not_and_le hβpos hq0.le hq1.le _ _).trans
            (sum_mono_pair hng (hreg_any s_mid (liftT 0 x)))))
      have hCross := (remExp_cross_slice_le (hd3 := hd3) γ rf hFlow hM'_ge hβ1 hq0.le hq1.le
        hA_rem hA_sqβ hLA hp'0 hp'_le s_mid
        (fun ω => remBlockedAtLayer hL hd hN (Equiv.swap x y) P s_mid ω)
        (fun ω => by rw [hB_eq_E]) (hBoot_all s_mid)
        {x} M_seg (fun ω _ v w => (γ.remSegMatSeq_doubly_stoch hβpos P ω _ _).1 w v)
        (fun ω _ w _ => ((γ.remSegMatSeq_doubly_stoch hβpos P ω _ _).2.1 w).le)
        M_box (fun ω _ _ _ v => (γ.remSegBoxSeq_nonneg_and_le hβpos P ω _ _ _ _).1 _ v)
        (fun ω _ _ _ v => (γ.remSegBoxSeq_nonneg_and_le hβpos P ω _ _ _ _).2 _ v)
        (fun ω _ w hw => by rw [mem_singleton.mp hw]; exact hsupp ω)
        (fun ω hω w hw v hv => by
          rw [mem_singleton.mp hw]; exact γ.box_entry_zero_to_seam β hP_eq hω (liftT 0 x) A s_mid hk v hv)
        Good (fun ω => γ.RemJumpFreeRound P ω s_mid)
        (fun ω hω w hw hG => by
          rw [mem_singleton.mp hw]; exact ⟨hG.1, hG.2.2, hpoint ω hω hG⟩)
        Y_raw hY_bd (exitBound := Δ_ex) (badBound := εbad)
        (fun w hw => by rw [mem_singleton.mp hw]; exact hExit)
        (fun w hw => by rw [mem_singleton.mp hw]; exact hBad)).1
      have hNs : γ.remExp β q (fun ω => normSqT (Y_raw ω)) ≤ N_norm :=
        γ.remExp_mono hβpos hq0.le hq1.le (fun ω _ =>
          γ.remSegMatSeq_normSq_le hβpos P ω (cycLayer s₀) (2 * d * r) (g ω))
      refine hfinish true u _ hNs ?_
      rw [hF_eq]
      have haux := rf.hC_dual
      refine (mul_le_mul_of_nonneg_left hCross (sub_nonneg.mpr hq1.le)).trans ?_
      simp only [Finset.card_singleton, Nat.cast_one, one_pow, one_mul, mul_one]
      apply mul_le_of_le_one_left _ (by linarith only [hq0])
      have hex : 0 ≤ Δ_ex := by unfold Δ_ex; positivity
      have hreg : 0 ≤ Δ_reg := by unfold Δ_reg; have := rf.hC_rem; positivity
      have hb : 0 ≤ εbad := by unfold εbad εjump; positivity
      positivity
  let E₀ : Bool → Fin M3 → ℝ := fun _ _ => 3 * D / β
  have hE₀ (i : Bool) : (∫ u, E₀ i u ∂ν) = 3 * D / β := by
    simp only [E₀, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hF₀ (i : Bool) (u : Fin M3) :
      F i u ≤ C_abs * 1 * δ + Real.sqrt (2 * J_s2 * E₀ i u) +
        C_abs * 1 * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
    have hmean := hE_avg i
    rw [finProbMeasure_integral hM3_pos] at hmean
    obtain ⟨v, hv, he⟩ := choose_small_energy hM3_pos (E i) (hE_nn i) (bad i)
      (hbadCard i) (by positivity : 0 ≤ 3 * D / β) hmean
    have hJ : 0 ≤ J_s2 := by unfold J_s2; have := rf.hC_dual; positivity
    refine (hF_bd i v hv).trans (sum_mono_pair (sum_mono_pair le_rfl (Real.sqrt_le_sqrt ?_)) le_rfl)
    unfold E₀
    linarith only [mul_le_mul_of_nonneg_left he hJ]
  have hEnergy : 1 * γ.remReturnRateStep2 β q =
      direct + (∫ u, F false u ∂ν) + (∫ u, F true u ∂ν) - D := by
    simp only [F, Bool.false_eq_true, ite_false, ite_true, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul, one_mul]
    rw [hr2_eq]
    exact hEq6
  have hJ : 0 ≤ 2 * J_s2 := by unfold J_s2; have := rf.hC_dual; positivity
  have hdir : direct ≤ C_abs * 1 * (δ + 1 * β ^ (-(d : ℝ) / 2)) := by
    rw [neg_div]; exact hDirect
  have hres := hAbs d hd3 β (L : ℝ) q 1 1 δ (γ.remReturnRateStep2 β q) D
    (2 * J_s2) N_norm direct hβpos hL_pos hq0 hq1.le le_rfl zero_le_one hδ_nn hD_nn
    hJ hN_nn hqN_le_D (Fin M3) ν E₀ F
    (fun i => ⟨finProbMeasure_integrable hM3_pos _, finProbMeasure_integrable hM3_pos _,
      (hE₀ i).le, fun u => ⟨by unfold E₀; positivity, hF₀ i u⟩⟩)
    hdir hEnergy
  have hJscale : 2 * J_s2 / β = 8 * rf.C_dual * β ^ (-s_dim) := by
    unfold J_s2 s_dim
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le,
      show (1 : ℝ) / 2 * (2 - (d : ℝ)) = -((d : ℝ) / 2) + 1 by ring,
      Real.rpow_add hβpos, Real.rpow_one]
    field_simp
    ring
  simp only [one_mul, neg_div, hJscale] at hres
  have hother : 0 ≤ (L : ℝ) ^ (-(d : ℝ)) / q := by positivity
  have hc := rf.hC_dual
  change γ.remReturnRateStep2 β q + D / (2 * 1) ≤
    K_abs * (δ + β ^ (-s_dim) + 8 * rf.C_dual * β ^ (-s_dim) +
      (L : ℝ) ^ (-(d : ℝ)) / q) at hres
  linarith only [hres, hD_nn, mul_nonneg (mul_nonneg hKabs.le hc.le) hδ_nn,
    mul_nonneg (mul_nonneg hKabs.le hc.le) hother]

end GoodTraj

end
end TothOCW
