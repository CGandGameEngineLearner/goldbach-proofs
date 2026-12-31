import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusSlicePairing

open scoped BigOperators Matrix Classical

namespace TothOCW
noncomputable section

/-! ## Section 3: Direct return term bound and Eq. (17) energy absorption -/

/-- Direct term `cfgExp ⟨Uext *ᵥ etaT T₀, etaT T₀⟩` bound (both general `m` and sparse `T₀`). -/
lemma cfgExp_direct_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d) (hL : Even L) (hN : 0 < N)
    {β q A p_boot : ℝ} (hβ : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN2 : 2 ≤ N) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_all : bt.A₀_all ≤ A) (hA_prop : bt.C_prop * β ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s_m : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s_m ω) ≤ p_boot ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (b_T : ℝ)
    (hbT : ∀ x ∈ T₀, ((T₀.filter (fun y => rhoT y x ≤ A)).card : ℝ) ≤ b_T) :
    cfgExp (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ipT (Uext hL bt.hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀)) ≤
      (T₀.card : ℝ) * (Real.exp (-bt.c_prop * β) +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) +
        b_T * bt.C_pt * β ^ (-(d : ℝ) / 2)) := by
  let hd := bt.hd
  have hβpos : 0 < β := by linarith
  have hA_nash : bt.A₀_nash ≤ A := (le_max_left _ _).trans hA_all
  have hA_flow : bt.fc.A₀_flow ≤ A := (le_max_right _ _).trans hA_all
  have hA1 : 1 ≤ A := bt.hA₀_all_ge1.trans hA_all
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by linarith
    have hdiv : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  have hA_lt_RL : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith
  let P := softPins d L N ∪ testPins s₀ T₀
  have hpt : ∀ ω : SwCfg d L N hd,
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀) ≤
      ∑ x ∈ T₀, (exitMass hL hd hN β P ω (liftT (L := L) 0 x) A s₀ (2 * d * N) x +
        (if ¬ nashGood hL hd hN P (liftT (L := L) 0 x) A bt.M_nash s₀ N ω then (1 : ℝ) else 0) +
        b_T * bt.C_pt * β ^ (-(d : ℝ) / 2)) := by
    intro ω
    have hU : ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀) =
        (1 - q) * ∑ x ∈ T₀, ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x := by
      unfold Uext ipT
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (s₁ := T₀) (Finset.subset_univ _)]
      · trans (∑ y ∈ T₀, ∑ x ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x)
        · apply Finset.sum_congr rfl; intro y hy
          simp only [Matrix.mulVec, dotProduct, etaT, hy, ite_true, mul_one]
          rw [← Finset.sum_subset (s₁ := T₀) (Finset.subset_univ _)]
          · exact Finset.sum_congr rfl (fun x hx => by simp [hx])
          · intro x _ hx; simp [hx]
        · exact Finset.sum_comm
      · intro y _ hy; simp [etaT, hy]
    have hK_nn : ∀ y x, 0 ≤ Kext hL hd hN β s₀ T₀ ω y x :=
      fun y x => (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * N)).1 y x
    have h1q : (1 - q) * ∑ x ∈ T₀, ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x ≤
        ∑ x ∈ T₀, ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x := by
      have hnn : 0 ≤ ∑ x ∈ T₀, ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hK_nn y x))
      nlinarith
    rw [hU]
    refine h1q.trans (Finset.sum_le_sum (fun x hx => ?_))
    set x₀ := liftT (L := L) 0 x
    have hx_red : redT (L := L) x₀ = x := redT_liftT 0 x
    have hex_nn := exitMass_nonneg hL hd hN hβpos P ω x₀ A s₀ (2 * d * N) x
    have hb_nn : 0 ≤ b_T * bt.C_pt * β ^ (-(d : ℝ) / 2) := by
      have hb0 : 0 ≤ b_T := le_trans (Nat.cast_nonneg _) (hbT x hx)
      exact mul_nonneg (mul_nonneg hb0 bt.hC_pt.le) (Real.rpow_nonneg hβpos.le _)
    by_cases hng : nashGood hL hd hN P x₀ A bt.M_nash s₀ N ω
    · simp only [hng, not_true_eq_false, ite_false, add_zero]
      have hsplit : ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x =
          (∑ y ∈ T₀, (Kext hL hd hN β s₀ T₀ ω y x - extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x)) +
          ∑ y ∈ T₀, extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; ring
      rw [hsplit]
      have hpart1 : ∑ y ∈ T₀, (Kext hL hd hN β s₀ T₀ ω y x - extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x) ≤
          exitMass hL hd hN β P ω x₀ A s₀ (2 * d * N) x := by
        calc ∑ y ∈ T₀, (Kext hL hd hN β s₀ T₀ ω y x - extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x)
            ≤ ∑ y : Tor d L, (Kext hL hd hN β s₀ T₀ ω y x - extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x) :=
              Finset.sum_le_univ_sum_of_nonneg (fun y => sub_nonneg.mpr
                (extSegBox_le_extSegMat hL hd hN hβpos P ω x₀ A s₀ (2 * d * N) y x))
          _ = 1 - ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x := by
              rw [Finset.sum_sub_distrib]
              have hcol := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * N)).2.2 x
              exact congrArg (· - _) hcol
          _ ≤ exitMass hL hd hN β P ω x₀ A s₀ (2 * d * N) x := by
              unfold exitMass
              linarith [Finset.sum_le_univ_sum_of_nonneg (s := boxT x₀ A)
                (fun y => extSegBox_nonneg hL hd hN hβpos P ω x₀ A s₀ (2 * d * N) y x)]
      have hpart2 : ∑ y ∈ T₀, extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x ≤
          b_T * bt.C_pt * β ^ (-(d : ℝ) / 2) := by
        have hx_box : x ∈ boxT x₀ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_red, rhoT_self]; linarith⟩
        have hsum_filt : ∑ y ∈ T₀, extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x =
            ∑ y ∈ T₀.filter (fun y => rhoT y x ≤ A), extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun y => rhoT y x ≤ A) T₀)]
          intro y hyT hyF
          have hnot : y ∉ boxT x₀ A := by
            intro hb; apply hyF
            exact Finset.mem_filter.mpr ⟨hyT, by rw [← hx_red]; exact (Finset.mem_filter.mp hb).2⟩
          exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β P ω x₀ A s₀ (by positivity) hnot
        rw [hsum_filt]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hNB : (N : ℝ) * β / (N : ℝ) = β := by field_simp
        calc ∑ y ∈ T₀.filter (fun y => rhoT y x ≤ A), extSegBox hL hd hN β P ω x₀ A s₀ (2 * d * N) y x
            ≤ ∑ _y ∈ T₀.filter (fun y => rhoT y x ≤ A), bt.C_pt * β ^ (-(d : ℝ) / 2) := by
              apply Finset.sum_le_sum; intro y hy
              have hyT : y ∈ T₀ := (Finset.mem_filter.mp hy).1
              have hy_box : y ∈ boxT x₀ A :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_red]; exact (Finset.mem_filter.mp hy).2⟩
              have hxn := testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hx
              have hyn := testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hyT
              have hpt_y := bt.hNash hL hN hβpos hN_big s₀ T₀ ω x₀ hA_nash hA_lt_RL hRL_lt s₀ hN2 hng
                x hx_box y hy_box hxn (by rw [cycLayer_numLayers]; exact hyn)
              rwa [hNB] at hpt_y
          _ = ((T₀.filter (fun y => rhoT y x ≤ A)).card : ℝ) * (bt.C_pt * β ^ (-(d : ℝ) / 2)) := by simp
          _ ≤ b_T * (bt.C_pt * β ^ (-(d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (hbT x hx) (mul_nonneg bt.hC_pt.le (Real.rpow_nonneg hβpos.le _))
          _ = b_T * bt.C_pt * β ^ (-(d : ℝ) / 2) := by ring
      linarith
    · simp only [hng, not_false_eq_true, ite_true]
      have hcol : ∑ y ∈ T₀, Kext hL hd hN β s₀ T₀ ω y x ≤ 1 := by
        calc _ ≤ ∑ y : Tor d L, Kext hL hd hN β s₀ T₀ ω y x :=
              Finset.sum_le_univ_sum_of_nonneg (fun y => hK_nn y x)
          _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * N)).2.2 x
      linarith
  calc cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀))
      ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ x ∈ T₀,
          (exitMass hL hd hN β P ω (liftT (L := L) 0 x) A s₀ (2 * d * N) x +
           (if ¬ nashGood hL hd hN P (liftT (L := L) 0 x) A bt.M_nash s₀ N ω then (1 : ℝ) else 0) +
           b_T * bt.C_pt * β ^ (-(d : ℝ) / 2))) := cfgExp_mono hβpos hN hq0 hq1 hpt
    _ = ∑ x ∈ T₀, (cfgExp (L := L) (N := N) (hd := hd) β q
          (fun ω => exitMass hL hd hN β P ω (liftT (L := L) 0 x) A s₀ (2 * d * N) (redT (liftT (L := L) 0 x))) +
          cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => ¬ nashGood hL hd hN P (liftT (L := L) 0 x) A bt.M_nash s₀ N ω) +
          b_T * bt.C_pt * β ^ (-(d : ℝ) / 2)) := by
        unfold cfgExp
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, cfgMass_sum_eq_one, one_mul, redT_liftT]
        congr 2; unfold cfgProb
        apply Finset.sum_congr rfl; intro ω _
        by_cases h : ¬ nashGood hL hd hN P (liftT (L := L) 0 x) A bt.M_nash s₀ N ω <;> simp [h]
    _ ≤ ∑ _x ∈ T₀, (Real.exp (-bt.c_prop * β) +
          10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
            bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) +
          b_T * bt.C_pt * β ^ (-(d : ℝ) / 2)) := by
        apply Finset.sum_le_sum; intro x _
        have h1 := (bt.hExitOne hL hN hβ hq0 hq1 P (liftT (L := L) 0 x) hA_prop s₀ le_rfl).1
        have h2 := cfgProb_not_nashGood_le bt hL hN hβpos hq0 hq1 hA_flow hLA hp0 hp_le hBoot_all s₀ T₀ (liftT (L := L) 0 x) s₀ hN
        linarith
    _ = _ := by simp; ring

private lemma ipT_mul_mulVec_left {d L : ℕ} [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((B * A) *ᵥ u) v = ipT (A *ᵥ u) (Bᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  exact ipT_mulVec B (A *ᵥ u) v

private lemma ipT_transpose_mul_mulVec_left {d L : ℕ} [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((B * A)ᵀ *ᵥ u) v = ipT (Bᵀ *ᵥ u) (A *ᵥ v) := by
  rw [Matrix.transpose_mul, ipT_mul_mulVec_left, Matrix.transpose_transpose]

private lemma ipT_smul_mulVec {d L : ℕ} [NeZero L] (c : ℝ) (M : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((c • M) *ᵥ u) v = c * ipT (M *ᵥ u) v := by
  simp only [ipT, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Eq. `(17)` energy-absorption theorem: given the sparse-blocked bootstrap hypothesis at all layers,
bounds `returnRate s₀ T₀ + D / (2 * |T₀|)` in BOTH the general-`m` and sparse-`T₀` regimes. -/
theorem returnRate_absorption {d : ℕ} (bt : BootToolkit d) :
    ∃ K_abs : ℝ, 0 < K_abs ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q A p_boot : ℝ} (hβ : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
        8 * (d : ℝ) * β ≤ (N : ℝ) →
        bt.A₀_all ≤ A → bt.C_prop * β ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
        0 ≤ p_boot → p_boot ≤ bt.fc.p₀_sp →
        (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ p_boot ^ F.card) →
        ∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty),
        let δ := Real.exp (-bt.c_prop * β) +
          (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)
        let D := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          dirichletT hL bt.hd hN β q s₀ T₀ ω
            ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ) hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀))
        (returnRate hL bt.hd hN β q s₀ T₀ + D / (2 * (T₀.card : ℝ)) ≤
          K_abs * (δ + (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) +
            (4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((T₀.card : ℝ) * β) +
            (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q)) ∧
        (sparseT (3 * (bt.fc.M_sp : ℝ)) T₀ →
          returnRate hL bt.hd hN β q s₀ T₀ + D / (2 * (T₀.card : ℝ)) ≤
          K_abs * (δ + (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2) +
            (4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (T₀.card : ℝ) * A ^ ((1 : ℝ) / 100)) / ((T₀.card : ℝ) * β) +
            (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q)) := by
  let hd := bt.hd
  let C_abs : ℝ := max 1 (max 11 (max bt.fc.C_dual bt.C_pt))
  have hCabs1 : 1 ≤ C_abs := le_max_left _ _
  obtain ⟨K_abs, hKabs, hAbs⟩ := Conjectures.EdgePublic.TothReturnEnergyAbsorption C_abs hCabs1
  refine ⟨K_abs, hKabs, ?_⟩
  intro L N _ hL hN hN6 β q A p_boot hβ hq0 hq1 hN_big hA_all hA_prop hLA hp0 hp_le hBoot_all s₀ T₀ hT₀ δ D
  let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hA1 : 1 ≤ A := bt.hA₀_all_ge1.trans hA_all
  have hs_ge1 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hβ
  have hs_leA : Real.sqrt β ≤ A := by
    have h1 : Real.sqrt β ≤ β := by
      have : Real.sqrt β ^ 2 ≤ β ^ 2 := by rw [Real.sq_sqrt hβpos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg β]
    have h2 : β ≤ bt.C_prop * β := by nlinarith [bt.hC_prop]
    linarith
  have hs_pos : 0 < Real.sqrt β := by linarith
  obtain ⟨k6, hk6⟩ := hN6
  set M3 : ℕ := N / 3
  have hM3_ge2 : 2 ≤ M3 := by omega
  have hM3_pos : 0 < M3 := by omega
  have hN_ge2 : 2 ≤ N := by omega
  have hM3_cast : (M3 : ℝ) = (N : ℝ) / 3 := by
    have h3 : 3 * M3 = N := by omega
    have hcast : 3 * (M3 : ℝ) = (N : ℝ) := by exact_mod_cast h3
    linarith
  let P := softPins d L N ∪ testPins s₀ T₀
  let g : SwCfg d L N bt.hd → Tor d L → ℝ := fun ω =>
    (mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀
  have hg_bd : ∀ ω v, |g ω v| ≤ 1 := by
    intro ω v
    have hf := (mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds v
    simp only [g, Pi.sub_apply, etaT]; rw [abs_le]; split_ifs <;> constructor <;> linarith
  let N_norm : ℝ := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => normSqT (g ω))
  have hN_nn : 0 ≤ N_norm := cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => normSqT_nonneg (g ω))
  have hqN_le_D : q * N_norm ≤ D := by
    rw [← cfgExp_const_mul]
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    have hsq : normSqT (g ω) = ipT (g ω) (g ω) := by unfold normSqT ipT; simp_rw [sq]
    rw [hsq]
    exact (mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (g ω)
  have hD_nn : 0 ≤ D := le_trans (mul_nonneg hq0.le hN_nn) hqN_le_D
  have hδ_nn : 0 ≤ δ := by
    unfold δ
    have h0 := (Real.exp_pos (-bt.c_prop * β)).le
    have h1 : 0 ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by positivity
    have h2 : 0 ≤ bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) := by have := bt.fc.hC_sp.le; positivity
    have h3 : 0 ≤ bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) :=
      mul_nonneg bt.fc.hC_sp.le (Real.exp_pos _).le
    linarith only [h0, h1, h2, h3]
  let E_raw : Bool → Fin M3 → ℝ := fun back u =>
    if back then
      let r_fwd := M3 + u.val
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r_fwd)) then
          dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r_fwd)) ω)
            (extSegMat hL hd hN β P ω s₀ (2 * d * r_fwd) *ᵥ g ω)
        else 0)
    else
      let r_bwd := M3 + u.val
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r_bwd))) then
          dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r_bwd))) ω)
            ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r_bwd))) (2 * d * r_bwd))ᵀ *ᵥ g ω)
        else 0)
  let E : Bool → Fin M3 → ℝ := fun back u => E_raw back u / 4
  let F : Bool → Fin M3 → ℝ := fun back _ =>
    if back then
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ etaT T₀) (g ω))
    else
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (g ω))
  let : MeasurableSpace (Fin M3) := ⊤
  let ν := finProbMeasure M3
  have : MeasureTheory.IsProbabilityMeasure ν := finProbMeasure_isProb hM3_pos
  have hE_nn : ∀ back u, 0 ≤ E back u := by
    intro back u; apply div_nonneg _ (by norm_num)
    unfold E_raw; split_ifs <;>
      exact cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
  have hE_avg : ∀ back : Bool, (∫ u, E back u ∂ν) ≤ 3 * D / β := by
    intro back; rw [finProbMeasure_integral hM3_pos]
    have hsum_le : (β / (N : ℝ)) * ∑ u : Fin M3, E_raw back u ≤ 4 * D := by
      let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h => by
        have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
      cases back
      · have hpt : ∀ ω : SwCfg d L N hd,
            (β / (N : ℝ)) * ∑ u : Fin M3,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
              else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω (g ω) := by
          intro ω
          refine le_trans ?_ (sum_jumpFree_dirAll_bwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (g ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub_eq : ∑ u : Fin M3,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
              else 0) =
              ∑ r ∈ Finset.univ.image emb,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
              else 0) :=
            (Finset.sum_image (f := fun r : Fin N =>
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
              else 0) (fun a _ b _ h => hemb_inj h)).symm
          rw [hsub_eq]
          exact Finset.sum_le_univ_sum_of_nonneg (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
        have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
        rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
        simpa [E_raw] using hExp
      · have hpt : ∀ ω : SwCfg d L N hd,
            (β / (N : ℝ)) * ∑ u : Fin M3,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (M3 + u.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (M3 + u.val))) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * (M3 + u.val)) *ᵥ g ω)
              else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω (g ω) := by
          intro ω
          refine le_trans ?_ (sum_jumpFree_dirAll_fwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (g ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub_eq : ∑ u : Fin M3,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (M3 + u.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (M3 + u.val))) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * (M3 + u.val)) *ᵥ g ω)
              else 0) =
              ∑ r ∈ Finset.univ.image emb,
              (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ g ω)
              else 0) :=
            (Finset.sum_image (f := fun r : Fin N =>
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ g ω)
              else 0) (fun a _ b _ h => hemb_inj h)).symm
          rw [hsub_eq]
          exact Finset.sum_le_univ_sum_of_nonneg (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
        have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
        rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
        simpa [E_raw] using hExp
    have hsumE : ∑ u : Fin M3, E back u = (∑ u : Fin M3, E_raw back u) / 4 := by
      unfold E; rw [← Finset.sum_div]
    rw [hsumE, hM3_cast]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_div, div_le_div_iff₀ (by positivity) hβpos]
    have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hsum_le
    have h1 : (β / (N : ℝ)) * (∑ u : Fin M3, E_raw back u) * (N : ℝ) = β * ∑ u : Fin M3, E_raw back u := by
      field_simp
    nlinarith only [hmul, h1]
  have hScale_M3 : ∀ {R : ℕ}, M3 ≤ R →
      ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt β) ^ (-(d : ℝ)) := by
    intro R hR
    have hR_ge : (N : ℝ) / 3 ≤ (R : ℝ) := by rw [← hM3_cast]; exact_mod_cast hR
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hratio : β / 3 ≤ (R : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]; nlinarith only [hR_ge, hβpos]
    have h1 : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (β / 3) ^ (-(d : ℝ) / 2) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
      have hneg : -(d : ℝ) / 2 < 0 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr bt.hd
        linarith
      exact (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
        (div_pos hβpos (by norm_num)) hneg).mpr hratio
    have h2 : (β / 3) ^ (-(d : ℝ) / 2) = (3 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt β) ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 3), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
      congr 2; ring
    linarith only [h1, h2]
  have hF_bounds : ∀ (back : Bool) (u : Fin M3),
      (F back u ≤ C_abs * (T₀.card : ℝ) * δ +
        Real.sqrt ((4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) * E back u) +
        C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm) ∧
      (sparseT (3 * (bt.fc.M_sp : ℝ)) T₀ →
        F back u ≤ C_abs * (T₀.card : ℝ) * δ +
        Real.sqrt ((4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (T₀.card : ℝ) * A ^ ((1 : ℝ) / 100)) * E back u) +
        C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm) := by
    intro back u
    have hC11 : (11 : ℝ) ≤ C_abs := le_trans (le_max_left _ _) (le_max_right _ _)
    have hCdual : bt.fc.C_dual ≤ C_abs :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have herr_le : Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) ≤
        C_abs * δ := by
      unfold δ
      have hex0 := (Real.exp_pos (-bt.c_prop * β)).le
      have h1 : 0 ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by positivity
      have h2 : 0 ≤ bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) := by have := bt.fc.hC_sp.le; positivity
      have h3 : 0 ≤ bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) :=
        mul_nonneg bt.fc.hC_sp.le (Real.exp_pos _).le
      nlinarith only [hC11, hex0, h1, h2, h3]
    have hterm1 : (T₀.card : ℝ) * (Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp))) ≤
        C_abs * (T₀.card : ℝ) * δ := by
      have hm := mul_le_mul_of_nonneg_left herr_le (Nat.cast_nonneg (α := ℝ) T₀.card)
      linarith only [hm]
    have h4E : ∀ J : ℝ, (4 * J) * E back u = J * E_raw back u := fun J => by unfold E; ring
    have hscale_out : ∀ (val E_val J J' : ℝ), J' = 4 * J →
        val ≤ (T₀.card : ℝ) * (Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
            bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp))) +
          Real.sqrt (J * E_raw back u) +
          bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt E_val →
        E_val ≤ N_norm →
        (1 - q) * val ≤ C_abs * (T₀.card : ℝ) * δ + Real.sqrt (J' * E back u) +
          C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
      intro val E_val J J' hJ hval hEv
      rw [hJ, h4E J]
      have hterm3 : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt E_val ≤
          C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
        calc _ ≤ bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEv)
                (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdual (Nat.cast_nonneg _))
                (Real.rpow_nonneg (Nat.cast_nonneg L) _)) (Real.sqrt_nonneg _)
      have hRHS_nn : 0 ≤ C_abs * (T₀.card : ℝ) * δ + Real.sqrt (J * E_raw back u) +
          C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
        have h1 : 0 ≤ C_abs * (T₀.card : ℝ) * δ := by positivity
        have h2 : 0 ≤ Real.sqrt (J * E_raw back u) := Real.sqrt_nonneg _
        have h3 : 0 ≤ C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCabs1]) (Nat.cast_nonneg _))
            (Real.rpow_nonneg (Nat.cast_nonneg L) _)) (Real.sqrt_nonneg _)
        linarith only [h1, h2, h3]
      have hle : val ≤ C_abs * (T₀.card : ℝ) * δ + Real.sqrt (J * E_raw back u) +
          C_abs * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_norm := by
        linarith only [hval, hterm1, hterm3]
      have h1q0 : 0 ≤ 1 - q := by linarith only [hq1]
      have h1q1 : 1 - q ≤ 1 := by linarith only [hq0]
      exact (mul_le_mul_of_nonneg_left hle h1q0).trans (mul_le_of_le_one_left hRHS_nn h1q1)
    cases back
    · let r_bwd := M3 + u.val
      let r_fwd := N - r_bwd
      have hr_fwd_ge : M3 ≤ r_fwd := by omega
      have hr_fwd_ge2 : 2 ≤ r_fwd := by omega
      let s_mid := cycLayer s₀ (2 * d * r_fwd)
      let s_blk := cycLayer s₀ (2 * d * (N - 1 - r_bwd))
      let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
        (extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd))ᵀ *ᵥ g ω
      have hY_bd : ∀ ω v, |Y_raw ω v| ≤ 1 := by
        intro ω v; simp only [Y_raw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v * g ω w|
            ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v * g ω w| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v := by
              apply Finset.sum_le_sum; intro w _
              rw [abs_mul, abs_of_nonneg ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 w v)]
              exact mul_le_of_le_one_right ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 w v) (hg_bd ω w)
          _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).2.2 v
      have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ N_norm :=
        cfgExp_mono hβpos hN hq0.le hq1.le (fun ω => extSegMat_transpose_normSq_le hL hd hN hβpos P ω _ _ (g ω))
      have hBlkEq : ∀ ω, JumpFreeRound hL hd hN P ω s_blk →
          blockedAtLayer hL hd hN P s_blk ω = blockedAtLayer hL hd hN P s_mid ω := by
        intro ω hjf
        have hstep := blockedAtLayer_const_of_jumpFreeRound hL hd hN s₀ T₀ ω s_blk hjf (2 * d) le_rfl
        have hcyc : cycLayer s_blk (2 * d) = s_mid := by
          dsimp only [s_blk, s_mid]; rw [cycLayer_add_val]; congr 1
          have : N - 1 - r_bwd + 1 = r_fwd := by omega
          calc 2 * d * (N - 1 - r_bwd) + 2 * d = 2 * d * (N - 1 - r_bwd + 1) := by ring
            _ = 2 * d * r_fwd := by rw [this]
        rw [hcyc] at hstep; exact hstep.symm
      have hpair := cfgExp_slice_pairing bt hL hN hβpos hq0.le hq1.le hN_big hA_all hs_ge1 hs_leA hLA
        hp0 hp_le hBoot_all s₀ T₀ T₀ false s₀ s_blk hr_fwd_ge2 (hScale_M3 hr_fwd_ge) hBlkEq
        (fun ω v hv => testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hv)
        (fun x₀ => (bt.hExitOne hL hN hβ hq0.le hq1.le P x₀ hA_prop s₀ (by omega : r_fwd ≤ N)).1)
        Y_raw hY_bd
      simp only [Bool.false_eq_true, ite_false] at hpair
      have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s_blk then
            dirAll (blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s_blk ω) (Y_raw ω)
          else 0) = E_raw false u := rfl
      rw [hE_eq] at hpair
      have hF_eq : F false u = (1 - q) *
          cfgExp (L := L) (N := N) (hd := hd) β q
            (fun ω => ipT (extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * r_fwd) *ᵥ etaT T₀) (Y_raw ω)) := by
        simp only [F, Bool.false_eq_true, ite_false]; rw [← cfgExp_const_mul]
        unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
        dsimp only [Uext, Kext, Y_raw, P]
        have hseg : extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (numLayers d N) =
            extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s_mid (2 * d * r_bwd) *
              extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * r_fwd) := by
          rw [extSegMat_add]; congr 1
          unfold numLayers; have : r_fwd + r_bwd = N := by omega
          calc 2 * d * N = 2 * d * (r_fwd + r_bwd) := by rw [this]
            _ = 2 * d * r_fwd + 2 * d * r_bwd := by ring
        rw [hseg, ipT_smul_mulVec, ipT_mul_mulVec_left]
      rw [hF_eq]
      exact ⟨hscale_out _ _ _ _ (by ring) hpair.1 hY_norm,
        fun hsp => hscale_out _ _ _ _ (by ring) (hpair.2 hsp) hY_norm⟩
    · let r_fwd := M3 + u.val
      let r_bwd := N - r_fwd
      have hr_bwd_ge : M3 ≤ r_bwd := by omega
      have hr_bwd_ge2 : 2 ≤ r_bwd := by omega
      let s_mid := cycLayer s₀ (2 * d * r_fwd)
      let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
        extSegMat hL hd hN β P ω s₀ (2 * d * r_fwd) *ᵥ g ω
      have hY_bd : ∀ ω v, |Y_raw ω v| ≤ 1 := by
        intro ω v; simp only [Y_raw, Matrix.mulVec, dotProduct]
        calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_fwd) v w * g ω w|
            ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s₀ (2 * d * r_fwd) v w * g ω w| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_fwd) v w := by
              apply Finset.sum_le_sum; intro w _
              rw [abs_mul, abs_of_nonneg ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 v w)]
              exact mul_le_of_le_one_right ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 v w) (hg_bd ω w)
          _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).2.1 v
      have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ N_norm :=
        cfgExp_mono hβpos hN hq0.le hq1.le (fun ω => extSegMat_normSq_le hL hd hN hβpos P ω _ _ (g ω))
      have hcyc_back : cycLayer s_mid (2 * d * r_bwd) = s₀ := by
        dsimp only [s_mid]; rw [cycLayer_add_val]
        have hsum : 2 * d * r_fwd + 2 * d * r_bwd = 2 * d * N := by
          have : r_fwd + r_bwd = N := by omega
          calc 2 * d * r_fwd + 2 * d * r_bwd = 2 * d * (r_fwd + r_bwd) := by ring
            _ = 2 * d * N := by rw [this]
        rw [hsum, cycLayer_numLayers]
      have hpair := cfgExp_slice_pairing bt hL hN hβpos hq0.le hq1.le hN_big hA_all hs_ge1 hs_leA hLA
        hp0 hp_le hBoot_all s₀ T₀ T₀ true s_mid s_mid hr_bwd_ge2 (hScale_M3 hr_bwd_ge)
        (fun _ _ => rfl)
        (fun ω v hv => by simp only [ite_true]; rw [hcyc_back]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hv)
        (fun x₀ => (bt.hExitOne hL hN hβ hq0.le hq1.le P x₀ hA_prop s_mid (by omega : r_bwd ≤ N)).2)
        Y_raw hY_bd
      simp only [ite_true] at hpair
      have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s_mid then
            dirAll (blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s_mid ω) (Y_raw ω)
          else 0) = E_raw true u := rfl
      rw [hE_eq] at hpair
      have hF_eq : F true u = (1 - q) *
          cfgExp (L := L) (N := N) (hd := hd) β q
            (fun ω => ipT ((extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s_mid (2 * d * r_bwd))ᵀ *ᵥ etaT T₀) (Y_raw ω)) := by
        simp only [F, ite_true]; rw [← cfgExp_const_mul]
        unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
        dsimp only [Uext, Kext, Y_raw, P]
        have hseg : extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (numLayers d N) =
            extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s_mid (2 * d * r_bwd) *
              extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * r_fwd) := by
          rw [extSegMat_add]; congr 1
          unfold numLayers; have : r_fwd + r_bwd = N := by omega
          calc 2 * d * N = 2 * d * (r_fwd + r_bwd) := by rw [this]
            _ = 2 * d * r_fwd + 2 * d * r_bwd := by ring
        rw [hseg, Matrix.transpose_smul, ipT_smul_mulVec, ipT_transpose_mul_mulVec_left]
      rw [hF_eq]
      exact ⟨hscale_out _ _ _ _ (by ring) hpair.1 hY_norm,
        fun hsp => hscale_out _ _ _ _ (by ring) (hpair.2 hsp) hY_norm⟩
  let direct := cfgExp (L := L) (N := N) (hd := hd) β q
    (fun ω => ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀))
  have hAvgF_false : (∫ u, F false u ∂ν) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (g ω)) := by
    rw [finProbMeasure_integral hM3_pos]
    simp only [F, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM3ne : (M3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM3_pos.ne'
    field_simp
  have hAvgF_true : (∫ u, F true u ∂ν) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ etaT T₀) (g ω)) := by
    rw [finProbMeasure_integral hM3_pos]
    simp only [F, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM3ne : (M3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM3_pos.ne'
    field_simp
  have hEnergy : (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ =
      direct + (∫ u, F false u ∂ν) + (∫ u, F true u ∂ν) - D := by
    rw [hAvgF_false, hAvgF_true]; exact energy_identity_eq6 hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀
  have hDirect_of_b : ∀ (b_T : ℝ), 0 ≤ b_T →
      (∀ x ∈ T₀, ((T₀.filter (fun y => rhoT y x ≤ A)).card : ℝ) ≤ b_T) →
      direct ≤ C_abs * (T₀.card : ℝ) * (δ + b_T * β ^ (-(d : ℝ) / 2)) := by
    intro b_T hb0 hbT
    have hdir := cfgExp_direct_le bt hL hN hβ hq0.le hq1.le hN_ge2 hN_big hA_all hA_prop hLA
      hp0 hp_le hBoot_all s₀ T₀ b_T hbT
    have hC10 : (10 : ℝ) ≤ C_abs := by
      have h11 : (11 : ℝ) ≤ C_abs := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [h11]
    have hCpt : bt.C_pt ≤ C_abs :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    refine hdir.trans ?_
    have h1 : Real.exp (-bt.c_prop * β) +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) ≤
        C_abs * δ := by
      unfold δ
      have hex0 := (Real.exp_pos (-bt.c_prop * β)).le
      have h1' : 0 ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by positivity
      have h2' : 0 ≤ bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) := by have := bt.fc.hC_sp.le; positivity
      have h3' : 0 ≤ bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) :=
        mul_nonneg bt.fc.hC_sp.le (Real.exp_pos _).le
      nlinarith only [hC10, hex0, h1', h2', h3']
    have h2 : b_T * bt.C_pt * β ^ (-(d : ℝ) / 2) ≤ C_abs * (b_T * β ^ (-(d : ℝ) / 2)) := by
      have hnn : 0 ≤ b_T * β ^ (-(d : ℝ) / 2) := mul_nonneg hb0 (Real.rpow_nonneg hβpos.le _)
      nlinarith only [hCpt, hnn]
    have hm0 : (0 : ℝ) ≤ (T₀.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hm0]
  have hm_ge1 : (1 : ℝ) ≤ (T₀.card : ℝ) := by exact_mod_cast hT₀.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hA1, hLA]
  refine ⟨?_, ?_⟩
  · have hJ_nn : 0 ≤ 4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) bt.fc.hC_dual.le)
        (Real.rpow_nonneg hs_pos.le _)
    have hdir_gen := hDirect_of_b (T₀.card : ℝ) (Nat.cast_nonneg _)
      (fun x _ => by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ T₀))
    exact hAbs d bt.hd3 β (L : ℝ) q (T₀.card : ℝ) (T₀.card : ℝ) δ
      (returnRate hL hd hN β q s₀ T₀) D
      (4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)))
      N_norm direct hβpos hL_pos hq0 hq1.le hm_ge1 (Nat.cast_nonneg _) hδ_nn hD_nn hJ_nn hN_nn hqN_le_D
      (Fin M3) ν E F
      (fun i => ⟨finProbMeasure_integrable hM3_pos _, finProbMeasure_integrable hM3_pos _,
        hE_avg i, fun u => ⟨hE_nn i u, (hF_bounds i u).1⟩⟩)
      hdir_gen hEnergy
  · intro hsp
    have hJ_nn : 0 ≤ 4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (T₀.card : ℝ) * A ^ ((1 : ℝ) / 100) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) bt.fc.hC_dual.le) (by positivity))
        (Nat.cast_nonneg _)) (Real.rpow_nonneg (by linarith only [hA1]) _)
    have hb_nn : 0 ≤ 3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [hA1]) _)
    have hdir_sp := hDirect_of_b (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) hb_nn
      (fun x _ => hsp x A (by linarith only [hA1]))
    exact hAbs d bt.hd3 β (L : ℝ) q (T₀.card : ℝ) (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) δ
      (returnRate hL hd hN β q s₀ T₀) D
      (4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (T₀.card : ℝ) * A ^ ((1 : ℝ) / 100))
      N_norm direct hβpos hL_pos hq0 hq1.le hm_ge1 hb_nn hδ_nn hD_nn hJ_nn hN_nn hqN_le_D
      (Fin M3) ν E F
      (fun i => ⟨finProbMeasure_integrable hM3_pos _, finProbMeasure_integrable hM3_pos _,
        hE_avg i, fun u => ⟨hE_nn i u, (hF_bounds i u).2 hsp⟩⟩)
      hdir_sp hEnergy

/-! ## Section 4: Unconditional Bootstrap Eq. (8) and Bounded-Set Estimate Eq. (18) -/

lemma rhoT_le_L {d L : ℕ} [NeZero L] (x y : Tor d L) : rhoT x y ≤ (L : ℝ) := by
  unfold rhoT
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)]
  intro j
  have hle : deltaL (x j) (y j) ≤ L := by
    unfold deltaL; have := (x j).val_lt; have := (y j).val_lt; omega
  have hcast : ((deltaL (x j) (y j) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
  have hnn : 0 ≤ min ((deltaL (x j) (y j) : ℕ) : ℝ) ((L : ℝ) - ((deltaL (x j) (y j) : ℕ) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (min_le_left _ _).trans hcast

/-- Complete unconditional Torus Bootstrap Eq. `(8)` + Bounded-Set Estimate Eq. `(18)`. -/
theorem torus_bootstrap_and_eq18 {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (bt : BootToolkit d) (B₀ C₁ : ℝ), 1 ≤ B₀ ∧ 0 < C₁ ∧
      ∀ {β : ℝ} (hβ1 : 1 ≤ β), B₀ ≤ β →
        ∃ L₀ : ℝ, 100 ≤ L₀ ∧
          ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
            L₀ ≤ (L : ℝ) →
            max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
            ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1), 1 / (L : ℝ) ≤ q →
              -- (a) Eq. (8): bootstrap sparse-blocked probability bound at ALL layers:
              (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
                F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
                cfgProb (L := L) (N := N) (hd := bt.hd) β q
                  (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) ∧
              -- (b) Eq. (18): `returnRate + cfgExp (dirichletT g) ≤ C₁ * β^(-d/2)` for `1 ≤ |T₀| ≤ 2`:
              (∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty),
                T₀.card ≤ 2 →
                returnRate hL bt.hd hN β q s₀ T₀ +
                cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
                  dirichletT hL bt.hd hN β q s₀ T₀ ω
                    ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
                C₁ * β ^ (-(d : ℝ) / 2)) ∧
              -- (c) Single-site blocked probability bound:
              (∀ (s : Fin (numLayers d N)) (x : Tor d L),
                cfgProb (L := L) (N := N) (hd := bt.hd) β q
                  (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)) := by
  obtain ⟨bt⟩ := exists_boot_toolkit hd3
  let hd := bt.hd
  obtain ⟨K_abs, hKabs, hAbs⟩ := returnRate_absorption bt
  let C_A : ℝ := max bt.A₀_all bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  obtain ⟨C_e1, hCe1, he1⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  have hc2_pos : 0 < bt.fc.c_sp * C_A ^ bt.fc.ξ_sp :=
    mul_pos bt.fc.hc_sp (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨C_e2, hCe2, he2⟩ := exists_C_exp_neg_rpow_le hc2_pos bt.fc.hξ_sp (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  let C_δ : ℝ := C_e1 + 1 + bt.fc.C_sp * C_A ^ d + bt.fc.C_sp * C_e2
  let C_b : ℝ := 3 * (bt.fc.M_sp : ℝ) * (2 * C_A) ^ ((1 : ℝ) / 100)
  let C_J : ℝ := 4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * C_A ^ ((1 : ℝ) / 100)
  let C_L : ℝ := 3 * (bt.fc.M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100)
  let C_boot : ℝ := max 1 (K_abs * max (max C_δ C_b) (max C_J C_L))
  have hCboot1 : 1 ≤ C_boot := le_max_left _ _
  obtain ⟨B_sp, hBsp1, hBootThm⟩ := Conjectures.EdgePublic.TothSparsePinBootstrap d hd3 C_boot hCboot1
  let B_p0 : ℝ := bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)
  let B₀ : ℝ := max 1 (max B_sp B_p0)
  have hB0_ge1 : 1 ≤ B₀ := le_max_left _ _
  let C₁ : ℝ := 4 * K_abs * (C_δ + 2 + 8 * bt.fc.C_dual + 2)
  have hCδ_pos : 0 < C_δ := by unfold C_δ; have := bt.fc.hC_sp; positivity
  have hC₁_pos : 0 < C₁ := by unfold C₁; have := bt.fc.hC_dual; positivity
  refine ⟨bt, B₀, C₁, hB0_ge1, hC₁_pos, ?_⟩
  intro β hβ1 hβ
  let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_sp : B_sp ≤ β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have hβ_p0 : B_p0 ≤ β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ
    have hBp0_pos : 0 < B_p0 := Real.rpow_pos_of_pos bt.fc.hp₀_pos _
    have h1 : β ^ (-(9 : ℝ) / 10) ≤ B_p0 ^ (-(9 : ℝ) / 10) :=
      (Real.rpow_le_rpow_iff_of_neg hβpos hBp0_pos (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hβ_p0
    have h2 : B_p0 ^ (-(9 : ℝ) / 10) = bt.fc.p₀_sp := by
      unfold B_p0; rw [← Real.rpow_mul bt.fc.hp₀_pos.le]; norm_num
    linarith only [h1, h2]
  obtain ⟨L_sp, hLsp1, hBootL⟩ := hBootThm β hβ_sp
  let A : ℝ := C_A * β
  have hA_all : bt.A₀_all ≤ A := by
    calc bt.A₀_all ≤ bt.A₀_all * β := by nlinarith [bt.hA₀_all_ge1]
      _ ≤ C_A * β := mul_le_mul_of_nonneg_right (le_max_left _ _) hβpos.le
  have hA_prop : bt.C_prop * β ≤ A := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  let L₀ : ℝ := max (max 100 L_sp) (max (100 * (A + 1)) β)
  refine ⟨L₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro L N _ hL hN hN6 hL_ge hN_ge q hq0 hq_hi hq_lo
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_sp : L_sp ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
  have hLA : 100 * (A + 1) ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hL_ge_β : β ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  let p := β ^ (-(9 : ℝ) / 10)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hβpos.le _
  have hδ_le : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A ^ d * p ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) ≤
      C_δ * β ^ (-4 * (d : ℝ) / 5) := by
    have h1 : Real.exp (-bt.c_prop * β) ≤ C_e1 * β ^ (-4 * (d : ℝ) / 5) := by
      have := he1 β hβ1; simpa [Real.rpow_one, neg_div, neg_mul] using this
    have h2 : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ 1 * β ^ (-4 * (d : ℝ) / 5) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
        exact hN_huge
      have hpow : β ^ (-(d : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5) := by
        have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      linarith
    have h3 : bt.fc.C_sp * A ^ d * p ^ (2 * d) = bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have hp2d : p ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        unfold p
        rw [← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d), ← Real.rpow_mul hβpos.le]
        congr 1; push_cast; ring
      have hAd : A ^ d = C_A ^ d * β ^ (d : ℝ) := by unfold A; rw [mul_pow, Real.rpow_natCast]
      rw [hAd, hp2d]
      calc bt.fc.C_sp * (C_A ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5)
          = bt.fc.C_sp * C_A ^ d * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
        _ = bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [← Real.rpow_add hβpos]; congr 2; ring
    have h4 : bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) ≤
        bt.fc.C_sp * C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
      have hmul_pow : -bt.fc.c_sp * A ^ bt.fc.ξ_sp = -(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp := by
        unfold A; rw [Real.mul_rpow (by linarith) hβpos.le]; ring
      rw [hmul_pow]
      have h4'' : Real.exp (-(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp) ≤ C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
        simpa [neg_div, neg_mul] using he2 β hβ1
      calc _ ≤ bt.fc.C_sp * (C_e2 * β ^ (-4 * (d : ℝ) / 5)) := mul_le_mul_of_nonneg_left h4'' bt.fc.hC_sp.le
        _ = _ := by ring
    unfold C_δ; linarith
  -- Apply `TothSparsePinBootstrap` over finite index `ι`:
  let S_idx : Finset (Fin (numLayers d N) × Finset (Tor d L)) :=
    Finset.univ.filter (fun pair => pair.2.Nonempty ∧ sparseT (3 * (bt.fc.M_sp : ℝ)) pair.2)
  let ι := {pair // pair ∈ S_idx}
  let m_fn : ι → ℕ := fun i => i.1.2.card
  let P_fn : ι → ℝ → ℝ := fun i q' =>
    cfgProb (L := L) (N := N) (hd := hd) β q' (fun ω => i.1.2 ⊆ blockedEAt hL hd hN i.1.1 ω)
  let r_fn : ι → ℝ → ℝ := fun i q' => returnRate hL hd hN β q' i.1.1 i.1.2
  have hBootStep : ∀ q' ∈ Set.Icc (1 / (L : ℝ)) (1 : ℝ), q' < 1 →
      (∀ i : ι, P_fn i q' ≤ p ^ m_fn i) →
      ∀ i : ι, r_fn i q' ≤ C_boot * (β ^ (-4 * (d : ℝ) / 5) +
        β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) + β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by
    intro q' hqI hq'lt hP_le i
    have hi_prop : i.1.2.Nonempty ∧ sparseT (3 * (bt.fc.M_sp : ℝ)) i.1.2 := (Finset.mem_filter.mp i.2).2
    have hq'0 : 0 < q' := lt_of_lt_of_le (div_pos zero_lt_one hL_pos) hqI.1
    have hBoot_all' : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
        F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
        cfgProb (L := L) (N := N) (hd := hd) β q' (fun ω => F ⊆ blockedEAt hL hd hN s ω) ≤ p ^ F.card :=
      fun s F hFne hFsp => hP_le ⟨(s, F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFne, hFsp⟩⟩
    have habs_sp := (hAbs hL hN hN6 hβ1 hq'0 hq'lt hN_big hA_all hA_prop hLA hp0 hp_le_p0
      hBoot_all' i.1.1 i.1.2 hi_prop.1).2 hi_prop.2
    have hD_nn' : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q' (fun ω =>
        dirichletT hL hd hN β q' i.1.1 i.1.2 ω
          ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).f - etaT i.1.2)) := by
      apply cfgExp_nonneg hβpos hN hq'0.le hq'lt.le; intro ω
      have hsq : normSqT ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).f - etaT i.1.2) =
          ipT ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).f - etaT i.1.2)
            ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).f - etaT i.1.2) := by
        unfold normSqT ipT; simp_rw [sq]
      exact le_trans (mul_nonneg hq'0.le (hsq ▸ normSqT_nonneg _))
        ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).hD_coercive _)
    have hr_le : r_fn i q' ≤ K_abs * ((Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A ^ d * p ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) +
        (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2) +
        (4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (i.1.2.card : ℝ) * A ^ ((1 : ℝ) / 100)) / ((i.1.2.card : ℝ) * β) +
        (i.1.2.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q') := by
      have hdiv_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q' (fun ω =>
          dirichletT hL hd hN β q' i.1.1 i.1.2 ω
            ((mkKilledData hL hd hN hβpos hq'0 hq'lt i.1.1 i.1.2 hi_prop.1 ω).f - etaT i.1.2)) /
          (2 * (i.1.2.card : ℝ)) := div_nonneg hD_nn' (by positivity)
      exact (le_add_of_nonneg_right hdiv_nn).trans habs_sp
    have ht2 : (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2) ≤
        C_b * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by
      have h1A : 1 + A ≤ (2 * C_A) * β := by unfold A; nlinarith
      have hpow : (1 + A) ^ ((1 : ℝ) / 100) ≤ (2 * C_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
        rw [← Real.mul_rpow (by linarith) hβpos.le]
        exact Real.rpow_le_rpow (by unfold A; positivity) h1A (by norm_num)
      calc (3 * (bt.fc.M_sp : ℝ) * (1 + A) ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2)
          ≤ (3 * (bt.fc.M_sp : ℝ) * ((2 * C_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100))) * β ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.rpow_nonneg hβpos.le _)
        _ = C_b * (β ^ (-(d : ℝ) / 2) * β ^ ((1 : ℝ) / 100)) := by unfold C_b; ring
        _ = C_b * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by rw [← Real.rpow_add hβpos]
    have ht3 : (4 * bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (i.1.2.card : ℝ) * A ^ ((1 : ℝ) / 100)) /
        ((i.1.2.card : ℝ) * β) = C_J * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by
      have hm_ne : (i.1.2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi_prop.1.card_pos.ne'
      have hA_pow : A ^ ((1 : ℝ) / 100) = C_A ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
        unfold A; exact Real.mul_rpow (by linarith) hβpos.le
      rw [hA_pow, Real.rpow_add hβpos, Real.rpow_neg_one]
      unfold C_J; field_simp
    have ht4 : (i.1.2.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q' ≤ C_L * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
      have hcard_le : (i.1.2.card : ℝ) ≤ 3 * (bt.fc.M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := by
        have hall : i.1.2.filter (fun w => rhoT w 0 ≤ (L : ℝ)) = i.1.2 := by ext w; simp [rhoT_le_L]
        simpa [hall] using hi_prop.2 0 (L : ℝ) hL_pos.le
      have h1L : (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [← Real.mul_rpow (by norm_num) hL_pos.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hinv_q : 1 / q' ≤ (L : ℝ) := by
        rw [div_le_iff₀ hq'0]; have := (div_le_iff₀ hL_pos).mp hqI.1; linarith
      calc (i.1.2.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q'
          = (i.1.2.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (1 / q') := by ring
        _ ≤ (3 * (bt.fc.M_sp : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100))) *
              (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL_pos.le _)
              exact hcard_le.trans (mul_le_mul_of_nonneg_left h1L (by positivity))
            · exact hinv_q
            · positivity
            · positivity
        _ = C_L * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) ^ ((1 : ℝ) / 100)) := by
            unfold C_L; rw [Real.rpow_one]; ring
        _ = C_L * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, sub_eq_add_neg]
    have hKC : K_abs * max (max C_δ C_b) (max C_J C_L) ≤ C_boot := le_max_right _ _
    have hC1 : K_abs * C_δ ≤ C_boot := (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) hKabs.le).trans hKC
    have hC2 : K_abs * C_b ≤ C_boot := (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hKabs.le).trans hKC
    have hC3 : K_abs * C_J ≤ C_boot := (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hKabs.le).trans hKC
    have hC4 : K_abs * C_L ≤ C_boot := (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) hKabs.le).trans hKC
    have hp1 : 0 ≤ β ^ (-4 * (d : ℝ) / 5) := Real.rpow_nonneg hβpos.le _
    have hp2 : 0 ≤ β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := Real.rpow_nonneg hβpos.le _
    have hp3 : 0 ≤ β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := Real.rpow_nonneg hβpos.le _
    have hp4 : 0 ≤ (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := Real.rpow_nonneg hL_pos.le _
    calc r_fn i q'
        ≤ K_abs * (C_δ * β ^ (-4 * (d : ℝ) / 5) + C_b * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
            C_J * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + C_L * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) :=
          hr_le.trans (mul_le_mul_of_nonneg_left (by linarith only [hδ_le, ht2, ht3, ht4]) hKabs.le)
      _ = (K_abs * C_δ) * β ^ (-4 * (d : ℝ) / 5) + (K_abs * C_b) * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          (K_abs * C_J) * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (K_abs * C_L) * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by ring
      _ ≤ C_boot * β ^ (-4 * (d : ℝ) / 5) + C_boot * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          C_boot * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + C_boot * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
          have m1 := mul_le_mul_of_nonneg_right hC1 hp1
          have m2 := mul_le_mul_of_nonneg_right hC2 hp2
          have m3 := mul_le_mul_of_nonneg_right hC3 hp3
          have m4 := mul_le_mul_of_nonneg_right hC4 hp4
          linarith only [m1, m2, m3, m4]
      _ = _ := by ring
  have hBoot_res := hBootL (L : ℝ) hL_sp ι m_fn P_fn r_fn
    (fun i => ⟨(Finset.mem_filter.mp i.2).2.1.card_pos,
      (cfgProb_blockedEAt_continuous hL hd hN β i.1.1 i.1.2).continuousOn,
      cfgProb_blockedEAt_one hL hd hN β i.1.1 i.1.2 (Finset.mem_filter.mp i.2).2.1⟩)
    (fun q' hqI _ i => ⟨returnRate_nonneg hL hd hN hβpos
        (le_trans (div_nonneg zero_le_one hL_pos.le) hqI.1) hqI.2 i.1.1 i.1.2,
      cfgProb_blockedEAt_le_returnRate_pow_at hL hd hN hβpos
        (le_trans (div_nonneg zero_le_one hL_pos.le) hqI.1) hqI.2 i.1.1 i.1.2 (Finset.mem_filter.mp i.2).2.1⟩)
    hBootStep q ⟨hq_lo, hq_hi.le⟩
  have hBoot_all_q : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s ω) ≤ p ^ F.card := by
    intro s F hFne hFsp
    refine (hBoot_res ⟨(s, F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFne, hFsp⟩⟩).trans ?_
    exact pow_le_pow_left₀ (by unfold p at hp0; linarith only [hp0]) (by unfold p at hp0 ⊢; linarith only [hp0]) F.card
  have hEq18 : ∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty),
      T₀.card ≤ 2 →
      returnRate hL hd hN β q s₀ T₀ +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletT hL hd hN β q s₀ T₀ ω
          ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
      C₁ * β ^ (-(d : ℝ) / 2) := by
    intro s₀ T₀ hT₀ hcard2
    have habs_gen := (hAbs hL hN hN6 hβ1 hq0 hq_hi hN_big hA_all hA_prop hLA hp0 hp_le_p0
      hBoot_all_q s₀ T₀ hT₀).1
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletT hL hd hN β q s₀ T₀ ω
          ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) := by
      apply cfgExp_nonneg hβpos hN hq0.le hq_hi.le; intro ω
      have hsq : normSqT ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀) =
          ipT ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)
            ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀) := by
        unfold normSqT ipT; simp_rw [sq]
      exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
        ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).hD_coercive _)
    have hr_nn : 0 ≤ returnRate hL hd hN β q s₀ T₀ := returnRate_nonneg hL hd hN hβpos hq0.le hq_hi.le s₀ T₀
    have hm_le2 : (T₀.card : ℝ) ≤ 2 := by exact_mod_cast hcard2
    have hm_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀.card_pos
    have hD_4 : returnRate hL hd hN β q s₀ T₀ + cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          dirichletT hL hd hN β q s₀ T₀ ω
            ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
        4 * (returnRate hL hd hN β q s₀ T₀ + cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          dirichletT hL hd hN β q s₀ T₀ ω
            ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ))) := by
      have hdiv_ge : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            dirichletT hL hd hN β q s₀ T₀ ω
              ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) / 4 ≤
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            dirichletT hL hd hN β q s₀ T₀ ω
              ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) :=
        div_le_div_of_nonneg_left hD_nn (by positivity) (by linarith)
      linarith only [hr_nn, hdiv_ge]
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hβ_45 : β ^ (-4 * (d : ℝ) / 5) ≤ β ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have ht1 : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) ≤
        C_δ * β ^ (-(d : ℝ) / 2) :=
      hδ_le.trans (mul_le_mul_of_nonneg_left hβ_45 hCδ_pos.le)
    have ht2 : (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) ≤ 2 * β ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hm_le2 (Real.rpow_nonneg hβpos.le _)
    have ht3 : (4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((T₀.card : ℝ) * β) ≤
        8 * bt.fc.C_dual * β ^ (-(d : ℝ) / 2) := by
      have hsq : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β = β ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le, ← Real.rpow_sub_one hβpos.ne']
        congr 1; ring
      have heq : (4 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((T₀.card : ℝ) * β) =
          4 * (T₀.card : ℝ) * bt.fc.C_dual * ((Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β) := by
        have hm_ne : (T₀.card : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      rw [heq, hsq]
      have hpos := mul_nonneg bt.fc.hC_dual.le (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      nlinarith only [hm_le2, hpos]
    have ht4 : (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ 2 * β ^ (-(d : ℝ) / 2) := by
      have hinv_q : 1 / q ≤ (L : ℝ) := by
        rw [div_le_iff₀ hq0]; have := (div_le_iff₀ hL_pos).mp hq_lo; linarith only [this]
      have hL_pow : (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) := by
        calc (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (1 - (d : ℝ)) :=
              (Real.rpow_le_rpow_iff_of_neg hL_pos hβpos (by linarith only [hdR] : 1 - (d : ℝ) < 0)).mpr hL_ge_β
          _ ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])
      calc (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q
          = (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (1 / q) := by ring
        _ ≤ 2 * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hm_le2 (Real.rpow_nonneg hL_pos.le _))
              hinv_q (by positivity) (by positivity)
        _ = 2 * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(d : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * (L : ℝ) ^ (1 - (d : ℝ)) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
        _ ≤ 2 * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_left hL_pow (by norm_num)
    have hsum4 : returnRate hL hd hN β q s₀ T₀ + cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          dirichletT hL hd hN β q s₀ T₀ ω
            ((mkKilledData hL hd hN hβpos hq0 hq_hi s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
        K_abs * ((C_δ + 2 + 8 * bt.fc.C_dual + 2) * β ^ (-(d : ℝ) / 2)) :=
      habs_gen.trans (mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) hKabs.le)
    unfold C₁; linarith only [hD_4, hsum4]
  refine ⟨hBoot_all_q, hEq18, ?_⟩
  intro s x
  have h1 := cfgProb_blockedEAt_le_returnRate_pow_at hL hd hN hβpos hq0.le hq_hi.le s {x} (Finset.singleton_nonempty x)
  simp only [Finset.card_singleton, pow_one, Finset.singleton_subset_iff] at h1
  have h2 := hEq18 s {x} (Finset.singleton_nonempty x) (by simp)
  have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletT hL hd hN β q s {x} ω
        ((mkKilledData hL hd hN hβpos hq0 hq_hi s {x} (Finset.singleton_nonempty x) ω).f - etaT {x})) := by
    apply cfgExp_nonneg hβpos hN hq0.le hq_hi.le; intro ω
    have hsq : normSqT ((mkKilledData hL hd hN hβpos hq0 hq_hi s {x} (Finset.singleton_nonempty x) ω).f - etaT {x}) =
        ipT ((mkKilledData hL hd hN hβpos hq0 hq_hi s {x} (Finset.singleton_nonempty x) ω).f - etaT {x})
          ((mkKilledData hL hd hN hβpos hq0 hq_hi s {x} (Finset.singleton_nonempty x) ω).f - etaT {x}) := by
      unfold normSqT ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
      ((mkKilledData hL hd hN hβpos hq0 hq_hi s {x} (Finset.singleton_nonempty x) ω).hD_coercive _)
  linarith only [h1, h2, hD_nn]

end
end TothOCW
