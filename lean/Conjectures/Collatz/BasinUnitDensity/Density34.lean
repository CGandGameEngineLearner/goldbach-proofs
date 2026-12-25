import Conjectures.Collatz.BasinUnitDensity.Density33

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitOnePeriodSuccessfulRoot
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitOnePeriodSuccessfulRootBound (b q : ℕ) : ℕ :=
  4 ^ (2 * b + 1 + 3 ^ q)

theorem explicitOnePeriodSuccessfulRootBound_pos (b q : ℕ) :
    0 < explicitOnePeriodSuccessfulRootBound b q := by
  unfold explicitOnePeriodSuccessfulRootBound
  positivity

theorem exists_onePeriod_bounded_oneStepSuccessful_root_in_residue
    (q b : ℕ) (hb : 1 ≤ b) (r : Fin (3 ^ q)) :
    ∃ M : ℕ, 16 ^ b < M ∧ M < explicitOnePeriodSuccessfulRootBound b q ∧
      Odd M ∧ Tao.syracuse M = 1 ∧ M % 3 ^ q = r := by
  obtain ⟨t, ht⟩ := ndCollapseSource_residue_surjective q r
  let Q := 3 ^ q
  let h := 2 * b + 1
  let v := h / Q + if (t : ℕ) < h % Q then 1 else 0
  let k := (t : ℕ) + v * Q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have htQ : (t : ℕ) < Q := t.isLt
  have hs : h % Q < Q := Nat.mod_lt h hQ
  have hdiv : h % Q + (h / Q) * Q = h := by
    simpa only [Nat.mul_comm] using Nat.mod_add_div h Q
  have hwindow : h ≤ k ∧ k < h + Q := by
    dsimp [k, v]
    split_ifs with hts <;> simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero] <;> omega
  have hklo : 2 * b + 1 ≤ k := hwindow.1
  have hkhi : k < 2 * b + 1 + 3 ^ q := hwindow.2
  have hmod : Nat.ModEq (3 ^ q) (ndA5PreviousPhysicalCollapseSource t)
      (ndA5PreviousPhysicalCollapseSource k) :=
    (ndCollapseSource_modEq_of_add_iff q t (v * Q)).2 (Nat.dvd_mul_left _ _)
  have hr : ndA5PreviousPhysicalCollapseSource k % 3 ^ q = r := by
    change ndA5PreviousPhysicalCollapseSource t % 3 ^ q =
      ndA5PreviousPhysicalCollapseSource k % 3 ^ q at hmod
    exact hmod.symm.trans (congrArg Fin.val ht)
  have he := three_mul_ndA5PreviousPhysicalCollapseSource_add_one k
  have hbpow : 16 ≤ 16 ^ b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) hb
  have hkpow := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hklo
  have hpowid : 4 ^ (2 * b + 1) = 4 * 16 ^ b := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hpowid] at hkpow
  have hlo : 16 ^ b < ndA5PreviousPhysicalCollapseSource k := by nlinarith
  have hhi : ndA5PreviousPhysicalCollapseSource k < explicitOnePeriodSuccessfulRootBound b q := by
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hkhi.le
    unfold explicitOnePeriodSuccessfulRootBound
    nlinarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨ndA5PreviousPhysicalCollapseSource k, hlo, hhi, ?_, ?_, hr⟩
  · rw [hj]
    exact ndA5PreviousPhysicalCollapseSource_odd j
  · rw [hj]
    exact syracuse_ndA5PreviousPhysicalCollapseSource_succ j

theorem exists_onePeriod_bounded_logTimeSuccessful_root_in_residue
    (q b : ℕ) (hb : 1 ≤ b) (r : Fin (3 ^ q)) {C : ℝ} (hC : 1 ≤ C) :
    ∃ M : ℕ, 16 ^ b < M ∧ M < explicitOnePeriodSuccessfulRootBound b q ∧
      M ∈ oddSyracuseLogTimeOneSet C ∧ Tao.syracuse M = 1 ∧ M % 3 ^ q = r := by
  obtain ⟨M, hM, hMb, hodd, hhit, hr⟩ :=
    exists_onePeriod_bounded_oneStepSuccessful_root_in_residue q b hb r
  have hbpow : 16 ≤ 16 ^ b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) hb
  have h16 : (16 : ℝ) ≤ M := by exact_mod_cast hbpow.trans hM.le
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16
  have hlog : (1 : ℝ) ≤ Real.log (M : ℝ) := by
    have htwo := Real.log_two_gt_d9
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith
  have hc : (1 : ℝ) ≤ C * Real.log (M : ℝ) :=
    hlog.trans (by simpa using mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ Real.log (M : ℝ)))
  exact ⟨M, hM, hMb, ⟨hodd.pos, hodd, 1, by simpa using hc, by simpa using hhit⟩, hhit, hr⟩

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitOnePeriodSeedToCount
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem explicitBackwardConductor_ge (b k n : ℕ) :
    k ≤ ndRootCoreBackwardConductor b k n := by
  induction n generalizing b with
  | zero => simp [ndRootCoreBackwardConductor]
  | succ n ih =>
    have h := ih (b + b / 100)
    simp only [ndRootCoreBackwardConductor]
    omega

def explicitOnePeriodSeedRootBound (b N : ℕ) : ℕ :=
  explicitOnePeriodSuccessfulRootBound b (explicitExactSeedConductor b N)

theorem explicitOnePeriodSeedRootBound_pos (b N : ℕ) :
    0 < explicitOnePeriodSeedRootBound b N := by
  unfold explicitOnePeriodSeedRootBound
  exact explicitOnePeriodSuccessfulRootBound_pos _ _

theorem explicitSeedFloor_monotone (b : ℕ) : Monotone (explicitSeedFloor b) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [explicitSeedFloor]
  omega

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitUnitSupportedCoreSeed
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem explicit_unit_filter_card {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.univ : Finset (ZMod (3 ^ q))).filter IsUnit).card = 2 * 3 ^ (q - 1) := by
  classical
  let emb : (ZMod (3 ^ q))ˣ ↪ ZMod (3 ^ q) :=
    ⟨((↑) : (ZMod (3 ^ q))ˣ → ZMod (3 ^ q)), Units.val_injective⟩
  have hs : (Finset.univ : Finset (ZMod (3 ^ q))).filter IsUnit =
      Finset.univ.map emb := by ext y; simp [emb, IsUnit]
  rw [hs, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_three (by omega : 0 < q)]
  norm_num
  ring

theorem explicit_unit_levelOne_iff {q : ℕ} (hq : 1 ≤ q) (y : ZMod (3 ^ q)) :
    IsUnit (y.val : ZMod (3 ^ 1)) ↔ IsUnit y := by
  calc
    _ ↔ y.val.Coprime 3 := by rw [ZMod.isUnit_iff_coprime]; norm_num
    _ ↔ y.val.Coprime (3 ^ q) := (Nat.coprime_pow_right_iff (by omega : 0 < q) _ _).symm
    _ ↔ IsUnit y := by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

theorem explicit_exists_unit_ge_of_supported_mean {q : ℕ} (hq : 1 ≤ q)
    (g : ZMod (3 ^ q) → ℝ) (P : ℝ)
    (hzero : ∀ y, ¬ IsUnit y → g y = 0)
    (hmean : ndTernaryUniformMean q g = (2/3:ℝ) * P) :
    ∃ y, IsUnit y ∧ P ≤ g y := by
  classical
  let S := (Finset.univ : Finset (ZMod (3 ^ q))).filter IsUnit
  have hcard : S.card = 2 * 3 ^ (q - 1) := explicit_unit_filter_card hq
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hsum : (∑ y ∈ S, g y) = ∑ y, g y := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : IsUnit y <;> simp [hy, hzero y]
  have hpow : (3:ℝ) ^ q = 3 ^ (q-1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  change (1 / ((3 ^ q : ℕ) : ℝ)) * (∑ y, g y) = (2/3:ℝ) * P at hmean
  have hs : (∑ _y ∈ S, P) ≤ ∑ y ∈ S, g y := by
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast at hmean ⊢
    rw [hpow] at hmean
    have hp : (3:ℝ) ^ (q-1) ≠ 0 := by positivity
    field_simp at hmean
    nlinarith only [hmean]
  obtain ⟨y, hy, hg⟩ := Finset.exists_le_of_sum_le hnonempty hs
  exact ⟨y, (Finset.mem_filter.mp hy).2, hg⟩

theorem exists_unit_rootCoreBackwardMark_ge_full_product
    {b k : ℕ} (hk : 1 ≤ k) (cap width : ℕ → ℕ) (n : ℕ) :
    ∃ y : ZMod (3 ^ ndRootCoreBackwardConductor b k n),
      IsUnit (y.val : ZMod (3 ^ 1)) ∧
      ndRootCoreProbabilityProduct b cap width n ≤
        ndRootCoreBackwardMark b cap width k n y := by
  have hq : 1 ≤ ndRootCoreBackwardConductor b k n := hk.trans (explicitBackwardConductor_ge b k n)
  obtain ⟨y, hy, hg⟩ := explicit_exists_unit_ge_of_supported_mean hq
    (ndRootCoreBackwardMark b cap width k n) (ndRootCoreProbabilityProduct b cap width n)
    (by
      intro y hy
      have hn : ¬ IsUnit (y.val : ZMod (3 ^ 1)) := fun hu =>
        hy ((explicit_unit_levelOne_iff hq y).mp hu)
      simpa only [ZMod.natCast_zmod_val] using
        rootCoreBackwardMark_natCast_eq_zero_of_not_unit b cap width hk n y.val hn)
    (rootCoreBackwardMark_fullMean_eq b cap width k n)
  exact ⟨y, (explicit_unit_levelOne_iff hq y).mpr hy, hg⟩

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitUnitSupportedFrozenSeed
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem exists_full_core_singleton_mark_of_bounded_residue_lift
    {b k : ℕ} (hb : 2 ^ 80 ≤ b) (hk : 1 ≤ k)
    (cap : ℕ → ℕ) (hcap : ∀ n, 16 + n / 100 ≤ cap n)
    (n : ℕ) {C : ℝ} (Mbound : ℕ)
    (hlift : ∀ r : Fin (3 ^ ndRootCoreBackwardConductor b k n),
      ∃ M : ℕ, 16 ^ b < M ∧ M < Mbound ∧
        M ∈ oddSyracuseLogTimeOneSet C ∧ Tao.syracuse M = 1 ∧
        M % 3 ^ ndRootCoreBackwardConductor b k n = r) :
    ∃ (M : ℕ) (hM : Odd M) (hl : 16 ^ b ≤ M),
      M < Mbound ∧
      M ∈ oddSyracuseLogTimeOneSet C ∧ Tao.syracuse M = 1 ∧
      IsUnit (M : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b M ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hM hl).forwardCoreMarkedMass
          cap ndRootCoreWidth n k (fun _ => 1) := by
  have hb200 : 200 ≤ b := (by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb
  obtain ⟨y, _, hy⟩ := exists_unit_rootCoreBackwardMark_ge_full_product
    hk cap ndRootCoreWidth n
  let q := ndRootCoreBackwardConductor b k n
  let r : Fin (3 ^ q) := ⟨y.val, ZMod.val_lt y⟩
  obtain ⟨M, hM, hMb, ht, hhit, hres⟩ :=
    hlift r
  have heq : (M : ZMod (3 ^ q)) = y := by
    calc
      _ = ((M % 3 ^ q : ℕ) : ZMod (3 ^ q)) := by simp
      _ = ((y.val : ℕ) : ZMod (3 ^ q)) := congrArg (fun a : ℕ => (a : ZMod (3 ^ q))) hres
      _ = y := ZMod.natCast_zmod_val y
  have hg : ndRootCoreProbabilityProduct b cap ndRootCoreWidth n ≤
      ndRootCoreBackwardMark b cap ndRootCoreWidth k n (M : ZMod (3 ^ q)) := by rwa [heq]
  have hodd : Odd M := ht.2.1
  let U := ndRootCoreSingletonState b M hb200 hodd hM.le
  have hp : (255 / 256 : ℝ) ≤ ndRootCoreProbabilityProduct b cap ndRootCoreWidth n :=
    U.coreProbabilityProduct_ge_255_div_256 hb cap hcap n
  have hu : IsUnit (M : ZMod (3 ^ 1)) := by
    by_contra hn
    have hz := rootCoreBackwardMark_natCast_eq_zero_of_not_unit b cap ndRootCoreWidth hk n M hn
    rw [hz] at hg
    nlinarith
  refine ⟨M, hodd, hM.le, hMb, ht, hhit, hu, ?_⟩
  rw [rootCoreSingletonState_markedMass_eq_backwardMark _ _ _ _ _ _ _ _ _ hk]
  nlinarith

theorem exists_onePeriod_bounded_successful_full_core_mark
    {b : ℕ} (hb : 2 ^ 80 ≤ b) (N : ℕ) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      r < explicitOnePeriodSeedRootBound b N ∧
      r ∈ oddSyracuseLogTimeOneSet 250 ∧ Tao.syracuse r = 1 ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).coreMarkedSequence
          (fun n => 16 + n / 100) ndRootCoreWidth N := by
  let k := explicitSeedFloor b N / 4
  have hfloor := explicitSeedFloor_bounds b N
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨r, hr, hl, hbound, ht, hhit, hunit, hmark⟩ :=
    exists_full_core_singleton_mark_of_bounded_residue_lift hb hk
      (fun n => 16 + n / 100) (fun _ => le_rfl) N
      (explicitOnePeriodSeedRootBound b N) (fun residue => by
        simpa only [explicitOnePeriodSeedRootBound, explicitExactSeedConductor] using
          exists_onePeriod_bounded_logTimeSuccessful_root_in_residue
            (ndRootCoreBackwardConductor b k N) b (by omega) residue (by norm_num : (1 : ℝ) ≤ 250))
  refine ⟨r, hr, hl, hbound, ht, hhit, hunit, ?_⟩
  unfold NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.coreMarkedSequence
  rw [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_forward_floor]
  exact hmark

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicit_good_marked_margin_logarithmic_full
    (C : ℕ) (hmix : Tao.syracFineScaleMixingAt 6 (C : ℝ))
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (e : ℕ) (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ 17 * (n + 1))
    (hcaplo : ∀ n, 16 + n / 100 ≤ cap n)
    {N n : ℕ} (hN : explicitLogarithmicSeedGeneration U.floor C ≤ N)
    (hNn : N ≤ n) (hn : explicitLogarithmicTerminalStart U.floor C e ≤ n)
    (hseed : (255 / 256 : ℝ) * U.denominator ≤
      U.coreMarkedSequence cap ndRootCoreWidth N)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    (175 / 256 : ℝ) * U.denominator ≤
      U.forwardCoreTerminalGoodDepthShiftUnitMass cap ndRootCoreWidth n (cap n)
        ((U.forwardIterate cap n).floor / 4) X hX hi := by
  have hb1 : 1 ≤ U.floor := by omega
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  have hcore := explicit_core_marked_difference hC hmix U hb cap 17 16 hcap hcaplo hNn
  have hcoreBudget := explicitCoreVariationTail_logarithmic_budget hb1 C 16 hC le_rfl hN
  have hcorePaid := hcore.trans (mul_le_mul_of_nonneg_left hcoreBudget hD)
  have hterminal := explicit_terminalUnitMass_le_majorant hC hmix
    U cap e 17 16 he hcap hcaplo n X hX hi
  have hterminalBudget := explicitTerminalVariation_logarithmic_budget hb1 C e 16 hC le_rfl hn
  have hterminalPaid := hterminal.trans (mul_le_mul_of_nonneg_left hterminalBudget hD)
  have hbad := U.forward_terminalBadDepthShiftUnitMass_le_summable_majorant
    cap e 17 he hcap n (cap n) X hX hi
  have hbadBudget := explicitTerminalVariation_logarithmic_budget hb1 C e 0 (by norm_num) hC hn
  have hbadPaid := hbad.trans (mul_le_mul_of_nonneg_left hbadBudget hD)
  have hc := (abs_le.mp hcorePaid).1
  have ht := (abs_le.mp hterminalPaid).1
  unfold forwardCoreTerminalGoodDepthShiftUnitMass
  linarith only [hseed, hc, ht, hbadPaid, hD]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem exists_bounded_logarithmic_uniform_twoThirds_seed_of_mark
    {b : ℕ} (hb : 2 ^ 80 ≤ b) (C : ℕ)
    (hmix : Tao.syracFineScaleMixingAt 6 (C : ℝ))
    {N : ℕ} (hN : explicitLogarithmicSeedGeneration b C ≤ N)
    (M : ℕ)
    (hsupplied : ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      r < M ∧ r ∈ oddSyracuseLogTimeOneSet 250 ∧ Tao.syracuse r = 1 ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).coreMarkedSequence
          (fun n => 16 + n / 100) ndRootCoreWidth N) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      r < M ∧
      r ∈ oddSyracuseLogTimeOneSet 250 ∧ Tao.syracuse r = 1 ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      ∀ n ≥ explicitLogarithmicGoodMarkedStart b C N,
        let U := ndRootCoreSingletonState b r
          ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl;
        let V := U.forwardIterate (fun j => 16 + j / 100) n;
        ∀ (X : ℝ) (hX : 0 < X)
          (hi : ∀ i : V.state.Label,
            ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
            X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
          (2 / 3 : ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
            (fun j => 16 + j / 100) ndRootCoreWidth n (16 + n / 100) (V.floor / 4) X hX hi := by
  obtain ⟨r, hr, hl, hbound, ht, hhit, hunit, hmark⟩ :=
    hsupplied
  refine ⟨r, hr, hl, hbound, ht, hhit, hunit, ?_⟩
  intro n hn U V X hX hi
  let cap := fun j : ℕ => 16 + j / 100
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hD : U.denominator = 1 := rootCoreSingletonState_denominator_eq_one _ _ _ _ _
  have hseed : (255 / 256 : ℝ) * U.denominator ≤
      U.coreMarkedSequence cap ndRootCoreWidth N := by
    simpa only [hD, mul_one] using hmark
  have hNn : N ≤ n := by unfold explicitLogarithmicGoodMarkedStart at hn; omega
  have hnBudget : explicitLogarithmicTerminalStart U.floor C 0 ≤ n := by
    change explicitLogarithmicTerminalStart b C 0 ≤ n
    unfold explicitLogarithmicGoodMarkedStart at hn
    omega
  have h := NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_good_marked_margin_logarithmic_full
    C hmix U ((by norm_num : (32 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb)
    cap 0 he hcap (fun _ => le_rfl) hN hNn hnBudget hseed X hX hi
  rw [hD, mul_one] at h
  exact (by norm_num : (2 / 3 : ℝ) ≤ 175 / 256).trans h

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetFrozenSeed
section
namespace Erdos1135.ND.PositiveDensity
noncomputable section

theorem exists_generalTarget_full_core_mark
    {a b k : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a)
    (hb : 2 ^ 80 ≤ b) (hk : 1 ≤ k)
    (cap : ℕ → ℕ) (hcap : ∀ n, 16 + n / 100 ≤ cap n) (n : ℕ) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      Erdos1135.Reaches r a ∧
      (∀ t : ℕ, 0 < t → (Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).forwardCoreMarkedMass
          cap ndRootCoreWidth n k (fun _ => 1) := by
  have hb200 : 200 ≤ b := (by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb
  obtain ⟨y, _, hy⟩ := exists_unit_rootCoreBackwardMark_ge_full_product
    (b := b) hk cap ndRootCoreWidth n
  let q := ndRootCoreBackwardConductor b k n
  let residue : Fin (3 ^ q) := ⟨y.val, ZMod.val_lt y⟩
  obtain ⟨r, hl, hr, htarget, hres, hnonreturn⟩ :=
    exists_large_nonreturning_predecessor_in_residue ha hthree q (16 ^ b) residue
  have heq : (r : ZMod (3 ^ q)) = y := by
    calc
      _ = ((r % 3 ^ q : ℕ) : ZMod (3 ^ q)) := by simp
      _ = ((y.val : ℕ) : ZMod (3 ^ q)) := congrArg (fun a : ℕ => (a : ZMod (3 ^ q))) hres
      _ = y := ZMod.natCast_zmod_val y
  have hg : ndRootCoreProbabilityProduct b cap ndRootCoreWidth n ≤
      ndRootCoreBackwardMark b cap ndRootCoreWidth k n (r : ZMod (3 ^ q)) := by rwa [heq]
  let U := ndRootCoreSingletonState b r hb200 hr hl.le
  have hp : (255 / 256 : ℝ) ≤ ndRootCoreProbabilityProduct b cap ndRootCoreWidth n :=
    U.coreProbabilityProduct_ge_255_div_256 hb cap hcap n
  have hu : IsUnit (r : ZMod (3 ^ 1)) := by
    by_contra hn
    have hz := rootCoreBackwardMark_natCast_eq_zero_of_not_unit b cap ndRootCoreWidth hk n r hn
    rw [hz] at hg
    nlinarith
  refine ⟨r, hr, hl.le, htarget, hnonreturn, hu, ?_⟩
  rw [rootCoreSingletonState_markedMass_eq_backwardMark _ _ _ _ _ _ _ _ _ hk]
  nlinarith

theorem exists_generalTarget_core_sequence_seed
    {a b : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a) (hb : 2 ^ 80 ≤ b) (N : ℕ) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      Erdos1135.Reaches r a ∧
      (∀ t : ℕ, 0 < t → (Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).coreMarkedSequence
          (fun n => 16 + n / 100) ndRootCoreWidth N := by
  let k := explicitSeedFloor b N / 4
  have hfloor := explicitSeedFloor_bounds b N
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨r, hr, hl, ht, hnonreturn, hunit, hmark⟩ :=
    exists_generalTarget_full_core_mark ha hthree hb hk
      (fun n => 16 + n / 100) (fun _ => le_rfl) N
  refine ⟨r, hr, hl, ht, hnonreturn, hunit, ?_⟩
  unfold NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.coreMarkedSequence
  rw [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_forward_floor]
  exact hmark

theorem exists_generalTarget_uniform_twoThirds_seed
    {a b : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a) (hb : 2 ^ 80 ≤ b) (C : ℕ)
    (hmix : Tao.syracFineScaleMixingAt 6 (C : ℝ))
    {N : ℕ} (hN : explicitLogarithmicSeedGeneration b C ≤ N) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      Erdos1135.Reaches r a ∧
      (∀ t : ℕ, 0 < t → (Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      ∀ n ≥ explicitLogarithmicGoodMarkedStart b C N,
        let U := ndRootCoreSingletonState b r
          ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl;
        let V := U.forwardIterate (fun j => 16 + j / 100) n;
        ∀ (X : ℝ) (hX : 0 < X)
          (hi : ∀ i : V.state.Label,
            ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
            X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
          (2 / 3 : ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
            (fun j => 16 + j / 100) ndRootCoreWidth n (16 + n / 100) (V.floor / 4) X hX hi := by
  obtain ⟨r, hr, hl, ht, hnonreturn, hunit, hmark⟩ :=
    exists_generalTarget_core_sequence_seed ha hthree hb N
  refine ⟨r, hr, hl, ht, hnonreturn, hunit, ?_⟩
  intro n hn U V X hX hi
  let cap := fun j : ℕ => 16 + j / 100
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hD : U.denominator = 1 := rootCoreSingletonState_denominator_eq_one _ _ _ _ _
  have hseed : (255 / 256 : ℝ) * U.denominator ≤
      U.coreMarkedSequence cap ndRootCoreWidth N := by
    simpa only [hD, mul_one] using hmark
  have hNn : N ≤ n := by unfold explicitLogarithmicGoodMarkedStart at hn; omega
  have hnBudget : explicitLogarithmicTerminalStart U.floor C 0 ≤ n := by
    change explicitLogarithmicTerminalStart b C 0 ≤ n
    unfold explicitLogarithmicGoodMarkedStart at hn
    omega
  have h := NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_good_marked_margin_logarithmic_full
    C hmix U ((by norm_num : (32 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb)
    cap 0 he hcap (fun _ => le_rfl) hN hNn hnBudget hseed X hX hi
  rw [hD, mul_one] at h
  exact (by norm_num : (2 / 3 : ℝ) ≤ 175 / 256).trans h

end
end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetTerminalCensus
section
namespace Erdos1135.ND.PositiveDensity
open scoped BigOperators
noncomputable section
namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminal_source_window
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    (z : U.FullTerminalIncidence X hX hi) :
    X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X := by
  have hpacket : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
  have hs := U.fullTerminalShift_spec X hX hi
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  have hb := ndGeom2RootSideCommonFloor_capOne_source_bounds U.state.root_odd
    (by have h := U.floor_twoHundred; omega) hpacket z
  refine ⟨hs.2.1.trans hb.1, ?_⟩
  nlinarith only [hb.2, hs.2.2]

theorem fullTerminal_weighted_residue_census_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (q : ℕ) (X : ℝ) (hX : 0 < X) (hQ : ((3 ^ q : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (psi : ZMod (3 ^ q) → ℝ) (hp : ∀ y, 0 ≤ psi y) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ZMod (3 ^ q))) ≤
      33 * U.parentSourcePotential * ndTernaryUniformMean q psi := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  have hc := U.fullTerminal_weighted_source_charge_of_nonreturningSeed cap n shift K hseed
    X hX (fun z => (hsource z).1) (fun x => psi (x : ZMod (3 ^ q))) (fun x => hp _)
  have hs := terminal_source_residue_sum_le (U.fullTerminalSources cap n shift K) q X hX hQ
    (fun x hx => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact (hsource z).2) psi hp
  calc
    _ ≤ _ := hc
    _ ≤ (U.parentSourcePotential / X) * (33 * X * ndTernaryUniformMean q psi) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg U.frozenSourcePotential_nonneg hX.le)
    _ = _ := by field_simp

theorem fullTerminal_subweight_fan_two_conductor_bound_of_height_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K J : ℕ)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (v : U.FullTerminalAt cap n shift K → ℝ)
    (hv : ∀ z, 0 ≤ v z)
    (hvw : ∀ z, v z ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z)
    (m k : ℕ) (hmk : m ≤ k) (X : ℝ) (hX : 0 < X)
    (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    (H : ℝ) (hH : 0 ≤ H)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ H) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K, v z *
        ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k))) ≤
      (4 / 3 : ℝ) * H * (∑ z, v z) +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  let source := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let delta := fun y : ZMod (3 ^ k) => |ndSyracuseUnitReferenceDensity k y -
    ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|
  have hmass : 0 ≤ ∑ z, v z := Finset.sum_nonneg fun z _ => hv z
  have hstep (j : ℕ) :
      (∑ z, v z * ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j (source z) : ZMod (3 ^ k))) ≤
      H * (∑ z, v z) + 33 * U.parentSourcePotential * epsilon := by
    let psi := fun y : ZMod (3 ^ k) => delta (ndTerminalResidueFan k j y)
    have hp : ∀ y, 0 ≤ psi y := fun _ => abs_nonneg _
    have hmean : ndTernaryUniformMean k psi ≤ epsilon := by
      rw [show psi = (fun y => delta (ndTerminalResidueFan k j y)) from rfl,
        terminalResidueFan_fullMean]
      exact hL1
    have hc := U.fullTerminal_weighted_residue_census_of_nonreturningSeed cap n shift K hseed
      k X hX hQ hsource psi hp
    have hc' : (∑ z, v z * psi (source z : ZMod (3 ^ k))) ≤
        33 * U.parentSourcePotential * epsilon := by
      apply le_trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hvw z) (hp _)))
      exact hc.trans (mul_le_mul_of_nonneg_left hmean
        (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg))
    have hpoint (x : ℕ) : ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j x : ZMod (3 ^ k)) ≤ H + psi (x : ZMod (3 ^ k)) := by
      dsimp [psi, delta]
      rw [terminalResidueFan_natCast]
      have hb := hheight
        (Tao.taoZModThreeProjection hmk (ndTerminalSourceFan j x : ZMod (3 ^ k)))
      have ha := le_abs_self (ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j x : ZMod (3 ^ k)) -
        ndSyracuseUnitReferenceDensity m
          (Tao.taoZModThreeProjection hmk (ndTerminalSourceFan j x : ZMod (3 ^ k))))
      linarith
    calc
      _ ≤ ∑ z, v z * (H + psi (source z : ZMod (3 ^ k))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint _) (hv z)
      _ = H * (∑ z, v z) + ∑ z, v z * psi (source z : ZMod (3 ^ k)) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]
      _ ≤ _ := add_le_add_right hc' _
  let B := H * (∑ z, v z) + 33 * U.parentSourcePotential * epsilon
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hH hmass)
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) he)
  calc
    _ = ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val *
        ∑ z, v z * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val (source z) : ZMod (3 ^ k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      dsimp [source]
      ring
    _ ≤ ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep _) (by positivity)
    _ = (∑ j : Fin J, (1 / 4 : ℝ) ^ j.val) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (terminal_fan_coeff_sum_le J) hB
    _ = _ := by dsimp [B]; ring

theorem forwardGoodDepthShiftUnitMass_le_two_conductor_of_height_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ) (hmk : m ≤ k)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (X : ℝ) (hX : 0 < X) (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hsource : ∀ z : (U.forwardIterate cap n).FullTerminalIncidence X hX hi,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    (p : ℕ) (hp : 0 < p)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ (2/3:ℝ)*(p:ℝ)) :
    U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi ≤
      (8 / 9 : ℝ) * (p : ℝ) * U.fullGoodCoreTerminalMass cap width n
        ((U.forwardIterate cap n).fullTerminalShift X hX hi) 1 +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  apply (U.forwardGoodDepthShiftUnitMass_le_full_cap_one_fan cap width n K k X hX hi).trans
  have h := U.fullTerminal_subweight_fan_two_conductor_bound_of_height_of_nonreturningSeed cap n (V.fullTerminalShift X hX hi)
    1 (K / 2 + 1) hseed
    (U.fullGoodCoreTerminalWeight cap width n (V.fullTerminalShift X hX hi) 1)
    (U.fullGoodCoreTerminalWeight_nonneg cap width n (V.fullTerminalShift X hX hi) 1)
    (U.fullGoodCoreTerminalWeight_le_original cap width n (V.fullTerminalShift X hX hi) 1)
    m k hmk X hX hQ hsource epsilon he hL1 ((2/3:ℝ)*(p:ℝ)) (by positivity) hheight
  convert h using 1; unfold fullGoodCoreTerminalMass; ring

theorem fullGoodCoreTerminalMass_ge_of_square_budget_and_height_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ (U.forwardIterate cap n).floor)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    {Cmix a : ℝ}
    (hCmix : 0 ≤ Cmix) (hmix : ndExplicitQuadraticMixingAt Cmix m)
    (ha : 0 < a) (hsquare : 88 * U.parentSourcePotential * Cmix ≤ a * (m : ℝ) ^ 2)
    (p : ℕ) (hp : 0 < p)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ (2/3:ℝ)*(p:ℝ))
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hmark : a ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi) :
    9 * a / (16 * (p : ℝ)) ≤ U.fullGoodCoreTerminalMass cap width n
      ((U.forwardIterate cap n).fullTerminalShift X hX hi) 1 := by
  let V := U.forwardIterate cap n
  have hOrig := (ha.trans_le hmark).trans_le
    (U.forwardGoodDepthShiftUnitMass_le_original cap width n K k X hX hi)
  have hQ := U.terminal_conductor_room_of_pos_mark cap width n K k hk X hX hi hOrig
  have hbound := U.forwardGoodDepthShiftUnitMass_le_two_conductor_of_height_of_nonreturningSeed cap width n K m k hmk
    hseed X hX hQ.le hi
    (fun z => V.fullTerminal_source_window X hX hi z)
    (Cmix / (m : ℝ) ^ 2) (div_nonneg hCmix (by positivity)) (hmix k hmk) p hp hheight
  have herror := explicitConductor_error_le_half hm hsquare
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (p : ℝ))).2
  nlinarith only [hmark, hbound, herror]

theorem fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ)) :
    X * U.fullGoodCoreTerminalMass cap width n shift K ≤
      U.parentSourcePotential * (U.fullGoodCoreTerminalSources cap width n shift K).card := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  let S := U.fullGoodCoreTerminalSources cap width n shift K
  let psi := fun x : ℕ => if x ∈ S then (1 : ℝ) else 0
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  have hW : ∀ z, 0 ≤ W z := fun z =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
      (U.forwardIterate cap n).state.weight_nonneg z
  have hp : ∀ x, 0 ≤ psi x := by intro x; dsimp [psi]; split_ifs <;> norm_num
  have hm : U.fullGoodCoreTerminalMass cap width n shift K ≤
      ∑ z, W z * psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
    apply Finset.sum_le_sum
    intro z _
    unfold fullGoodCoreTerminalWeight
    rw [U.fullCoreTerminalWeight_eq_ite]
    unfold ndTerminalDepthShiftIndicator
    split_ifs with hc hg hg
    · have hs : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈ S :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hg⟩, rfl⟩
      simp only [psi, ite_eq_left hs, mul_one]
      exact le_rfl
    all_goals simpa only [mul_zero, zero_mul] using mul_nonneg (hW z) (hp _)
  have hsum : (∑ x ∈ U.fullTerminalSources cap n shift K, psi x) = (S.card : ℝ) := by
    calc
      _ = ∑ x ∈ S, psi x := by
        symm
        apply Finset.sum_subset (U.fullGoodCoreTerminalSources_subset_fullTerminalSources cap width n shift K)
        intro x _ hx
        simp only [psi, S, ite_eq_right hx]
      _ = _ := by simp [psi]
  have hc := U.fullTerminal_weighted_source_charge_of_nonreturningSeed cap n shift K hseed
    X hX hsource psi hp
  rw [hsum] at hc
  have h := hm.trans hc
  rw [div_mul_eq_mul_div] at h
  exact (by simpa only [mul_comm X] using (le_div_iff₀ hX).mp h)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
end
end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetPredecessorCount
section
namespace Erdos1135.ND.PositiveDensity
open scoped BigOperators
noncomputable section

def ordinaryPredecessorSet (a : ℕ) : Set ℕ :=
  {n | 0 < n ∧ Erdos1135.Reaches n a}

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem generalTarget_publicCount_from_mass
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (a : ℕ)
    (hreach : ∀ i, Erdos1135.Reaches (U.state.root i) a)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (cap : ℕ → ℕ) {e L : ℕ} (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1))
    {eta : ℝ} (hP : 0 < U.parentSourcePotential)
    (N H : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N)
    (hH : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap N).floor
        ((U.iterate cap N).state.root i) ≤ H)
    (hmass : ∀ n, N ≤ n →
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n (V.fullTerminalShift X hX hi) 1) :
    ∀ Y : ℕ, 32 * (H + 1) ≤ Y →
      eta / (32 * U.parentSourcePotential) * Y ≤
        (Terras.natCount (ordinaryPredecessorSet a) Y : ℝ) := by
  classical
  intro Y hY
  have hYlarge : 32 * ((H : ℝ) + 1) ≤ Y := by exact_mod_cast hY
  let X := (Y : ℝ) / 32
  have hX : 0 < X := by dsimp [X]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hHX : (H : ℝ) < X := by dsimp [X]; linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    N hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  let V := U.forwardIterate cap n
  let shift := V.fullTerminalShift X hX hif
  let := V.state.labelFintype
  let sources := U.fullGoodCoreTerminalSources cap ndRootCoreWidth n shift 1
  have hm : eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 :=
    hmass n hn X hX hif
  have hwindow : ∀ z : U.FullTerminalAt cap n shift 1,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X :=
    fun z => V.fullTerminal_source_window X hX hif z
  have hrange : sources ⊆ Finset.range Y := by
    intro source hs
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
    have h := (hwindow z).2
    have hlt : (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < Y := by
      dsimp [X] at h
      linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  have htargetS : (↑sources : Set ℕ) ⊆ ordinaryPredecessorSet a := by
    intro source hs
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(U.fullTerminalPath cap n shift 1 z).sourceOdd.pos,
      U.fullTerminal_reaches_target_of_seed_reaches cap n shift 1 a hreach z⟩
  have hcard : sources.card ≤ Terras.natCount (ordinaryPredecessorSet a) Y :=
    finset_card_le_natCount_of_subset_range hrange htargetS
  have hcharge := U.fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card_of_nonreturningSeed
    cap ndRootCoreWidth n shift 1 hseed X hX (fun z => (hwindow z).1)
  have hcount : X * U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 ≤
      U.parentSourcePotential * (Terras.natCount (ordinaryPredecessorSet a) Y : ℝ) :=
    hcharge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hP.le)
  have htotal := (mul_le_mul_of_nonneg_left hm hX.le).trans hcount
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * U.parentSourcePotential)).2
  dsimp [X] at htotal
  nlinarith only [htotal]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
end
end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetPositiveDensity
section
namespace Erdos1135.ND.PositiveDensity
noncomputable section

theorem generalTarget_predecessors_positive_lower_density
    {a : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      c * (X : ℝ) ≤ (Terras.natCount (ordinaryPredecessorSet a) X : ℝ) := by
  let b : ℕ := 2 ^ 80
  let C : ℕ := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let Nmark := explicitLogarithmicGoodMarkedStart b C N
  have hmix : Tao.syracFineScaleMixingAt 6 (C : ℝ) := explicitSyracuseMixing_six
  obtain ⟨r, hr, hl, ht, hnonreturn, _hunit, hgood⟩ :=
    exists_generalTarget_uniform_twoThirds_seed ha hthree (b := b) le_rfl C hmix
      (N := N) le_rfl
  have hb200 : 200 ≤ b := by dsimp [b]; norm_num
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j / 100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have hreach : ∀ i, Erdos1135.Reaches (U.state.root i) a := fun _ => ht
  have hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i :=
    fun _ => hnonreturn
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  have hPpos : 0 < U.parentSourcePotential := by rw [hP]; exact_mod_cast hr.pos
  let m : ℕ := 132 * r * C + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmdef : (m : ℝ) = 132 * (r : ℝ) * (C : ℝ) + 1 := by
    dsimp [m]
    push_cast
    ring
  have hsquare : 88 * U.parentSourcePotential * (C : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) ^ 2 := by
    rw [hP]
    linarith only [hmdef, hmR, sq_nonneg ((m : ℝ) - 1)]
  have hquadratic : ndExplicitQuadraticMixingAt (C : ℝ) m :=
    explicitMixing_quadratic (Nat.cast_nonneg C) hmix hm
  let J := Nmark + 2 * m + 20 * 10 ^ 9
  let H := ndExplicitRootIntervalHeight b 17 r J
  let eta : ℝ := 9 * (2 / 3 : ℝ) / (16 * ((3 ^ m : ℕ) : ℝ))
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨eta / (32 * U.parentSourcePotential), by positivity, 32 * (H + 1), ?_⟩
  apply U.generalTarget_publicCount_from_mass a hreach hseed cap he hcap hPpos J H
    (by dsimp [J]; omega)
    (fun i => U.iterate_physicalIntervalMax_le_explicit cap 17 r hcap (fun _ => le_rfl) J i)
  intro n hn V X hX hi
  have hroom := U.explicitConductor_quarter_room cap m n (by dsimp [J] at hn; omega)
  exact U.fullGoodCoreTerminalMass_ge_of_square_budget_and_height_of_nonreturningSeed
    cap ndRootCoreWidth n (cap n) m ((U.forwardIterate cap n).floor / 4)
    hm hroom.1 hroom.2 hseed (Nat.cast_nonneg C) hquadratic (by norm_num)
    hsquare (3 ^ m) (by positivity) (unitReferenceDensity_finite_upper m)
    X hX hi (hgood n (by dsimp [J] at hn; omega) X hX hi)

end
end Erdos1135.ND.PositiveDensity
end
