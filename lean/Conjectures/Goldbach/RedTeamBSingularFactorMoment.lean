import Mathlib
import Conjectures.Goldbach.RedTeamBMod3Kernel

/-!
红队 B · 互异五幂短位移的奇异因子一阶矩与 Cauchy 比例引理。

本模块把 `Conjectures.Goldbach.RedTeamBMod3Kernel` 给出的模三局部密度接到奇异因子上：

1. 奇异因子 `localFactor m = ∏_{p | m, p > 2} (p-1)/(p-2)`，与蓝队二阶矩任务
   `L-goldbach-blue-linnik-five-shift-second-moment` 使用**同一个函数**；
2. 每个因子都不小于 1，且当 3 整除 m 时总因子不小于 2；
3. 互异五幂位移像集中落在余类 `N mod 3` 的位移个数，等于模三纤维 `fiber3 (N mod 3) L` 的基数；
4. 于是在 `L ≥ 15` 时，奇异因子在位移像集上的一阶矩不小于 `(49/39)·|D|`；
5. 另给一条一般性的 Cauchy 引理：由一阶矩下界与二阶矩上界得到「好位移」个数的下界。
-/

namespace Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux

open RedTeamBMod3Kernel_aux

noncomputable section

/-- 乘积下界：若每个因子都不小于 1，则乘积不小于 1。 -/
theorem prod_ge_one_of_ge_one (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha' : 1 ≤ f a := h a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, 1 ≤ f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' : 1 ≤ ∏ i ∈ s, f i := ih hs'
      rw [Finset.prod_insert ha]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ f a * ∏ i ∈ s, f i :=
          mul_le_mul ha' ih' (by norm_num) (le_trans (by norm_num) ha')

/-- 奇异因子的单个素因子贡献：`(p-1)/(p-2)`。 -/
def localFactorFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- 奇异因子的素因子集合：大于 2 的素因子。 -/
def localFactorSet (m : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => 2 < p)

/-- 奇异因子。与蓝队二阶矩任务 `L-goldbach-blue-linnik-five-shift-second-moment`
中的 `localFactor` 是同一个函数。 -/
def localFactor (m : ℕ) : ℝ :=
  ∏ p ∈ localFactorSet m, localFactorFactor p

/-- `[1,L]` 中恰有五个元素的子集。 -/
def powersetFive (L : ℕ) : Finset (Finset ℕ) := (Finset.Icc 1 L).powersetCard 5

/-- 互异五幂短位移的像集：五元子集指数集的 2 的幂和。 -/
def shifts (L : ℕ) : Finset ℕ :=
  Finset.image (fun J => ∑ j ∈ J, (2 : ℕ) ^ j) (powersetFive L)

/-- 幂和落在余类 `r` 的五元子集。 -/
def fiberSubsets (L r : ℕ) : Finset (Finset ℕ) :=
  Finset.filter (fun J => (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = r % 3) (powersetFive L)

/-- 幂和落在余类 `r` 的互异五幂短位移。 -/
def shiftsInClass (L r : ℕ) : Finset ℕ :=
  Finset.image (fun J => ∑ j ∈ J, (2 : ℕ) ^ j) (fiberSubsets L r)

/-- 好位移的判据：小于 `N` 且与 `N` 同余模 3。 -/
def goodShiftPred (N : ℕ) (d : ℕ) : Prop := d < N ∧ d % 3 = N % 3

instance instDecidableGoodShiftPred (N : ℕ) : DecidablePred (goodShiftPred N) :=
  fun d => inferInstanceAs (Decidable (d < N ∧ d % 3 = N % 3))

/-- `[1,L]` 中五元子集的个数等于 `C(L,5)`。 -/
theorem card_powersetFive (L : ℕ) : ((Finset.Icc 1 L).powersetCard 5).card = L.choose 5 := by
  rw [Finset.card_powersetCard]
  have h : (Finset.Icc 1 L).card = L := by simp
  rw [h]

/-- 奇异因子的每个素因子带来的因子 `(p-1)/(p-2)` 都不小于 1。 -/
theorem localFactor_factor_ge_one (m p : ℕ) (hp : p ∈ localFactorSet m) :
    (1 : ℝ) ≤ localFactorFactor p := by
  have hp2 : 2 < p := by
    simp only [localFactorSet] at hp
    exact (Finset.mem_filter.mp hp).2
  have hp2R : (2 : ℝ) < p := by exact_mod_cast hp2
  have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hone : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  rw [localFactorFactor, le_div_iff₀ hpos]
  linarith

/-- 奇异因子不小于 1。 -/
theorem localFactor_ge_one (m : ℕ) : 1 ≤ localFactor m := by
  unfold localFactor
  exact prod_ge_one_of_ge_one _ _ (fun p hp => localFactor_factor_ge_one m p hp)

/-- 若 3 是 m 的素因子，则奇异因子不小于 2。 -/
theorem localFactor_ge_two_of_mem (m : ℕ) (h3 : 3 ∈ m.primeFactors) :
    2 ≤ localFactor m := by
  unfold localFactor
  have h3S : 3 ∈ localFactorSet m := by
    simp only [localFactorSet]
    exact Finset.mem_filter.mpr ⟨h3, by norm_num⟩
  have hprod : (∏ p ∈ (localFactorSet m).erase 3, localFactorFactor p) * 2
      = ∏ p ∈ localFactorSet m, localFactorFactor p := by
    have h := Finset.prod_erase_mul (localFactorSet m) localFactorFactor h3S
    rw [show localFactorFactor 3 = 2 by norm_num [localFactorFactor]] at h
    exact h
  calc (2 : ℝ) ≤ (∏ p ∈ (localFactorSet m).erase 3, localFactorFactor p) * 2 := by
        have h1 : (1 : ℝ) ≤ ∏ p ∈ (localFactorSet m).erase 3, localFactorFactor p :=
          prod_ge_one_of_ge_one _ _ (fun p hp => localFactor_factor_ge_one m p
            (Finset.mem_of_mem_erase hp))
        linarith
    _ = ∏ p ∈ localFactorSet m, localFactorFactor p := hprod
    _ = localFactor m := rfl

/-- 若 `d < N` 且 `d ≡ N (mod 3)`，则 `localFactor (N - d) ≥ 2`。 -/
theorem localFactor_ge_two_of_good (N d : ℕ) (hlt : d < N) (hmod : d % 3 = N % 3) :
    2 ≤ localFactor (N - d) := by
  have hpos : 0 < N - d := by omega
  have hle : d ≤ N := by omega
  have hdvd : 3 ∣ N - d := by
    have hmodEq : d ≡ N [MOD 3] := by
      show d % 3 = N % 3
      exact hmod
    have hdv := (Nat.modEq_iff_dvd' hle).mp hmodEq
    simpa using hdv
  have hmem : 3 ∈ (N - d).primeFactors :=
    (Nat.mem_primeFactors).2 ⟨by norm_num, hdvd, by omega⟩
  exact localFactor_ge_two_of_mem (N - d) hmem

/-- 落在余类 `r` 的互异五幂短位移，恰是余类 `r` 的五元子集的幂和。 -/
theorem shiftsInClass_eq_filter (L r : ℕ) :
    shiftsInClass L r = (shifts L).filter (fun d => d % 3 = r % 3) := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨J, hJ, hgd⟩
    have hJ2 := Finset.mem_filter.mp hJ
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨J, hJ2.1, hgd⟩, ?_⟩
    have hJ3 : (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = r % 3 := hJ2.2
    simpa [hgd] using hJ3
  · intro hd
    have hd2 := Finset.mem_filter.mp hd
    rcases Finset.mem_image.mp hd2.1 with ⟨J, hJ, hgd⟩
    refine Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, ?_⟩, hgd⟩
    have hd3 : d % 3 = r % 3 := hd2.2
    simpa [← hgd] using hd3

/-- 像集里落在余类 `r` 的位移个数，等于模三纤维 `fiber3 r L` 的基数。 -/
theorem card_filter_shifts_eq_fiber3 (L r : ℕ) :
    ((shifts L).filter (fun d => d % 3 = r % 3)).card = (fiber3 r L).card := by
  classical
  have hcard : (shiftsInClass L r).card = (fiberSubsets L r).card := by
    apply Finset.card_image_of_injOn
    intro J hJ J' hJ' heq
    exact sum_pow_two_injective L J J'
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).1
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ').1).1
      heq
  have hfib : (fiberSubsets L r).card = (fiber3 r L).card := rfl
  rw [← shiftsInClass_eq_filter, hcard, hfib]

/-- 好位移的个数不超过模三纤维 `fiber3 (N mod 3) L` 的基数。 -/
theorem card_goodShifts_le_fiber3 (L N : ℕ) :
    ((shifts L).filter (goodShiftPred N)).card ≤ (fiber3 (N % 3) L).card := by
  have hsub : (shifts L).filter (goodShiftPred N) ⊆ (shifts L).filter (fun d => d % 3 = N % 3) := by
    intro d hd
    have hd2 := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd2.1, ?_⟩
    have hgs : d < N ∧ d % 3 = N % 3 := hd2.2
    exact hgs.2
  have h1 := card_filter_shifts_eq_fiber3 L (N % 3)
  have h1' : ((shifts L).filter (fun d => d % 3 = N % 3)).card = (fiber3 (N % 3) L).card := by
    simpa using h1
  calc ((shifts L).filter (goodShiftPred N)).card
      ≤ ((shifts L).filter (fun d => d % 3 = N % 3)).card := Finset.card_le_card hsub
    _ = (fiber3 (N % 3) L).card := h1'

/-- 奇异因子在互异五幂位移像集上的一阶矩不小于 `(49/39)·|D|`。

前提「所有位移都小于 `N`」是必要的：位移 `d > N` 使 `N - d = 0`，此时奇异因子为 1
而不是 2，素数 3 处的增益无从体现。 -/
theorem sum_localFactor_ge_forty_nine_39ths (L N : ℕ) (hL : 15 ≤ L)
    (hN : ∀ d ∈ shifts L, d < N) :
    (49 / 39 : ℝ) * (shifts L).card ≤ ∑ d ∈ shifts L, localFactor (N - d) := by
  classical
  set D : Finset ℕ := shifts L with hD
  set C : Finset ℕ := D.filter (fun d => d % 3 = N % 3) with hC
  have hsplit : (∑ d ∈ D.filter (fun d => d % 3 = N % 3), localFactor (N - d))
      + (∑ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), localFactor (N - d))
      = ∑ d ∈ D, localFactor (N - d) := by
    exact Finset.sum_filter_add_sum_filter_not D (fun d => d % 3 = N % 3) (fun d => localFactor (N - d))
  have hCsub : C ⊆ D := by
    rw [hC]
    exact Finset.filter_subset _ _
  have hcardbad : ((D.filter (fun d => ¬ (d % 3 = N % 3))).card : ℕ) = D.card - C.card := by
    have h1 : D.filter (fun d => ¬ (d % 3 = N % 3)) = D \ C := by
      ext d
      constructor
      · intro hd
        have hd2 := Finset.mem_filter.mp hd
        refine Finset.mem_sdiff.mpr ⟨hd2.1, ?_⟩
        intro hdC
        rw [hC] at hdC
        exact hd2.2 (Finset.mem_filter.mp hdC).2
      · intro hd
        have hd2 := Finset.mem_sdiff.mp hd
        refine Finset.mem_filter.mpr ⟨hd2.1, ?_⟩
        intro hcl
        exact hd2.2 (Finset.mem_filter.mpr ⟨hd2.1, hcl⟩)
    have hinter : C ∩ D = C := by
      ext d
      simp only [Finset.mem_inter]
      constructor
      · intro hd; exact hd.1
      · intro hd; exact ⟨hd, hCsub hd⟩
    rw [h1, Finset.card_sdiff, hinter]
  have hgood : ∀ d ∈ D.filter (fun d => d % 3 = N % 3), 2 ≤ localFactor (N - d) := by
    intro d hd
    have hd2 := Finset.mem_filter.mp hd
    have hdn : d < N := by
      rw [hD] at hN
      exact hN d hd2.1
    exact localFactor_ge_two_of_good N d hdn hd2.2
  have hrest : ∀ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), 1 ≤ localFactor (N - d) :=
    fun _ _ => localFactor_ge_one _
  have hsum : (D.card : ℝ) + (C.card : ℝ) ≤ ∑ d ∈ D, localFactor (N - d) := by
    have h1 : (2 : ℝ) * (C.card : ℝ)
        ≤ ∑ d ∈ D.filter (fun d => d % 3 = N % 3), localFactor (N - d) := by
      calc (2 : ℝ) * (C.card : ℝ) = (C.card : ℝ) * 2 := by ring
        _ = ∑ d ∈ D.filter (fun d => d % 3 = N % 3), 2 := by
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
          rw [← hC]
        _ ≤ ∑ d ∈ D.filter (fun d => d % 3 = N % 3), localFactor (N - d) := Finset.sum_le_sum hgood
    have h2 : (1 : ℝ) * ((D.card : ℝ) - (C.card : ℝ))
        ≤ ∑ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), localFactor (N - d) := by
      calc (1 : ℝ) * ((D.card : ℝ) - (C.card : ℝ)) = ((D.card : ℝ) - (C.card : ℝ)) * 1 := by ring
        _ = ∑ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), 1 := by
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
          rw [hcardbad]
          rw [Nat.cast_sub (Finset.card_le_card hCsub)]
        _ ≤ ∑ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), localFactor (N - d) := Finset.sum_le_sum hrest
    calc (D.card : ℝ) + (C.card : ℝ)
        = (2 : ℝ) * (C.card : ℝ) + (1 : ℝ) * ((D.card : ℝ) - (C.card : ℝ)) := by ring
      _ ≤ (∑ d ∈ D.filter (fun d => d % 3 = N % 3), localFactor (N - d))
          + (∑ d ∈ D.filter (fun d => ¬ (d % 3 = N % 3)), localFactor (N - d)) := by
        linarith
      _ = ∑ d ∈ D, localFactor (N - d) := hsplit
  have hCcard : (C.card : ℝ) = ((fiber3 (N % 3) L).card : ℝ) := by
    have h := card_filter_shifts_eq_fiber3 L (N % 3)
    have h' : ((shifts L).filter (fun d => d % 3 = N % 3)).card = (fiber3 (N % 3) L).card := by
      simpa using h
    have : ((shifts L).filter (fun d => d % 3 = N % 3)).card = C.card := by
      rw [hC]
    rw [this] at h'
    exact_mod_cast h'
  have hfiber : (10 / 39 : ℝ) * ((L.choose 5 : ℕ) : ℝ) ≤ ((fiber3 (N % 3) L).card : ℝ) := by
    have hmain : (39 : ℝ) * ((fiber3 (N % 3) L).card : ℝ) ≥ (10 : ℝ) * ((L.choose 5 : ℕ) : ℝ) := by
      have hq : (39 : ℚ) * ((fiber3 (N % 3) L).card : ℚ) ≥ (10 : ℚ) * ((L.choose 5 : ℕ) : ℚ) :=
        fiber3_ge_ten_39ths L hL (N % 3) (by omega)
      exact_mod_cast hq
    nlinarith
  have hcardD : (L.choose 5 : ℕ) = (D.card : ℕ) := by
    have h := card_image_powersetCard_five L
    have hpc := card_powersetFive L
    have hD : (D.card : ℕ) = ((Finset.Icc 1 L).powersetCard 5).card := by
      rw [hD]
      simp only [shifts, powersetFive]
      exact h
    omega
  have hmain : (49 / 39 : ℝ) * (D.card : ℝ) ≤ ∑ d ∈ D, localFactor (N - d) := by
    have hCf : (10 / 39 : ℝ) * (D.card : ℝ) ≤ (C.card : ℝ) := by
      have h1 := hfiber
      have h2 := hCcard
      rw [hcardD] at h1
      linarith
    have h3 := hsum
    linarith
  rw [hD] at hmain
  exact hmain

/-- Cauchy 引理：若一阶矩不小于 `A`、二阶矩不大于 `B`，则超过阈值 `t` 的元素个数
不小于 `(A - t·s.card)^2 / B`。这是 brief 中「用奇异因子二阶矩经 Cauchy 得到正比例
好位移」的那一步。 -/
theorem card_filter_ge_sq_div (s : Finset ℕ) (f : ℕ → ℝ) (A B t : ℝ)
    (hB : 0 < B) (ht : 0 ≤ t) (hA : 0 ≤ A - t * (s.card : ℝ))
    (h1 : A ≤ ∑ x ∈ s, f x) (h2 : ∑ x ∈ s, (f x) ^ 2 ≤ B) :
    ((s.filter (fun x => t ≤ f x)).card : ℝ) ≥ (A - t * (s.card : ℝ)) ^ 2 / B := by
  classical
  set W : Finset ℕ := s.filter (fun x => t ≤ f x) with hW
  have hWs : W ⊆ s := by
    rw [hW]
    exact Finset.filter_subset _ _
  have hsplit : (∑ x ∈ s.filter (fun x => t ≤ f x), f x)
      + (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x) = ∑ x ∈ s, f x := by
    exact Finset.sum_filter_add_sum_filter_not s (fun x => t ≤ f x) (fun x => f x)
  have hbad : (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x)
      ≤ t * ((s.filter (fun x => ¬ t ≤ f x)).card : ℝ) := by
    calc (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x)
        ≤ ∑ x ∈ s.filter (fun x => ¬ t ≤ f x), t :=
          Finset.sum_le_sum (fun x hx => le_of_not_ge (Finset.mem_filter.mp hx).2)
      _ = t * ((s.filter (fun x => ¬ t ≤ f x)).card : ℝ) := by
        rw [Finset.sum_const]
        simp only [nsmul_eq_mul]
        ring
  have hgoodsum : A - t * (s.card : ℝ) ≤ ∑ x ∈ W, f x := by
    have h1' : A ≤ (∑ x ∈ s.filter (fun x => t ≤ f x), f x)
        + (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x) := by
      calc A ≤ ∑ x ∈ s, f x := h1
        _ = (∑ x ∈ s.filter (fun x => t ≤ f x), f x)
            + (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x) := hsplit.symm
    have hcard : ((s.filter (fun x => ¬ t ≤ f x)).card : ℝ) ≤ (s.card : ℝ) := by
      have h := Finset.card_le_card (Finset.filter_subset (fun x => ¬ t ≤ f x) s)
      exact_mod_cast h
    have hgood' : (∑ x ∈ s.filter (fun x => t ≤ f x), f x) ≤ ∑ x ∈ W, f x := by
      simp [hW]
    have hts : t * ((s.filter (fun x => ¬ t ≤ f x)).card : ℝ) ≤ t * (s.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard ht
    have htot : A ≤ (∑ x ∈ W, f x) + t * (s.card : ℝ) := by
      calc A ≤ (∑ x ∈ s.filter (fun x => t ≤ f x), f x)
            + (∑ x ∈ s.filter (fun x => ¬ t ≤ f x), f x) := h1'
        _ ≤ (∑ x ∈ W, f x) + t * ((s.filter (fun x => ¬ t ≤ f x)).card : ℝ) := by
          linarith
        _ ≤ (∑ x ∈ W, f x) + t * (s.card : ℝ) := by linarith
    linarith
  have hWnonneg : (0 : ℝ) ≤ ∑ x ∈ W, f x := by
    apply Finset.sum_nonneg
    intro x hx
    have hx2 := Finset.mem_filter.mp hx
    exact le_trans ht hx2.2
  have hsq : (A - t * (s.card : ℝ)) ^ 2 ≤ (∑ x ∈ W, f x) ^ 2 := by
    have hle : A - t * (s.card : ℝ) ≤ ∑ x ∈ W, f x := hgoodsum
    nlinarith [sq_nonneg (∑ x ∈ W, f x - (A - t * (s.card : ℝ)))]
  have hcs : (∑ x ∈ W, f x) ^ 2 ≤ (W.card : ℝ) * ∑ x ∈ W, (f x) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := W) (f := f))
  have hWsq : (∑ x ∈ W, (f x) ^ 2) ≤ B := by
    calc (∑ x ∈ W, (f x) ^ 2) ≤ ∑ x ∈ s, (f x) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hWs (fun _ _ _ => by positivity)
      _ ≤ B := h2
  have hmul : (W.card : ℝ) * B ≥ (A - t * (s.card : ℝ)) ^ 2 := by
    have h3 : (∑ x ∈ W, f x) ^ 2 ≤ (W.card : ℝ) * B := by
      have hmul := mul_le_mul_of_nonneg_left hWsq (Nat.cast_nonneg W.card)
      linarith
    linarith
  apply (div_le_iff₀ hB).2
  exact hmul

end

end Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux

/-- 互异五幂短位移的奇异因子一阶矩。

对每个 `L ≥ 15` 与每个偶目标 `N`，只要全部五幂位移都小于 `N`，则位移像集上的奇异因子
一阶矩不小于 `(49/39)·|D|`：素数 3 处的因子在 `3 | N - d` 时为 2、否则为 1，而落在余类
`N mod 3` 的位移不少于 `10/39` 的份额（来自 `Conjectures.Goldbach.RedTeamBMod3Kernel`）。 -/
theorem Conjectures.Goldbach.RedTeamBSingularFactorMoment :
    ∀ (L : ℕ) (N : ℕ), 15 ≤ L →
      let D : Finset ℕ :=
        ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2 ^ j)
      let localFactor := fun m : ℕ =>
        ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      (∀ d ∈ D, d < N) →
      (49/39 : ℝ) * (D.card : ℝ) ≤ ∑ d ∈ D, localFactor (N - d) := by
  intro L N hL
  dsimp only
  intro hN
  exact Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux.sum_localFactor_ge_forty_nine_39ths L N hL hN

/-- Cauchy 比例引理：一阶矩下界与二阶矩上界给出「好位移」个数的下界。 -/
theorem Conjectures.Goldbach.RedTeamBSingularFactorMoment_cauchy :
    ∀ (s : Finset ℕ) (f : ℕ → ℝ) (A B t : ℝ), 0 < B → 0 ≤ t → 0 ≤ A - t * (s.card : ℝ) →
      A ≤ ∑ x ∈ s, f x → (∑ x ∈ s, (f x) ^ 2 ≤ B) →
      ((s.filter (fun x => t ≤ f x)).card : ℝ) ≥ (A - t * (s.card : ℝ)) ^ 2 / B := by
  intro s f A B t hB ht hA h1 h2
  exact Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux.card_filter_ge_sq_div s f A B t hB ht hA h1 h2

