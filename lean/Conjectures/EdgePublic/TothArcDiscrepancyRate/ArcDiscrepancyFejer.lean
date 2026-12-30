import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure

/-!
# Section 15.8 Part A: Fejer Low-Frequency Bound (Q22)-(Q23) and Small-Cycle Bound

Assembles the discrete `N`-slice arc discrepancy bound `discAvg d l N β (arcDiscrep d l r z)`
from:
1. The small-cycle second-moment bound via `sHit` (eq (Q5)).
2. The large-cycle low-frequency Fourier bound via `discrete_eq35` and
   `permResolvent_quadForm_ge_lowFreq_Q22` (eq (Q22)).
3. The cycle-wise Fejer approximation `perm_arc_discrepancy_fejer` (eq (Q23)).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer

open scoped BigOperators
open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure

section ElementaryHelpers

theorem len_eq_cycleLen (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    len d l σ x = cycleLen σ x := by
  have h1 := len_spec d l σ x
  have h2_pos : 0 < cycleLen σ x := cycleLen_pos σ x
  have h2_eq : (σ : X d l → X d l)^[cycleLen σ x] x = x := iterate_cycleLen σ x
  have hle1 : len d l σ x ≤ cycleLen σ x := by
    by_contra hgt
    push Not at hgt
    exact h1.2.2.2 (cycleLen σ x) h2_pos hgt h2_eq
  have hle2 : cycleLen σ x ≤ len d l σ x := by
    by_contra hgt
    push Not at hgt
    have hinj := iterate_injOn_range_cycleLen σ x
    have h0 : (0 : ℕ) ∈ (Finset.range (cycleLen σ x) : Set ℕ) := by simp [h2_pos]
    have hl_mem : len d l σ x ∈ (Finset.range (cycleLen σ x) : Set ℕ) := by simp [hgt]
    have h0eq : (σ : X d l → X d l)^[len d l σ x] x = (σ : X d l → X d l)^[0] x := by
      simpa using h1.2.2.1
    have hzero := hinj hl_mem h0 h0eq
    omega
  omega

theorem arc_subset_cycleFinset (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) (n : ℕ) :
    arc d l σ x n ⊆ cycleFinset σ x := by
  intro y hy
  rcases mem_image.mp hy with ⟨k, _, rfl⟩
  exact (mem_cycleFinset_iff_exists_iterate σ x _).mpr ⟨k, rfl⟩

theorem extractExposure_empty_blocked0 (d l N : ℕ) (ω : SwitchCfg d l N) (ξ : SoftCfg d l) :
    (extractExposure d l N ∅ ω ξ).blocked0 = blockedSeam d l (permOf d l N ω) ξ := by
  ext x
  simp [extractExposure, blockedSeam]

theorem mem_H0_extractExposure_empty_iff (d l N : ℕ) (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    (x : X d l) :
    x ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 ↔
      ∃ y ∈ cycleFinset (permOf d l N ω) x, ξ y = true := by
  rw [mem_expHoles_iff, expBlocked_zero, extractExposure_empty_blocked0, mem_blockedSeam_iff]
  push Not
  constructor
  · rintro ⟨y, hy, hne⟩
    refine ⟨y, hy, ?_⟩
    cases h : ξ y with
    | true => rfl
    | false => exact absurd h hne
  · rintro ⟨y, hy, htr⟩
    exact ⟨y, hy, by simp [htr]⟩

theorem one_sub_pow_ge_one_eighth {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    {k : ℕ} (hk : (k : ℝ) ≤ 1 / q) :
    (1 / 8 : ℝ) ≤ (1 - q) ^ k := by
  have h1mq_pos : 0 < 1 - q := by linarith
  have hinv_le : (1 - q)⁻¹ ≤ Real.exp (2 * q) := by
    have h1 : (1 - q)⁻¹ = 1 + q / (1 - q) := by field_simp; ring
    have h2 : q / (1 - q) ≤ 2 * q := by
      rw [div_le_iff₀ h1mq_pos]; nlinarith
    have h3 : 1 + 2 * q ≤ Real.exp (2 * q) := by
      linarith [Real.add_one_le_exp (2 * q)]
    linarith
  have hpow_le : ((1 - q) ^ k)⁻¹ ≤ Real.exp 2 := by
    rw [← inv_pow]
    calc ((1 - q)⁻¹) ^ k ≤ (Real.exp (2 * q)) ^ k :=
          pow_le_pow_left₀ (by positivity) hinv_le k
      _ = Real.exp ((k : ℝ) * (2 * q)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hkq : (k : ℝ) * q ≤ 1 := (le_div_iff₀ hq0).mp hk
          linarith
  have hexp2_le : Real.exp 2 ≤ 8 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hinv8 : ((1 - q) ^ k)⁻¹ ≤ 8 := le_trans hpow_le hexp2_le
  have hpk_pos : 0 < (1 - q) ^ k := pow_pos h1mq_pos k
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have := mul_le_mul_of_nonneg_left hinv8 hpk_pos.le
  rwa [mul_inv_cancel₀ hpk_pos.ne'] at this

theorem one_sub_pow_le_half {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {k : ℕ} (hk : 1 / q ≤ (k : ℝ)) :
    (1 - q) ^ k ≤ 1 / 2 := by
  have h1mq_nn : 0 ≤ 1 - q := by linarith
  have hle_exp : 1 - q ≤ Real.exp (-q) := by
    linarith [Real.add_one_le_exp (-q)]
  have hpow_le : (1 - q) ^ k ≤ Real.exp (-1) := by
    calc (1 - q) ^ k ≤ (Real.exp (-q)) ^ k := pow_le_pow_left₀ h1mq_nn hle_exp k
      _ = Real.exp ((k : ℝ) * (-q)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hkq : 1 ≤ (k : ℝ) * q := (div_le_iff₀ hq0).mp hk
          linarith
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he1.le
  exact le_trans hpow_le hexp_neg1

theorem sum_softWeight_cycleActive {d l : ℕ} {q : ℝ} (C : Finset (X d l)) :
    (∑ ξ : SoftCfg d l, if ∃ y ∈ C, ξ y = true then softWeight d l q ξ else 0) =
      1 - (1 - q) ^ C.card := by
  have hcomp : (∑ ξ : SoftCfg d l, if ∀ y ∈ C, ξ y = false then softWeight d l q ξ else 0) =
      (1 - q) ^ C.card := by
    have hmatch : ∀ ξ : SoftCfg d l,
        (if ∀ y ∈ C, ξ y = false then softWeight d l q ξ else 0) =
          ∏ x : X d l, if x ∈ C then (if ξ x then (0 : ℝ) else 1 - q)
            else (if ξ x then q else 1 - q) := by
      intro ξ
      by_cases hall : ∀ y ∈ C, ξ y = false
      · rw [if_pos hall]
        unfold softWeight
        apply Finset.prod_congr rfl; intro x _
        by_cases hx : x ∈ C
        · simp [hx, hall x hx]
        · simp [hx]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨y, hyC, hyf⟩
        have hyt : ξ y = true := by cases h : ξ y <;> [exact absurd h hyf; rfl]
        symm
        exact Finset.prod_eq_zero (mem_univ y) (by simp [hyC, hyt])
    simp_rw [hmatch]
    rw [← Fintype.prod_sum (fun (x : X d l) (b : Bool) =>
      if x ∈ C then (if b then (0 : ℝ) else 1 - q) else (if b then q else 1 - q))]
    trans (∏ x : X d l, if x ∈ C then 1 - q else 1)
    · apply Finset.prod_congr rfl; intro x _
      by_cases hx : x ∈ C <;> simp [hx, Fintype.sum_bool]
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2; ext x; simp
  have htot := sum_softWeight_eq_one d l q
  have hsplit : ∑ ξ : SoftCfg d l, softWeight d l q ξ =
      (∑ ξ : SoftCfg d l, if ∃ y ∈ C, ξ y = true then softWeight d l q ξ else 0) +
      (∑ ξ : SoftCfg d l, if ∀ y ∈ C, ξ y = false then softWeight d l q ξ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ξ _
    by_cases hex : ∃ y ∈ C, ξ y = true
    · have hnot : ¬ ∀ y ∈ C, ξ y = false := by
        rcases hex with ⟨y, hyC, hyt⟩; intro hall; have := hall y hyC; simp [hyt] at this
      rw [if_pos hex, if_neg hnot, add_zero]
    · have hall : ∀ y ∈ C, ξ y = false := by
        intro y hyC; cases h : ξ y with
        | false => rfl
        | true => exact absurd ⟨y, hyC, h⟩ hex
      rw [if_neg hex, if_pos hall, zero_add]
  linarith

theorem weighted_sqrt_sum_le {ι : Type*} [Fintype ι] (w g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, w i * Real.sqrt (g i) ≤ Real.sqrt (∑ i, w i * g i) := by
  have hsq : (∑ i : ι, w i * Real.sqrt (g i)) ^ 2 ≤ ∑ i : ι, w i * g i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * Real.sqrt (g i))
    have hlhs : ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (g i)) =
        ∑ i : ι, w i * Real.sqrt (g i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have hrhs1 : ∑ i : ι, (Real.sqrt (w i)) ^ 2 = 1 := by
      rw [← hw1]; apply Finset.sum_congr rfl; intro i _; exact Real.sq_sqrt (hw i)
    have hrhs2 : ∑ i : ι, (Real.sqrt (w i) * Real.sqrt (g i)) ^ 2 = ∑ i : ι, w i * g i := by
      apply Finset.sum_congr rfl; intro i _
      rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hg i)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  have hnn : 0 ≤ ∑ i : ι, w i * Real.sqrt (g i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _)
  calc ∑ i : ι, w i * Real.sqrt (g i)
      = Real.sqrt ((∑ i : ι, w i * Real.sqrt (g i)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (∑ i : ι, w i * g i) := Real.sqrt_le_sqrt hsq

/-- Restriction of a permutation to `H0 ex` preserves iterates, cycle lengths, and Fourier norms. -/
theorem restrictPermH0_iterate {d l N : ℕ} (ex : Exposure d l N) (σ : Equiv.Perm (X d l))
    (hpres : ∀ x : X d l, σ x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0)
    (x : H0 ex) (k : ℕ) :
    ((restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] x).1 = (σ : X d l → X d l)^[k] x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem restrictPermH0_cycleLen {d l N : ℕ} (ex : Exposure d l N) (σ : Equiv.Perm (X d l))
    (hpres : ∀ x : X d l, σ x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0)
    (x : H0 ex) :
    cycleLen (restrictPermH0 ex σ hpres) x = cycleLen σ x.1 := by
  let σH := restrictPermH0 ex σ hpres
  have hle1 : cycleLen σH x ≤ cycleLen σ x.1 := by
    by_contra hgt; push Not at hgt
    have hinj := iterate_injOn_range_cycleLen σH x
    have h0 : (0 : ℕ) ∈ (Finset.range (cycleLen σH x) : Set ℕ) := by simp [cycleLen_pos σH x]
    have hl_mem : cycleLen σ x.1 ∈ (Finset.range (cycleLen σH x) : Set ℕ) := by simp [hgt]
    have heq : (σH : H0 ex → H0 ex)^[cycleLen σ x.1] x = (σH : H0 ex → H0 ex)^[0] x := by
      apply Subtype.ext
      rw [restrictPermH0_iterate, iterate_cycleLen]; rfl
    have hzero := hinj hl_mem h0 heq
    exact absurd hzero (cycleLen_ne_zero σ x.1)
  have hle2 : cycleLen σ x.1 ≤ cycleLen σH x := by
    by_contra hgt; push Not at hgt
    have hinj := iterate_injOn_range_cycleLen σ x.1
    have h0 : (0 : ℕ) ∈ (Finset.range (cycleLen σ x.1) : Set ℕ) := by simp [cycleLen_pos σ x.1]
    have hl_mem : cycleLen σH x ∈ (Finset.range (cycleLen σ x.1) : Set ℕ) := by simp [hgt]
    have heq : (σ : X d l → X d l)^[cycleLen σH x] x.1 = (σ : X d l → X d l)^[0] x.1 := by
      rw [← restrictPermH0_iterate ex σ hpres, iterate_cycleLen]; rfl
    have hzero := hinj hl_mem h0 heq
    exact absurd hzero (cycleLen_ne_zero σH x)
  change cycleLen σH x = cycleLen σ x.1
  omega

theorem restrictPermH0_permCycleFourierNorm {d l N : ℕ} (ex : Exposure d l N)
    (σ : Equiv.Perm (X d l))
    (hpres : ∀ x : X d l, σ x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0)
    {C : Finset (X d l)} (hC : C ∈ permCycles σ) {r : H0 ex} (hr : r.1 ∈ C)
    (f : X d l → ℝ) (j : ℕ) :
    let σH := restrictPermH0 ex σ hpres
    permCycleFourierNorm σH (cycleFinset σH r) (fun y : H0 ex => f y.1) j =
      permCycleFourierNorm σ C f j := by
  intro σH
  have hCH : cycleFinset σH r ∈ permCycles σH := mem_image.mpr ⟨r, mem_univ r, rfl⟩
  rw [permCycleFourierNorm_eq σH hCH (mem_cycleFinset_self σH r),
    permCycleFourierNorm_eq σ hC hr]
  have hlen : cycleLen σH r = cycleLen σ r.1 := restrictPermH0_cycleLen ex σ hpres r
  have hcf : cycFourier (cycleLen σH r) (cycleFun σH r (fun y : H0 ex => f y.1)) j =
      cycFourier (cycleLen σ r.1) (cycleFun σ r.1 f) j := by
    unfold cycFourier
    rw [← Equiv.sum_comp (finCongr hlen.symm)]
    apply Finset.sum_congr rfl; intro k _
    simp only [finCongr_apply, Fin.val_cast, cycleFun, hlen]
    dsimp only [σH]
    rw [restrictPermH0_iterate]
  rw [hcf]

end ElementaryHelpers

section SmallAndLargeCycleDiscrepancy

/-- Pointwise arc discrepancy term for starting point `x` and length `n`. -/
noncomputable def arcTerm (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l))
    (x : X d l) (n : ℕ) : ℝ :=
  |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / (V d l : ℝ)|

theorem arcTerm_nonneg (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) (x : X d l) (n : ℕ) :
    0 ≤ arcTerm d l r z σ x n := abs_nonneg _

/-- Finite index set of all pairs `(x, n)` with `n ≤ len d l σ x`. -/
def allArcPairs (d l : ℕ) (σ : Equiv.Perm (X d l)) : Finset (X d l × Fin (V d l + 1)) :=
  univ.filter (fun p => p.2.val ≤ len d l σ p.1)

/-- Maximum arc discrepancy over small cycles (`len < 1 / q`). -/
noncomputable def smallCycleDiscrep (d l r : ℕ) (z : X d l) (q : ℝ)
    (σ : Equiv.Perm (X d l)) : ℝ :=
  ((allArcPairs d l σ).filter (fun p => (len d l σ p.1 : ℝ) < 1 / q)).fold max 0
    (fun p => arcTerm d l r z σ p.1 p.2.val)

/-- Maximum arc discrepancy over large cycles (`1 / q ≤ len`). -/
noncomputable def largeCycleDiscrep (d l r : ℕ) (z : X d l) (q : ℝ)
    (σ : Equiv.Perm (X d l)) : ℝ :=
  ((allArcPairs d l σ).filter (fun p => 1 / q ≤ (len d l σ p.1 : ℝ))).fold max 0
    (fun p => arcTerm d l r z σ p.1 p.2.val)

private theorem fold_max_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f :=
  (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)

private theorem fold_max_le_iff {α : Type*} (s : Finset α) (f : α → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    s.fold max 0 f ≤ B ↔ ∀ a ∈ s, f a ≤ B := by
  constructor
  · intro h a ha
    exact le_trans ((Finset.le_fold_max (f a)).mpr (Or.inr ⟨a, ha, le_rfl⟩)) h
  · intro hall
    exact (Finset.fold_max_le B).mpr ⟨hB, hall⟩

private theorem exists_mem_eq_fold_max {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hpos : 0 < s.fold max 0 f) :
    ∃ a ∈ s, f a = s.fold max 0 f := by
  by_contra hnone
  push Not at hnone
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.fold_empty] at hpos
    linarith
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s f hne
  have hle : s.fold max 0 f ≤ f a₀ :=
    (Finset.fold_max_le (f a₀)).mpr ⟨hf a₀ ha₀, fun a ha => hmax a ha⟩
  have hge : f a₀ ≤ s.fold max 0 f :=
    (Finset.le_fold_max (f a₀)).mpr (Or.inr ⟨a₀, ha₀, le_rfl⟩)
  exact hnone a₀ ha₀ (le_antisymm hge hle)

theorem smallCycleDiscrep_nonneg (d l r : ℕ) (z : X d l) (q : ℝ) (σ : Equiv.Perm (X d l)) :
    0 ≤ smallCycleDiscrep d l r z q σ := fold_max_nonneg _ _

theorem largeCycleDiscrep_nonneg (d l r : ℕ) (z : X d l) (q : ℝ) (σ : Equiv.Perm (X d l)) :
    0 ≤ largeCycleDiscrep d l r z q σ := fold_max_nonneg _ _

theorem arcDiscrep_le_small_add_large (d l r : ℕ) (z : X d l) (q : ℝ)
    (σ : Equiv.Perm (X d l)) :
    arcDiscrep d l r z σ ≤ smallCycleDiscrep d l r z q σ + largeCycleDiscrep d l r z q σ := by
  unfold arcDiscrep
  apply csSup_le (arcDiscrep_set_nonempty d l r z σ)
  rintro t ⟨x, n, hn, rfl⟩
  have hnV : n < V d l + 1 := Nat.lt_succ_of_le (le_trans hn (len_le_V d l σ x))
  let p : X d l × Fin (V d l + 1) := (x, ⟨n, hnV⟩)
  have hp_all : p ∈ allArcPairs d l σ := mem_filter.mpr ⟨mem_univ _, hn⟩
  have hsm_nn := smallCycleDiscrep_nonneg d l r z q σ
  have hlg_nn := largeCycleDiscrep_nonneg d l r z q σ
  by_cases hlt : (len d l σ x : ℝ) < 1 / q
  · have hp_s : p ∈ (allArcPairs d l σ).filter (fun p => (len d l σ p.1 : ℝ) < 1 / q) :=
      mem_filter.mpr ⟨hp_all, hlt⟩
    have hle : arcTerm d l r z σ p.1 p.2.val ≤ smallCycleDiscrep d l r z q σ :=
      (Finset.le_fold_max (arcTerm d l r z σ p.1 p.2.val)).mpr (Or.inr ⟨p, hp_s, le_rfl⟩)
    change arcTerm d l r z σ p.1 p.2.val ≤ _
    linarith
  · push Not at hlt
    have hp_l : p ∈ (allArcPairs d l σ).filter (fun p => 1 / q ≤ (len d l σ p.1 : ℝ)) :=
      mem_filter.mpr ⟨hp_all, hlt⟩
    have hle : arcTerm d l r z σ p.1 p.2.val ≤ largeCycleDiscrep d l r z q σ :=
      (Finset.le_fold_max (arcTerm d l r z σ p.1 p.2.val)).mpr (Or.inr ⟨p, hp_l, le_rfl⟩)
    change arcTerm d l r z σ p.1 p.2.val ≤ _
    linarith

/-- Pointwise bound on `smallCycleDiscrep` by L2 sum of small-cycle box masses plus `1 / (q V)`. -/
theorem smallCycleDiscrep_le_sqrt_sum (d l r : ℕ) (z : X d l) {q : ℝ} (hq0 : 0 < q)
    (σ : Equiv.Perm (X d l)) :
    smallCycleDiscrep d l r z q σ ≤
      Real.sqrt (∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
        (((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) ^ 2) + 1 / (q * (V d l : ℝ)) := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hRHS_nn : 0 ≤ Real.sqrt (∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
      (((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) ^ 2) + 1 / (q * (V d l : ℝ)) := by positivity
  rw [smallCycleDiscrep, fold_max_le_iff _ _ _ hRHS_nn]
  intro p hp
  have hp_all := (mem_filter.mp hp).1
  have hlt : (len d l σ p.1 : ℝ) < 1 / q := (mem_filter.mp hp).2
  have hn : p.2.val ≤ len d l σ p.1 := (mem_filter.mp hp_all).2
  let C := cycleFinset σ p.1
  have hC_mem : C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q) := by
    rw [mem_filter]
    refine ⟨mem_image.mpr ⟨p.1, mem_univ _, rfl⟩, ?_⟩
    rw [card_cycleFinset, ← len_eq_cycleLen]
    exact hlt
  have ha_nn : 0 ≤ ((arc d l σ p.1 p.2.val ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d := by positivity
  have ha_le : ((arc d l σ p.1 p.2.val ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d ≤
      ((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (Finset.inter_subset_inter (arc_subset_cycleFinset d l σ p.1 p.2.val) Subset.rfl)
  have hb_nn : 0 ≤ (p.2.val : ℝ) / (V d l : ℝ) := by positivity
  have hb_le : (p.2.val : ℝ) / (V d l : ℝ) ≤ 1 / (q * (V d l : ℝ)) := by
    have hnR : (p.2.val : ℝ) ≤ 1 / q := le_trans (by exact_mod_cast hn) hlt.le
    calc (p.2.val : ℝ) / (V d l : ℝ) ≤ (1 / q) / (V d l : ℝ) :=
          div_le_div_of_nonneg_right hnR hVpos.le
      _ = 1 / (q * (V d l : ℝ)) := by rw [div_div]
  have hC_le_sqrt : ((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d ≤
      Real.sqrt (∑ C' ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
        (((C' ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) ^ 2) := by
    have hnn : 0 ≤ ((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun C' => (((C' ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) ^ 2)
      (fun _ _ => sq_nonneg _) hC_mem
  unfold arcTerm
  rw [abs_le]
  constructor <;> linarith

/-- Sum of squared box masses over small cycles bounded by `1 / r^d` plus `8 * hitWeightTo` pairs. -/
theorem smallCycle_sq_sum_le_hitWeight (d l r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3)
    (z : X d l) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (σ : Equiv.Perm (X d l)) :
    ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
      (((C ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) ^ 2 ≤
      1 / (r : ℝ) ^ d +
      (8 / ((r : ℝ) ^ d) ^ 2) *
        ∑ x ∈ box d l z r, ∑ i ∈ (box d l z r).erase x, hitWeightTo σ {x} (1 - q) i := by
  let B := box d l z r
  have hBcard : (B.card : ℝ) = (r : ℝ) ^ d := by exact_mod_cast card_box d l z r hr2
  have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hhit_ge : ∀ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
      ∀ x ∈ C ∩ B, ∀ i ∈ (C ∩ B).erase x,
        (1 : ℝ) ≤ 8 * hitWeightTo σ {x} (1 - q) i := by
    intro C hC x hx i hi
    have hC_p := (mem_filter.mp hC).1
    have hC_lt : (C.card : ℝ) < 1 / q := (mem_filter.mp hC).2
    have hxC : x ∈ C := (mem_inter.mp hx).1
    have hiC : i ∈ C := (mem_inter.mp (mem_of_mem_erase hi)).1
    have hCi : cycleFinset σ i = C := by
      rcases mem_image.mp hC_p with ⟨y, _, rfl⟩
      exact cycleFinset_eq_of_mem σ hiC
    have hxCi : x ∈ cycleFinset σ i := hCi.symm ▸ hxC
    rcases mem_image.mp hxCi with ⟨k, hk_range, hk_eq⟩
    have hex : ∃ m : ℕ, (σ : X d l → X d l)^[m] i ∈ ({x} : Finset (X d l)) :=
      ⟨k, mem_singleton.mpr hk_eq⟩
    have hsteps_le : hitStepsTo σ {x} i ≤ k := by
      unfold hitStepsTo; rw [dif_pos hex]; exact Nat.find_min' hex (mem_singleton.mpr hk_eq)
    have hk_lt : k < C.card := by
      have hlen_eq : cycleLen σ i = C.card := by rw [← card_cycleFinset σ i, hCi]
      rw [← hlen_eq]; exact mem_range.mp hk_range
    have hst_le_inv : (hitStepsTo σ {x} i : ℝ) ≤ 1 / q := by
      have hlt_C : (hitStepsTo σ {x} i : ℝ) < (C.card : ℝ) := by exact_mod_cast lt_of_le_of_lt hsteps_le hk_lt
      linarith
    have hge8 := one_sub_pow_ge_one_eighth hq0 hq1 hst_le_inv
    unfold hitWeightTo
    rw [if_pos hex]
    linarith
  have hsum_num : ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
      ((C ∩ B).card : ℝ) ^ 2 ≤
      (B.card : ℝ) + 8 * ∑ x ∈ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i := by
    have hsplit_C : ∀ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
        ((C ∩ B).card : ℝ) ^ 2 ≤
          ((C ∩ B).card : ℝ) + 8 * ∑ x ∈ C ∩ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i := by
      intro C hC
      have hsq_eq : ((C ∩ B).card : ℝ) ^ 2 =
          ((C ∩ B).card : ℝ) + ∑ x ∈ C ∩ B, ∑ _i ∈ (C ∩ B).erase x, (1 : ℝ) := by
        have h1 : ∀ x ∈ C ∩ B, (∑ _i ∈ (C ∩ B).erase x, (1 : ℝ)) = ((C ∩ B).card : ℝ) - 1 := by
          intro x hx
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hx]
          have hpos : 1 ≤ (C ∩ B).card := Finset.card_pos.mpr ⟨x, hx⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsq_eq]
      apply add_le_add le_rfl
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      rw [Finset.mul_sum]
      calc ∑ _i ∈ (C ∩ B).erase x, (1 : ℝ)
          ≤ ∑ i ∈ (C ∩ B).erase x, 8 * hitWeightTo σ {x} (1 - q) i :=
            Finset.sum_le_sum fun i hi => hhit_ge C hC x hx i hi
        _ ≤ ∑ i ∈ B.erase x, 8 * hitWeightTo σ {x} (1 - q) i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.erase_subset_erase x inter_subset_right
            · intro i _ _
              unfold hitWeightTo
              split_ifs
              · exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
              · linarith
    calc ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q), ((C ∩ B).card : ℝ) ^ 2
        ≤ ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
            (((C ∩ B).card : ℝ) + 8 * ∑ x ∈ C ∩ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i) :=
          Finset.sum_le_sum hsplit_C
      _ = (∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q), ((C ∩ B).card : ℝ)) +
          8 * (∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
            ∑ x ∈ C ∩ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (B.card : ℝ) + 8 * ∑ x ∈ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i := by
          have hdisj : Set.PairwiseDisjoint
              (((permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q)) : Set (Finset (X d l)))
              (fun C => C ∩ B) := by
            intro C₁ h1 C₂ h2 hne
            have hd := permCycles_disjoint σ (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
            exact Disjoint.mono inter_subset_left inter_subset_left hd
          have hsub_B : (((permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q)).biUnion
              (fun C => C ∩ B)) ⊆ B := by
            intro x hx; rcases mem_biUnion.mp hx with ⟨_, _, hxCB⟩; exact (mem_inter.mp hxCB).2
          apply add_le_add
          · have hc : ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q), (C ∩ B).card ≤ B.card := by
              rw [← Finset.card_biUnion hdisj]
              exact card_le_card hsub_B
            exact_mod_cast hc
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [← Finset.sum_biUnion hdisj]
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub_B
            intro x _ _
            apply Finset.sum_nonneg; intro i _
            unfold hitWeightTo; split_ifs
            · exact pow_nonneg (by linarith) _
            · exact le_rfl
  calc ∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q),
        (((C ∩ B).card : ℝ) / (r : ℝ) ^ d) ^ 2
      = (∑ C ∈ (permCycles σ).filter (fun C => (C.card : ℝ) < 1 / q), ((C ∩ B).card : ℝ) ^ 2) /
          ((r : ℝ) ^ d) ^ 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro C _; rw [div_pow]
    _ ≤ ((B.card : ℝ) + 8 * ∑ x ∈ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i) /
          ((r : ℝ) ^ d) ^ 2 := div_le_div_of_nonneg_right hsum_num (by positivity)
    _ = 1 / (r : ℝ) ^ d + (8 / ((r : ℝ) ^ d) ^ 2) *
          ∑ x ∈ B, ∑ i ∈ B.erase x, hitWeightTo σ {x} (1 - q) i := by
        rw [hBcard]; field_simp

/-- Expectation bound on `smallCycleDiscrep` from the box-averaged `sHit` bound (Q5). -/
theorem expect_smallCycleDiscrep_le (d l N r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3)
    (z : X d l) {p q M_s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hQ5 : ∀ x ∈ box d l z r,
      (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z r).erase x, sHit d l N p q i x ≤ M_s) :
    ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * smallCycleDiscrep d l r z q (permOf d l N ω) ≤
      Real.sqrt (1 / (r : ℝ) ^ d + 8 * M_s) + 1 / (q * (V d l : ℝ)) := by
  let B := box d l z r
  have hBcard : (B.card : ℝ) = (r : ℝ) ^ d := by exact_mod_cast card_box d l z r hr2
  have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hsum_w := sum_bernWeight_eq_one d l N p
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let g : SwitchCfg d l N → ℝ := fun ω =>
    ∑ C ∈ (permCycles (permOf d l N ω)).filter (fun C => (C.card : ℝ) < 1 / q),
      (((C ∩ B).card : ℝ) / (r : ℝ) ^ d) ^ 2
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep1 : ∑ ω : SwitchCfg d l N,
      bernWeight d l N p ω * smallCycleDiscrep d l r z q (permOf d l N ω) ≤
      (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * Real.sqrt (g ω)) + 1 / (q * (V d l : ℝ)) := by
    calc ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * smallCycleDiscrep d l r z q (permOf d l N ω)
        ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (Real.sqrt (g ω) + 1 / (q * (V d l : ℝ))) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (smallCycleDiscrep_le_sqrt_sum d l r z hq0 _) (hw_nn ω)
      _ = (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * Real.sqrt (g ω)) +
          (∑ ω : SwitchCfg d l N, bernWeight d l N p ω) * (1 / (q * (V d l : ℝ))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = _ := by rw [hsum_w, one_mul]
  have hEg : ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * g ω ≤ 1 / (r : ℝ) ^ d + 8 * M_s := by
    calc ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * g ω
        ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
            (1 / (r : ℝ) ^ d + (8 / ((r : ℝ) ^ d) ^ 2) *
              ∑ x ∈ B, ∑ i ∈ B.erase x, hitWeightTo (permOf d l N ω) {x} (1 - q) i) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (smallCycle_sq_sum_le_hitWeight d l r hr1 hr2 z hq0 hq1 _) (hw_nn ω)
      _ = (∑ ω : SwitchCfg d l N, bernWeight d l N p ω) * (1 / (r : ℝ) ^ d) +
          (8 / ((r : ℝ) ^ d) ^ 2) *
            ∑ x ∈ B, ∑ i ∈ B.erase x, sHit d l N p q i x := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          trans (8 / ((r : ℝ) ^ d) ^ 2) *
              ∑ ω : SwitchCfg d l N, ∑ x ∈ B, ∑ i ∈ B.erase x,
                bernWeight d l N p ω * hitWeightTo (permOf d l N ω) {x} (1 - q) i
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ω _
            rw [← mul_assoc, mul_comm (bernWeight d l N p ω), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
          · congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            rfl
      _ = 1 / (r : ℝ) ^ d + 8 * ((1 / (r : ℝ) ^ d) *
            ∑ x ∈ B, ((1 / (r : ℝ) ^ d) * ∑ i ∈ B.erase x, sHit d l N p q i x)) := by
          rw [hsum_w, one_mul, ← Finset.mul_sum]
          ring
      _ ≤ 1 / (r : ℝ) ^ d + 8 * ((1 / (r : ℝ) ^ d) * ∑ _x ∈ B, M_s) := by
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun x hx => hQ5 x hx
      _ = 1 / (r : ℝ) ^ d + 8 * M_s := by
          rw [Finset.sum_const, nsmul_eq_mul, hBcard]
          field_simp
  have hsqrt := weighted_sqrt_sum_le (bernWeight d l N p) g hw_nn hsum_w hg_nn
  linarith [Real.sqrt_le_sqrt hEg]

end SmallAndLargeCycleDiscrepancy

section LargeCycleLowFreqAndFejer

/-- Reference centered exposure-measurable source `f_* = θ⁻¹ 1_{H0} (1_B/|B| - 1/V)`. -/
noncomputable def fStar {d l N : ℕ} (r : ℕ) (z : X d l) (θ : ℝ)
    (ex : Exposure d l N) (x : X d l) : ℝ :=
  if x ∈ expHoles ex 0 then
    θ⁻¹ * ((if x ∈ box d l z r then (1 : ℝ) / (r : ℝ) ^ d else 0) - 1 / (V d l : ℝ))
  else 0

/-- Section 15.8 eq (Q22): expected low-frequency Fourier energy over active large cycles
bounded by `(1 + 4 π^2) * t * E⟨f, (1 - a P₀)⁻¹ f⟩`. -/
theorem lowFreq_energy_Q22 (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (f : Exposure d l N → X d l → ℝ) :
    let a := 1 - q
    let t := q * (V d l : ℝ)
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ C ∈ (permCycles (permOf d l N cfg.1)).filter
            (fun C => (∃ y ∈ C, cfg.2 y = true) ∧ 1 / q ≤ (C.card : ℝ)),
          ∑ j ∈ range (Nat.floor (q * (C.card : ℝ)) + 1),
            (permCycleFourierNorm (permOf d l N cfg.1) C
              (f (extractExposure d l N ∅ cfg.1 cfg.2)) j) ^ 2) ≤
      (1 + 4 * Real.pi ^ 2) * t *
        ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N ∅ ex then
            expProb d l N p q ∅ ex *
              ∑ i : H0 ex, f ex i.1 *
                ((1 - a • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i
          else 0 := by
  intro a t
  have hpi_pos : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 := by positivity
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have ht_pos : 0 < t := mul_pos hq0 hV_pos
  have h35 := discrete_eq35 d l N hp0 hp1 hq0 hq1.le f
  dsimp only at h35
  rw [← h35, Finset.mul_sum]
  apply Finset.sum_le_sum; intro cfg _
  set ex := extractExposure d l N ∅ cfg.1 cfg.2
  set hval := extractExposure_valid d l N ∅ cfg.1 cfg.2
  have hpres : ∀ x : X d l, permOf d l N cfg.1 x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0 := by
    intro x
    have hB := (expBlocked_extractExposure_eq d l N ∅ cfg.1 cfg.2 (M_steps d l N) le_rfl).2
    rw [hval.2.1, partStepPerm_full] at hB
    rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
    constructor
    · intro hnot hxB; apply hnot; rw [hB]; exact mem_image_of_mem _ hxB
    · intro hnot hσxB; apply hnot; rw [hB] at hσxB
      rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
      exact ((permOf d l N cfg.1).injective heq) ▸ hyB
  set σ := permOf d l N cfg.1
  set σH := restrictPermH0 ex σ hpres
  have hwt_nn : 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0.le hq1.le cfg
  rw [← mul_assoc, mul_comm ((1 + 4 * Real.pi ^ 2) * t), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hwt_nn
  -- Map each active large cycle `C` of `σ` to the corresponding cycle `C_H` of `σH`
  let S_X := (permCycles σ).filter (fun C => (∃ y ∈ C, cfg.2 y = true) ∧ 1 / q ≤ (C.card : ℝ))
  let S_H := (permCycles σH).filter (fun C_H => 1 / q ≤ (C_H.card : ℝ))
  have hsum_le_H : (∑ C ∈ S_X, ∑ j ∈ range (Nat.floor (q * (C.card : ℝ)) + 1),
        (permCycleFourierNorm σ C (f ex) j) ^ 2) ≤
      ∑ C_H ∈ S_H, ∑ j ∈ range (Nat.floor (q * (C_H.card : ℝ)) + 1),
        (permCycleFourierNorm σH C_H (fun y : H0 ex => f ex y.1) j) ^ 2 := by
    apply le_of_eq
    refine Finset.sum_bij
      (fun C hC =>
        have hne : C.Nonempty := permCycles_nonempty σ (mem_filter.mp hC).1
        have hxH : hne.choose ∈ expHoles ex 0 := by
          rw [mem_H0_extractExposure_empty_iff]
          rcases (mem_filter.mp hC).2.1 with ⟨y, hyC, hyt⟩
          have hCeq : cycleFinset σ hne.choose = C := by
            rcases mem_image.mp (mem_filter.mp hC).1 with ⟨w, _, rfl⟩
            exact cycleFinset_eq_of_mem σ hne.choose_spec
          exact ⟨y, hCeq.symm ▸ hyC, hyt⟩
        cycleFinset σH ⟨hne.choose, hxH⟩)
      ?_ ?_ ?_ ?_
    · intro C hC
      have hne : C.Nonempty := permCycles_nonempty σ (mem_filter.mp hC).1
      have hxH : hne.choose ∈ expHoles ex 0 := by
        rw [mem_H0_extractExposure_empty_iff]
        rcases (mem_filter.mp hC).2.1 with ⟨y, hyC, hyt⟩
        have hCeq : cycleFinset σ hne.choose = C := by
          rcases mem_image.mp (mem_filter.mp hC).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne.choose_spec
        exact ⟨y, hCeq.symm ▸ hyC, hyt⟩
      rw [mem_filter]
      refine ⟨mem_image.mpr ⟨⟨hne.choose, hxH⟩, mem_univ _, rfl⟩, ?_⟩
      have hcard : (cycleFinset σH ⟨hne.choose, hxH⟩).card = C.card := by
        rw [card_cycleFinset, restrictPermH0_cycleLen, ← card_cycleFinset]
        have hCeq : cycleFinset σ hne.choose = C := by
          rcases mem_image.mp (mem_filter.mp hC).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne.choose_spec
        rw [hCeq]
      rw [hcard]; exact (mem_filter.mp hC).2.2
    · intro C₁ h1 C₂ h2 heq
      have hne1 : C₁.Nonempty := permCycles_nonempty σ (mem_filter.mp h1).1
      have hne2 : C₂.Nonempty := permCycles_nonempty σ (mem_filter.mp h2).1
      have hx1 : hne1.choose ∈ expHoles ex 0 := by
        rw [mem_H0_extractExposure_empty_iff]
        rcases (mem_filter.mp h1).2.1 with ⟨y, hyC, hyt⟩
        have hCeq : cycleFinset σ hne1.choose = C₁ := by
          rcases mem_image.mp (mem_filter.mp h1).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne1.choose_spec
        exact ⟨y, hCeq.symm ▸ hyC, hyt⟩
      have hx2 : hne2.choose ∈ expHoles ex 0 := by
        rw [mem_H0_extractExposure_empty_iff]
        rcases (mem_filter.mp h2).2.1 with ⟨y, hyC, hyt⟩
        have hCeq : cycleFinset σ hne2.choose = C₂ := by
          rcases mem_image.mp (mem_filter.mp h2).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne2.choose_spec
        exact ⟨y, hCeq.symm ▸ hyC, hyt⟩
      have hmem : (⟨hne1.choose, hx1⟩ : H0 ex) ∈ cycleFinset σH ⟨hne2.choose, hx2⟩ :=
        heq ▸ mem_cycleFinset_self σH ⟨hne1.choose, hx1⟩
      rcases (mem_cycleFinset_iff_exists_iterate σH _ _).mp hmem with ⟨k, hk⟩
      have hk1 : (σ : X d l → X d l)^[k] hne2.choose = hne1.choose := by
        have := congrArg Subtype.val hk
        rwa [restrictPermH0_iterate] at this
      have h1in2 : hne1.choose ∈ cycleFinset σ hne2.choose :=
        (mem_cycleFinset_iff_exists_iterate σ _ _).mpr ⟨k, hk1⟩
      have hC1 : cycleFinset σ hne1.choose = C₁ := by
        rcases mem_image.mp (mem_filter.mp h1).1 with ⟨w, _, rfl⟩
        exact cycleFinset_eq_of_mem σ hne1.choose_spec
      have hC2 : cycleFinset σ hne2.choose = C₂ := by
        rcases mem_image.mp (mem_filter.mp h2).1 with ⟨w, _, rfl⟩
        exact cycleFinset_eq_of_mem σ hne2.choose_spec
      rw [← hC1, ← hC2]
      exact cycleFinset_eq_of_mem σ h1in2
    · intro C_H hCH
      have hneH : C_H.Nonempty := permCycles_nonempty σH (mem_filter.mp hCH).1
      rcases hneH with ⟨r, hr⟩
      have hCH_eq : cycleFinset σH r = C_H := by
        rcases mem_image.mp (mem_filter.mp hCH).1 with ⟨w, _, rfl⟩
        exact cycleFinset_eq_of_mem σH hr
      let C := cycleFinset σ r.1
      have hC_card : C.card = C_H.card := by
        rw [← hCH_eq, card_cycleFinset, card_cycleFinset, restrictPermH0_cycleLen]
      have hC_mem : C ∈ S_X := by
        rw [mem_filter]
        refine ⟨mem_image.mpr ⟨r.1, mem_univ _, rfl⟩, ?_, by rw [hC_card]; exact (mem_filter.mp hCH).2⟩
        exact (mem_H0_extractExposure_empty_iff d l N cfg.1 cfg.2 r.1).mp r.2
      refine ⟨C, hC_mem, ?_⟩
      have hne : C.Nonempty := permCycles_nonempty σ (mem_filter.mp hC_mem).1
      have hxH : hne.choose ∈ expHoles ex 0 := by
        rw [mem_H0_extractExposure_empty_iff]
        rcases (mem_filter.mp hC_mem).2.1 with ⟨y, hyC, hyt⟩
        exact ⟨y, (cycleFinset_eq_of_mem σ hne.choose_spec).symm ▸ hyC, hyt⟩
      rcases (mem_cycleFinset_iff_exists_iterate σ r.1 hne.choose).mp hne.choose_spec with ⟨k, hk⟩
      have hmemH : (⟨hne.choose, hxH⟩ : H0 ex) ∈ cycleFinset σH r := by
        rw [mem_cycleFinset_iff_exists_iterate]
        refine ⟨k, Subtype.ext ?_⟩
        rw [restrictPermH0_iterate]; exact hk
      rw [← hCH_eq]
      exact cycleFinset_eq_of_mem σH hmemH
    · intro C hC
      have hne : C.Nonempty := permCycles_nonempty σ (mem_filter.mp hC).1
      have hxH : hne.choose ∈ expHoles ex 0 := by
        rw [mem_H0_extractExposure_empty_iff]
        rcases (mem_filter.mp hC).2.1 with ⟨y, hyC, hyt⟩
        have hCeq : cycleFinset σ hne.choose = C := by
          rcases mem_image.mp (mem_filter.mp hC).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne.choose_spec
        exact ⟨y, hCeq.symm ▸ hyC, hyt⟩
      have hcard : (cycleFinset σH ⟨hne.choose, hxH⟩).card = C.card := by
        rw [card_cycleFinset, restrictPermH0_cycleLen, ← card_cycleFinset]
        have hCeq : cycleFinset σ hne.choose = C := by
          rcases mem_image.mp (mem_filter.mp hC).1 with ⟨w, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hne.choose_spec
        rw [hCeq]
      rw [hcard]
      apply Finset.sum_congr rfl; intro j _
      rw [restrictPermH0_permCycleFourierNorm ex σ hpres (mem_filter.mp hC).1 hne.choose_spec]
  have hQ22 := permResolvent_quadForm_ge_lowFreq_Q22 σH hq0 hq1 (fun y : H0 ex => f ex y.1)
    S_H (filter_subset _ _) (fun C_H => Nat.floor (q * (C_H.card : ℝ))) (fun C_H _ =>
      Nat.floor_le (by positivity))
  have hcardH_le : (Fintype.card (H0 ex) : ℝ) ≤ (V d l : ℝ) := by
    have h1 : Fintype.card (H0 ex) ≤ Fintype.card (X d l) := Fintype.card_subtype_le _
    rw [card_X] at h1
    exact_mod_cast h1
  have hcoeff : (1 / ((1 + 4 * Real.pi ^ 2) * t)) *
      ∑ C_H ∈ S_H, ∑ j ∈ range (Nat.floor (q * (C_H.card : ℝ)) + 1),
        (permCycleFourierNorm σH C_H (fun y : H0 ex => f ex y.1) j) ^ 2 ≤
      ∑ i : H0 ex, f ex i.1 * ((1 - a • permMat σH)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i := by
    by_cases hH0 : Fintype.card (H0 ex) = 0
    · have hSH_emp : S_H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C_H hCH
        have hpos := permCycles_card_pos σH (mem_filter.mp hCH).1
        have hle := card_le_univ C_H
        rw [hH0] at hle; omega
      rw [hSH_emp, Finset.sum_empty, mul_zero]
      haveI : IsEmpty (H0 ex) := Fintype.card_eq_zero_iff.mp hH0
      simp
    · have hHpos : (0 : ℝ) < (Fintype.card (H0 ex) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
      have hdiv_le : 1 / ((1 + 4 * Real.pi ^ 2) * t) ≤
          1 / ((1 + 4 * Real.pi ^ 2) * q * (Fintype.card (H0 ex) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have heq : (1 + 4 * Real.pi ^ 2) * t = (1 + 4 * Real.pi ^ 2) * q * (V d l : ℝ) := by
          dsimp only [t]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hcardH_le (by positivity)
      have hsum_nn : 0 ≤ ∑ C_H ∈ S_H, ∑ j ∈ range (Nat.floor (q * (C_H.card : ℝ)) + 1),
          (permCycleFourierNorm σH C_H (fun y : H0 ex => f ex y.1) j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_trans (mul_le_mul_of_nonneg_right hdiv_le hsum_nn) hQ22
  have hmul := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (1 + 4 * Real.pi ^ 2) * t)
  rw [← mul_assoc, mul_one_div_cancel (by positivity : (1 + 4 * Real.pi ^ 2) * t ≠ 0), one_mul] at hmul
  exact le_trans hsum_le_H hmul

/-- Expectation bound on `largeCycleDiscrep` from (Q18) L1 error `ε₁` and (Q21) energy `ε₂`. -/
theorem expect_largeCycleDiscrep_le (d l N r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3)
    (z : X d l) {p q θ ε₁ ε₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (f : Exposure d l N → X d l → ℝ)
    (hQ18 : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
          |f (extractExposure d l N ∅ cfg.1 cfg.2) x -
            fStar r z θ (extractExposure d l N ∅ cfg.1 cfg.2) x| ≤ ε₁)
    (hQ21 : ∑ ex : Exposure d l N,
      (if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex *
          ∑ i : H0 ex, f ex i.1 *
            ((1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i
       else 0) ≤ ε₂) :
    let t := q * (V d l : ℝ)
    ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * largeCycleDiscrep d l r z q (permOf d l N ω) ≤
      2 * C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
        θ * ε₁ + θ * Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * ε₂)) := by
  intro t
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have ht_pos : 0 < t := mul_pos hq0 hV_pos
  have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hBcard : ((box d l z r).card : ℝ) = (r : ℝ) ^ d := by exact_mod_cast card_box d l z r hr2
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let μ : X d l → ℝ := fun x => if x ∈ box d l z r then (1 : ℝ) / (r : ℝ) ^ d else 0
  have hμ_nn : ∀ x, 0 ≤ μ x := fun x => by dsimp only [μ]; split_ifs <;> positivity
  -- Define per-`(ω, ξ)` Fejer upper bound `U(ω, ξ)`
  let L1 : SwitchCfg d l N × SoftCfg d l → ℝ := fun cfg =>
    ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
      |f (extractExposure d l N ∅ cfg.1 cfg.2) x -
        fStar r z θ (extractExposure d l N ∅ cfg.1 cfg.2) x|
  let E_low : SwitchCfg d l N × SoftCfg d l → ℝ := fun cfg =>
    ∑ C ∈ (permCycles (permOf d l N cfg.1)).filter
        (fun C => (∃ y ∈ C, cfg.2 y = true) ∧ 1 / q ≤ (C.card : ℝ)),
      ∑ j ∈ range (Nat.floor (q * (C.card : ℝ)) + 1),
        (permCycleFourierNorm (permOf d l N cfg.1) C
          (f (extractExposure d l N ∅ cfg.1 cfg.2)) j) ^ 2
  have hE_low_nn : ∀ cfg, 0 ≤ E_low cfg := fun cfg =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Pointwise for each `ω`: `largeCycleDiscrep (permOf ω) ≤ 2 * ∑ ξ, softWeight ξ * C_fejer * (...)`
  have hpt_ω : ∀ ω : SwitchCfg d l N,
      largeCycleDiscrep d l r z q (permOf d l N ω) ≤
        2 * ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          (C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
            θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ)))) := by
    intro ω
    set σ := permOf d l N ω
    have hRHS_term_nn : ∀ ξ : SoftCfg d l,
        0 ≤ C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
          θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ))) := by
      intro ξ
      have hL1_nn : 0 ≤ L1 (ω, ξ) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hCf_nn : 0 ≤ C_fejer := by unfold C_fejer; norm_num
      have hsq_nn : 0 ≤ Real.sqrt (E_low (ω, ξ)) := Real.sqrt_nonneg _
      have : 0 ≤ Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) + θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ)) := by
        positivity
      exact mul_nonneg hCf_nn this
    by_cases hpos : 0 < largeCycleDiscrep d l r z q σ
    · -- Pick a maximizing pair `(x₀, n₀)` on a large cycle `C₀ = cycleFinset σ x₀`
      obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := exists_mem_eq_fold_max _ _
        (fun p _ => arcTerm_nonneg d l r z σ p.1 p.2.val) hpos
      have hp₀_all := (mem_filter.mp hp₀_mem).1
      have hC_ge : 1 / q ≤ (len d l σ p₀.1 : ℝ) := (mem_filter.mp hp₀_mem).2
      have hn₀_le : p₀.2.val ≤ len d l σ p₀.1 := (mem_filter.mp hp₀_all).2
      let C₀ := cycleFinset σ p₀.1
      have hC₀_mem : C₀ ∈ permCycles σ := mem_image.mpr ⟨p₀.1, mem_univ _, rfl⟩
      have hC₀_card : C₀.card = len d l σ p₀.1 := by rw [card_cycleFinset, len_eq_cycleLen]
      have hC₀_ge : 1 / q ≤ (C₀.card : ℝ) := by rw [hC₀_card]; exact hC_ge
      have hact_ge : (1 / 2 : ℝ) ≤
          ∑ ξ : SoftCfg d l, if ∃ y ∈ C₀, ξ y = true then softWeight d l q ξ else 0 := by
        rw [sum_softWeight_cycleActive C₀]
        linarith [one_sub_pow_le_half hq0 hq1.le hC₀_ge]
      -- On every `ξ` where `C₀` is active, apply `perm_arc_discrepancy_fejer`
      have hfejer_act : ∀ ξ : SoftCfg d l, (∃ y ∈ C₀, ξ y = true) →
          largeCycleDiscrep d l r z q σ ≤
            C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
              θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ))) := by
        intro ξ hact
        let ex := extractExposure d l N ∅ ω ξ
        let N₀ := Nat.floor (q * (C₀.card : ℝ))
        have hqC_ge1 : 1 ≤ q * (C₀.card : ℝ) := (div_le_iff₀ hq0).mp hC₀_ge |>.trans_eq (mul_comm _ _)
        have hN₀_ge1 : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr (by
          intro hz
          have := Nat.floor_eq_zero.mp hz
          linarith)
        have hN₀_ge_half : q * (C₀.card : ℝ) / 2 ≤ (N₀ : ℝ) := by
          have hlt := Nat.lt_floor_add_one (q * (C₀.card : ℝ))
          have h1le : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
          linarith
        have hfejer := perm_arc_discrepancy_fejer σ hV_pos hθ hN₀_ge1 μ (f ex) hμ_nn
          hC₀_mem (mem_cycleFinset_self σ p₀.1) (n := p₀.2.val) (by rw [hC₀_card]; exact hn₀_le)
        -- Rewrite LHS to `arcTerm`
        have hlhs_eq : |∑ x ∈ (range p₀.2.val).image (fun k => (σ : X d l → X d l)^[k] p₀.1),
            (μ x - 1 / (V d l : ℝ))| = arcTerm d l r z σ p₀.1 p₀.2.val := by
          have harc_card : ((range p₀.2.val).image (fun k => (σ : X d l → X d l)^[k] p₀.1)).card = p₀.2.val :=
            card_arc d l σ p₀.1 p₀.2.val hn₀_le
          have hsum_μ : ∑ x ∈ (range p₀.2.val).image (fun k => (σ : X d l → X d l)^[k] p₀.1), μ x =
              ((arc d l σ p₀.1 p₀.2.val ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d := by
            change ∑ x ∈ arc d l σ p₀.1 p₀.2.val, (if x ∈ box d l z r then (1 : ℝ) / (r : ℝ) ^ d else 0) = _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hf : (arc d l σ p₀.1 p₀.2.val).filter (fun x => x ∈ box d l z r) =
                arc d l σ p₀.1 p₀.2.val ∩ box d l z r := by ext x; simp
            rw [hf]; ring
          rw [Finset.sum_sub_distrib, hsum_μ, Finset.sum_const, harc_card, nsmul_eq_mul]
          unfold arcTerm; congr 1; ring
        unfold largeCycleDiscrep
        rw [← hp₀_eq, ← hlhs_eq]
        refine le_trans hfejer ?_
        have hCf_nn : 0 ≤ C_fejer := by unfold C_fejer; norm_num
        apply mul_le_mul_of_nonneg_left _ hCf_nn
        -- Term 1: `((C₀.card : ℝ) / V) / √N₀ ≤ √2 / √t`
        have ht1 : ((C₀.card : ℝ) / (V d l : ℝ)) / Real.sqrt (N₀ : ℝ) ≤ Real.sqrt 2 / Real.sqrt t := by
          have hC_le_V : (C₀.card : ℝ) ≤ (V d l : ℝ) := by
            have := card_le_univ C₀; rw [card_X] at this; exact_mod_cast this
          have hC_pos : (0 : ℝ) < (C₀.card : ℝ) := Nat.cast_pos.mpr (permCycles_card_pos σ hC₀_mem)
          have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsq_ge : Real.sqrt (q * (C₀.card : ℝ) / 2) ≤ Real.sqrt (N₀ : ℝ) :=
            Real.sqrt_le_sqrt hN₀_ge_half
          have hsq_pos : 0 < Real.sqrt (q * (C₀.card : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
          calc ((C₀.card : ℝ) / (V d l : ℝ)) / Real.sqrt (N₀ : ℝ)
              ≤ ((C₀.card : ℝ) / (V d l : ℝ)) / Real.sqrt (q * (C₀.card : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_ge
            _ ≤ Real.sqrt 2 / Real.sqrt t := by
                rw [div_le_div_iff₀ hsq_pos (Real.sqrt_pos.mpr ht_pos)]
                have hlhs_nn : 0 ≤ (C₀.card : ℝ) / (V d l : ℝ) * Real.sqrt t := by positivity
                have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.sqrt (q * (C₀.card : ℝ) / 2) := by positivity
                rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
                apply Real.sqrt_le_sqrt
                rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
                  Real.sq_sqrt (by positivity : 0 ≤ q * (C₀.card : ℝ) / 2)]
                have heq : ((C₀.card : ℝ) / (V d l : ℝ)) ^ 2 * t =
                    q * (C₀.card : ℝ) * ((C₀.card : ℝ) / (V d l : ℝ)) := by
                  dsimp only [t]; field_simp
                have hrhs_eq : (2 : ℝ) * (q * (C₀.card : ℝ) / 2) = q * (C₀.card : ℝ) := by ring
                rw [heq, hrhs_eq]
                exact mul_le_of_le_one_right (by positivity) ((div_le_one hV_pos).mpr hC_le_V)
        -- Term 3: `C₀ ⊆ expHoles ex 0` so sum over `C₀` ≤ `L1 (ω, ξ)`
        have hC₀_sub : C₀ ⊆ expHoles ex 0 := by
          intro y hy
          rw [mem_H0_extractExposure_empty_iff]
          rcases hact with ⟨w, hwC, hwt⟩
          exact ⟨w, (cycleFinset_eq_of_mem σ hy).symm ▸ hwC, hwt⟩
        have ht3 : ∑ x ∈ C₀, |f ex x - θ⁻¹ * (μ x - 1 / (V d l : ℝ))| ≤ L1 (ω, ξ) := by
          calc ∑ x ∈ C₀, |f ex x - θ⁻¹ * (μ x - 1 / (V d l : ℝ))|
              = ∑ x ∈ C₀, |f ex x - fStar r z θ ex x| := by
                apply Finset.sum_congr rfl; intro x hx
                simp [fStar, hC₀_sub hx, μ]
            _ ≤ ∑ x ∈ expHoles ex 0, |f ex x - fStar r z θ ex x| :=
                Finset.sum_le_sum_of_subset_of_nonneg hC₀_sub fun _ _ _ => abs_nonneg _
        -- Term 4: `C₀` is in the active large cycles filter of `E_low (ω, ξ)`
        have hC₀_in_low : C₀ ∈ (permCycles σ).filter
            (fun C => (∃ y ∈ C, ξ y = true) ∧ 1 / q ≤ (C.card : ℝ)) :=
          mem_filter.mpr ⟨hC₀_mem, hact, hC₀_ge⟩
        have ht4 : Real.sqrt (∑ j ∈ range (N₀ + 1), (permCycleFourierNorm σ C₀ (f ex) j) ^ 2) ≤
            Real.sqrt (E_low (ω, ξ)) := by
          apply Real.sqrt_le_sqrt
          exact Finset.single_le_sum
            (f := fun C => ∑ j ∈ range (Nat.floor (q * (C.card : ℝ)) + 1),
              (permCycleFourierNorm σ C (f ex) j) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hC₀_in_low
        have h3mul := mul_le_mul_of_nonneg_left ht3 hθ.le
        have h4mul := mul_le_mul_of_nonneg_left ht4 hθ.le
        linarith only [ht1, h3mul, h4mul]
      -- Average over `ξ` using `hact_ge`
      have hhalf : (1 / 2 : ℝ) * largeCycleDiscrep d l r z q σ ≤
          ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            (C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
              θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ)))) := by
        calc (1 / 2 : ℝ) * largeCycleDiscrep d l r z q σ
            ≤ (∑ ξ : SoftCfg d l, if ∃ y ∈ C₀, ξ y = true then softWeight d l q ξ else 0) *
                largeCycleDiscrep d l r z q σ :=
              mul_le_mul_of_nonneg_right hact_ge hpos.le
          _ = ∑ ξ : SoftCfg d l, if ∃ y ∈ C₀, ξ y = true then
                softWeight d l q ξ * largeCycleDiscrep d l r z q σ else 0 := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _; split_ifs <;> ring
          _ ≤ ∑ ξ : SoftCfg d l, softWeight d l q ξ *
                (C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
                  θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ)))) := by
              apply Finset.sum_le_sum; intro ξ _
              have hs_nn := softWeight_nonneg d l hq0.le hq1.le ξ
              split_ifs with hact
              · exact mul_le_mul_of_nonneg_left (hfejer_act ξ hact) hs_nn
              · exact mul_nonneg hs_nn (hRHS_term_nn ξ)
      linarith
    · -- `largeCycleDiscrep ≤ 0`, hence `= 0 ≤ RHS`
      have hle0 : largeCycleDiscrep d l r z q σ ≤ 0 := le_of_not_gt hpos
      have hnn : 0 ≤ 2 * ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          (C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
            θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ)))) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun ξ _ =>
          mul_nonneg (softWeight_nonneg d l hq0.le hq1.le ξ) (hRHS_term_nn ξ))
      linarith
  -- Sum over `ω` with `bernWeight` -> `jointWeight`!
  have hsum_jw : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  have hjw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg :=
    jointWeight_nonneg d l N hp0 hp1 hq0.le hq1.le
  have hE_low_bound : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * E_low cfg ≤ (1 + 4 * Real.pi ^ 2) * t * ε₂ :=
    le_trans (lowFreq_energy_Q22 d l N hp0 hp1 hq0 hq1 f)
      (mul_le_mul_of_nonneg_left hQ21 (by positivity))
  have hsqrt_E_low : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * Real.sqrt (E_low cfg) ≤
      Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * ε₂) :=
    le_trans (weighted_sqrt_sum_le (jointWeight d l N p q) E_low hjw_nn hsum_jw hE_low_nn)
      (Real.sqrt_le_sqrt hE_low_bound)
  calc ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * largeCycleDiscrep d l r z q (permOf d l N ω)
      ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
          (2 * ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            (C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
              θ * L1 (ω, ξ) + θ * Real.sqrt (E_low (ω, ξ))))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_ω ω) (hw_nn ω)
    _ = 2 * C_fejer * ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
              θ * L1 cfg + θ * Real.sqrt (E_low cfg)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _
        unfold jointWeight; ring
    _ = 2 * C_fejer * ((∑ cfg, jointWeight d l N p q cfg) * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ)) +
          θ * (∑ cfg, jointWeight d l N p q cfg * L1 cfg) +
          θ * (∑ cfg, jointWeight d l N p q cfg * Real.sqrt (E_low cfg))) := by
        congr 1
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc,
          mul_comm (jointWeight d l N p q _) θ, mul_assoc, ← Finset.mul_sum]
    _ ≤ 2 * C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
          θ * ε₁ + θ * Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * ε₂)) := by
        rw [hsum_jw, one_mul]
        have hCf_nn : 0 ≤ 2 * C_fejer := by unfold C_fejer; norm_num
        apply mul_le_mul_of_nonneg_left _ hCf_nn
        have h1 := mul_le_mul_of_nonneg_left hQ18 hθ.le
        have h2 := mul_le_mul_of_nonneg_left hsqrt_E_low hθ.le
        linarith

/-- Master Section 15.8 assembly: combines `expect_smallCycleDiscrep_le` and
`expect_largeCycleDiscrep_le` directly into a bound on `discAvg d l N β (arcDiscrep d l r z)`! -/
theorem discAvg_arcDiscrep_from_Q5_Q18_Q21 (d l N r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3)
    (z : X d l) {β q θ M_s ε₁ ε₂ : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (f : Exposure d l N → X d l → ℝ)
    (hQ5 : ∀ x ∈ box d l z r,
      (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z r).erase x, sHit d l N (β / (N : ℝ)) q i x ≤ M_s)
    (hQ18 : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N (β / (N : ℝ)) q cfg *
        ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
          |f (extractExposure d l N ∅ cfg.1 cfg.2) x -
            fStar r z θ (extractExposure d l N ∅ cfg.1 cfg.2) x| ≤ ε₁)
    (hQ21 : ∑ ex : Exposure d l N,
      (if hval : isValidExposure d l N ∅ ex then
        expProb d l N (β / (N : ℝ)) q ∅ ex *
          ∑ i : H0 ex, f ex i.1 *
            ((1 - (1 - q) • expKernel ex hval (β / (N : ℝ)))⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i
       else 0) ≤ ε₂) :
    let t := q * (V d l : ℝ)
    discAvg d l N β (arcDiscrep d l r z) ≤
      Real.sqrt (1 / (r : ℝ) ^ d + 8 * M_s) + 1 / t +
      2 * C_fejer * (Real.sqrt 2 / Real.sqrt t + 1 / (V d l : ℝ) +
        θ * ε₁ + θ * Real.sqrt ((1 + 4 * Real.pi ^ 2) * t * ε₂)) := by
  intro t
  set p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hβ0 (Nat.cast_nonneg N)
  have hp1 : p ≤ 1 := by
    by_cases hNz : (N : ℝ) = 0
    · simp [p, hNz]
    · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hNz))).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  have hsm := expect_smallCycleDiscrep_le d l N r hr1 hr2 z hp0 hp1 hq0 hq1 hQ5
  have hlg := expect_largeCycleDiscrep_le d l N r hr1 hr2 z hp0 hp1 hq0 (by linarith) hθ hε₂ f hQ18 hQ21
  unfold discAvg
  calc ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * arcDiscrep d l r z (permOf d l N ω)
      ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
          (smallCycleDiscrep d l r z q (permOf d l N ω) +
           largeCycleDiscrep d l r z q (permOf d l N ω)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (arcDiscrep_le_small_add_large d l r z q _) (hw_nn ω)
    _ = (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * smallCycleDiscrep d l r z q (permOf d l N ω)) +
        (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * largeCycleDiscrep d l r z q (permOf d l N ω)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hsm hlg

end LargeCycleLowFreqAndFejer

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
