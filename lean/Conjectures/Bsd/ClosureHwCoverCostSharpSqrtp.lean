import Mathlib
import Conjectures.Bsd.ClosureHwCoverCostRatioP
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Sharpened cover-to-cost ratio bound: mapping the disjoint low
bands by `exp` and `exp (-.)` and summing measures removes the
`logp` factor from the F21 constant, leaving
`cover <= 2 exp (1/20) sqrt p / (N log 200) * cost`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverCostSharpSqrtpAux

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  unfold Recipe.fee
  split
  · exact pow_pos d.jitter 2
  · norm_num

lemma slot_cost_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.cost d := by
  unfold Strip.cost
  have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1 q d
  have hN : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
  have hdiag : (0 : ℝ) ≤ (d.N : ℝ) * q.diag d :=
    mul_nonneg hN h.2.2.2.2.1
  linarith only [hdiag, h.2.2.2.2.2, (fee_pos d).le]

lemma cost_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ L.cost := by
  unfold Layout.cost
  exact Finset.sum_nonneg fun i _ => slot_cost_nonneg (L.slot i) L.d

lemma diag_true {I E : Type} {S : Set Nat.Primes} (L : Layout I E)
    (hL : L.Legal S) (i : I) :
    (L.slot (i, true)).diag L.d =
      Real.exp (-L.ret.gap) * (L.slot (i, false)).diag L.d := by
  have hp := hL.pairs i
  unfold Strip.diag Strip.taxLog
  rw [hp.ℓ, hp.b, hp.m]
  have hexp : (Real.exp (-L.ret.gap / 2)) ^ 2 =
      Real.exp (-L.ret.gap) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have heq : ((L.slot (i, false)).b *
        ((L.slot (i, false)).m * Real.exp (-L.ret.gap / 2))) ^ 2 =
      ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 *
        Real.exp (-L.ret.gap) := by
    rw [mul_pow, mul_pow, hexp]
    ring
  rw [heq]
  ring

lemma sum_diag_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, (L.slot j).diag L.d) =
      (1 + Real.exp (-L.ret.gap)) *
        ∑ i, (L.slot (i, false)).diag L.d := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, (L.slot (i, b)).diag L.d) =
        (1 + Real.exp (-L.ret.gap)) *
          (L.slot (i, false)).diag L.d := by
    intro i
    rw [Fintype.sum_bool, diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma taxLog_ge (q : Strip) (d : Recipe) :
    Real.log 200 ≤ q.taxLog d := by
  unfold Strip.taxLog
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (mul_pos d.jitter q.pos)]
  have hηℓ : d.η * q.ℓ ≤ 1 / 100 := by
    have h := mul_le_mul d.small q.short q.pos.le (by norm_num)
    norm_num at h
    exact h
  have hN := d.casts
  linarith only [hηℓ, hN]

lemma exp_sums_le {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S)
    (a : ℝ) (ha : ∀ i, a ≤ (L.slot (i, false)).x)
    (hb : ∀ i, (L.slot (i, false)).x + (L.slot (i, false)).ℓ ≤
      a + logp L.ret.p) :
    (∑ i, (L.slot (i, false)).ℓ *
        Real.exp (L.slot (i, false)).x) ≤
      Real.exp a * ((L.ret.p.val : ℝ) - 1) ∧
    (∑ i, (L.slot (i, false)).ℓ *
        Real.exp (-(L.slot (i, false)).x)) ≤
      Real.exp (1 / 10) * Real.exp (-a) *
        (1 - 1 / (L.ret.p.val : ℝ)) := by
  have hp_pos : (0:ℝ) < L.ret.p.val := by
    exact_mod_cast L.ret.p.property.pos
  have hexp_logp : Real.exp (a + logp L.ret.p) =
      Real.exp a * L.ret.p.val := by
    rw [Real.exp_add]
    unfold logp
    rw [Real.exp_log hp_pos]
  have hexp_neg : Real.exp (-(a + logp L.ret.p)) =
      Real.exp (-a) / L.ret.p.val := by
    have hlogp_exp : Real.exp (logp L.ret.p) = L.ret.p.val := by
      unfold logp
      exact Real.exp_log hp_pos
    rw [show -(a + logp L.ret.p) = -a + -(logp L.ret.p) by ring,
      Real.exp_add,
      show Real.exp (-logp L.ret.p) =
        (Real.exp (logp L.ret.p))⁻¹ from Real.exp_neg _,
      hlogp_exp, div_eq_mul_inv]
  constructor
  · -- exp-image intervals
    have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint
        (fun i => Set.Ioc (Real.exp (L.slot (i, false)).x)
          (Real.exp ((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t ht ht'
      apply hij
      have ht_pos : 0 < t :=
        lt_trans (Real.exp_pos _) ht.1
      have hlog1 : (L.slot (i, false)).x < Real.log t := by
        have h := Real.log_lt_log (Real.exp_pos _) ht.1
        rwa [Real.log_exp] at h
      have hlog2 : Real.log t ≤
          (L.slot (i, false)).x + (L.slot (i, false)).ℓ := by
        have h := Real.log_le_log ht_pos ht.2
        rwa [Real.log_exp] at h
      have hlog1' : (L.slot (j, false)).x < Real.log t := by
        have h := Real.log_lt_log (Real.exp_pos _) ht'.1
        rwa [Real.log_exp] at h
      have hlog2' : Real.log t ≤
          (L.slot (j, false)).x + (L.slot (j, false)).ℓ := by
        have h := Real.log_le_log ht_pos ht'.2
        rwa [Real.log_exp] at h
      have hband : Real.log t ∈ (L.slot (i, false)).band :=
        ⟨hlog1, hlog2⟩
      have hband' : Real.log t ∈ (L.slot (j, false)).band :=
        ⟨hlog1', hlog2'⟩
      have h := hL.separate (i, false) (j, false)
        (Real.log t) hband hband'
      exact congrArg Prod.fst h
    have hmeas : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          Set.Ioc (Real.exp (L.slot (i, false)).x)
            (Real.exp ((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ))) =
        ∑ i, MeasureTheory.volume
          (Set.Ioc (Real.exp (L.slot (i, false)).x)
            (Real.exp ((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ))) :=
      MeasureTheory.measure_biUnion_finset hdisj
        (fun i _ => measurableSet_Ioc)
    have hsub : (⋃ i ∈ (Finset.univ : Finset I),
        Set.Ioc (Real.exp (L.slot (i, false)).x)
          (Real.exp ((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ))) ⊆
        Set.Ioc (Real.exp a) (Real.exp (a + logp L.ret.p)) := by
      intro t ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨i, ht⟩ := ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨-, ht⟩ := ht
      refine ⟨lt_of_le_of_lt
        (Real.exp_le_exp.mpr (ha i)) ht.1,
        le_trans ht.2 (Real.exp_le_exp.mpr (hb i))⟩
    have hle : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          Set.Ioc (Real.exp (L.slot (i, false)).x)
            (Real.exp ((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ))) ≤
        MeasureTheory.volume
          (Set.Ioc (Real.exp a) (Real.exp (a + logp L.ret.p))) :=
      MeasureTheory.measure_mono hsub
    rw [hmeas, Real.volume_Ioc, hexp_logp] at hle
    have hterm : ∀ i : I, MeasureTheory.volume
        (Set.Ioc (Real.exp (L.slot (i, false)).x)
          (Real.exp ((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ))) =
        ENNReal.ofReal (Real.exp ((L.slot (i, false)).x +
          (L.slot (i, false)).ℓ) -
          Real.exp (L.slot (i, false)).x) := by
      intro i
      rw [Real.volume_Ioc]
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => by
          have h : Real.exp (L.slot (i, false)).x ≤
              Real.exp ((L.slot (i, false)).x +
                (L.slot (i, false)).ℓ) :=
            Real.exp_le_exp.mpr (by
              have hℓ := (L.slot (i, false)).pos
              linarith only [hℓ])
          linarith only [h])] at hle
    have hsum_le : (∑ i, (Real.exp ((L.slot (i, false)).x +
        (L.slot (i, false)).ℓ) -
        Real.exp (L.slot (i, false)).x)) ≤
        Real.exp a * L.ret.p.val - Real.exp a := by
      have hnonneg : (0:ℝ) ≤ Real.exp a * L.ret.p.val -
          Real.exp a := by
        have h1 : (1:ℝ) ≤ L.ret.p.val := by
          exact_mod_cast L.ret.p.property.pos
        nlinarith only [Real.exp_pos a, h1]
      exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle
    refine le_trans (Finset.sum_le_sum
      (g := fun i => Real.exp ((L.slot (i, false)).x +
        (L.slot (i, false)).ℓ) - Real.exp (L.slot (i, false)).x)
      fun i _ => ?_) ?_
    · have hℓ : (L.slot (i, false)).ℓ ≤
          Real.exp (L.slot (i, false)).ℓ - 1 := by
        have h := Real.add_one_le_exp (L.slot (i, false)).ℓ
        linarith only [h]
      have h := mul_le_mul_of_nonneg_left hℓ
        (Real.exp_pos (L.slot (i, false)).x).le
      have heq : Real.exp (L.slot (i, false)).x *
          (Real.exp (L.slot (i, false)).ℓ - 1) =
          Real.exp ((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ) -
          Real.exp (L.slot (i, false)).x := by
        rw [Real.exp_add]
        ring
      linarith only [h, heq]
    · linarith only [hsum_le]
  · -- exp-neg-image intervals
    have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint
        (fun i => Set.Ico
          (Real.exp (-((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ)))
          (Real.exp (-(L.slot (i, false)).x))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t ht ht'
      apply hij
      have ht_pos : 0 < t :=
        lt_of_lt_of_le (Real.exp_pos _) ht.1
      have hlog1 : -((L.slot (i, false)).x +
          (L.slot (i, false)).ℓ) ≤ Real.log t := by
        have h := Real.log_le_log (Real.exp_pos _) ht.1
        rwa [Real.log_exp] at h
      have hlog2 : Real.log t < -(L.slot (i, false)).x := by
        have h := Real.log_lt_log ht_pos ht.2
        rwa [Real.log_exp] at h
      have hlog1' : -((L.slot (j, false)).x +
          (L.slot (j, false)).ℓ) ≤ Real.log t := by
        have h := Real.log_le_log (Real.exp_pos _) ht'.1
        rwa [Real.log_exp] at h
      have hlog2' : Real.log t < -(L.slot (j, false)).x := by
        have h := Real.log_lt_log ht_pos ht'.2
        rwa [Real.log_exp] at h
      have hband : (-Real.log t) ∈ (L.slot (i, false)).band :=
        ⟨by linarith only [hlog2], by linarith only [hlog1]⟩
      have hband' : (-Real.log t) ∈ (L.slot (j, false)).band :=
        ⟨by linarith only [hlog2'], by linarith only [hlog1']⟩
      have h := hL.separate (i, false) (j, false)
        (-Real.log t) hband hband'
      exact congrArg Prod.fst h
    have hmeas : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          Set.Ico (Real.exp (-((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ)))
            (Real.exp (-(L.slot (i, false)).x))) =
        ∑ i, MeasureTheory.volume
          (Set.Ico (Real.exp (-((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ)))
            (Real.exp (-(L.slot (i, false)).x))) :=
      MeasureTheory.measure_biUnion_finset hdisj
        (fun i _ => measurableSet_Ico)
    have hsub : (⋃ i ∈ (Finset.univ : Finset I),
        Set.Ico (Real.exp (-((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ)))
          (Real.exp (-(L.slot (i, false)).x))) ⊆
        Set.Ico (Real.exp (-(a + logp L.ret.p)))
          (Real.exp (-a)) := by
      intro t ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨i, ht⟩ := ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨-, ht⟩ := ht
      refine ⟨le_trans
        (Real.exp_le_exp.mpr (by
          have h := hb i
          linarith only [h])) ht.1,
        lt_of_lt_of_le ht.2
          (Real.exp_le_exp.mpr (by
            have h := ha i
            linarith only [h]))⟩
    have hle : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          Set.Ico (Real.exp (-((L.slot (i, false)).x +
              (L.slot (i, false)).ℓ)))
            (Real.exp (-(L.slot (i, false)).x))) ≤
        MeasureTheory.volume
          (Set.Ico (Real.exp (-(a + logp L.ret.p)))
            (Real.exp (-a))) :=
      MeasureTheory.measure_mono hsub
    rw [hmeas, Real.volume_Ico, hexp_neg] at hle
    have hterm : ∀ i : I, MeasureTheory.volume
        (Set.Ico (Real.exp (-((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ)))
          (Real.exp (-(L.slot (i, false)).x))) =
        ENNReal.ofReal (Real.exp (-(L.slot (i, false)).x) -
          Real.exp (-((L.slot (i, false)).x +
            (L.slot (i, false)).ℓ))) := by
      intro i
      rw [Real.volume_Ico]
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => by
          have h : Real.exp (-((L.slot (i, false)).x +
                (L.slot (i, false)).ℓ)) ≤
              Real.exp (-(L.slot (i, false)).x) :=
            Real.exp_le_exp.mpr (by
              have hℓ := (L.slot (i, false)).pos
              linarith only [hℓ])
          linarith only [h])] at hle
    have hsum_le : (∑ i, (Real.exp (-(L.slot (i, false)).x) -
        Real.exp (-((L.slot (i, false)).x +
          (L.slot (i, false)).ℓ)))) ≤
        Real.exp (-a) - Real.exp (-a) / L.ret.p.val := by
      have hnonneg : (0:ℝ) ≤ Real.exp (-a) -
          Real.exp (-a) / L.ret.p.val := by
        have h1 : (1:ℝ) ≤ L.ret.p.val := by
          exact_mod_cast L.ret.p.property.pos
        rw [sub_nonneg, div_le_iff₀ hp_pos]
        nlinarith only [Real.exp_pos (-a), h1]
      exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle
    have hfactor : ∀ i : I,
        (L.slot (i, false)).ℓ *
            Real.exp (-(L.slot (i, false)).x) ≤
          Real.exp (1 / 10) *
            (Real.exp (-(L.slot (i, false)).x) -
              Real.exp (-((L.slot (i, false)).x +
                (L.slot (i, false)).ℓ))) := by
      intro i
      set ℓ : ℝ := (L.slot (i, false)).ℓ with hℓdef
      have hdiff : Real.exp (-(L.slot (i, false)).x) -
          Real.exp (-((L.slot (i, false)).x + ℓ)) =
          Real.exp (-(L.slot (i, false)).x) *
            (1 - Real.exp (-ℓ)) := by
        rw [show -((L.slot (i, false)).x + ℓ) =
          -(L.slot (i, false)).x + -ℓ by ring, Real.exp_add]
        ring
      rw [hdiff]
      have hℓle : ℓ ≤ Real.exp (1 / 10) * (1 - Real.exp (-ℓ)) := by
        have hv : 1 + ℓ ≤ Real.exp ℓ := by
          have h := Real.add_one_le_exp ℓ
          linarith only [h]
        have hexp_le : Real.exp ℓ ≤ Real.exp (1 / 10) :=
          Real.exp_le_exp.mpr (L.slot (i, false)).short
        have hnonneg : (0:ℝ) ≤ 1 - Real.exp (-ℓ) := by
          have h : Real.exp (-ℓ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have hℓ := (L.slot (i, false)).pos
              linarith only [hℓ])
          linarith only [h]
        have h1 : Real.exp ℓ * (1 - Real.exp (-ℓ)) ≤
            Real.exp (1 / 10) * (1 - Real.exp (-ℓ)) :=
          mul_le_mul_of_nonneg_right hexp_le hnonneg
        have heq : Real.exp ℓ * (1 - Real.exp (-ℓ)) =
            Real.exp ℓ - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          simp
        linarith only [h1, heq, hv]
      have h := mul_le_mul_of_nonneg_left hℓle
        (Real.exp_pos (-(L.slot (i, false)).x)).le
      linarith only [h]
    calc (∑ i, (L.slot (i, false)).ℓ *
          Real.exp (-(L.slot (i, false)).x))
        ≤ ∑ i, Real.exp (1 / 10) *
            (Real.exp (-(L.slot (i, false)).x) -
              Real.exp (-((L.slot (i, false)).x +
                (L.slot (i, false)).ℓ))) :=
          Finset.sum_le_sum fun i _ => hfactor i
      _ = Real.exp (1 / 10) *
            (∑ i, (Real.exp (-(L.slot (i, false)).x) -
              Real.exp (-((L.slot (i, false)).x +
                (L.slot (i, false)).ℓ)))) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (1 / 10) * Real.exp (-a) *
            (1 - 1 / (L.ret.p.val : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hsum_le
            (Real.exp_pos (1 / 10)).le
          have heq : Real.exp (1 / 10) *
              (Real.exp (-a) - Real.exp (-a) / L.ret.p.val) =
              Real.exp (1 / 10) * Real.exp (-a) *
                (1 - 1 / (L.ret.p.val : ℝ)) := by
            field_simp
          linarith only [h, heq]

end ClosureHwCoverCostSharpSqrtpAux

open ClosureHwCoverCostSharpSqrtpAux in
theorem Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp : ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → (∀ a : ℝ, (∀ i, a ≤ (L.slot (i, false)).x) → (∀ i, (L.slot (i, false)).x + (L.slot (i, false)).ℓ ≤ a + Conjectures.Bsd.SeedTests.Window.logp L.ret.p) → (∑ i, (L.slot (i, false)).ℓ * Real.exp (L.slot (i, false)).x) ≤ Real.exp a * ((L.ret.p.val : ℝ) - 1) ∧ (∑ i, (L.slot (i, false)).ℓ * Real.exp (-(L.slot (i, false)).x)) ≤ Real.exp (1 / 10) * Real.exp (-a) * (1 - 1 / (L.ret.p.val : ℝ))) ∧ L.cover ≤ (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) * L.cost ∧ (∀ θ : Nat.Primes → ℝ, L.cover ≤ (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ P : ℝ, 2 ≤ P → (L.ret.p.val : ℝ) ≤ P → L.cover ≤ (2 * Real.exp (1 / 20) * Real.sqrt P / ((L.d.N : ℝ) * Real.log 200)) * L.cost) ∧ (5 ≤ L.ret.p.val → (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) < (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200))) := by
  intro I E _ _ L S hL
  obtain ⟨-, -, -, hcover_eq, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverCostRatioP L S hL
  have hlogp_pos : 0 < logp L.ret.p := logp_pos L.ret.p
  have hp_pos : (0:ℝ) < L.ret.p.val := by
    exact_mod_cast L.ret.p.property.pos
  have hN_pos : (0 : ℝ) < L.d.N :=
    lt_of_lt_of_le zero_lt_one L.d.casts
  have hlog200 : (0 : ℝ) < Real.log 200 := Real.log_pos (by norm_num)
  have hconst_nonneg : (0 : ℝ) ≤
      2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200) := by
    apply div_nonneg _ (mul_nonneg hN_pos.le hlog200.le)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)
  have hcover_le : L.cover ≤
      (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
    by_cases hI : Nonempty I
    · obtain ⟨imin, -, himin⟩ := Finset.exists_min_image
        (Finset.univ : Finset I) (fun i => (L.slot (i, false)).x)
        ⟨Classical.arbitrary I, Finset.mem_univ _⟩
      set a : ℝ := (L.slot (imin, false)).x with hadef
      obtain ⟨hsum_pos, hsum_neg⟩ := exp_sums_le L S hL a
        (fun i => himin i (Finset.mem_univ i))
        (fun i => by
          have h := hL.span i imin
          linarith only [h])
      set X : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp ((L.slot (i, false)).x / 2) with hXdef
      set Y : ℝ := ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hYdef
      set Yell : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) with hYelldef
      set W : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        ((L.slot (i, false)).m * (L.slot (i, false)).b) ^ 2 with hWdef
      have hw_nonneg : ∀ i : I, (0 : ℝ) ≤
          (L.slot (i, false)).m * (L.slot (i, false)).b := by
        intro i
        have hb : (0 : ℝ) < (L.slot (i, false)).b :=
          lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
        exact mul_nonneg (L.slot (i, false)).weight.le hb.le
      have hW_nonneg : (0 : ℝ) ≤ W :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (L.slot (i, false)).pos.le (sq_nonneg _)
      have hX_nonneg : (0 : ℝ) ≤ X := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hb : (0 : ℝ) < (L.slot (i, false)).b :=
          lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
        exact mul_nonneg (mul_nonneg (mul_nonneg
          (L.slot (i, false)).pos.le (L.slot (i, false)).weight.le)
          hb.le) (Real.exp_pos _).le
      have hY_nonneg : (0 : ℝ) ≤ Y := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hfac : (0:ℝ) ≤ 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
          have h : Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have hℓ := (L.slot (i, false)).pos
              linarith only [hℓ])
          linarith only [h]
        exact mul_nonneg (mul_nonneg (hw_nonneg i)
          (Real.exp_pos _).le) hfac
      have hY_le : Y ≤ Yell := by
        rw [hYdef, hYelldef]
        refine Finset.sum_le_sum fun i _ => ?_
        have hfac : 1 - Real.exp (-(L.slot (i, false)).ℓ) ≤
            (L.slot (i, false)).ℓ := by
          have h := Real.add_one_le_exp (-(L.slot (i, false)).ℓ)
          linarith only [h]
        have hcoeff : (0:ℝ) ≤ (L.slot (i, false)).m *
            (L.slot (i, false)).b *
            Real.exp (-(L.slot (i, false)).x / 2) :=
          mul_nonneg (hw_nonneg i) (Real.exp_pos _).le
        have h := mul_le_mul_of_nonneg_left hfac hcoeff
        linarith only [h]
      have hX_sq : X ^ 2 ≤
          (∑ i, (L.slot (i, false)).ℓ *
            Real.exp (L.slot (i, false)).x) * W := by
        have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset I)
          (fun i => Real.sqrt (L.slot (i, false)).ℓ *
            Real.exp ((L.slot (i, false)).x / 2))
          (fun i => Real.sqrt (L.slot (i, false)).ℓ *
            ((L.slot (i, false)).m * (L.slot (i, false)).b))
        have heq1 : (∑ i, Real.sqrt (L.slot (i, false)).ℓ *
              Real.exp ((L.slot (i, false)).x / 2) *
            (Real.sqrt (L.slot (i, false)).ℓ *
              ((L.slot (i, false)).m *
                (L.slot (i, false)).b))) = X := by
          rw [hXdef]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsqrt : Real.sqrt (L.slot (i, false)).ℓ *
              Real.sqrt (L.slot (i, false)).ℓ =
              (L.slot (i, false)).ℓ :=
            Real.mul_self_sqrt (L.slot (i, false)).pos.le
          linear_combination
            ((L.slot (i, false)).m * (L.slot (i, false)).b *
              Real.exp ((L.slot (i, false)).x / 2)) * hsqrt
        have heq2 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ *
              Real.exp ((L.slot (i, false)).x / 2)) ^ 2) =
            ∑ i, (L.slot (i, false)).ℓ *
              Real.exp (L.slot (i, false)).x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (L.slot (i, false)).pos.le,
            ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have heq3 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ *
              ((L.slot (i, false)).m *
                (L.slot (i, false)).b)) ^ 2) = W := by
          rw [hWdef]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (L.slot (i, false)).pos.le]
        rw [heq1, heq2, heq3] at hcauchy
        exact hcauchy
      have hYell_sq : Yell ^ 2 ≤
          (∑ i, (L.slot (i, false)).ℓ *
            Real.exp (-(L.slot (i, false)).x)) * W := by
        have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset I)
          (fun i => Real.sqrt (L.slot (i, false)).ℓ *
            Real.exp (-(L.slot (i, false)).x / 2))
          (fun i => Real.sqrt (L.slot (i, false)).ℓ *
            ((L.slot (i, false)).m * (L.slot (i, false)).b))
        have heq1 : (∑ i, Real.sqrt (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x / 2) *
            (Real.sqrt (L.slot (i, false)).ℓ *
              ((L.slot (i, false)).m *
                (L.slot (i, false)).b))) = Yell := by
          rw [hYelldef]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsqrt : Real.sqrt (L.slot (i, false)).ℓ *
              Real.sqrt (L.slot (i, false)).ℓ =
              (L.slot (i, false)).ℓ :=
            Real.mul_self_sqrt (L.slot (i, false)).pos.le
          linear_combination
            ((L.slot (i, false)).m * (L.slot (i, false)).b *
              Real.exp (-(L.slot (i, false)).x / 2)) * hsqrt
        have heq2 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x / 2)) ^ 2) =
            ∑ i, (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (L.slot (i, false)).pos.le,
            ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have heq3 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ *
              ((L.slot (i, false)).m *
                (L.slot (i, false)).b)) ^ 2) = W := by
          rw [hWdef]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (L.slot (i, false)).pos.le]
        rw [heq1, heq2, heq3] at hcauchy
        exact hcauchy
      have hsum_pos_nonneg : (0:ℝ) ≤ ∑ i, (L.slot (i, false)).ℓ *
          Real.exp (L.slot (i, false)).x :=
        Finset.sum_nonneg fun i _ => mul_nonneg
          (L.slot (i, false)).pos.le (Real.exp_pos _).le
      have hsum_neg_nonneg : (0:ℝ) ≤ ∑ i, (L.slot (i, false)).ℓ *
          Real.exp (-(L.slot (i, false)).x) :=
        Finset.sum_nonneg fun i _ => mul_nonneg
          (L.slot (i, false)).pos.le (Real.exp_pos _).le
      have hprod_le : (∑ i, (L.slot (i, false)).ℓ *
            Real.exp (L.slot (i, false)).x) *
          (∑ i, (L.slot (i, false)).ℓ *
            Real.exp (-(L.slot (i, false)).x)) ≤
          Real.exp (1 / 10) * L.ret.p.val := by
        have h := mul_le_mul hsum_pos hsum_neg hsum_neg_nonneg
          (by
            have h1 : (0:ℝ) ≤ (L.ret.p.val : ℝ) - 1 := by
              have : (1:ℝ) ≤ L.ret.p.val := by
                exact_mod_cast L.ret.p.property.pos
              linarith only [this]
            exact mul_nonneg (Real.exp_pos a).le h1)
        have heq : Real.exp a * ((L.ret.p.val : ℝ) - 1) *
            (Real.exp (1 / 10) * Real.exp (-a) *
              (1 - 1 / (L.ret.p.val : ℝ))) =
            Real.exp (1 / 10) *
              (((L.ret.p.val : ℝ) - 1) *
                (1 - 1 / (L.ret.p.val : ℝ))) := by
          have hmul : Real.exp a * Real.exp (-a) = 1 := by
            rw [← Real.exp_add]
            simp
          field_simp
          nlinarith only [hmul]
        have hle2 : ((L.ret.p.val : ℝ) - 1) *
            (1 - 1 / (L.ret.p.val : ℝ)) ≤ L.ret.p.val := by
          rw [show ((L.ret.p.val : ℝ) - 1) *
              (1 - 1 / (L.ret.p.val : ℝ)) =
              L.ret.p.val - 2 + 1 / L.ret.p.val by
            field_simp
            ring]
          have h : 1 / (L.ret.p.val : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hp_pos]
            have h1 : (1:ℝ) ≤ L.ret.p.val := by
              exact_mod_cast L.ret.p.property.pos
            linarith only [h1]
          linarith only [h]
        have h2 := mul_le_mul_of_nonneg_left hle2
          (Real.exp_pos (1 / 10)).le
        linarith only [h, heq, h2]
      have hXY_sq : (X * Y) ^ 2 ≤
          Real.exp (1 / 10) * L.ret.p.val * W ^ 2 := by
        have hY_sq : Y ^ 2 ≤ Yell ^ 2 :=
          pow_le_pow_left₀ hY_nonneg hY_le 2
        have h1 : (X * Y) ^ 2 ≤
            ((∑ i, (L.slot (i, false)).ℓ *
              Real.exp (L.slot (i, false)).x) * W) *
            ((∑ i, (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x)) * W) := by
          have h := mul_le_mul hX_sq (le_trans hY_sq hYell_sq)
            (sq_nonneg Y)
            (mul_nonneg hsum_pos_nonneg hW_nonneg)
          have heq : (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
          linarith only [h, heq]
        have h2 : ((∑ i, (L.slot (i, false)).ℓ *
              Real.exp (L.slot (i, false)).x) * W) *
            ((∑ i, (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x)) * W) =
            ((∑ i, (L.slot (i, false)).ℓ *
              Real.exp (L.slot (i, false)).x) *
            (∑ i, (L.slot (i, false)).ℓ *
              Real.exp (-(L.slot (i, false)).x))) * W ^ 2 := by ring
        have h3 := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg W)
        linarith only [h1, h2, h3]
      have hXY_le : X * Y ≤
          Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) * W := by
        have htarget_nonneg : (0:ℝ) ≤
            Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) * W :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (Real.sqrt_nonneg _)) hW_nonneg
        have hsq : (X * Y) ^ 2 ≤
            (Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
              W) ^ 2 := by
          have heq : (Real.exp (1 / 20) *
              Real.sqrt (L.ret.p.val : ℝ) * W) ^ 2 =
              Real.exp (1 / 10) * L.ret.p.val * W ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hp_pos.le,
              ← Real.exp_nat_mul]
            congr 1
            congr 1
            push_cast
            ring
          linarith only [hXY_sq, heq]
        have h := abs_le_of_sq_le_sq hsq htarget_nonneg
        exact le_trans (le_abs_self _) h
      have hcost_ge : ((L.d.N : ℝ) * Real.log 200 *
          (1 + Real.exp (-L.ret.gap))) * W ≤ L.cost := by
        have hdiag_sum : (1 + Real.exp (-L.ret.gap)) *
            (Real.log 200 * W) ≤ ∑ j, (L.slot j).diag L.d := by
          rw [sum_diag_eq L hL]
          have hterm : Real.log 200 * W ≤
              ∑ i, (L.slot (i, false)).diag L.d := by
            rw [hWdef, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            unfold Strip.diag
            have htax := taxLog_ge (L.slot (i, false)) L.d
            have hcoeff : (0 : ℝ) ≤ (L.slot (i, false)).ℓ *
                ((L.slot (i, false)).m *
                  (L.slot (i, false)).b) ^ 2 :=
              mul_nonneg (L.slot (i, false)).pos.le (sq_nonneg _)
            have h := mul_le_mul_of_nonneg_left htax hcoeff
            have heq : (L.slot (i, false)).ℓ *
                ((L.slot (i, false)).b *
                  (L.slot (i, false)).m) ^ 2 =
                (L.slot (i, false)).ℓ *
                  ((L.slot (i, false)).m *
                    (L.slot (i, false)).b) ^ 2 := by ring
            rw [heq]
            linarith only [h]
          exact mul_le_mul_of_nonneg_left hterm (by
            have h := Real.exp_pos (-L.ret.gap)
            linarith only [h])
        have hcost_diag : (L.d.N : ℝ) *
            (∑ j, (L.slot j).diag L.d) ≤ L.cost := by
          unfold Layout.cost
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          unfold Strip.cost
          have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1
            (L.slot j) L.d
          linarith only [h.2.2.2.2.2, fee_pos L.d]
        have hmul := mul_le_mul_of_nonneg_left hdiag_sum hN_pos.le
        have heq : (L.d.N : ℝ) * ((1 + Real.exp (-L.ret.gap)) *
            (Real.log 200 * W)) =
            ((L.d.N : ℝ) * Real.log 200 *
              (1 + Real.exp (-L.ret.gap))) * W := by ring
        linarith only [hmul, hcost_diag, heq]
      have hden : (0 : ℝ) < (L.d.N : ℝ) * Real.log 200 :=
        mul_pos hN_pos hlog200
      rw [hcover_eq]
      have hcoverXY : 2 * (1 + Real.exp (-L.ret.gap)) * X * Y ≤
          2 * (1 + Real.exp (-L.ret.gap)) *
            (Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
              W) := by
        have hcoeff : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
          have h := Real.exp_pos (-L.ret.gap)
          linarith only [h]
        have h := mul_le_mul_of_nonneg_left hXY_le hcoeff
        linarith only [h]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hfinal : (2 * (1 + Real.exp (-L.ret.gap)) * X * Y) *
          ((L.d.N : ℝ) * Real.log 200) ≤
          2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
            L.cost := by
        have hstep1 : (2 * (1 + Real.exp (-L.ret.gap)) * X * Y) *
            ((L.d.N : ℝ) * Real.log 200) ≤
            (2 * (1 + Real.exp (-L.ret.gap)) *
              (Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
                W)) * ((L.d.N : ℝ) * Real.log 200) :=
          mul_le_mul_of_nonneg_right hcoverXY hden.le
        have heq : (2 * (1 + Real.exp (-L.ret.gap)) *
            (Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
              W)) * ((L.d.N : ℝ) * Real.log 200) =
            2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
              (((L.d.N : ℝ) * Real.log 200 *
                (1 + Real.exp (-L.ret.gap))) * W) := by ring
        have hstep2 : 2 * Real.exp (1 / 20) *
            Real.sqrt (L.ret.p.val : ℝ) *
            (((L.d.N : ℝ) * Real.log 200 *
              (1 + Real.exp (-L.ret.gap))) * W) ≤
            2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) *
              L.cost :=
          mul_le_mul_of_nonneg_left hcost_ge
            (mul_nonneg (mul_nonneg (by norm_num)
              (Real.exp_pos _).le) (Real.sqrt_nonneg _))
        linarith only [hstep1, heq, hstep2]
      exact hfinal
    · have hEmpty : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
      have hcover0 : L.cover = 0 := by
        rw [hcover_eq, Fintype.sum_empty]
        simp
      rw [hcover0]
      exact mul_nonneg hconst_nonneg (cost_nonneg L)
  refine ⟨fun a ha hb => exp_sums_le L S hL a ha hb, hcover_le, ?_,
    ?_, ?_⟩
  · intro θ
    have herr0 : (0 : ℝ) ≤ layoutError L θ :=
      (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
    have h := mul_le_mul_of_nonneg_left
      (show L.cost ≤ L.cost + layoutError L θ by
        linarith only [herr0]) hconst_nonneg
    linarith only [hcover_le, h]
  · intro P hP hpP
    have hsqrt_le : Real.sqrt (L.ret.p.val : ℝ) ≤ Real.sqrt P :=
      Real.sqrt_le_sqrt hpP
    have hnum : 2 * Real.exp (1 / 20) *
        Real.sqrt (L.ret.p.val : ℝ) ≤
        2 * Real.exp (1 / 20) * Real.sqrt P :=
      mul_le_mul_of_nonneg_left hsqrt_le
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have hden : (0 : ℝ) < (L.d.N : ℝ) * Real.log 200 :=
      mul_pos hN_pos hlog200
    have hconst_le : (2 * Real.exp (1 / 20) *
        Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) ≤
        2 * Real.exp (1 / 20) * Real.sqrt P /
          ((L.d.N : ℝ) * Real.log 200) :=
      div_le_div_of_nonneg_right hnum hden.le
    have h := mul_le_mul_of_nonneg_right hconst_le (cost_nonneg L)
    linarith only [hcover_le, h]
  · intro hp5
    have hden : (0 : ℝ) < (L.d.N : ℝ) * Real.log 200 :=
      mul_pos hN_pos hlog200
    have hexp_lt : Real.exp (1 / 20) < 11 / 10 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num)]
      have h := Real.one_sub_inv_le_log_of_pos
        (x := (11 : ℝ) / 10) (by norm_num)
      norm_num at h
      linarith only [h]
    have hlogp_ge : (3 : ℝ) / 2 ≤ logp L.ret.p := by
      have h5 : Real.log 5 ≤ logp L.ret.p := by
        unfold logp
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hp5
      have hlog5 : (3 : ℝ) / 2 ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        by_contra h
        push_neg at h
        have h1 : Real.exp 1 ≤ 14 / 5 := by
          linarith only [Real.exp_one_lt_d9]
        have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 =
            (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        have hgt : (5 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        have hle : (Real.exp 1) ^ 3 ≤ (14 / 5 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
        norm_num at hgt
        have hle' : (Real.exp 1) ^ 3 ≤ 2744 / 125 :=
          le_trans hle (by norm_num)
        linarith only [hsq, hgt, hle']
      linarith only [h5, hlog5]
    have hnum : 2 * Real.exp (1 / 20) *
        Real.sqrt (L.ret.p.val : ℝ) <
        2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) := by
      have hsqrt_pos : (0:ℝ) < Real.sqrt (L.ret.p.val : ℝ) :=
        Real.sqrt_pos.mpr hp_pos
      have h : Real.exp (1 / 20) < logp L.ret.p := by
        linarith only [hexp_lt, hlogp_ge]
      have h2 := mul_lt_mul_of_pos_right h hsqrt_pos
      linarith only [h2]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hnum (inv_pos.mpr hden)
