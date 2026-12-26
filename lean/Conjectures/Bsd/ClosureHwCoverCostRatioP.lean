import Mathlib
import Conjectures.Bsd.ClosureHwStripMomentMass
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Cover-to-cost ratio bound with constant depending on the return
prime in the scalar bound behind `ClutchGameSupply`: low slot bands
are disjoint inside an interval of length `logp ret.p`, the moments
factor over return pairs, and Cauchy-Schwarz plus the diagonal cost
give `cover <= const(p, N) * cost`.  The constant grows like
`logp * sqrt p`; uniformity over unbounded `p` is not claimed. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverCostRatioPAux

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

lemma sum_ell_le {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S) :
    (∑ i, (L.slot (i, false)).ℓ) ≤ logp L.ret.p := by
  by_cases hI : Nonempty I
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image
      (Finset.univ : Finset I) (fun i => (L.slot (i, false)).x)
      ⟨Classical.arbitrary I, Finset.mem_univ _⟩
    set a : ℝ := (L.slot (i0, false)).x with hadef
    have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint
        (fun i => (L.slot (i, false)).band) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t ht ht'
      apply hij
      have h := hL.separate (i, false) (j, false) t ht ht'
      exact congrArg Prod.fst h
    have hmeas : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          (L.slot (i, false)).band) =
        ∑ i, MeasureTheory.volume (L.slot (i, false)).band :=
      MeasureTheory.measure_biUnion_finset hdisj
        (fun i _ => measurableSet_Ioc)
    have hsub : (⋃ i ∈ (Finset.univ : Finset I),
        (L.slot (i, false)).band) ⊆
        Set.Ioc a (a + logp L.ret.p) := by
      intro t ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨i, ht⟩ := ht
      rw [Set.mem_iUnion] at ht
      obtain ⟨-, ht⟩ := ht
      have htIoc : t ∈ Set.Ioc (L.slot (i, false)).x
          ((L.slot (i, false)).x + (L.slot (i, false)).ℓ) := ht
      have hspan := hL.span i i0
      refine ⟨lt_of_le_of_lt (hi0 i (Finset.mem_univ i)) htIoc.1, ?_⟩
      have h1 : (L.slot (i, false)).x + (L.slot (i, false)).ℓ <
          a + logp L.ret.p := hspan
      linarith only [htIoc.2, h1]
    have hle : MeasureTheory.volume
        (⋃ i ∈ (Finset.univ : Finset I),
          (L.slot (i, false)).band) ≤
        MeasureTheory.volume (Set.Ioc a (a + logp L.ret.p)) :=
      MeasureTheory.measure_mono hsub
    rw [hmeas, Real.volume_Ioc] at hle
    have hband : ∀ i : I, MeasureTheory.volume
        (L.slot (i, false)).band =
        ENNReal.ofReal (L.slot (i, false)).ℓ := by
      intro i
      unfold Strip.band
      rw [Real.volume_Ioc]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun i _ => hband i,
      ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (L.slot (i, false)).pos.le)] at hle
    have heq : a + logp L.ret.p - a = logp L.ret.p := by ring
    rw [heq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (logp_pos L.ret.p).le).mp hle
  · have hEmpty : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
    rw [Fintype.sum_empty]
    exact (logp_pos L.ret.p).le

lemma moment_pair {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S) :
    L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) *
        (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m *
          (L.slot (i, false)).b *
          Real.exp ((L.slot (i, false)).x / 2)) ∧
      L.moment (-1 / 2) = 2 *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          Real.exp (-(L.slot (i, false)).x / 2) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) ∧
      L.cover = 2 * (1 + Real.exp (-L.ret.gap)) *
        (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m *
          (L.slot (i, false)).b *
          Real.exp ((L.slot (i, false)).x / 2)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          Real.exp (-(L.slot (i, false)).x / 2) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
  have hplus : L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) *
      (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m *
        (L.slot (i, false)).b *
        Real.exp ((L.slot (i, false)).x / 2)) := by
    unfold Layout.moment
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hp := hL.pairs i
    have hlow := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, false))).2.1
    have hhigh := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, true))).2.1
    rw [hlow, hhigh, hp.m, hp.b, hp.ℓ, hp.x]
    have hexp : Real.exp (-L.ret.gap / 2) *
        Real.exp (((L.slot (i, false)).x - L.ret.gap) / 2) =
        Real.exp (-L.ret.gap) *
          Real.exp ((L.slot (i, false)).x / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have heq : (L.slot (i, false)).m * Real.exp (-L.ret.gap / 2) *
        (L.slot (i, false)).b *
        Real.exp (((L.slot (i, false)).x - L.ret.gap) / 2) *
        (L.slot (i, false)).ℓ =
        Real.exp (-L.ret.gap) *
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).m *
            (L.slot (i, false)).b *
            Real.exp ((L.slot (i, false)).x / 2)) := by
      have h := congrArg (fun t : ℝ =>
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ * t) hexp
      linarith only [h]
    rw [heq]
    ring
  have hminus : L.moment (-1 / 2) = 2 *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    unfold Layout.moment
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hp := hL.pairs i
    have hlow := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, false))).2.2.1
    have hhigh := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, true))).2.2.1
    rw [hlow, hhigh, hp.m, hp.b, hp.ℓ, hp.x]
    have hexp : Real.exp (-L.ret.gap / 2) *
        Real.exp (-((L.slot (i, false)).x - L.ret.gap) / 2) =
        Real.exp (-(L.slot (i, false)).x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have heq : (L.slot (i, false)).m * Real.exp (-L.ret.gap / 2) *
        (L.slot (i, false)).b *
        Real.exp (-((L.slot (i, false)).x - L.ret.gap) / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) =
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          Real.exp (-(L.slot (i, false)).x / 2) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      have h := congrArg (fun t : ℝ =>
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) * t) hexp
      linarith only [h]
    rw [heq]
    ring
  refine ⟨hplus, hminus, ?_⟩
  unfold Layout.cover
  rw [hminus, hplus]
  ring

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

end ClosureHwCoverCostRatioPAux

open ClosureHwCoverCostRatioPAux in
theorem Conjectures.Bsd.ClosureHwCoverCostRatioP : ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → (∑ i, (L.slot (i, false)).ℓ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp ((L.slot (i, false)).x / 2)) ∧ L.moment (-1 / 2) = 2 * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2) * (1 - Real.exp (-(L.slot (i, false)).ℓ))) ∧ L.cover = 2 * (1 + Real.exp (-L.ret.gap)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp ((L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2) * (1 - Real.exp (-(L.slot (i, false)).ℓ))) ∧ L.cover ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) * L.cost ∧ (∀ θ : Nat.Primes → ℝ, L.cover ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ P : ℝ, 2 ≤ P → (L.ret.p.val : ℝ) ≤ P → L.cover ≤ (2 * Real.log P * Real.sqrt P / ((L.d.N : ℝ) * Real.log 200)) * L.cost) ∧ (∀ (θ : Nat.Primes → ℝ) (e0 : ℝ), 0 < e0 → e0 ≤ L.ret.error L.d θ → L.cover ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / e0) := by
  intro I E _ _ L S hL
  obtain ⟨hplus, hminus, hcover_eq⟩ := moment_pair L S hL
  have hsum_ell := sum_ell_le L S hL
  have hlogp_pos : 0 < logp L.ret.p := logp_pos L.ret.p
  have hN_pos : (0 : ℝ) < L.d.N :=
    lt_of_lt_of_le zero_lt_one L.d.casts
  have hlog200 : (0 : ℝ) < Real.log 200 := Real.log_pos (by norm_num)
  have hconst_nonneg : (0 : ℝ) ≤
      2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200) := by
    apply div_nonneg _ (mul_nonneg hN_pos.le hlog200.le)
    exact mul_nonneg (mul_nonneg (by norm_num) hlogp_pos.le)
      (Real.sqrt_nonneg _)
  have hcover_le : L.cover ≤
      (2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
    by_cases hI : Nonempty I
    · obtain ⟨imax, -, himax⟩ := Finset.exists_max_image
        (Finset.univ : Finset I) (fun i => (L.slot (i, false)).x)
        ⟨Classical.arbitrary I, Finset.mem_univ _⟩
      obtain ⟨imin, -, himin⟩ := Finset.exists_min_image
        (Finset.univ : Finset I) (fun i => (L.slot (i, false)).x)
        ⟨Classical.arbitrary I, Finset.mem_univ _⟩
      set A : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        ((L.slot (i, false)).m * (L.slot (i, false)).b) with hAdef
      set X : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp ((L.slot (i, false)).x / 2) with hXdef
      set Y : ℝ := ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hYdef
      set W : ℝ := ∑ i, (L.slot (i, false)).ℓ *
        ((L.slot (i, false)).m * (L.slot (i, false)).b) ^ 2 with hWdef
      have hw_nonneg : ∀ i : I, (0 : ℝ) ≤
          (L.slot (i, false)).m * (L.slot (i, false)).b := by
        intro i
        have hb : (0 : ℝ) < (L.slot (i, false)).b :=
          lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
        exact mul_nonneg (L.slot (i, false)).weight.le hb.le
      have hA_nonneg : (0 : ℝ) ≤ A :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (L.slot (i, false)).pos.le (hw_nonneg i)
      have hW_nonneg : (0 : ℝ) ≤ W :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (L.slot (i, false)).pos.le (sq_nonneg _)
      have hX_le : X ≤ Real.exp ((L.slot (imax, false)).x / 2) * A := by
        rw [hXdef, hAdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hexp : Real.exp ((L.slot (i, false)).x / 2) ≤
            Real.exp ((L.slot (imax, false)).x / 2) :=
          Real.exp_le_exp.mpr (by
            have h := himax i (Finset.mem_univ i)
            linarith only [h])
        have hcoeff : (0 : ℝ) ≤ (L.slot (i, false)).ℓ *
            ((L.slot (i, false)).m * (L.slot (i, false)).b) :=
          mul_nonneg (L.slot (i, false)).pos.le (hw_nonneg i)
        have h := mul_le_mul_of_nonneg_left hexp hcoeff
        linarith only [h]
      have hY_le : Y ≤
          Real.exp (-(L.slot (imin, false)).x / 2) * A := by
        rw [hYdef, hAdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hexp : Real.exp (-(L.slot (i, false)).x / 2) ≤
            Real.exp (-(L.slot (imin, false)).x / 2) :=
          Real.exp_le_exp.mpr (by
            have h := himin i (Finset.mem_univ i)
            linarith only [h])
        have hfac := (Conjectures.Bsd.ClosureHwStripMomentMass.1
          (L.slot (i, false))).2.2.2.2
        have h1 : (L.slot (i, false)).m * (L.slot (i, false)).b *
            Real.exp (-(L.slot (i, false)).x / 2) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
            ((L.slot (i, false)).m * (L.slot (i, false)).b) *
              Real.exp (-(L.slot (imin, false)).x / 2) *
              (L.slot (i, false)).ℓ := by
          have hstep1 : Real.exp (-(L.slot (i, false)).x / 2) *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
              Real.exp (-(L.slot (imin, false)).x / 2) *
                (L.slot (i, false)).ℓ :=
            mul_le_mul hexp hfac.2 hfac.1
              (Real.exp_pos _).le
          have h := mul_le_mul_of_nonneg_left hstep1 (hw_nonneg i)
          linarith only [h]
        linarith only [h1]
      have hX_nonneg : (0 : ℝ) ≤ X := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hb : (0 : ℝ) < (L.slot (i, false)).b :=
          lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
        exact mul_nonneg (mul_nonneg (mul_nonneg
          (L.slot (i, false)).pos.le (L.slot (i, false)).weight.le)
          hb.le) (Real.exp_pos _).le
      have hY_nonneg : (0 : ℝ) ≤ Y := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hfac := (Conjectures.Bsd.ClosureHwStripMomentMass.1
          (L.slot (i, false))).2.2.2.2.1
        exact mul_nonneg (mul_nonneg (hw_nonneg i)
          (Real.exp_pos _).le) hfac
      have hspan : (L.slot (imax, false)).x -
          (L.slot (imin, false)).x < logp L.ret.p := by
        have h := hL.span imax imin
        have hℓ := (L.slot (imax, false)).pos
        linarith only [h, hℓ]
      have hexp_span : Real.exp ((L.slot (imax, false)).x / 2) *
          Real.exp (-(L.slot (imin, false)).x / 2) ≤
          Real.sqrt (L.ret.p.val : ℝ) := by
        have h1 : Real.exp ((L.slot (imax, false)).x / 2) *
            Real.exp (-(L.slot (imin, false)).x / 2) =
            Real.exp (((L.slot (imax, false)).x -
              (L.slot (imin, false)).x) / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h2 : Real.exp (((L.slot (imax, false)).x -
            (L.slot (imin, false)).x) / 2) ≤
            Real.exp (logp L.ret.p / 2) :=
          Real.exp_le_exp.mpr (by linarith only [hspan])
        have h3 : Real.exp (logp L.ret.p / 2) =
            Real.sqrt (L.ret.p.val : ℝ) := by
          have hsq : (Real.exp (logp L.ret.p / 2)) ^ 2 =
              (L.ret.p.val : ℝ) := by
            rw [← Real.exp_nat_mul]
            have heq : ((2 : ℕ) : ℝ) * (logp L.ret.p / 2) =
                logp L.ret.p := by
              push_cast
              ring
            rw [heq]
            unfold logp
            exact Real.exp_log (by
              exact_mod_cast L.ret.p.property.pos)
          rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
        linarith only [h1, h2, h3]
      have hA_sq : A ^ 2 ≤ logp L.ret.p * W := by
        have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset I)
          (fun i => Real.sqrt (L.slot (i, false)).ℓ)
          (fun i => Real.sqrt (L.slot (i, false)).ℓ *
            ((L.slot (i, false)).m * (L.slot (i, false)).b))
        have heq1 : (∑ i, Real.sqrt (L.slot (i, false)).ℓ *
            (Real.sqrt (L.slot (i, false)).ℓ *
              ((L.slot (i, false)).m *
                (L.slot (i, false)).b))) = A := by
          rw [hAdef]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt
            (L.slot (i, false)).pos.le]
        have heq2 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ) ^ 2) =
            ∑ i, (L.slot (i, false)).ℓ :=
          Finset.sum_congr rfl fun i _ =>
            Real.sq_sqrt (L.slot (i, false)).pos.le
        have heq3 : (∑ i, (Real.sqrt (L.slot (i, false)).ℓ *
            ((L.slot (i, false)).m *
              (L.slot (i, false)).b)) ^ 2) = W := by
          rw [hWdef]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (L.slot (i, false)).pos.le]
        rw [heq1, heq2, heq3] at hcauchy
        have h := mul_le_mul_of_nonneg_right hsum_ell hW_nonneg
        linarith only [hcauchy, h]
      have hXY : X * Y ≤ Real.sqrt (L.ret.p.val : ℝ) *
          (logp L.ret.p * W) := by
        have h1 : X * Y ≤
            (Real.exp ((L.slot (imax, false)).x / 2) * A) *
              (Real.exp (-(L.slot (imin, false)).x / 2) * A) :=
          mul_le_mul hX_le hY_le hY_nonneg
            (mul_nonneg (Real.exp_pos _).le hA_nonneg)
        have h2 : (Real.exp ((L.slot (imax, false)).x / 2) * A) *
            (Real.exp (-(L.slot (imin, false)).x / 2) * A) =
            (Real.exp ((L.slot (imax, false)).x / 2) *
              Real.exp (-(L.slot (imin, false)).x / 2)) * A ^ 2 := by
          ring
        have h3 : (Real.exp ((L.slot (imax, false)).x / 2) *
            Real.exp (-(L.slot (imin, false)).x / 2)) * A ^ 2 ≤
            Real.sqrt (L.ret.p.val : ℝ) * (logp L.ret.p * W) :=
          mul_le_mul hexp_span hA_sq (sq_nonneg A)
            (Real.sqrt_nonneg _)
        linarith only [h1, h2, h3]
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
            (Real.sqrt (L.ret.p.val : ℝ) * (logp L.ret.p * W)) := by
        have hcoeff : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
          have h := Real.exp_pos (-L.ret.gap)
          linarith only [h]
        have h := mul_le_mul_of_nonneg_left hXY hcoeff
        linarith only [h]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hfinal : (2 * (1 + Real.exp (-L.ret.gap)) * X * Y) *
          ((L.d.N : ℝ) * Real.log 200) ≤
          2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) * L.cost := by
        have hstep1 : (2 * (1 + Real.exp (-L.ret.gap)) * X * Y) *
            ((L.d.N : ℝ) * Real.log 200) ≤
            (2 * (1 + Real.exp (-L.ret.gap)) *
              (Real.sqrt (L.ret.p.val : ℝ) *
                (logp L.ret.p * W))) *
              ((L.d.N : ℝ) * Real.log 200) :=
          mul_le_mul_of_nonneg_right hcoverXY hden.le
        have heq : (2 * (1 + Real.exp (-L.ret.gap)) *
            (Real.sqrt (L.ret.p.val : ℝ) * (logp L.ret.p * W))) *
            ((L.d.N : ℝ) * Real.log 200) =
            2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) *
              (((L.d.N : ℝ) * Real.log 200 *
                (1 + Real.exp (-L.ret.gap))) * W) := by ring
        have hstep2 : 2 * logp L.ret.p *
            Real.sqrt (L.ret.p.val : ℝ) *
            (((L.d.N : ℝ) * Real.log 200 *
              (1 + Real.exp (-L.ret.gap))) * W) ≤
            2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) *
              L.cost :=
          mul_le_mul_of_nonneg_left hcost_ge
            (mul_nonneg (mul_nonneg (by norm_num) hlogp_pos.le)
              (Real.sqrt_nonneg _))
        linarith only [hstep1, heq, hstep2]
      exact hfinal
    · have hEmpty : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
      have hcover0 : L.cover = 0 := by
        rw [hcover_eq, Fintype.sum_empty]
        simp
      rw [hcover0]
      exact mul_nonneg hconst_nonneg (cost_nonneg L)
  refine ⟨hsum_ell, hplus, hminus, hcover_eq, hcover_le, ?_, ?_, ?_⟩
  · intro θ
    have herr0 : (0 : ℝ) ≤ layoutError L θ :=
      (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
    have h := mul_le_mul_of_nonneg_left
      (show L.cost ≤ L.cost + layoutError L θ by
        linarith only [herr0]) hconst_nonneg
    linarith only [hcover_le, h]
  · intro P hP hpP
    have hlog_le : logp L.ret.p ≤ Real.log P := by
      unfold logp
      exact Real.log_le_log
        (by exact_mod_cast L.ret.p.property.pos) hpP
    have hsqrt_le : Real.sqrt (L.ret.p.val : ℝ) ≤ Real.sqrt P :=
      Real.sqrt_le_sqrt hpP
    have hnum : 2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) ≤
        2 * Real.log P * Real.sqrt P :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        hsqrt_le (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (le_trans hlogp_pos.le hlog_le))
    have hden : (0 : ℝ) < (L.d.N : ℝ) * Real.log 200 :=
      mul_pos hN_pos hlog200
    have hconst_le : (2 * logp L.ret.p *
        Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) ≤
        2 * Real.log P * Real.sqrt P /
          ((L.d.N : ℝ) * Real.log 200) :=
      div_le_div_of_nonneg_right hnum hden.le
    have h := mul_le_mul_of_nonneg_right hconst_le (cost_nonneg L)
    linarith only [hcover_le, h]
  · intro θ e0 he0 herr
    have hcover0 : (0 : ℝ) ≤ L.cover :=
      (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
    have h1 : e0 * L.cover ≤ layoutError L θ := by
      unfold layoutError
      exact mul_le_mul_of_nonneg_right herr hcover0
    rw [le_div_iff₀ he0]
    linarith only [h1]
