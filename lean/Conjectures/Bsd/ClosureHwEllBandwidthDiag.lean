import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDecomposition
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Ell-bandwidth absorption for the diag sum: the false slot
bands of a legal layout are disjoint inside an interval of
length `logp`, so the false ells sum to at most `logp` and all
ells to at most `2 logp`.  Hence at most `logp / delta` false
slots (and `2 logp / delta` slots in total) have
`ell >= delta`, and the large-ell part of the diag sum is at
most `(2 logp / delta) (cost / N)` with no card factor.
Ell-weighted Cauchy-Schwarz gives the card-free bound
`(sum sqrt diag)^2 <= (sum ell) (sum diag / ell)` with
`diag / ell = (b m)^2 taxLog`.  The small-ell part and the
`(b m)^2 taxLog` sum are not absorbed here; uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEllBandwidthDiagAux

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d :=
  ClosureHwBadPairDecompositionAux.diag_nonneg q d

lemma sum_false_ell_le {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ i, (L.slot (i, false)).ℓ) ≤ logp L.ret.p := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (logp_pos L.ret.p).le
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
      (fun i => (L.slot (i, false)).x) Finset.univ_nonempty
    set a : ℝ := (L.slot (i0, false)).x with hadef
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset I)
        (fun i => (L.slot (i, false)).band) := by
      intro i _ i' _ hii'
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      have h := hL.separate (i, false) (i', false) x hx hx'
      exact hii' (Prod.ext_iff.mp h).1
    have hmeas : ∀ i ∈ (Finset.univ : Finset I),
        MeasurableSet (L.slot (i, false)).band := by
      intro i _
      unfold Strip.band
      exact measurableSet_Ioc
    have hunion : (⋃ i ∈ (Finset.univ : Finset I),
        (L.slot (i, false)).band) ⊆ Set.Ioc a (a + logp L.ret.p) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, -, hx⟩ := hx
      have hxi : a ≤ (L.slot (i, false)).x := hi0 i (Finset.mem_univ i)
      have hspan := hL.span i i0
      unfold Strip.band at hx
      obtain ⟨hx1, hx2⟩ := hx
      constructor <;> linarith only [hxi, hspan, hx1, hx2]
    have hvol : (∑ i, ENNReal.ofReal (L.slot (i, false)).ℓ) ≤
        ENNReal.ofReal (logp L.ret.p) := by
      have h1 : (∑ i, MeasureTheory.volume
            (L.slot (i, false)).band) =
          MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset I),
            (L.slot (i, false)).band) :=
        (measure_biUnion_finset hdisj hmeas).symm
      have h2 : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset I),
            (L.slot (i, false)).band) ≤
          MeasureTheory.volume (Set.Ioc a (a + logp L.ret.p)) :=
        measure_mono hunion
      have h3 : ∀ i : I, MeasureTheory.volume
            (L.slot (i, false)).band =
          ENNReal.ofReal (L.slot (i, false)).ℓ := by
        intro i
        unfold Strip.band
        rw [Real.volume_Ioc]
        congr 1
        ring
      have h4 : MeasureTheory.volume (Set.Ioc a (a + logp L.ret.p)) =
          ENNReal.ofReal (logp L.ret.p) := by
        rw [Real.volume_Ioc]
        congr 1
        ring
      rw [← h4]
      refine le_trans ?_ h2
      rw [← h1]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => (h3 i).symm)
    have hsum_nonneg : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).ℓ :=
      Finset.sum_nonneg fun i _ => (L.slot (i, false)).pos.le
    have hofReal : ENNReal.ofReal (∑ i, (L.slot (i, false)).ℓ) ≤
        ENNReal.ofReal (logp L.ret.p) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (L.slot (i, false)).pos.le)]
      exact hvol
    exact (ENNReal.ofReal_le_ofReal_iff (logp_pos L.ret.p).le).mp
      hofReal

lemma sum_ell_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, (L.slot j).ℓ) = 2 * ∑ i, (L.slot (i, false)).ℓ := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, (L.slot (i, b)).ℓ) =
        2 * (L.slot (i, false)).ℓ := by
    intro i
    rw [Fintype.sum_bool, (hL.pairs i).ℓ]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma diag_div_ell (q : Strip) (d : Recipe) :
    q.diag d / q.ℓ = (q.b * q.m) ^ 2 * q.taxLog d := by
  have heq : q.diag d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by
    unfold Strip.diag
    ring
  rw [heq]
  exact mul_div_cancel_left₀ _ q.pos.ne'

end ClosureHwEllBandwidthDiagAux

open ClosureHwEllBandwidthDiagAux in
theorem Conjectures.Bsd.ClosureHwEllBandwidthDiag :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∑ i, (L.slot (i, false)).ℓ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (∑ j, (L.slot j).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (∀ δ : ℝ, 0 < δ → (((Finset.univ.filter (fun i => δ ≤ (L.slot (i, false)).ℓ)).card : ℝ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) ∧ (((Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) ∧ (∑ j ∈ (Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ)), Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ))) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ (∑ j, (L.slot j).ℓ) * (∑ j, (L.slot j).diag L.d / (L.slot j).ℓ) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 * (L.slot j).taxLog L.d) ∧ (∑ j, (L.slot j).diag L.d / (L.slot j).ℓ) = ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 * (L.slot j).taxLog L.d) := by
  intro I E _ _ S L hL
  have hlogp := logp_pos L.ret.p
  have hfalse := sum_false_ell_le L hL
  have hall : (∑ j, (L.slot j).ℓ) ≤ 2 * logp L.ret.p := by
    rw [sum_ell_eq L hL]
    linarith only [hfalse]
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have hcost_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) :=
    (Finset.sum_nonneg fun j _ => diag_nonneg _ _).trans hdiag_sum
  refine ⟨hfalse, hall, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have hcount_false :
        ((Finset.univ.filter
          (fun i => δ ≤ (L.slot (i, false)).ℓ)).card : ℝ) ≤
          logp L.ret.p / δ := by
      rw [le_div_iff₀ hδ]
      calc ((Finset.univ.filter
              (fun i => δ ≤ (L.slot (i, false)).ℓ)).card : ℝ) * δ
          = ∑ _i ∈ Finset.univ.filter
              (fun i => δ ≤ (L.slot (i, false)).ℓ), δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.filter
              (fun i => δ ≤ (L.slot (i, false)).ℓ),
              (L.slot (i, false)).ℓ :=
            Finset.sum_le_sum fun i hi =>
              (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i, (L.slot (i, false)).ℓ :=
            Finset.sum_le_univ_sum_of_nonneg
              fun i => (L.slot (i, false)).pos.le
        _ ≤ logp L.ret.p := hfalse
    have hcount_all :
        ((Finset.univ.filter
          (fun j => δ ≤ (L.slot j).ℓ)).card : ℝ) ≤
          2 * logp L.ret.p / δ := by
      rw [le_div_iff₀ hδ]
      calc ((Finset.univ.filter
              (fun j => δ ≤ (L.slot j).ℓ)).card : ℝ) * δ
          = ∑ _j ∈ Finset.univ.filter
              (fun j => δ ≤ (L.slot j).ℓ), δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter
              (fun j => δ ≤ (L.slot j).ℓ), (L.slot j).ℓ :=
            Finset.sum_le_sum fun j hj =>
              (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j, (L.slot j).ℓ :=
            Finset.sum_le_univ_sum_of_nonneg
              fun j => (L.slot j).pos.le
        _ ≤ 2 * logp L.ret.p := hall
    refine ⟨hcount_false, hcount_all, ?_⟩
    have hcauchy :
        (∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
            Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
          ((Finset.univ.filter
            (fun j => δ ≤ (L.slot j).ℓ)).card : ℝ) *
            ∑ j, (L.slot j).diag L.d := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ))
        (fun _ => (1 : ℝ))
        (fun j => Real.sqrt ((L.slot j).diag L.d))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one] at h
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc ∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
              Real.sqrt ((L.slot j).diag L.d) ^ 2
          = ∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
              (L.slot j).diag L.d :=
            Finset.sum_congr rfl fun j _ =>
              Real.sq_sqrt (diag_nonneg _ _)
        _ ≤ ∑ j, (L.slot j).diag L.d :=
            Finset.sum_le_univ_sum_of_nonneg
              fun j => diag_nonneg _ _
    refine hcauchy.trans ?_
    calc ((Finset.univ.filter
            (fun j => δ ≤ (L.slot j).ℓ)).card : ℝ) *
          ∑ j, (L.slot j).diag L.d
        ≤ (2 * logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) :=
          mul_le_mul hcount_all hdiag_sum
            (Finset.sum_nonneg fun j _ => diag_nonneg _ _)
            (div_nonneg (by linarith only [hlogp]) hδ.le)
      _ = (2 * logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) := rfl
  · -- ell-weighted Cauchy-Schwarz
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (I × Bool))
      (fun j => Real.sqrt (L.slot j).ℓ)
      (fun j => Real.sqrt ((L.slot j).diag L.d) /
        Real.sqrt (L.slot j).ℓ)
    have hterm : ∀ j : I × Bool,
        Real.sqrt (L.slot j).ℓ *
          (Real.sqrt ((L.slot j).diag L.d) /
            Real.sqrt (L.slot j).ℓ) =
          Real.sqrt ((L.slot j).diag L.d) := by
      intro j
      exact mul_div_cancel₀ _
        (Real.sqrt_ne_zero'.mpr (L.slot j).pos)
    rw [Finset.sum_congr rfl fun j _ => hterm j] at h
    refine h.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (L.slot j).pos.le
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt (diag_nonneg _ _),
        Real.sq_sqrt (L.slot j).pos.le]
  · have hweighted :
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
          (∑ j, (L.slot j).ℓ) *
            ∑ j, (L.slot j).diag L.d / (L.slot j).ℓ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (I × Bool))
        (fun j => Real.sqrt (L.slot j).ℓ)
        (fun j => Real.sqrt ((L.slot j).diag L.d) /
          Real.sqrt (L.slot j).ℓ)
      have hterm : ∀ j : I × Bool,
          Real.sqrt (L.slot j).ℓ *
            (Real.sqrt ((L.slot j).diag L.d) /
              Real.sqrt (L.slot j).ℓ) =
            Real.sqrt ((L.slot j).diag L.d) := by
        intro j
        exact mul_div_cancel₀ _
          (Real.sqrt_ne_zero'.mpr (L.slot j).pos)
      rw [Finset.sum_congr rfl fun j _ => hterm j] at h
      refine h.trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun j _ =>
          Real.sq_sqrt (L.slot j).pos.le
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_pow, Real.sq_sqrt (diag_nonneg _ _),
          Real.sq_sqrt (L.slot j).pos.le]
    have hsum_eq : (∑ j, (L.slot j).diag L.d / (L.slot j).ℓ) =
        ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).taxLog L.d :=
      Finset.sum_congr rfl fun j _ => diag_div_ell _ _
    have hQ_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).diag L.d / (L.slot j).ℓ :=
      Finset.sum_nonneg fun j _ =>
        div_nonneg (diag_nonneg _ _) (L.slot j).pos.le
    calc (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2
        ≤ (∑ j, (L.slot j).ℓ) *
            ∑ j, (L.slot j).diag L.d / (L.slot j).ℓ := hweighted
      _ ≤ (2 * logp L.ret.p) *
            ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 *
              (L.slot j).taxLog L.d := by
          rw [← hsum_eq]
          exact mul_le_mul_of_nonneg_right hall hQ_nonneg
  · exact Finset.sum_congr rfl fun j _ => diag_div_ell _ _
