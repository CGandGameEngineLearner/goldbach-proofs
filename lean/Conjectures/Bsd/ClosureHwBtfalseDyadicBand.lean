import Mathlib
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwSqrtpQuarterInterface
import Conjectures.Bsd.ClosureHwUltraSpacingCount

/- Dyadic band absorption attempt for the false-slot
ultra-small sum.  Splitting the false slots with
ell < t into the band t / 2 <= ell < t and the
smaller scale ell < t / 2, the band part is priced
by the ell b m sum, hence by 6 sqrt (2 cover) / t,
its count and reciprocal sum are priced by logp / t,
and the false Cauchy bound prices the whole false
sum by 3 sqrt (2 cover) times the b m / ell sum.
Only the smaller scale B_{t/2}^false remains
unabsorbed and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBtfalseDyadicBandAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwBtfalseDyadicBandAux

open ClosureHwBtfalseDyadicBandAux in
theorem Conjectures.Bsd.ClosureHwBtfalseDyadicBand :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) = (∑ i ∈ (Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i ∈ (Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (2 / t) * (∑ i ∈ (Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i ∈ (Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (6 / t) * Real.sqrt (2 * L.cover) ∧ ((Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t ∧ (∑ i ∈ (Finset.univ.filter (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧ (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t ^ 2 ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 ≤ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 ≤ (3 * Real.sqrt (2 * L.cover)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ t * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((6 / t) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ∧ ((Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)).card : ℝ) ^ 2 ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p) := by
  intro I E _ _ S L hL t ht
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  have he_pos : (0 : ℝ) < e := by
    rw [hedef]
    exact Real.exp_pos _
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  set UF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hUF
  set MID : Finset I := Finset.univ.filter
    (fun i => t / 2 ≤ (L.slot (i, false)).ℓ ∧
      (L.slot (i, false)).ℓ < t) with hMID
  set SMALL : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t / 2) with hSMALL
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit L hL t ht
  rw [← hUF, ← hULTRA, ← hedef] at hpair
  obtain ⟨-, -, -, -, -, hBt_eq, hEllBm_eq, hBmEll_eq, -, -,
    -, -, hell_eq, -⟩ := hpair
  have hsp := Conjectures.Bsd.ClosureHwUltraSpacingCount L hL t ht
  rw [← hUF, ← hULTRA] at hsp
  have hcountf := hsp.2.2.2.1
  have hultraell := hsp.2.2.2.2.1
  have hbt2 := hsp.2.2.2.2.2.2.2.2
  have hellf : (∑ i ∈ UF, (L.slot (i, false)).ℓ) ≤ logp L.ret.p := by
    linarith only [hell_eq, hultraell]
  have hsum_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤ 3 * Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwSqrtpQuarterInterface.1 L).2.2.1
  have hellbmf_le : (∑ i ∈ UF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
      3 * Real.sqrt (2 * L.cover) := by
    have hsub : (∑ j ∈ ULTRA, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le
    rw [hEllBm_eq] at hsub
    have hnonneg : (0 : ℝ) ≤ ∑ i ∈ UF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (L.slot (i, false)).pos.le
          (strip_b_pos _).le) (L.slot (i, false)).weight.le
    nlinarith only [hsub, hsum_le, hnonneg, he_pos]
  have hsplit : (∑ i ∈ UF, (L.slot (i, false)).b *
        (L.slot (i, false)).m) =
      (∑ i ∈ MID, (L.slot (i, false)).b *
        (L.slot (i, false)).m) +
      ∑ i ∈ SMALL, (L.slot (i, false)).b *
        (L.slot (i, false)).m := by
    have hmid_eq : MID = UF.filter
        (fun i => t / 2 ≤ (L.slot (i, false)).ℓ) := by
      ext i
      simp only [hMID, hUF, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h
        exact ⟨h.2, h.1⟩
      · intro h
        exact ⟨h.2, h.1⟩
    have hsmall_eq : SMALL = UF.filter
        (fun i => ¬ t / 2 ≤ (L.slot (i, false)).ℓ) := by
      ext i
      simp only [hSMALL, hUF, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h
        constructor
        · linarith only [h, ht]
        · push Not
          exact h
      · intro h
        have h2 : (L.slot (i, false)).ℓ < t / 2 := by
          by_contra hcon
          push Not at hcon
          exact h.2 hcon
        exact h2
    rw [hmid_eq, hsmall_eq,
      ← Finset.sum_filter_add_sum_filter_not UF
        (fun i => t / 2 ≤ (L.slot (i, false)).ℓ)
        (fun i => (L.slot (i, false)).b * (L.slot (i, false)).m)]
  have hmid_sub : MID ⊆ UF := by
    intro i hi
    simp only [hMID, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    simp only [hUF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi.2
  have hband_term : ∀ i ∈ MID, (L.slot (i, false)).b *
        (L.slot (i, false)).m ≤
      (2 / t) * ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
        (L.slot (i, false)).m) := by
    intro i hi
    simp only [hMID, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    have hbm_nonneg : (0 : ℝ) ≤ (L.slot (i, false)).b *
        (L.slot (i, false)).m :=
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
    have hfactor : (1 : ℝ) ≤ (2 / t) * (L.slot (i, false)).ℓ := by
      have heq : (2 / t) * (L.slot (i, false)).ℓ =
          (2 * (L.slot (i, false)).ℓ) / t := by ring
      rw [heq, le_div_iff₀ ht]
      nlinarith only [hi.1, ht]
    have h := mul_le_mul_of_nonneg_right hfactor hbm_nonneg
    have heq : (2 / t) * (L.slot (i, false)).ℓ *
          ((L.slot (i, false)).b * (L.slot (i, false)).m) =
        (2 / t) * ((L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m) := by
      ring
    rw [one_mul, heq] at h
    exact h
  have hband_le : (∑ i ∈ MID, (L.slot (i, false)).b *
        (L.slot (i, false)).m) ≤
      (2 / t) * ∑ i ∈ MID, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hband_term
  have hmid_ellbm_le : (∑ i ∈ MID, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
      3 * Real.sqrt (2 * L.cover) := by
    have hsub : (∑ i ∈ MID, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
        ∑ i ∈ UF, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m :=
      Finset.sum_le_sum_of_subset_of_nonneg hmid_sub
        fun i _ _ => mul_nonneg (mul_nonneg
          (L.slot (i, false)).pos.le (strip_b_pos _).le)
          (L.slot (i, false)).weight.le
    linarith only [hsub, hellbmf_le]
  have hband_cover : (∑ i ∈ MID, (L.slot (i, false)).b *
        (L.slot (i, false)).m) ≤
      (6 / t) * Real.sqrt (2 * L.cover) := by
    have h2t : (0 : ℝ) ≤ 2 / t := by positivity
    have h := mul_le_mul_of_nonneg_left hmid_ellbm_le h2t
    have heq : (2 / t) * (3 * Real.sqrt (2 * L.cover)) =
        (6 / t) * Real.sqrt (2 * L.cover) := by
      ring
    linarith only [hband_le, h, heq]
  have hmid_ell_le : (∑ i ∈ MID, (L.slot (i, false)).ℓ) ≤
      logp L.ret.p := by
    have hsub : (∑ i ∈ MID, (L.slot (i, false)).ℓ) ≤
        ∑ i ∈ UF, (L.slot (i, false)).ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg hmid_sub
        fun i _ _ => (L.slot (i, false)).pos.le
    linarith only [hsub, hellf]
  have hcard_mid : (MID.card : ℝ) ≤ 2 * logp L.ret.p / t := by
    have hterm : ∀ i ∈ MID, t / 2 ≤ (L.slot (i, false)).ℓ := by
      intro i hi
      simp only [hMID, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      exact hi.1
    have hsum : (MID.card : ℝ) * (t / 2) ≤
        ∑ i ∈ MID, (L.slot (i, false)).ℓ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    rw [le_div_iff₀ ht]
    nlinarith only [hsum, hmid_ell_le, ht]
  have hinv_mid : (∑ i ∈ MID, 1 / (L.slot (i, false)).ℓ) ≤
      4 * logp L.ret.p / t ^ 2 := by
    have hterm : ∀ i ∈ MID, 1 / (L.slot (i, false)).ℓ ≤ 2 / t := by
      intro i hi
      simp only [hMID, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      rw [div_le_div_iff₀ (L.slot (i, false)).pos ht]
      nlinarith only [hi.1]
    have hsum : (∑ i ∈ MID, 1 / (L.slot (i, false)).ℓ) ≤
        (MID.card : ℝ) * (2 / t) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    have h2t : (0 : ℝ) ≤ 2 / t := by positivity
    have h := mul_le_mul_of_nonneg_right hcard_mid h2t
    have heq : (2 * logp L.ret.p / t) * (2 / t) =
        4 * logp L.ret.p / t ^ 2 := by
      field_simp
      ring
    linarith only [hsum, h, heq]
  have hcauchy_f : (∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m) ^ 2 ≤
      (∑ i ∈ UF, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m) *
        ∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m / (L.slot (i, false)).ℓ := by
    rw [hBt_eq, hEllBm_eq, hBmEll_eq] at hbt2
    have ha : (0 : ℝ) < (1 + e) ^ 2 := by positivity
    have hform : (1 + e) ^ 2 *
          ((∑ i ∈ UF, (L.slot (i, false)).b *
              (L.slot (i, false)).m) ^ 2) ≤
        (1 + e) ^ 2 *
          ((∑ i ∈ UF, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
            ∑ i ∈ UF, (L.slot (i, false)).b *
              (L.slot (i, false)).m / (L.slot (i, false)).ℓ) := by
      have heq1 : ((1 + e) * ∑ i ∈ UF, (L.slot (i, false)).b *
            (L.slot (i, false)).m) ^ 2 =
          (1 + e) ^ 2 * ((∑ i ∈ UF, (L.slot (i, false)).b *
            (L.slot (i, false)).m) ^ 2) := by ring
      have heq2 : ((1 + e) * ∑ i ∈ UF, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
            ((1 + e) * ∑ i ∈ UF, (L.slot (i, false)).b *
              (L.slot (i, false)).m / (L.slot (i, false)).ℓ) =
          (1 + e) ^ 2 *
            ((∑ i ∈ UF, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m) *
              ∑ i ∈ UF, (L.slot (i, false)).b *
                (L.slot (i, false)).m /
                (L.slot (i, false)).ℓ) := by ring
      rw [heq1, heq2] at hbt2
      exact hbt2
    exact le_of_mul_le_mul_left hform ha
  have hbmell_nonneg : (0 : ℝ) ≤ ∑ i ∈ UF,
      (L.slot (i, false)).b * (L.slot (i, false)).m /
        (L.slot (i, false)).ℓ :=
    Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (strip_b_pos _).le
        (L.slot (i, false)).weight.le) (L.slot (i, false)).pos.le
  have hcauchy_cover : (∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m) ^ 2 ≤
      (3 * Real.sqrt (2 * L.cover)) *
        ∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m / (L.slot (i, false)).ℓ := by
    have h := mul_le_mul_of_nonneg_right hellbmf_le hbmell_nonneg
    linarith only [hcauchy_f, h]
  have hellbm_le_tbf : (∑ i ∈ UF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
      t * ∑ i ∈ UF, (L.slot (i, false)).b *
        (L.slot (i, false)).m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [hUF, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    have hbm_nonneg : (0 : ℝ) ≤ (L.slot (i, false)).b *
        (L.slot (i, false)).m :=
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
    have h := mul_le_mul_of_nonneg_right hi.le hbm_nonneg
    have heq : (L.slot (i, false)).ℓ *
          ((L.slot (i, false)).b * (L.slot (i, false)).m) =
        (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m := by ring
    rw [heq] at h
    exact h
  have hbt_band : (∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m) ≤
      (1 + e) * ((6 / t) * Real.sqrt (2 * L.cover) +
        ∑ i ∈ SMALL, (L.slot (i, false)).b *
          (L.slot (i, false)).m) := by
    rw [hBt_eq, hsplit]
    have h1e : (0 : ℝ) ≤ 1 + e := by linarith only [he_pos]
    have h := mul_le_mul_of_nonneg_left
      (by linarith only [hband_cover] :
        (∑ i ∈ MID, (L.slot (i, false)).b *
            (L.slot (i, false)).m) +
          ∑ i ∈ SMALL, (L.slot (i, false)).b *
            (L.slot (i, false)).m ≤
        (6 / t) * Real.sqrt (2 * L.cover) +
          ∑ i ∈ SMALL, (L.slot (i, false)).b *
            (L.slot (i, false)).m) h1e
    exact h
  exact ⟨hsplit, hband_le, hband_cover, hcard_mid, hinv_mid,
    hcauchy_f, hcauchy_cover, hellbm_le_tbf, hbt_band, hcountf,
    hellf⟩
