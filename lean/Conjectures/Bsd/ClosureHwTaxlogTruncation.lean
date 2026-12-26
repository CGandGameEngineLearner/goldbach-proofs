import Mathlib
import Conjectures.Bsd.ClosureHwEllBandwidthDiag
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Truncated taxLog absorption for small ell slots.  The tax
factor splits exactly as `log (2 / ell) + log (N / eta)` and is
at least `log 200`.  On `ell <= delta <= 1 / 10` the product
`ell * taxLog` is at most its value at the truncation point
`delta`, so a small slot has
`diag <= (b m)^2 delta (log (2 / delta) + log (N / eta))` and
`sqrt diag <= (b m) sqrt (delta (log (2 / delta) + log (N / eta)))`.
Splitting the diag sum at `delta`, the large part is absorbed
by the ell bandwidth bound `(2 logp / delta) (cost / N)` and
the small part carries the vanishing factor
`delta (log (2 / delta) + log (N / eta))` times
`(sum of b m over small slots)^2`.  The price is that `b m`
sum, which is not absorbed here; uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwTaxlogTruncationAux

lemma strip_b_nonneg (q : Strip) : 0 ≤ q.b :=
  le_trans zero_le_one q.bank_one

lemma taxLog_split (q : Strip) (d : Recipe) :
    q.taxLog d = Real.log (2 / q.ℓ) +
      Real.log ((d.N : ℝ) / d.η) := by
  unfold Strip.taxLog
  have h1 : (2 : ℝ) / q.ℓ ≠ 0 :=
    div_ne_zero (by norm_num) q.pos.ne'
  have h2 : (d.N : ℝ) / d.η ≠ 0 :=
    div_ne_zero (by exact_mod_cast (lt_of_lt_of_le zero_lt_one d.pos).ne') d.jitter.ne'
  have heq : 2 * (d.N : ℝ) / (d.η * q.ℓ) =
      (2 / q.ℓ) * ((d.N : ℝ) / d.η) := by
    field_simp
  rw [heq, Real.log_mul h1 h2]

lemma taxLog_ge_log200 (q : Strip) (d : Recipe) :
    Real.log 200 ≤ q.taxLog d := by
  rw [taxLog_split q d]
  have h1 : Real.log 20 ≤ Real.log (2 / q.ℓ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ q.pos]
    linarith only [q.short]
  have h2 : Real.log 10 ≤ Real.log ((d.N : ℝ) / d.η) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ d.jitter]
    have hN : (1 : ℝ) ≤ d.N := d.casts
    nlinarith only [d.small, hN, d.jitter]
  have h3 : Real.log 200 = Real.log 20 + Real.log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith only [h1, h2, h3]

lemma ell_taxLog_trunc (q : Strip) (d : Recipe) {δ : ℝ}
    (hℓδ : q.ℓ ≤ δ) (hδ : δ ≤ 1 / 10) :
    q.ℓ * q.taxLog d ≤
      δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η)) := by
  have hδpos : 0 < δ := lt_of_lt_of_le q.pos hℓδ
  set A : ℝ := 2 * (d.N : ℝ) / d.η with hAdef
  have hA : (20 : ℝ) ≤ A := by
    rw [hAdef, le_div_iff₀ d.jitter]
    have hN : (1 : ℝ) ≤ d.N := d.casts
    nlinarith only [d.small, hN, d.jitter]
  have htax : q.taxLog d = Real.log (A / q.ℓ) := by
    unfold Strip.taxLog
    congr 1
    rw [hAdef]
    field_simp
  have hsplit : Real.log (A / q.ℓ) =
      Real.log (A / δ) + Real.log (δ / q.ℓ) := by
    have heq : A / q.ℓ = (A / δ) * (δ / q.ℓ) := by
      field_simp
    rw [heq, Real.log_mul
      (div_ne_zero (by linarith only [hA]) hδpos.ne')
      (div_ne_zero hδpos.ne' q.pos.ne')]
  have hlog_le : Real.log (δ / q.ℓ) ≤ δ / q.ℓ - 1 := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos hδpos q.pos)
    linarith only [h]
  have hlogAδ : (1 : ℝ) ≤ Real.log (A / δ) := by
    have h200 : (200 : ℝ) ≤ A / δ := by
      rw [le_div_iff₀ hδpos]
      nlinarith only [hA, hδ, hδpos]
    have h1 : Real.log 200 ≤ Real.log (A / δ) :=
      Real.log_le_log (by norm_num) h200
    have h2 : (1 : ℝ) ≤ Real.log 200 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      linarith only [h]
    linarith only [h1, h2]
  have hmain : q.ℓ * Real.log (A / q.ℓ) ≤
      δ * Real.log (A / δ) := by
    rw [hsplit]
    have hterm : q.ℓ * Real.log (δ / q.ℓ) ≤ δ - q.ℓ := by
      have h := mul_le_mul_of_nonneg_left hlog_le q.pos.le
      have heq : q.ℓ * (δ / q.ℓ - 1) = δ - q.ℓ := by
        field_simp [q.pos.ne']
      linarith only [h, heq]
    have hgap : (δ - q.ℓ) * 1 ≤
        (δ - q.ℓ) * Real.log (A / δ) :=
      mul_le_mul_of_nonneg_left hlogAδ (by linarith only [hℓδ])
    nlinarith only [hterm, hgap]
  have hδsplit : Real.log (A / δ) =
      Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η) := by
    have heq : A / δ = (2 / δ) * ((d.N : ℝ) / d.η) := by
      rw [hAdef]
      field_simp
    rw [heq, Real.log_mul
      (div_ne_zero (by norm_num) hδpos.ne')
      (div_ne_zero (by exact_mod_cast (lt_of_lt_of_le zero_lt_one d.pos).ne') d.jitter.ne')]
  rw [htax]
  rwa [hδsplit] at hmain

lemma diag_trunc (q : Strip) (d : Recipe) {δ : ℝ}
    (hℓδ : q.ℓ ≤ δ) (hδ : δ ≤ 1 / 10) :
    q.diag d ≤ (q.b * q.m) ^ 2 *
      (δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η))) ∧
    Real.sqrt (q.diag d) ≤ (q.b * q.m) *
      Real.sqrt (δ * (Real.log (2 / δ) +
        Real.log ((d.N : ℝ) / d.η))) := by
  have hδpos : 0 < δ := lt_of_lt_of_le q.pos hℓδ
  have htrunc := ell_taxLog_trunc q d hℓδ hδ
  have hdiag_eq : q.diag d =
      (q.b * q.m) ^ 2 * (q.ℓ * q.taxLog d) := by
    unfold Strip.diag
    ring
  have hdiag_le : q.diag d ≤ (q.b * q.m) ^ 2 *
      (δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η))) := by
    rw [hdiag_eq]
    exact mul_le_mul_of_nonneg_left htrunc (sq_nonneg _)
  refine ⟨hdiag_le, ?_⟩
  have hbm : (0 : ℝ) ≤ q.b * q.m :=
    mul_nonneg (strip_b_nonneg q) q.weight.le
  have hsqrt_eq : Real.sqrt ((q.b * q.m) ^ 2 *
        (δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η)))) =
      (q.b * q.m) * Real.sqrt (δ * (Real.log (2 / δ) +
        Real.log ((d.N : ℝ) / d.η))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbm]
  exact hsqrt_eq ▸ Real.sqrt_le_sqrt hdiag_le

end ClosureHwTaxlogTruncationAux

open ClosureHwTaxlogTruncationAux in
theorem Conjectures.Bsd.ClosureHwTaxlogTruncation :
    (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), q.taxLog d = Real.log (2 / q.ℓ) + Real.log ((d.N : ℝ) / d.η) ∧ Real.log 200 ≤ q.taxLog d ∧ ∀ δ : ℝ, q.ℓ ≤ δ → δ ≤ 1 / 10 → q.ℓ * q.taxLog d ≤ δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η)) ∧ q.diag d ≤ (q.b * q.m) ^ 2 * (δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η))) ∧ Real.sqrt (q.diag d) ≤ (q.b * q.m) * Real.sqrt (δ * (Real.log (2 / δ) + Real.log ((d.N : ℝ) / d.η)))) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).diag L.d) ≤ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) + (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2)) := by
  refine ⟨fun q d => ⟨taxLog_split q d, taxLog_ge_log200 q d,
    fun δ hℓδ hδ => ⟨ell_taxLog_trunc q d hℓδ hδ,
      (diag_trunc q d hℓδ hδ).1, (diag_trunc q d hℓδ hδ).2⟩⟩,
    ?_⟩
  intro I E _ _ S L hL δ hδpos hδ
  set T : ℝ := δ * (Real.log (2 / δ) +
    Real.log ((L.d.N : ℝ) / L.d.η)) with hTdef
  have hT_nonneg : 0 ≤ T := by
    rw [hTdef]
    apply mul_nonneg hδpos.le
    have h1 : (0 : ℝ) ≤ Real.log (2 / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδpos]
      linarith only [hδ]
    have h2 : (0 : ℝ) ≤ Real.log ((L.d.N : ℝ) / L.d.η) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ L.d.jitter]
      have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
      nlinarith only [L.d.small, hN, L.d.jitter]
    linarith only [h1, h2]
  set SMALL : Finset (I × Bool) :=
    Finset.univ.filter (fun j => (L.slot j).ℓ < δ) with hSMALL
  have hsmall_diag : (∑ j ∈ SMALL, (L.slot j).diag L.d) ≤
      T * ∑ j ∈ SMALL, ((L.slot j).b * (L.slot j).m) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjℓ : (L.slot j).ℓ < δ := by
      have := Finset.mem_filter.mp hj
      exact this.2
    have h := (diag_trunc (L.slot j) L.d hjℓ.le hδ).1
    have heq : T * ((L.slot j).b * (L.slot j).m) ^ 2 =
        ((L.slot j).b * (L.slot j).m) ^ 2 * T := by ring
    rw [heq]
    exact h
  have hsmall_sqrt : (∑ j ∈ SMALL,
        Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      T * (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 := by
    have hterm : ∀ j ∈ SMALL,
        Real.sqrt ((L.slot j).diag L.d) ≤
          ((L.slot j).b * (L.slot j).m) * Real.sqrt T := by
      intro j hj
      have hjℓ : (L.slot j).ℓ < δ :=
        (Finset.mem_filter.mp hj).2
      exact (diag_trunc (L.slot j) L.d hjℓ.le hδ).2
    have hsum_le : (∑ j ∈ SMALL,
          Real.sqrt ((L.slot j).diag L.d)) ≤
        (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) *
          Real.sqrt T := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hsum_nonneg : (0 : ℝ) ≤ ∑ j ∈ SMALL,
        Real.sqrt ((L.slot j).diag L.d) :=
      Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
    have hbm_nonneg : (0 : ℝ) ≤
        ∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (strip_b_nonneg _) (L.slot j).weight.le
    have hsq := pow_le_pow_left₀ hsum_nonneg hsum_le 2
    have heq : ((∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) *
          Real.sqrt T) ^ 2 =
        T * (∑ j ∈ SMALL, (L.slot j).b * (L.slot j).m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT_nonneg]
      ring
    linarith only [hsq, heq]
  refine ⟨hsmall_diag, hsmall_sqrt, ?_⟩
  have hell := Conjectures.Bsd.ClosureHwEllBandwidthDiag L hL
  have hlarge : (∑ j ∈ Finset.univ.filter
        (fun j => δ ≤ (L.slot j).ℓ),
        Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      (2 * logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) :=
    (hell.2.2.1 δ hδpos).2.2
  have hsplit : (∑ j, Real.sqrt ((L.slot j).diag L.d)) =
      (∑ j ∈ SMALL, Real.sqrt ((L.slot j).diag L.d)) +
      ∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
        Real.sqrt ((L.slot j).diag L.d) := by
    rw [hSMALL]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => (L.slot j).ℓ < δ)
      (fun j => Real.sqrt ((L.slot j).diag L.d))]
    congr 1
    apply Finset.sum_congr _ fun j _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt]
  have ha_nonneg : (0 : ℝ) ≤ ∑ j ∈ SMALL,
      Real.sqrt ((L.slot j).diag L.d) :=
    Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hb_nonneg : (0 : ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
        Real.sqrt ((L.slot j).diag L.d) :=
    Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  rw [hsplit]
  nlinarith only [hsmall_sqrt, hlarge, ha_nonneg, hb_nonneg,
    sq_nonneg ((∑ j ∈ SMALL,
      Real.sqrt ((L.slot j).diag L.d)) -
      ∑ j ∈ Finset.univ.filter (fun j => δ ≤ (L.slot j).ℓ),
        Real.sqrt ((L.slot j).diag L.d))]
