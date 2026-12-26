import Mathlib
import Conjectures.Bsd.ClosureHwTerminateLayersMinell
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Scaling every ell by r in (0, 1] keeps a
Legal layout Legal: the Pair ell equality, band
separation by shrinking, and span all persist.
Moment (1 / 2) scales by r, moment (-1 / 2) is
sandwiched between r / 2 and 2 r times, cover
between r ^ 2 / 2 and 2 r ^ 2 times, B_t becomes
the original B at t / r, and diag gains a
log (1 / r) term.  Hence Legal layouts exist
with every false ell below any given delta, so
no uniform smallest-ell lower bound can come
from separate or band; uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEllScaleLegalAux

def scaleStrip (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (q : Strip) :
    Strip where
  x := q.x
  ℓ := r * q.ℓ
  m := q.m
  C := q.C
  b := q.b
  σ := q.σ
  pos := mul_pos hr q.pos
  short := le_trans (mul_le_of_le_one_left q.pos.le hr1) q.short
  weight := q.weight
  clip := q.clip
  bank := q.bank
  sign := q.sign

def scaleLayout {I E : Type} (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (L : Layout I E) : Layout I E where
  d := L.d
  ret := L.ret
  slot := fun j => scaleStrip r hr hr1 (L.slot j)
  step := L.step

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma legal_scale {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) : (scaleLayout r hr hr1 L).Legal S := by
  refine ⟨hL.prime, fun i => ?_, fun hrank => ?_,
    fun j j' y hy hy' => ?_, fun i j => ?_, hL.edges,
    hL.injective, hL.route⟩
  · have hp := hL.pairs i
    refine ⟨hp.x, ?_, hp.m, hp.C, hp.b, hp.σ⟩
    show r * (L.slot (i, true)).ℓ = r * (L.slot (i, false)).ℓ
    rw [hp.ℓ]
  · obtain ⟨hζ, hσ⟩ := hL.rank hrank
    exact ⟨hζ, fun j => hσ j⟩
  · apply hL.separate j j' y
    · have h1 : (L.slot j).x < y := hy.1
      have h2 : y ≤ (L.slot j).x + r * (L.slot j).ℓ := hy.2
      have h3 : r * (L.slot j).ℓ ≤ (L.slot j).ℓ :=
        mul_le_of_le_one_left (L.slot j).pos.le hr1
      exact ⟨h1, by linarith only [h2, h3]⟩
    · have h1 : (L.slot j').x < y := hy'.1
      have h2 : y ≤ (L.slot j').x + r * (L.slot j').ℓ := hy'.2
      have h3 : r * (L.slot j').ℓ ≤ (L.slot j').ℓ :=
        mul_le_of_le_one_left (L.slot j').pos.le hr1
      exact ⟨h1, by linarith only [h2, h3]⟩
  · have h := hL.span i j
    have h3 : r * (L.slot (i, false)).ℓ ≤ (L.slot (i, false)).ℓ :=
      mul_le_of_le_one_left (L.slot (i, false)).pos.le hr1
    show (L.slot (i, false)).x + r * (L.slot (i, false)).ℓ <
      (L.slot (j, false)).x + logp L.ret.p
    linarith only [h, h3]

lemma moment_half_scale {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (scaleLayout r hr hr1 L).moment (1 / 2) =
      r * L.moment (1 / 2) := by
  rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2
      (scaleLayout r hr hr1 L)).1,
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show r * (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
      Real.exp ((L.slot j).x / 2) =
    r * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
      Real.exp ((L.slot j).x / 2))
  ring

lemma moment_neg_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) * L.moment (-1 / 2) ≤
        (scaleLayout r hr hr1 L).moment (-1 / 2) ∧
      (scaleLayout r hr hr1 L).moment (-1 / 2) ≤
        (2 * r) * L.moment (-1 / 2) ∧
      (0 : ℝ) ≤ L.moment (-1 / 2) ∧
      (0 : ℝ) ≤ L.moment (1 / 2) := by
  set Ssum : ℝ := ∑ j, (L.slot j).ℓ * (L.slot j).b *
    (L.slot j).m * Real.exp (-(L.slot j).x / 2) with hSdef
  have hS_nonneg : (0 : ℝ) ≤ Ssum :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
  have hL_lo : (1 / 2) * Ssum ≤ L.moment (-1 / 2) := by
    unfold Layout.moment
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.1
      (L.slot j)).2.2.1
    have heq : (1 / 2) * ((L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (-(L.slot j).x / 2)) =
        1 / 2 * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2)) := by ring
    linarith only [h, heq]
  have hL_hi : L.moment (-1 / 2) ≤ Ssum := by
    unfold Layout.moment
    refine Finset.sum_le_sum fun j _ => ?_
    exact (Conjectures.Bsd.ClosureHwMomentEllBmCover.1
      (L.slot j)).2.2.2
  have hL'_lo : (r / 2) * Ssum ≤
      (scaleLayout r hr hr1 L).moment (-1 / 2) := by
    unfold Layout.moment
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : 1 / 2 * (r * (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤
        (scaleStrip r hr hr1 (L.slot j)).moment (-1 / 2) :=
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.1
        (scaleStrip r hr hr1 (L.slot j))).2.2.1
    show (r / 2) * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2)) ≤
      (scaleStrip r hr hr1 (L.slot j)).moment (-1 / 2)
    have heq : 1 / 2 * (r * (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m * Real.exp (-(L.slot j).x / 2)) =
        (r / 2) * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2)) := by ring
    linarith only [h, heq]
  have hL'_hi : (scaleLayout r hr hr1 L).moment (-1 / 2) ≤
      r * Ssum := by
    unfold Layout.moment
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : (scaleStrip r hr hr1 (L.slot j)).moment (-1 / 2) ≤
          r * (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(L.slot j).x / 2) :=
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.1
        (scaleStrip r hr hr1 (L.slot j))).2.2.2
    show (scaleStrip r hr hr1 (L.slot j)).moment (-1 / 2) ≤
      r * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2))
    have heq : r * (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2) =
        r * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2)) := by ring
    linarith only [h, heq]
  have hmom_half_nonneg : (0 : ℝ) ≤ L.moment (1 / 2) := by
    rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
  refine ⟨by nlinarith only [hL'_lo, hL_hi, hr, hS_nonneg],
    by nlinarith only [hL'_hi, hL_lo, hr, hS_nonneg],
    by linarith only [hL_lo, hS_nonneg], hmom_half_nonneg⟩

lemma cover_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (r ^ 2 / 2) * L.cover ≤ (scaleLayout r hr hr1 L).cover ∧
      (scaleLayout r hr hr1 L).cover ≤ (2 * r ^ 2) * L.cover ∧
      (0 : ℝ) ≤ L.cover := by
  obtain ⟨hlo, hhi, hneg, hhalf⟩ := moment_neg_bounds L r hr hr1
  have hhalf' := moment_half_scale L r hr hr1
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    unfold Layout.cover
    exact mul_nonneg hneg hhalf
  constructor
  · unfold Layout.cover
    rw [hhalf']
    have h1 := mul_le_mul_of_nonneg_right hlo
      (mul_nonneg hr.le hhalf)
    have heq : (r / 2) * L.moment (-1 / 2) *
          (r * L.moment (1 / 2)) =
        (r ^ 2 / 2) * (L.moment (-1 / 2) * L.moment (1 / 2)) := by
      ring
    linarith only [h1, heq]
  · constructor
    · unfold Layout.cover
      rw [hhalf']
      have h1 := mul_le_mul_of_nonneg_right hhi
        (mul_nonneg hr.le hhalf)
      have heq : (2 * r) * L.moment (-1 / 2) *
            (r * L.moment (1 / 2)) =
          (2 * r ^ 2) * (L.moment (-1 / 2) * L.moment (1 / 2)) := by
        ring
      linarith only [h1, heq]
    · exact hcover_nonneg

end ClosureHwEllScaleLegalAux

open ClosureHwEllScaleLegalAux in
theorem Conjectures.Bsd.ClosureHwEllScaleLegal :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ L'.moment (1 / 2) = r * L.moment (1 / 2) ∧ (r / 2) * L.moment (-1 / 2) ≤ L'.moment (-1 / 2) ∧ L'.moment (-1 / 2) ≤ (2 * r) * L.moment (-1 / 2) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (∀ t : ℝ, (∑ j ∈ (Finset.univ.filter (fun j => (L'.slot j).ℓ < t)), (L'.slot j).b * (L'.slot j).m) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t / r)), (L.slot j).b * (L.slot j).m)) ∧ (∀ j : I × Bool, (L'.slot j).diag L'.d = r * (L.slot j).diag L.d + r * (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 * Real.log (1 / r)) ∧ (∀ t δ : ℝ, 0 < t → 0 < δ → (∀ i : I, δ ≤ (L'.slot (i, false)).ℓ) → (∑ i ∈ (Finset.univ.filter (fun i => (L'.slot (i, false)).ℓ < t)), (L'.slot (i, false)).b * (L'.slot (i, false)).m) ≤ (12 / δ) * (2 * r * Real.sqrt L.cover)) ∧ ∀ δ : ℝ, 0 < δ → ∃ r' : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, 0 < r' ∧ r' ≤ 1 ∧ r' < 10 * δ ∧ L''.Legal S ∧ (∀ i : I, (L''.slot (i, false)).ℓ = r' * (L.slot (i, false)).ℓ ∧ (L''.slot (i, false)).ℓ < δ) ∧ (r' ^ 2 / 2) * L.cover ≤ L''.cover ∧ L''.cover ≤ (2 * r' ^ 2) * L.cover) := by
  intro I E _ _ S L hL r hr hr1
  have hlegal : (scaleLayout r hr hr1 L).Legal S :=
    legal_scale L hL r hr hr1
  obtain ⟨hcov_lo, hcov_hi, hcov_nonneg⟩ := cover_bounds L r hr hr1
  obtain ⟨hmom_lo, hmom_hi, -, -⟩ := moment_neg_bounds L r hr hr1
  refine ⟨scaleLayout r hr hr1 L, hlegal, rfl, rfl,
    fun j => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    moment_half_scale L r hr hr1, hmom_lo, hmom_hi, hcov_lo,
    hcov_hi, fun t => ?_, fun j => ?_,
    fun t δ ht hδ hge => ?_, fun δ hδ => ?_⟩
  · have hfilter : Finset.univ.filter
        (fun j => ((scaleLayout r hr hr1 L).slot j).ℓ < t) =
        Finset.univ.filter (fun j => (L.slot j).ℓ < t / r) := by
      refine Finset.filter_congr fun j _ => ?_
      show r * (L.slot j).ℓ < t ↔ (L.slot j).ℓ < t / r
      rw [lt_div_iff₀ hr]
      constructor <;> intro h
      · have heq : (L.slot j).ℓ * r = r * (L.slot j).ℓ := by ring
        linarith only [h, heq]
      · have heq : (L.slot j).ℓ * r = r * (L.slot j).ℓ := by ring
        linarith only [h, heq]
    rw [hfilter]
    rfl
  · show (scaleStrip r hr hr1 (L.slot j)).diag L.d = _
    unfold Strip.diag Strip.taxLog
    show r * (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
        Real.log (2 * (L.d.N : ℝ) / (L.d.η * (r * (L.slot j).ℓ))) =
      r * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
        Real.log (2 * (L.d.N : ℝ) / (L.d.η * (L.slot j).ℓ))) +
        r * (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
          Real.log (1 / r)
    have hN : (0 : ℝ) < (L.d.N : ℝ) := by
      have h := L.d.pos
      exact_mod_cast h
    have hbase_pos : (0 : ℝ) <
        2 * (L.d.N : ℝ) / (L.d.η * (L.slot j).ℓ) :=
      div_pos (by linarith only [hN])
        (mul_pos L.d.jitter (L.slot j).pos)
    have heq : 2 * (L.d.N : ℝ) / (L.d.η * (r * (L.slot j).ℓ)) =
        (2 * (L.d.N : ℝ) / (L.d.η * (L.slot j).ℓ)) * (1 / r) := by
      field_simp
    rw [heq, Real.log_mul hbase_pos.ne' (by positivity)]
    ring
  · have h := (Conjectures.Bsd.ClosureHwTerminateLayersMinell
      (scaleLayout r hr hr1 L) hlegal t ht).2 δ hδ hge
    obtain ⟨n, -, -, -, -, -, hbf, -⟩ := h
    have hsqrt_le : Real.sqrt
          (2 * (scaleLayout r hr hr1 L).cover) ≤
        2 * r * Real.sqrt L.cover := by
      have h1 : 2 * (scaleLayout r hr hr1 L).cover ≤
          (2 * r * Real.sqrt L.cover) ^ 2 := by
        have hsq : (2 * r * Real.sqrt L.cover) ^ 2 =
            4 * r ^ 2 * L.cover := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hcov_nonneg]
          ring
        nlinarith only [hcov_hi, hsq]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity :
        (0 : ℝ) ≤ 2 * r * Real.sqrt L.cover)] at h2
      exact h2
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : (0 : ℝ) ≤ 12 / δ)
    linarith only [hbf, hmul]
  · set r' : ℝ := min (1 / 2) (5 * δ) with hr'def
    have hr'pos : 0 < r' := lt_min (by norm_num) (by linarith only [hδ])
    have hr'1 : r' ≤ 1 :=
      le_trans (min_le_left _ _) (by norm_num)
    have hr'lt : r' < 10 * δ := by
      have h1 : r' ≤ 5 * δ := min_le_right _ _
      linarith only [h1, hδ]
    obtain ⟨hcov_lo', hcov_hi', -⟩ := cover_bounds L r' hr'pos hr'1
    refine ⟨r', scaleLayout r' hr'pos hr'1 L, hr'pos, hr'1, hr'lt,
      legal_scale L hL r' hr'pos hr'1, fun i => ⟨rfl, ?_⟩,
      hcov_lo', hcov_hi'⟩
    show r' * (L.slot (i, false)).ℓ < δ
    have h1 : r' * (L.slot (i, false)).ℓ ≤ r' * (1 / 10) :=
      mul_le_mul_of_nonneg_left (L.slot (i, false)).short hr'pos.le
    have h2 : r' ≤ 5 * δ := min_le_right _ _
    nlinarith only [h1, h2, hδ, hr'pos]
