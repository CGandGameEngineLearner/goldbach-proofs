import Mathlib
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwMomentPositionCover

/- Quarter-exponent moments with the span bound.
Cauchy with the position weights exp (x / 4) and
exp (-x / 4) against the half-exponent weights bounds
moment (1 / 4) squared by moment (1 / 2) times the
ell-weighted sum, and moment (-1 / 4) squared by twice
moment (-1 / 2) times the same sum; since that sum is
at most sqrt (2 cover), the quarter moments multiply
to at most 2 cover.  Span bounds false-slot position
differences by logp, so the quarter position weight
ratio is at most the fourth root of p and the half
ratio at most sqrt p.  The sqrt p reward coefficient
remains and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwMomentQuarterSpanAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma cauchy_price {ι : Type} (s : Finset ι)
    (a w p : ι → ℝ) (hw : ∀ j ∈ s, 0 < w j)
    (hp : ∀ j ∈ s, a j ^ 2 / w j ≤ p j) :
    (∑ j ∈ s, a j) ^ 2 ≤
      (∑ j ∈ s, w j) * (∑ j ∈ s, p j) := by
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (w j))
    (fun j => a j / Real.sqrt (w j))
  have hfg : (∑ j ∈ s, Real.sqrt (w j) *
        (a j / Real.sqrt (w j))) = ∑ j ∈ s, a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_div_cancel₀]
    exact Real.sqrt_ne_zero'.mpr (hw j hj)
  have hf : (∑ j ∈ s, Real.sqrt (w j) ^ 2) =
      ∑ j ∈ s, w j :=
    Finset.sum_congr rfl fun j hj =>
      Real.sq_sqrt (hw j hj).le
  have hg : (∑ j ∈ s, (a j / Real.sqrt (w j)) ^ 2) ≤
      ∑ j ∈ s, p j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have heq : (a j / Real.sqrt (w j)) ^ 2 =
        a j ^ 2 / w j := by
      rw [div_pow, Real.sq_sqrt (hw j hj).le]
    rw [heq]
    exact hp j hj
  rw [hfg, hf] at hcauchy
  have hw_nonneg : (0 : ℝ) ≤ ∑ j ∈ s, w j :=
    Finset.sum_nonneg fun j hj => (hw j hj).le
  exact le_trans hcauchy
    (mul_le_mul_of_nonneg_left hg hw_nonneg)

lemma exp_logp_eq (p : Nat.Primes) :
    Real.exp (logp p) = (p.val : ℝ) := by
  unfold logp
  exact Real.exp_log (by exact_mod_cast p.property.pos)

lemma exp_logp_half_le (p : Nat.Primes) :
    Real.exp (logp p / 2) ≤ Real.sqrt (p.val : ℝ) := by
  have hp_pos : (0 : ℝ) < p.val := by
    exact_mod_cast p.property.pos
  apply Real.le_sqrt_of_sq_le
  have hsq : (Real.exp (logp p / 2)) ^ 2 = (p.val : ℝ) := by
    rw [pow_two, ← Real.exp_add]
    have heq : logp p / 2 + logp p / 2 = logp p := by ring
    rw [heq]
    exact exp_logp_eq p
  linarith only [hsq]

lemma exp_logp_quarter_le (p : Nat.Primes) :
    Real.exp (logp p / 4) ≤
      Real.sqrt (Real.sqrt (p.val : ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  have hsq : (Real.exp (logp p / 4)) ^ 2 =
      Real.exp (logp p / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  exact exp_logp_half_le p

end ClosureHwMomentQuarterSpanAux

open ClosureHwMomentQuarterSpanAux in
theorem Conjectures.Bsd.ClosureHwMomentQuarterSpan :
    ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.moment (1 / 4) ^ 2 ≤ L.moment (1 / 2) * Real.sqrt (2 * L.cover) ∧ L.moment (-1 / 4) ^ 2 ≤ 2 * L.moment (-1 / 2) * Real.sqrt (2 * L.cover) ∧ L.moment (1 / 4) * L.moment (-1 / 4) ≤ 2 * L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 9 * (L.moment (1 / 4) * L.moment (-1 / 4)) ∧ L.moment 0 ^ 2 ≤ 2 * L.cover) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ i j : I, (L.slot (i, false)).x - (L.slot (j, false)).x < Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 4) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) ∧ Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp ((L.slot (i, false)).x / 4)) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * Real.exp ((L.slot (j, false)).x / 4) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (-(L.slot (i, false)).x / 4)) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * Real.exp (-(L.slot (j, false)).x / 4) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m))) := by
  constructor
  · intro I E _ _ L
    have hpos14 := (Conjectures.Bsd.ClosureHwMomentPositionCover.2
      L (1 / 4) (by norm_num) (by norm_num))
    have hneg14 := (Conjectures.Bsd.ClosureHwMomentPositionCover.2
      L (-1 / 4) (by norm_num) (by norm_num))
    have hmom_half : L.moment (1 / 2) =
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((L.slot j).x / 2) :=
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1
    have hellbm_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ≤ Real.sqrt (2 * L.cover) :=
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
    have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
      have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2
        L).2.2.1
      nlinarith only [h, sq_nonneg
        (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
    have hcover_eq : L.cover =
        L.moment (-1 / 2) * L.moment (1 / 2) := rfl
    have hterm_pos : ∀ (c : ℝ) (j : I × Bool), (0 : ℝ) <
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (c * (L.slot j).x) := fun c j =>
      mul_pos (mul_pos (mul_pos (L.slot j).pos
        (strip_b_pos _)) (L.slot j).weight) (Real.exp_pos _)
    have hmom14_nonneg : (0 : ℝ) ≤ L.moment (1 / 4) := by
      have h1 := hpos14.2.1
      have h2 : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp (1 / 4 * (L.slot j).x) :=
        Finset.sum_nonneg fun j _ => (hterm_pos _ j).le
      linarith only [h1, h2]
    have hmomneg14_nonneg : (0 : ℝ) ≤ L.moment (-1 / 4) := by
      have h1 := hneg14.2.1
      have h2 : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp (-1 / 4 * (L.slot j).x) :=
        Finset.sum_nonneg fun j _ => (hterm_pos _ j).le
      linarith only [h1, h2]
    have hmomhalf_nonneg : (0 : ℝ) ≤ L.moment (1 / 2) := by
      rw [hmom_half]
      exact Finset.sum_nonneg fun j _ => by
        have h := hterm_pos (1 / 2) j
        have heq : (1 / 2 : ℝ) * (L.slot j).x =
            (L.slot j).x / 2 := by ring
        rw [heq] at h
        exact h.le
    have hmomneghalf_nonneg : (0 : ℝ) ≤ L.moment (-1 / 2) := by
      have h := (Conjectures.Bsd.ClosureHwMomentPositionCover.2
        L (-1 / 2) (by norm_num) (by norm_num)).2.1
      have h2 : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp (-1 / 2 * (L.slot j).x) :=
        Finset.sum_nonneg fun j _ => (hterm_pos _ j).le
      linarith only [h, h2]
    have hsq14 : L.moment (1 / 4) ^ 2 ≤
        L.moment (1 / 2) * Real.sqrt (2 * L.cover) := by
      have hle : L.moment (1 / 4) ≤
          ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp ((L.slot j).x / 4) := by
        have h := hpos14.1
        have heq : ∀ j : I × Bool, (1 / 4 : ℝ) * (L.slot j).x =
            (L.slot j).x / 4 := fun j => by ring
        simp only [heq] at h
        exact h
      have hsum_nonneg : (0 : ℝ) ≤
          ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp ((L.slot j).x / 4) :=
        Finset.sum_nonneg fun j _ => by
          have h := hterm_pos (1 / 4) j
          have heq : (1 / 4 : ℝ) * (L.slot j).x =
              (L.slot j).x / 4 := by ring
          rw [heq] at h
          exact h.le
      have hcauchy : (∑ j, (L.slot j).ℓ * (L.slot j).b *
              (L.slot j).m * Real.exp ((L.slot j).x / 4)) ^ 2 ≤
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
              Real.exp ((L.slot j).x / 2)) *
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) := by
        refine cauchy_price Finset.univ
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp ((L.slot j).x / 4))
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp ((L.slot j).x / 2))
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
          (fun j _ => by
            have h := hterm_pos (1 / 2) j
            have heq : (1 / 2 : ℝ) * (L.slot j).x =
                (L.slot j).x / 2 := by ring
            rw [heq] at h
            exact h)
          (fun j _ => by
            have hpos : (0 : ℝ) < (L.slot j).ℓ * (L.slot j).b *
                (L.slot j).m * Real.exp ((L.slot j).x / 2) := by
              have h := hterm_pos (1 / 2) j
              have heq : (1 / 2 : ℝ) * (L.slot j).x =
                  (L.slot j).x / 2 := by ring
              rw [heq] at h
              exact h
            rw [div_le_iff₀ hpos]
            have hexp : Real.exp ((L.slot j).x / 4) *
                  Real.exp ((L.slot j).x / 4) =
                Real.exp ((L.slot j).x / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have heq : (L.slot j).ℓ * (L.slot j).b *
                  (L.slot j).m *
                ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                  Real.exp ((L.slot j).x / 2)) =
                ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                  Real.exp ((L.slot j).x / 4)) ^ 2 := by
              calc (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                      Real.exp ((L.slot j).x / 2))
                  = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m) ^ 2 *
                      Real.exp ((L.slot j).x / 2) := by ring
                _ = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m) ^ 2 *
                      (Real.exp ((L.slot j).x / 4) *
                        Real.exp ((L.slot j).x / 4)) := by
                    rw [hexp]
                _ = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m *
                      Real.exp ((L.slot j).x / 4)) ^ 2 := by ring
            linarith only [heq])
      have hsq_le := pow_le_pow_left₀ hmom14_nonneg hle 2
      have hmul := mul_le_mul_of_nonneg_left hellbm_le
        hmomhalf_nonneg
      rw [← hmom_half] at hcauchy
      nlinarith only [hsq_le, hcauchy, hmul]
    have hsqneg14 : L.moment (-1 / 4) ^ 2 ≤
        2 * L.moment (-1 / 2) * Real.sqrt (2 * L.cover) := by
      have hle : L.moment (-1 / 4) ≤
          ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(L.slot j).x / 4) := by
        have h := hneg14.1
        have heq : ∀ j : I × Bool, -1 / 4 * (L.slot j).x =
            -(L.slot j).x / 4 := fun j => by ring
        simp only [heq] at h
        exact h
      have hneg_half_sum : (∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤
          2 * L.moment (-1 / 2) := by
        have hterm : ∀ j : I × Bool,
            (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
              Real.exp (-(L.slot j).x / 2) ≤
            2 * (L.slot j).moment (-1 / 2) := by
          intro j
          have hb := (Conjectures.Bsd.ClosureHwMomentEllBmCover.1
            (L.slot j)).2.2.1
          nlinarith only [hb]
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        have heq : (∑ j, 2 * (L.slot j).moment (-1 / 2)) =
            2 * L.moment (-1 / 2) := by
          unfold Layout.moment
          rw [Finset.mul_sum]
        linarith only [hsum, heq]
      have hcauchy : (∑ j, (L.slot j).ℓ * (L.slot j).b *
              (L.slot j).m * Real.exp (-(L.slot j).x / 4)) ^ 2 ≤
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
              Real.exp (-(L.slot j).x / 2)) *
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) := by
        refine cauchy_price Finset.univ
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(L.slot j).x / 4))
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(L.slot j).x / 2))
          (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
          (fun j _ => by
            have h := hterm_pos (-1 / 2) j
            have heq : -1 / 2 * (L.slot j).x =
                -(L.slot j).x / 2 := by ring
            rw [heq] at h
            exact h)
          (fun j _ => by
            have hpos : (0 : ℝ) < (L.slot j).ℓ * (L.slot j).b *
                (L.slot j).m * Real.exp (-(L.slot j).x / 2) := by
              have h := hterm_pos (-1 / 2) j
              have heq : -1 / 2 * (L.slot j).x =
                  -(L.slot j).x / 2 := by ring
              rw [heq] at h
              exact h
            rw [div_le_iff₀ hpos]
            have hexp : Real.exp (-(L.slot j).x / 4) *
                  Real.exp (-(L.slot j).x / 4) =
                Real.exp (-(L.slot j).x / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have heq : (L.slot j).ℓ * (L.slot j).b *
                  (L.slot j).m *
                ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                  Real.exp (-(L.slot j).x / 2)) =
                ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                  Real.exp (-(L.slot j).x / 4)) ^ 2 := by
              calc (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                    ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
                      Real.exp (-(L.slot j).x / 2))
                  = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m) ^ 2 *
                      Real.exp (-(L.slot j).x / 2) := by ring
                _ = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m) ^ 2 *
                      (Real.exp (-(L.slot j).x / 4) *
                        Real.exp (-(L.slot j).x / 4)) := by
                    rw [hexp]
                _ = ((L.slot j).ℓ * (L.slot j).b *
                      (L.slot j).m *
                      Real.exp (-(L.slot j).x / 4)) ^ 2 := by ring
            linarith only [heq])
      have hsq_le := pow_le_pow_left₀ hmomneg14_nonneg hle 2
      have hellbm_nonneg : (0 : ℝ) ≤
          ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (L.slot j).pos.le
            (strip_b_pos _).le) (L.slot j).weight.le
      have hmul1 := mul_le_mul hneg_half_sum hellbm_le
        hellbm_nonneg (by linarith only [hmomneghalf_nonneg])
      nlinarith only [hsq_le, hcauchy, hmul1]
    have hprod : L.moment (1 / 4) * L.moment (-1 / 4) ≤
        2 * L.cover := by
      have hprod_nonneg : (0 : ℝ) ≤
          L.moment (1 / 4) * L.moment (-1 / 4) :=
        mul_nonneg hmom14_nonneg hmomneg14_nonneg
      have hsq : (L.moment (1 / 4) *
            L.moment (-1 / 4)) ^ 2 ≤ (2 * L.cover) ^ 2 := by
        have hsqrt_sq : Real.sqrt (2 * L.cover) ^ 2 =
            2 * L.cover :=
          Real.sq_sqrt (by linarith only [hcover_nonneg])
        have hmul := mul_le_mul hsq14 hsqneg14
          (sq_nonneg _) (by
            have h1 : (0 : ℝ) ≤ L.moment (1 / 2) *
                Real.sqrt (2 * L.cover) :=
              mul_nonneg hmomhalf_nonneg (Real.sqrt_nonneg _)
            linarith only [h1])
        nlinarith only [hmul, hsqrt_sq, hcover_eq,
          hmomhalf_nonneg, hmomneghalf_nonneg]
      have h := abs_le_of_sq_le_sq hsq
        (by linarith only [hcover_nonneg])
      rw [abs_of_nonneg hprod_nonneg] at h
      exact h
    have hmain : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ^ 2 ≤
        9 * (L.moment (1 / 4) * L.moment (-1 / 4)) := by
      have h := hpos14.2.2.1
      have heq : (-(1 / 4) : ℝ) = -1 / 4 := by ring
      rw [heq] at h
      exact h
    have hmom0 : L.moment 0 ^ 2 ≤ 2 * L.cover := by
      have h0 := (Conjectures.Bsd.ClosureHwMomentPositionCover.2
        L 0 (by norm_num) (by norm_num)).2.2.2.2.1
      have hmom0_nonneg : (0 : ℝ) ≤ L.moment 0 := by
        have h1 := (Conjectures.Bsd.ClosureHwMomentPositionCover.2
          L 0 (by norm_num) (by norm_num)).2.1
        simp only [zero_mul, Real.exp_zero, mul_one] at h1
        have h2 : (0 : ℝ) ≤
            ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (L.slot j).pos.le
              (strip_b_pos _).le) (L.slot j).weight.le
        linarith only [h1, h2]
      have hle : L.moment 0 ≤ Real.sqrt (2 * L.cover) :=
        le_trans h0.2 hellbm_le
      have hsq_le := pow_le_pow_left₀ hmom0_nonneg hle 2
      rw [Real.sq_sqrt (by linarith only [hcover_nonneg])]
        at hsq_le
      exact hsq_le
    exact ⟨hsq14, hsqneg14, hprod, hmain, hmom0⟩
  · intro I E _ _ S L hL i j
    have hspan := hL.span i j
    have hdiff : (L.slot (i, false)).x -
        (L.slot (j, false)).x < logp L.ret.p := by
      linarith only [hspan, (L.slot (i, false)).pos]
    have hexp4 : Real.exp (((L.slot (i, false)).x -
          (L.slot (j, false)).x) / 4) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (exp_logp_quarter_le L.ret.p)
      linarith only [hdiff]
    have hexp2 : Real.exp (((L.slot (i, false)).x -
          (L.slot (j, false)).x) / 2) ≤
        Real.sqrt (L.ret.p.val : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (exp_logp_half_le L.ret.p)
      linarith only [hdiff]
    have hsum_pos : ∀ i' : I, Real.exp
          (((L.slot (i', false)).x -
            (L.slot (j, false)).x) / 4) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
      intro i'
      have hspan' := hL.span i' j
      have hdiff' : (L.slot (i', false)).x -
          (L.slot (j, false)).x < logp L.ret.p := by
        linarith only [hspan', (L.slot (i', false)).pos]
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (exp_logp_quarter_le L.ret.p)
      linarith only [hdiff']
    have hsum_neg : ∀ i' : I, Real.exp
          (((L.slot (j, false)).x -
            (L.slot (i', false)).x) / 4) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
      intro i'
      have hspan' := hL.span j i'
      have hdiff' : (L.slot (j, false)).x -
          (L.slot (i', false)).x < logp L.ret.p := by
        linarith only [hspan', (L.slot (j, false)).pos]
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (exp_logp_quarter_le L.ret.p)
      linarith only [hdiff']
    have hcoef_nonneg : ∀ i' : I, (0 : ℝ) ≤
        (L.slot (i', false)).ℓ * (L.slot (i', false)).b *
          (L.slot (i', false)).m :=
      fun i' => mul_nonneg (mul_nonneg (L.slot (i', false)).pos.le
        (strip_b_pos _).le) (L.slot (i', false)).weight.le
    have hweighted_pos : (∑ i', (L.slot (i', false)).ℓ *
          (L.slot (i', false)).b * (L.slot (i', false)).m *
          Real.exp ((L.slot (i', false)).x / 4)) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          Real.exp ((L.slot (j, false)).x / 4) *
          (∑ i', (L.slot (i', false)).ℓ *
            (L.slot (i', false)).b * (L.slot (i', false)).m) := by
      have hterm : ∀ i' : I, (L.slot (i', false)).ℓ *
            (L.slot (i', false)).b * (L.slot (i', false)).m *
            Real.exp ((L.slot (i', false)).x / 4) ≤
          (Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
            Real.exp ((L.slot (j, false)).x / 4)) *
            ((L.slot (i', false)).ℓ * (L.slot (i', false)).b *
              (L.slot (i', false)).m) := by
        intro i'
        have hexp_eq : Real.exp ((L.slot (i', false)).x / 4) =
            Real.exp ((L.slot (j, false)).x / 4) *
              Real.exp (((L.slot (i', false)).x -
                (L.slot (j, false)).x) / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hmul := mul_le_mul_of_nonneg_left (hsum_pos i')
          (Real.exp_pos ((L.slot (j, false)).x / 4)).le
        have hcoef := hcoef_nonneg i'
        nlinarith only [hmul, hexp_eq, hcoef,
          Real.exp_pos ((L.slot (j, false)).x / 4),
          Real.sqrt_nonneg (Real.sqrt (L.ret.p.val : ℝ))]
      have hsum := Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) => hterm i'
      rw [← Finset.mul_sum] at hsum
      linarith only [hsum]
    have hweighted_neg : (∑ i', (L.slot (i', false)).ℓ *
          (L.slot (i', false)).b * (L.slot (i', false)).m *
          Real.exp (-(L.slot (i', false)).x / 4)) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          Real.exp (-(L.slot (j, false)).x / 4) *
          (∑ i', (L.slot (i', false)).ℓ *
            (L.slot (i', false)).b * (L.slot (i', false)).m) := by
      have hterm : ∀ i' : I, (L.slot (i', false)).ℓ *
            (L.slot (i', false)).b * (L.slot (i', false)).m *
            Real.exp (-(L.slot (i', false)).x / 4) ≤
          (Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
            Real.exp (-(L.slot (j, false)).x / 4)) *
            ((L.slot (i', false)).ℓ * (L.slot (i', false)).b *
              (L.slot (i', false)).m) := by
        intro i'
        have hexp_eq : Real.exp (-(L.slot (i', false)).x / 4) =
            Real.exp (-(L.slot (j, false)).x / 4) *
              Real.exp (((L.slot (j, false)).x -
                (L.slot (i', false)).x) / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hmul := mul_le_mul_of_nonneg_left (hsum_neg i')
          (Real.exp_pos (-(L.slot (j, false)).x / 4)).le
        have hcoef := hcoef_nonneg i'
        nlinarith only [hmul, hexp_eq, hcoef,
          Real.exp_pos (-(L.slot (j, false)).x / 4),
          Real.sqrt_nonneg (Real.sqrt (L.ret.p.val : ℝ))]
      have hsum := Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) => hterm i'
      rw [← Finset.mul_sum] at hsum
      linarith only [hsum]
    exact ⟨hdiff, hexp4, hexp2, hweighted_pos, hweighted_neg⟩
