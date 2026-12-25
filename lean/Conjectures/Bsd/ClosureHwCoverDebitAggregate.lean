import Mathlib
import Conjectures.Bsd.ClosureHwStripMomentMass
import Conjectures.Bsd.ClosureHwLegalSpanKernelSupport
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces

/- Cover and debit aggregate bounds for the two-color scalar bound behind
`ClutchGameSupply`.  For a legal layout the false-slot coefficient sum
`A = sum m b ell` satisfies `A^2 <= cover`, total slot mass is at most
`A / 500`, and the cover cross term for any two slots absorbs the
exponential factor of their separation.  Hence total recipe-edge debit is
at most `cover / 2 + g^2 / 500000`, with a constant depending only on the
gear parameter `g`, not on the return data, `eta`, or the slot count; the
squared slot coefficient sum is controlled by both `layoutBlemish / 32`
and one eighth of the buy-loss sum. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverDebitAggregateAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma exp_ge_one_add {x : ℝ} (hx : -1 < x) : 1 + x ≤ exp x := by
  have hlog : log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
    linarith
  exact Real.le_exp_of_log_le hlog

lemma half_ell_le (q : Strip) : q.ℓ / 2 ≤ 1 - exp (-q.ℓ) := by
  have h1 : 1 + q.ℓ ≤ exp q.ℓ := exp_ge_one_add (by linarith [q.pos])
  have h2 : exp (-q.ℓ) = (exp q.ℓ)⁻¹ := by rw [exp_neg]
  have h3 : exp (-q.ℓ) ≤ 1 - q.ℓ / 2 := by
    rw [h2]
    have h4 : (exp q.ℓ)⁻¹ ≤ (1 + q.ℓ)⁻¹ :=
      inv_anti₀ (by linarith [q.pos]) h1
    refine h4.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith [q.pos] : (0:ℝ) < 1 + q.ℓ)]
    nlinarith [sq_nonneg q.ℓ, q.pos, q.short]
  linarith

lemma moment_minus_formula (q : Strip) :
    q.moment (-1 / 2) = q.m * q.b * exp (-q.x / 2) * (1 - exp (-q.ℓ)) :=
  (Conjectures.Bsd.ClosureHwStripMomentMass.1 q).2.2.1

lemma moment_plus_formula (q : Strip) :
    q.moment (1 / 2) = q.m * q.b * exp (q.x / 2) * q.ℓ :=
  (Conjectures.Bsd.ClosureHwStripMomentMass.1 q).2.1

lemma mass_formula (q : Strip) : q.mass = q.m * (1 - exp (-q.ℓ)) :=
  (Conjectures.Bsd.ClosureHwStripMomentMass.1 q).1

lemma moment_minus_nonneg (q : Strip) : 0 ≤ q.moment (-1 / 2) := by
  rw [moment_minus_formula]
  have h : 0 ≤ 1 - exp (-q.ℓ) := by
    have h4 : exp (-q.ℓ) ≤ exp 0 := exp_le_exp.mpr (by linarith [q.pos])
    simpa using h4
  have hm := q.weight.le
  have hb := strip_b_pos q
  positivity

lemma moment_plus_nonneg (q : Strip) : 0 ≤ q.moment (1 / 2) := by
  rw [moment_plus_formula]
  have hb := strip_b_pos q
  have hm := q.weight.le
  have hℓ := q.pos.le
  positivity

/-- Sum over slots split into false/true pairs. -/
lemma sum_slots {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (f : Strip → ℝ) :
    (∑ j, f (L.slot j)) =
      ∑ i, (f (L.slot (i, false)) + f (L.slot (i, true))) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  ring

lemma gap_nonneg {I E : Type} (L : Layout I E) : 0 ≤ L.ret.gap := by
  unfold Return.gap
  have hk : (0:ℝ) < L.ret.k := by exact_mod_cast L.ret.hk
  have hp : 0 < logp L.ret.p := logp_pos _
  positivity

lemma cover_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S) :
    (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) ^ 2 ≤ L.cover ∧
    (∑ j, (L.slot j).mass) ≤
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) / 500 ∧
    ∀ j j' : I × Bool,
      ((L.slot j).m * (L.slot j).b) * ((L.slot j').m * (L.slot j').b) *
        (L.slot j).ℓ * (L.slot j').ℓ *
        exp (|(L.slot j).x - (L.slot j').x| / 2) / 2 ≤ L.cover := by
  classical
  have hpair := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.1 L S hL).2.1
  set a : I → ℝ := fun i =>
    (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ
    with hadef
  have ha_nn : ∀ i, 0 ≤ a i := by
    intro i
    rw [hadef]
    simp only []
    have hb := strip_b_pos (L.slot (i, false))
    have hm := (L.slot (i, false)).weight.le
    have hℓ := (L.slot (i, false)).pos.le
    positivity
  -- Pair moment sums dominate the exponential weights of `a`.
  have hminus : (∑ i, a i * exp (-(L.slot (i, false)).x / 2)) ≤
      L.moment (-1 / 2) := by
    unfold Layout.moment
    have hsplit := sum_slots L (fun q => q.moment (-1 / 2))
    rw [hsplit]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hx, hℓ, hm, hb⟩ := hpair i
    rw [moment_minus_formula, moment_minus_formula, hx, hℓ, hm, hb]
    have hgap := gap_nonneg L
    have hcoef : (0:ℝ) ≤ (L.slot (i, false)).m * (L.slot (i, false)).b *
        exp (-(L.slot (i, false)).x / 2) := by
      have hbpos := strip_b_pos (L.slot (i, false))
      have hmpos := (L.slot (i, false)).weight.le
      positivity
    have hhalf := half_ell_le (L.slot (i, false))
    have htrue : (L.slot (i, false)).m * exp (-L.ret.gap / 2) *
        (L.slot (i, false)).b *
        exp (-((L.slot (i, false)).x - L.ret.gap) / 2) *
        (1 - exp (-(L.slot (i, false)).ℓ)) =
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          exp (-(L.slot (i, false)).x / 2) *
          (1 - exp (-(L.slot (i, false)).ℓ)) := by
      have hexp : exp (-L.ret.gap / 2) *
          exp (-((L.slot (i, false)).x - L.ret.gap) / 2) =
          exp (-(L.slot (i, false)).x / 2) := by
        rw [← exp_add]
        congr 1
        ring
      calc (L.slot (i, false)).m * exp (-L.ret.gap / 2) *
            (L.slot (i, false)).b *
            exp (-((L.slot (i, false)).x - L.ret.gap) / 2) *
            (1 - exp (-(L.slot (i, false)).ℓ))
          = ((L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - exp (-(L.slot (i, false)).ℓ))) *
              (exp (-L.ret.gap / 2) *
                exp (-((L.slot (i, false)).x - L.ret.gap) / 2)) := by ring
        _ = (L.slot (i, false)).m * (L.slot (i, false)).b *
              exp (-(L.slot (i, false)).x / 2) *
              (1 - exp (-(L.slot (i, false)).ℓ)) := by
            rw [hexp]; ring
    rw [htrue]
    have hsum_eq : (L.slot (i, false)).m * (L.slot (i, false)).b *
          exp (-(L.slot (i, false)).x / 2) *
          (1 - exp (-(L.slot (i, false)).ℓ)) +
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          exp (-(L.slot (i, false)).x / 2) *
          (1 - exp (-(L.slot (i, false)).ℓ)) =
        2 * ((L.slot (i, false)).m * (L.slot (i, false)).b *
          exp (-(L.slot (i, false)).x / 2)) *
          (1 - exp (-(L.slot (i, false)).ℓ)) := by ring
    rw [hsum_eq]
    have hgoal : a i * exp (-(L.slot (i, false)).x / 2) =
        ((L.slot (i, false)).m * (L.slot (i, false)).b *
          exp (-(L.slot (i, false)).x / 2)) * (L.slot (i, false)).ℓ := by
      rw [hadef]; simp only []; ring
    rw [hgoal]
    have := mul_le_mul_of_nonneg_left hhalf hcoef
    linarith only [this]
  have hplus : (∑ i, a i * exp ((L.slot (i, false)).x / 2)) ≤
      L.moment (1 / 2) := by
    unfold Layout.moment
    have hsplit := sum_slots L (fun q => q.moment (1 / 2))
    rw [hsplit]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hx, hℓ, hm, hb⟩ := hpair i
    rw [moment_plus_formula, moment_plus_formula, hx, hℓ, hm, hb]
    have htrue_nn : 0 ≤ (L.slot (i, false)).m * exp (-L.ret.gap / 2) *
        (L.slot (i, false)).b *
        exp (((L.slot (i, false)).x - L.ret.gap) / 2) *
        (L.slot (i, false)).ℓ := by
      have hbpos := strip_b_pos (L.slot (i, false))
      have hmpos := (L.slot (i, false)).weight.le
      have hℓpos := (L.slot (i, false)).pos.le
      positivity
    have hgoal : a i * exp ((L.slot (i, false)).x / 2) =
        (L.slot (i, false)).m * (L.slot (i, false)).b *
          exp ((L.slot (i, false)).x / 2) * (L.slot (i, false)).ℓ := by
      rw [hadef]; simp only []; ring
    rw [hgoal]
    linarith only [htrue_nn]
  have hcover_ge : (∑ i, a i * exp (-(L.slot (i, false)).x / 2)) *
        (∑ i, a i * exp ((L.slot (i, false)).x / 2)) ≤ L.cover := by
    unfold Layout.cover
    apply mul_le_mul hminus hplus
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (ha_nn i) (exp_pos _).le)
      (by
        unfold Layout.moment
        exact Finset.sum_nonneg fun j _ => moment_minus_nonneg _)
  have hsq : (∑ i, a i) ^ 2 ≤
      (∑ i, a i * exp (-(L.slot (i, false)).x / 2)) *
        (∑ i, a i * exp ((L.slot (i, false)).x / 2)) := by
    have hdouble : (∑ i, a i * exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, a i * exp ((L.slot (i, false)).x / 2)) =
        ∑ i, ∑ j, a i * a j *
          exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc a i * exp (-(L.slot (i, false)).x / 2) *
            (a j * exp ((L.slot (j, false)).x / 2))
          = a i * a j * (exp (-(L.slot (i, false)).x / 2) *
              exp ((L.slot (j, false)).x / 2)) := by ring
        _ = a i * a j *
              exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) := by
            rw [← exp_add]
            congr 2
            ring
    have hdouble' : (∑ i, a i * exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, a i * exp ((L.slot (i, false)).x / 2)) =
        ∑ i, ∑ j, a i * a j *
          exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) := by
      rw [hdouble, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
    have hterm : ∀ i j : I, 2 * (a i * a j) ≤
        a i * a j * exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) +
        a i * a j * exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) := by
      intro i j
      have hnn : 0 ≤ a i * a j := mul_nonneg (ha_nn i) (ha_nn j)
      have h1 : (1:ℝ) ≤
          (exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) +
            exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2)) / 2 := by
        have h := Real.add_one_le_exp
          (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2)
        have h' := Real.add_one_le_exp
          (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2)
        have hprod : exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) *
            exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) = 1 := by
          rw [← exp_add,
            show ((L.slot (j, false)).x - (L.slot (i, false)).x) / 2 +
              ((L.slot (i, false)).x - (L.slot (j, false)).x) / 2 = 0 by ring,
            exp_zero]
        nlinarith [exp_pos (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2),
          exp_pos (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2),
          sq_nonneg (exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) - 1),
          sq_nonneg (exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) - 1)]
      have := mul_le_mul_of_nonneg_left h1 hnn
      linarith only [this]
    have hsum2 : 2 * (∑ i, a i) ^ 2 ≤
        (∑ i, ∑ j, a i * a j *
          exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2)) +
        (∑ i, ∑ j, a i * a j *
          exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2)) := by
      have hsq_eq : (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq_eq, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hterm i j
    linarith only [hsum2, hdouble, hdouble']
  refine ⟨hsq.trans hcover_ge, ?_, ?_⟩
  · -- mass bound
    have hmass_pair : ∀ i, (L.slot (i, false)).mass + (L.slot (i, true)).mass ≤
        2 * ((L.slot (i, false)).m * (L.slot (i, false)).ℓ) := by
      intro i
      obtain ⟨hx, hℓ, hm, hb⟩ := hpair i
      rw [mass_formula, mass_formula, hℓ, hm]
      have hgap := gap_nonneg L
      have hexp_le : exp (-L.ret.gap / 2) ≤ 1 := by
        rw [← exp_zero]
        exact exp_le_exp.mpr (by linarith)
      have hfac : 0 ≤ 1 - exp (-(L.slot (i, false)).ℓ) := by
        have h4 : exp (-(L.slot (i, false)).ℓ) ≤ exp 0 :=
          exp_le_exp.mpr (by linarith [(L.slot (i, false)).pos])
        simpa using h4
      have hfac_le : 1 - exp (-(L.slot (i, false)).ℓ) ≤
          (L.slot (i, false)).ℓ :=
        (Conjectures.Bsd.ClosureHwStripMomentMass.1 _).2.2.2.2.2
      have hm_nn := (L.slot (i, false)).weight.le
      have h1 : (L.slot (i, false)).m *
            (1 - exp (-(L.slot (i, false)).ℓ)) ≤
          (L.slot (i, false)).m * (L.slot (i, false)).ℓ :=
        mul_le_mul_of_nonneg_left hfac_le hm_nn
      have h2 : (L.slot (i, false)).m * exp (-L.ret.gap / 2) *
            (1 - exp (-(L.slot (i, false)).ℓ)) ≤
          (L.slot (i, false)).m * (L.slot (i, false)).ℓ := by
        calc (L.slot (i, false)).m * exp (-L.ret.gap / 2) *
              (1 - exp (-(L.slot (i, false)).ℓ))
            ≤ (L.slot (i, false)).m * 1 *
              (1 - exp (-(L.slot (i, false)).ℓ)) := by
              apply mul_le_mul_of_nonneg_right _ hfac
              exact mul_le_mul_of_nonneg_left hexp_le hm_nn
          _ ≤ (L.slot (i, false)).m * (L.slot (i, false)).ℓ := by
              simpa using h1
      linarith only [h1, h2]
    have hA_ge : 1000 * (∑ i, (L.slot (i, false)).m *
          (L.slot (i, false)).ℓ) ≤ ∑ i, a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hb : (1000:ℝ) ≤ (L.slot (i, false)).b := by
        have h1 := (L.slot (i, false)).bank
        have h2 := (L.slot (i, false)).clip
        linarith
      have hnn : 0 ≤ (L.slot (i, false)).m * (L.slot (i, false)).ℓ :=
        mul_nonneg (L.slot (i, false)).weight.le (L.slot (i, false)).pos.le
      have : 1000 * ((L.slot (i, false)).m * (L.slot (i, false)).ℓ) ≤
          (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ := by
        have h := mul_le_mul_of_nonneg_right hb
          (mul_nonneg (L.slot (i, false)).weight.le (L.slot (i, false)).pos.le)
        linarith only [h]
      exact this
    calc (∑ j, (L.slot j).mass)
        = ∑ i, ((L.slot (i, false)).mass + (L.slot (i, true)).mass) :=
          sum_slots L (fun q => q.mass)
      _ ≤ ∑ i, 2 * ((L.slot (i, false)).m * (L.slot (i, false)).ℓ) :=
          Finset.sum_le_sum fun i _ => hmass_pair i
      _ = 2 * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).ℓ) := by
          rw [Finset.mul_sum]
      _ ≤ (∑ i, a i) / 500 := by linarith only [hA_ge]
  · intro j j'
    have hcover1 : (L.slot j).moment (-1 / 2) * (L.slot j').moment (1 / 2) ≤
        L.cover := by
      unfold Layout.cover Layout.moment
      apply mul_le_mul
        (Finset.single_le_sum (fun k _ => moment_minus_nonneg (L.slot k))
          (Finset.mem_univ j))
        (Finset.single_le_sum (fun k _ => moment_plus_nonneg (L.slot k))
          (Finset.mem_univ j'))
        (moment_plus_nonneg _)
        (Finset.sum_nonneg fun k _ => moment_minus_nonneg _)
    have hcover2 : (L.slot j').moment (-1 / 2) * (L.slot j).moment (1 / 2) ≤
        L.cover := by
      unfold Layout.cover Layout.moment
      apply mul_le_mul
        (Finset.single_le_sum (fun k _ => moment_minus_nonneg (L.slot k))
          (Finset.mem_univ j'))
        (Finset.single_le_sum (fun k _ => moment_plus_nonneg (L.slot k))
          (Finset.mem_univ j))
        (moment_plus_nonneg _)
        (Finset.sum_nonneg fun k _ => moment_minus_nonneg _)
    have hterm1 : ((L.slot j).m * (L.slot j).b) *
          ((L.slot j').m * (L.slot j').b) * (L.slot j).ℓ * (L.slot j').ℓ *
          exp (((L.slot j').x - (L.slot j).x) / 2) / 2 ≤ L.cover := by
      refine (le_trans ?_ hcover1)
      rw [moment_minus_formula, moment_plus_formula]
      have hcoef : (0:ℝ) ≤ (L.slot j).m * (L.slot j).b *
          ((L.slot j').m * (L.slot j').b) * (L.slot j').ℓ *
          exp (-(L.slot j).x / 2) * exp ((L.slot j').x / 2) := by
        have hb1 := strip_b_pos (L.slot j)
        have hb2 := strip_b_pos (L.slot j')
        have hm1 := (L.slot j).weight.le
        have hm2 := (L.slot j').weight.le
        have hℓ1 := (L.slot j).pos.le
        have hℓ2 := (L.slot j').pos.le
        positivity
      have hhalf := half_ell_le (L.slot j)
      have hexp : exp (-(L.slot j).x / 2) * exp ((L.slot j').x / 2) =
          exp (((L.slot j').x - (L.slot j).x) / 2) := by
        rw [← exp_add]; congr 1; ring
      have h := mul_le_mul_of_nonneg_left hhalf hcoef
      have heq1 : ((L.slot j).m * (L.slot j).b) *
            ((L.slot j').m * (L.slot j').b) * (L.slot j).ℓ * (L.slot j').ℓ *
            exp (((L.slot j').x - (L.slot j).x) / 2) / 2 =
          ((L.slot j).m * (L.slot j).b *
            ((L.slot j').m * (L.slot j').b) * (L.slot j').ℓ *
            exp (-(L.slot j).x / 2) * exp ((L.slot j').x / 2)) *
            ((L.slot j).ℓ / 2) := by
        rw [← hexp]; ring
      have heq2 : (L.slot j).m * (L.slot j).b * exp (-(L.slot j).x / 2) *
            (1 - exp (-(L.slot j).ℓ)) *
            ((L.slot j').m * (L.slot j').b * exp ((L.slot j').x / 2) *
              (L.slot j').ℓ) =
          ((L.slot j).m * (L.slot j).b *
            ((L.slot j').m * (L.slot j').b) * (L.slot j').ℓ *
            exp (-(L.slot j).x / 2) * exp ((L.slot j').x / 2)) *
            (1 - exp (-(L.slot j).ℓ)) := by ring
      rw [heq1, heq2]
      exact h
    have hterm2 : ((L.slot j).m * (L.slot j).b) *
          ((L.slot j').m * (L.slot j').b) * (L.slot j).ℓ * (L.slot j').ℓ *
          exp (((L.slot j).x - (L.slot j').x) / 2) / 2 ≤ L.cover := by
      refine (le_trans ?_ hcover2)
      rw [moment_minus_formula, moment_plus_formula]
      have hcoef : (0:ℝ) ≤ (L.slot j').m * (L.slot j').b *
          ((L.slot j).m * (L.slot j).b) * (L.slot j).ℓ *
          exp (-(L.slot j').x / 2) * exp ((L.slot j).x / 2) := by
        have hb1 := strip_b_pos (L.slot j)
        have hb2 := strip_b_pos (L.slot j')
        have hm1 := (L.slot j).weight.le
        have hm2 := (L.slot j').weight.le
        have hℓ1 := (L.slot j).pos.le
        have hℓ2 := (L.slot j').pos.le
        positivity
      have hhalf := half_ell_le (L.slot j')
      have hexp : exp (-(L.slot j').x / 2) * exp ((L.slot j).x / 2) =
          exp (((L.slot j).x - (L.slot j').x) / 2) := by
        rw [← exp_add]; congr 1; ring
      have h := mul_le_mul_of_nonneg_left hhalf hcoef
      have heq1 : ((L.slot j).m * (L.slot j).b) *
            ((L.slot j').m * (L.slot j').b) * (L.slot j).ℓ * (L.slot j').ℓ *
            exp (((L.slot j).x - (L.slot j').x) / 2) / 2 =
          ((L.slot j').m * (L.slot j').b *
            ((L.slot j).m * (L.slot j).b) * (L.slot j).ℓ *
            exp (-(L.slot j').x / 2) * exp ((L.slot j).x / 2)) *
            ((L.slot j').ℓ / 2) := by
        rw [← hexp]; ring
      have heq2 : (L.slot j').m * (L.slot j').b * exp (-(L.slot j').x / 2) *
            (1 - exp (-(L.slot j').ℓ)) *
            ((L.slot j).m * (L.slot j).b * exp ((L.slot j).x / 2) *
              (L.slot j).ℓ) =
          ((L.slot j').m * (L.slot j').b *
            ((L.slot j).m * (L.slot j).b) * (L.slot j).ℓ *
            exp (-(L.slot j').x / 2) * exp ((L.slot j).x / 2)) *
            (1 - exp (-(L.slot j').ℓ)) := by ring
      rw [heq1, heq2]
      exact h
    rcases le_total (L.slot j).x (L.slot j').x with hle | hle
    · have habs : |(L.slot j).x - (L.slot j').x| =
          (L.slot j').x - (L.slot j).x := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs]
      exact hterm1
    · have habs : |(L.slot j).x - (L.slot j').x| =
          (L.slot j).x - (L.slot j').x := abs_of_nonneg (by linarith)
      rw [habs]
      exact hterm2

end ClosureHwCoverDebitAggregateAux

open ClosureHwCoverDebitAggregateAux in
theorem Conjectures.Bsd.ClosureHwCoverDebitAggregate : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ) ^ 2 ≤ L.cover ∧ (∑ j, (L.slot j).mass) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ) / 500 ∧ ∀ j j' : I × Bool, ((L.slot j).m * (L.slot j).b) * ((L.slot j').m * (L.slot j').b) * (L.slot j).ℓ * (L.slot j').ℓ * Real.exp (|(L.slot j).x - (L.slot j').x| / 2) / 2 ≤ L.cover) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G ≤ G.g ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.g ^ 2 / 500000) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 32 ∧ (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) ≤ (∑ j, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot j) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot j) L.d) / 8) := by
  refine ⟨fun L S hL => cover_bounds L S hL, ?_, ?_⟩
  · intro I E _ _ L S hL r G
    obtain ⟨hsq, hmass, -⟩ := cover_bounds L S hL
    have hedge_nn : 0 ≤ recipeEdge L.d G := by
      unfold recipeEdge
      split
      · exact G.hg.le
      · exact le_rfl
    have hedge_le : recipeEdge L.d G ≤ G.g := by
      unfold recipeEdge
      split
      · exact le_rfl
      · exact G.hg.le
    refine ⟨hedge_nn, hedge_le, ?_⟩
    set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
      (L.slot (i, false)).ℓ with hAdef
    have hA_nn : 0 ≤ A := by
      rw [hAdef]
      apply Finset.sum_nonneg
      intro i _
      have hb := strip_b_pos (L.slot (i, false))
      have hm := (L.slot (i, false)).weight.le
      have hℓ := (L.slot (i, false)).pos.le
      positivity
    have hmass_nn : 0 ≤ ∑ i, (L.slot i).mass := by
      apply Finset.sum_nonneg
      intro i _
      rw [mass_formula]
      have hfac : 0 ≤ 1 - exp (-(L.slot i).ℓ) := by
        have h4 : exp (-(L.slot i).ℓ) ≤ exp 0 :=
          exp_le_exp.mpr (by linarith [(L.slot i).pos])
        simpa using h4
      have hm := (L.slot i).weight.le
      positivity
    have hdebit : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        G.g * A / 500 := by
      rw [← Finset.mul_sum]
      calc recipeEdge L.d G * (∑ i, (L.slot i).mass)
          ≤ G.g * (A / 500) :=
            mul_le_mul hedge_le hmass
              hmass_nn G.hg.le
        _ = G.g * A / 500 := by ring
    refine hdebit.trans ?_
    nlinarith [hsq, sq_nonneg (A - G.g / 500)]
  · intro I E _ _ L
    constructor
    · have h : ∑ j, 32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ ≤
          layoutBlemish L := by
        unfold layoutBlemish
        apply Finset.sum_le_sum
        intro j _
        have h1 := (Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.2.1
          (L.slot j) L.d).1
        linarith only [h1]
      have hsum : ∑ j, 32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ =
          32 * ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum] at h
      linarith only [h]
    · have h : ∑ j, 8 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ ≤
          ∑ j, buy (L.slot j) * loss (L.slot j) L.d := by
        apply Finset.sum_le_sum
        intro j _
        have h1 := (Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.2.1
          (L.slot j) L.d).2
        linarith only [h1]
      have hsum : ∑ j, 8 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ =
          8 * ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum] at h
      linarith only [h]
