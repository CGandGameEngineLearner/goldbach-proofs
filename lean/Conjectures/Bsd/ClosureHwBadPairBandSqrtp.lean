import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDecomposition
import Conjectures.Bsd.ClosureHwSpanRecipeFactor

/- Bool-band sharpening of the bad-pair diag absorption: only
true-to-false slot pairs can have `x`-difference up to
`logp + gap`, and for those pairs the true slot's diag carries
the `exp (-gap)` suppression, so `exp (gap/2)` cancels against
`sqrt diag`.  Every other Bool band has difference `< logp`.
Hence the bad-pair coefficient is `4 C sqrt p / log (2/delta)`
instead of `2 C p^k sqrt p / log (2/delta)`: the `p^k` growth
is removed.  Uniform Budgets is still not proved: `sqrt p`,
card and cover absorption remain. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBadPairBandSqrtpAux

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

lemma sqrt_diag_true {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (i : I) :
    Real.sqrt ((L.slot (i, true)).diag L.d) =
      Real.exp (-L.ret.gap / 2) *
        Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [diag_true L hL i, Real.sqrt_mul (Real.exp_nonneg _)]
  congr 1
  have heq : Real.exp (-L.ret.gap) =
      (Real.exp (-L.ret.gap / 2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq, Real.sqrt_sq (Real.exp_pos _).le]

lemma sum_sqrt_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, Real.sqrt ((L.slot (i, b)).diag L.d)) =
        (1 + Real.exp (-L.ret.gap / 2)) *
          Real.sqrt ((L.slot (i, false)).diag L.d) := by
    intro i
    rw [Fintype.sum_bool, sqrt_diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma exp_logp' (p : Nat.Primes) :
    Real.exp (logp p) = (p.val : ℝ) := by
  unfold logp
  exact Real.exp_log (by exact_mod_cast p.property.pos)

lemma exp_logp_half (p : Nat.Primes) :
    Real.exp (logp p / 2) = Real.sqrt (p.val : ℝ) := by
  have hp_pos : (0 : ℝ) < p.val := by
    exact_mod_cast p.property.pos
  have hsq : (Real.exp (logp p / 2)) ^ 2 = (p.val : ℝ) := by
    rw [pow_two, ← Real.exp_add]
    have heq : logp p / 2 + logp p / 2 = logp p := by ring
    rw [heq]
    exact exp_logp' p
  have h := Real.sqrt_sq (Real.exp_pos (logp p / 2)).le
  rw [hsq] at h
  exact h.symm

lemma gap_pos {I E : Type} (L : Layout I E) : 0 < L.ret.gap := by
  unfold Return.gap
  have hk : (0 : ℝ) < L.ret.k := by exact_mod_cast L.ret.hk
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  positivity

end ClosureHwBadPairBandSqrtpAux

open ClosureHwBadPairBandSqrtpAux in
theorem Conjectures.Bsd.ClosureHwBadPairBandSqrtp : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ δ : ℝ, 0 < δ → δ < 2 → (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) then (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) ≤ (4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log (2 / δ)) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ (4 * C / δ) * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log (2 / δ)) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ 2 * C * Real.exp (Real.sqrt (L.ret.p.val : ℝ)) * L.cover + 6 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) = (L.ret.p.val : ℝ) ^ L.ret.k * Real.sqrt (L.ret.p.val : ℝ) ∧ 2 * Real.sqrt (L.ret.p.val : ℝ) ≤ Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) ∧ 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 ≤ 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairDecomposition S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  classical
  -- slot x positions by Bool band
  have hslotx : ∀ j : I × Bool,
      (L.slot j).x = (L.slot (j.1, false)).x -
        (if j.2 then L.ret.gap else 0) := by
    intro ⟨i, b⟩
    cases b
    · simp
    · simp [(hL.pairs i).x]
  have hbase : ∀ i i' : I,
      (L.slot (i', false)).x - (L.slot (i, false)).x <
        logp L.ret.p := by
    intro i i'
    have h := hL.span i' i
    linarith only [h, (L.slot (i', false)).pos]
  have hgap := gap_pos L
  have hs_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast L.ret.p.property.pos
  have hdiag_sum : (∑ j, ∑ k,
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) =
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    exact Real.sqrt_mul
      (ClosureHwBadPairDecompositionAux.diag_nonneg
        (L.slot j) L.d) _
  -- band weight sum bound
  set A : I → ℝ :=
    fun i => Real.sqrt ((L.slot (i, false)).diag L.d) with hAdef
  have hA_nonneg : ∀ i, 0 ≤ A i := fun i => Real.sqrt_nonneg _
  have hsumA_le : (∑ i, A i) ^ 2 ≤
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    rw [sum_sqrt_eq L hL]
    have ht : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
      (Real.exp_pos _).le
    have hsum_nonneg : (0 : ℝ) ≤ ∑ i, A i :=
      Finset.sum_nonneg fun i _ => hA_nonneg i
    have hle : (∑ i, A i) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * ∑ i, A i := by
      nlinarith only [ht, hsum_nonneg,
        mul_nonneg ht hsum_nonneg]
    exact pow_le_pow_left₀ hsum_nonneg hle 2
  have hgen : ∀ δ : ℝ, 0 < δ → δ < 2 →
      (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d *
            (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        then (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
        else 0) ≤
        (4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧
      L.reward R χ ≤ (4 * C / δ) * L.cover +
        (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    intro δ hδ hδ2
    have hdec := hlay L hL χ δ hδ
    have hlogδ_pos : (0 : ℝ) < Real.log (2 / δ) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hδ]
      linarith only [hδ2]
    have hlog_ne : Real.log (2 / δ) ≠ 0 := hlogδ_pos.ne'
    set K : ℝ := 2 * C / Real.log (2 / δ) with hKdef
    have hK_nonneg : (0 : ℝ) ≤ K :=
      div_nonneg (by linarith only [hC]) hlogδ_pos.le
    -- pointwise bound with the actual x-difference
    have hpoint : ∀ j k : I × Bool,
        (if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧
            Real.sqrt ((L.slot j).taxLog L.d *
              (L.slot k).taxLog L.d) <
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)
          then (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
          else 0) ≤
          K * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d) := by
      intro j k
      by_cases hbad : (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d *
            (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
      · rw [if_pos hbad]
        obtain ⟨htaxj, htaxk, -, -, hfiber⟩ :=
          hdec.2.2.1 j k hbad.1 hbad.2
        have hsqrt_tax_ge : Real.log (2 / δ) ≤
            Real.sqrt ((L.slot j).taxLog L.d *
              (L.slot k).taxLog L.d) := by
          calc Real.log (2 / δ)
              = Real.sqrt ((Real.log (2 / δ)) ^ 2) :=
                (Real.sqrt_sq hlogδ_pos.le).symm
            _ ≤ Real.sqrt ((L.slot j).taxLog L.d *
                  (L.slot k).taxLog L.d) :=
                Real.sqrt_le_sqrt (by
                  nlinarith only [mul_pos (sub_pos.mpr htaxj)
                    (sub_pos.mpr htaxk),
                    mul_pos hlogδ_pos (sub_pos.mpr htaxj),
                    mul_pos hlogδ_pos (sub_pos.mpr htaxk)])
        have hccmin_nonneg : (0 : ℝ) ≤
            ((L.slot j).m * (L.slot k).m * (L.slot j).b *
              (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ :=
          mul_nonneg
            (ClosureHwBadPairDecompositionAux.cc_nonneg
              (L.slot j) (L.slot k))
            (le_min (L.slot j).pos.le (L.slot k).pos.le)
        have hdiag_ge :
            ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                Real.log (2 / δ) ≤
              Real.sqrt ((L.slot j).diag L.d *
                (L.slot k).diag L.d) := by
          calc ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                  (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                  Real.log (2 / δ)
              ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                    (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                    Real.sqrt ((L.slot j).taxLog L.d *
                      (L.slot k).taxLog L.d) :=
                mul_le_mul_of_nonneg_left hsqrt_tax_ge
                  hccmin_nonneg
            _ ≤ Real.sqrt ((L.slot j).diag L.d *
                  (L.slot k).diag L.d) :=
                ClosureHwBadPairDecompositionAux.sqrt_diag_ge
                  (L.slot j) (L.slot k) L.d
        have hexp_nonneg : (0 : ℝ) ≤
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
          (Real.exp_pos _).le
        calc (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j ∧
                  (L.step a).high = k),
                (L.slot j).reward (L.slot k) L.d R χ
                  (L.step a).q)
            ≤ 2 * C * ((L.slot j).m * (L.slot k).m *
                (L.slot j).b * (L.slot k).b) *
                min (L.slot j).ℓ (L.slot k).ℓ *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
              hfiber
          _ = K * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
                (((L.slot j).m * (L.slot k).m * (L.slot j).b *
                  (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                  Real.log (2 / δ)) := by
              rw [hKdef]
              field_simp
          _ ≤ K * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
                Real.sqrt ((L.slot j).diag L.d *
                  (L.slot k).diag L.d) :=
              mul_le_mul_of_nonneg_left hdiag_ge
                (mul_nonneg hK_nonneg hexp_nonneg)
      · rw [if_neg hbad]
        exact mul_nonneg (mul_nonneg hK_nonneg
          (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    -- band bound: exp(diff/2) * sqrtprod <= sqrt p * w
    set w : I × Bool → I × Bool → ℝ := fun j k =>
      if j.2 = true ∧ k.2 = false then
        Real.sqrt ((L.slot (j.1, false)).diag L.d *
          (L.slot (k.1, false)).diag L.d)
      else
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)
      with hwdef
    have hband : ∀ j k : I × Bool,
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d) ≤
          Real.sqrt (L.ret.p.val : ℝ) * w j k := by
      intro j k
      obtain ⟨i, b⟩ := j
      obtain ⟨i', b'⟩ := k
      have hb := hbase i i'
      have hxj := hslotx (i, b)
      have hxk := hslotx (i', b')
      simp only [] at hxj hxk
      have hsqrtprod_nonneg : (0 : ℝ) ≤
          Real.sqrt ((L.slot (i, b)).diag L.d *
            (L.slot (i', b')).diag L.d) := Real.sqrt_nonneg _
      cases b <;> cases b'
      · -- false, false
        have hdiff : (L.slot (i', false)).x -
            (L.slot (i, false)).x < logp L.ret.p := hb
        have hexp_le : Real.exp (((L.slot (i', false)).x -
              (L.slot (i, false)).x) / 2) ≤
            Real.sqrt (L.ret.p.val : ℝ) := by
          rw [← exp_logp_half L.ret.p]
          exact Real.exp_le_exp.mpr (by linarith only [hdiff])
        have hw_eq : w (i, false) (i', false) =
            Real.sqrt ((L.slot (i, false)).diag L.d *
              (L.slot (i', false)).diag L.d) := by
          rw [hwdef]
          simp
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_right hexp_le
          hsqrtprod_nonneg
      · -- false, true
        have hdiff : (L.slot (i', true)).x -
            (L.slot (i, false)).x < logp L.ret.p := by
          rw [hxk, hxj]
          simp
          linarith only [hb, hgap]
        have hexp_le : Real.exp (((L.slot (i', true)).x -
              (L.slot (i, false)).x) / 2) ≤
            Real.sqrt (L.ret.p.val : ℝ) := by
          rw [← exp_logp_half L.ret.p]
          exact Real.exp_le_exp.mpr (by linarith only [hdiff])
        have hw_eq : w (i, false) (i', true) =
            Real.sqrt ((L.slot (i, false)).diag L.d *
              (L.slot (i', true)).diag L.d) := by
          rw [hwdef]
          simp
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_right hexp_le
          hsqrtprod_nonneg
      · -- true, false: the only span band, diag suppression cancels
        have hdiff : (L.slot (i', false)).x -
            (L.slot (i, true)).x < logp L.ret.p + L.ret.gap := by
          rw [hxk, hxj]
          simp
          linarith only [hb]
        have hexp_le : Real.exp (((L.slot (i', false)).x -
              (L.slot (i, true)).x) / 2) ≤
            Real.sqrt (L.ret.p.val : ℝ) *
              Real.exp (L.ret.gap / 2) := by
          have h1 : Real.exp (((L.slot (i', false)).x -
                (L.slot (i, true)).x) / 2) ≤
              Real.exp ((logp L.ret.p + L.ret.gap) / 2) :=
            Real.exp_le_exp.mpr (by linarith only [hdiff])
          have h2 : Real.exp ((logp L.ret.p + L.ret.gap) / 2) =
              Real.sqrt (L.ret.p.val : ℝ) *
                Real.exp (L.ret.gap / 2) := by
            have heq : (logp L.ret.p + L.ret.gap) / 2 =
                logp L.ret.p / 2 + L.ret.gap / 2 := by ring
            rw [heq, Real.exp_add, exp_logp_half]
          linarith only [h1, h2]
        have hsqrtprod_eq :
            Real.sqrt ((L.slot (i, true)).diag L.d *
              (L.slot (i', false)).diag L.d) =
            Real.exp (-L.ret.gap / 2) *
              Real.sqrt ((L.slot (i, false)).diag L.d *
                (L.slot (i', false)).diag L.d) := by
          rw [Real.sqrt_mul
              (ClosureHwBadPairDecompositionAux.diag_nonneg
                (L.slot (i, true)) L.d),
            Real.sqrt_mul
              (ClosureHwBadPairDecompositionAux.diag_nonneg
                (L.slot (i, false)) L.d),
            sqrt_diag_true L hL i]
          ring
        have hw_eq : w (i, true) (i', false) =
            Real.sqrt ((L.slot (i, false)).diag L.d *
              (L.slot (i', false)).diag L.d) := by
          rw [hwdef]
          simp
        rw [hw_eq, hsqrtprod_eq]
        have hw_nonneg : (0 : ℝ) ≤
            Real.sqrt ((L.slot (i, false)).diag L.d *
              (L.slot (i', false)).diag L.d) := Real.sqrt_nonneg _
        have hcancel : Real.exp (L.ret.gap / 2) *
            Real.exp (-L.ret.gap / 2) = 1 := by
          have harg : L.ret.gap / 2 + -L.ret.gap / 2 = 0 := by ring
          rw [← Real.exp_add, harg, Real.exp_zero]
        calc Real.exp (((L.slot (i', false)).x -
                (L.slot (i, true)).x) / 2) *
              (Real.exp (-L.ret.gap / 2) *
                Real.sqrt ((L.slot (i, false)).diag L.d *
                  (L.slot (i', false)).diag L.d))
            ≤ (Real.sqrt (L.ret.p.val : ℝ) *
                Real.exp (L.ret.gap / 2)) *
              (Real.exp (-L.ret.gap / 2) *
                Real.sqrt ((L.slot (i, false)).diag L.d *
                  (L.slot (i', false)).diag L.d)) :=
              mul_le_mul_of_nonneg_right hexp_le
                (mul_nonneg (Real.exp_pos _).le hw_nonneg)
          _ = Real.sqrt (L.ret.p.val : ℝ) *
              Real.sqrt ((L.slot (i, false)).diag L.d *
                (L.slot (i', false)).diag L.d) := by
              have heq : (Real.sqrt (L.ret.p.val : ℝ) *
                    Real.exp (L.ret.gap / 2)) *
                  (Real.exp (-L.ret.gap / 2) *
                    Real.sqrt ((L.slot (i, false)).diag L.d *
                      (L.slot (i', false)).diag L.d)) =
                  Real.sqrt (L.ret.p.val : ℝ) *
                    ((Real.exp (L.ret.gap / 2) *
                      Real.exp (-L.ret.gap / 2)) *
                      Real.sqrt ((L.slot (i, false)).diag L.d *
                        (L.slot (i', false)).diag L.d)) := by ring
              rw [heq, hcancel]
              ring
      · -- true, true
        have hdiff : (L.slot (i', true)).x -
            (L.slot (i, true)).x < logp L.ret.p := by
          rw [hxk, hxj]
          simp
          linarith only [hb]
        have hexp_le : Real.exp (((L.slot (i', true)).x -
              (L.slot (i, true)).x) / 2) ≤
            Real.sqrt (L.ret.p.val : ℝ) := by
          rw [← exp_logp_half L.ret.p]
          exact Real.exp_le_exp.mpr (by linarith only [hdiff])
        have hw_eq : w (i, true) (i', true) =
            Real.sqrt ((L.slot (i, true)).diag L.d *
              (L.slot (i', true)).diag L.d) := by
          rw [hwdef]
          simp
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_right hexp_le
          hsqrtprod_nonneg
    -- sum of band weights
    have hw_le : ∀ j k : I × Bool, w j k ≤
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) +
          (if j.2 = true then A j.1 else 0) *
            (if k.2 = false then A k.1 else 0) := by
      intro j k
      by_cases hTF : j.2 = true ∧ k.2 = false
      · have hw_eq : w j k =
            Real.sqrt ((L.slot (j.1, false)).diag L.d *
              (L.slot (k.1, false)).diag L.d) := by
          rw [hwdef]
          simp [hTF]
        have hprod_eq :
            Real.sqrt ((L.slot (j.1, false)).diag L.d *
              (L.slot (k.1, false)).diag L.d) =
            A j.1 * A k.1 := by
          rw [hAdef]
          simp only []
          exact Real.sqrt_mul
            (ClosureHwBadPairDecompositionAux.diag_nonneg
              (L.slot (j.1, false)) L.d) _
        rw [hw_eq, hprod_eq]
        have h1 : (if j.2 = true then A j.1 else 0) = A j.1 := by
          rw [if_pos hTF.1]
        have h2 : (if k.2 = false then A k.1 else 0) = A k.1 := by
          rw [if_pos hTF.2]
        rw [h1, h2]
        have hnn : (0 : ℝ) ≤
            Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d) := Real.sqrt_nonneg _
        linarith only [hnn]
      · have hw_eq : w j k =
            Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d) := by
          rw [hwdef]
          simp only [hTF, if_false]
        rw [hw_eq]
        have hnn : (0 : ℝ) ≤ (if j.2 = true then A j.1 else 0) *
            (if k.2 = false then A k.1 else 0) := by
          apply mul_nonneg <;> split
          · exact hA_nonneg _
          · exact le_refl 0
          · exact hA_nonneg _
          · exact le_refl 0
        linarith only [hnn]
    have hsum_u : (∑ j : I × Bool,
        (if j.2 = true then A j.1 else 0)) = ∑ i, A i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp
    have hsum_v : (∑ k : I × Bool,
        (if k.2 = false then A k.1 else 0)) = ∑ i, A i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp
    have hw_sum_le : (∑ j, ∑ k, w j k) ≤
        2 * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
      calc (∑ j, ∑ k, w j k)
          ≤ ∑ j, ∑ k,
              (Real.sqrt ((L.slot j).diag L.d *
                  (L.slot k).diag L.d) +
                (if j.2 = true then A j.1 else 0) *
                  (if k.2 = false then A k.1 else 0)) :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => hw_le j k
        _ = (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
              (∑ i, A i) ^ 2 := by
            simp_rw [Finset.sum_add_distrib]
            rw [hdiag_sum,
              ← Finset.sum_mul_sum, hsum_u, hsum_v]
            ring
        _ ≤ 2 * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
            linarith only [hsumA_le]
    have hbad_le : (∑ j, ∑ k, if (max (L.slot j).ℓ
            (L.slot k).ℓ) < δ ∧
            Real.sqrt ((L.slot j).taxLog L.d *
              (L.slot k).taxLog L.d) <
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)
          then (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
          else 0) ≤
        (4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
      calc (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧
              Real.sqrt ((L.slot j).taxLog L.d *
                (L.slot k).taxLog L.d) <
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)
            then (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j ∧
                  (L.step a).high = k),
                (L.slot j).reward (L.slot k) L.d R χ
                  (L.step a).q)
            else 0)
          ≤ ∑ j, ∑ k, (K * Real.sqrt (L.ret.p.val : ℝ)) *
              w j k := by
            refine Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => ?_
            refine (hpoint j k).trans ?_
            have h := mul_le_mul_of_nonneg_left (hband j k)
              hK_nonneg
            have heq1 : K * (Real.exp (((L.slot k).x -
                  (L.slot j).x) / 2) *
                Real.sqrt ((L.slot j).diag L.d *
                  (L.slot k).diag L.d)) =
                K * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
                  Real.sqrt ((L.slot j).diag L.d *
                    (L.slot k).diag L.d) := by ring
            have heq2 : K * (Real.sqrt (L.ret.p.val : ℝ) * w j k) =
                (K * Real.sqrt (L.ret.p.val : ℝ)) * w j k := by ring
            linarith only [h, heq1, heq2]
        _ = (K * Real.sqrt (L.ret.p.val : ℝ)) *
              (∑ j, ∑ k, w j k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
        _ ≤ (K * Real.sqrt (L.ret.p.val : ℝ)) *
              (2 * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sum_le
              (mul_nonneg hK_nonneg hs_pos.le)
        _ = (4 * C * Real.sqrt (L.ret.p.val : ℝ) /
              Real.log (2 / δ)) *
              (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
            rw [hKdef]
            field_simp
            ring
    refine ⟨hbad_le, ?_⟩
    have heq : (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 =
        2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
          (4 * C * Real.sqrt (L.ret.p.val : ℝ) /
            Real.log (2 / δ)) *
            (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by ring
    linarith only [hdec.1, hbad_le, heq]
  -- corollaries
  have hδ1 := (hgen 1 one_pos (by norm_num)).2
  have hcor1 : L.reward R χ ≤ 4 * C * L.cover +
      (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
        Real.log 2) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    have heq1 : (4 * C / (1 : ℝ)) * L.cover = 4 * C * L.cover := by
      ring
    have heq2 : Real.log (2 / (1 : ℝ)) = Real.log 2 := by norm_num
    rw [heq1, heq2] at hδ1
    exact hδ1
  set s : ℝ := Real.sqrt (L.ret.p.val : ℝ) with hsdef
  have hδ0pos : (0 : ℝ) < 2 * Real.exp (-s) := by positivity
  have hδ0lt : 2 * Real.exp (-s) < 2 := by
    have h1 : Real.exp (-s) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith only [hs_pos]
    linarith only [h1]
  have hδ0 := (hgen (2 * Real.exp (-s)) hδ0pos hδ0lt).2
  have hcor2 : L.reward R χ ≤
      2 * C * Real.exp (Real.sqrt (L.ret.p.val : ℝ)) * L.cover +
        6 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    have hlogδ0 : Real.log (2 / (2 * Real.exp (-s))) = s := by
      have harg : 2 / (2 * Real.exp (-s)) = Real.exp s := by
        rw [Real.exp_neg]
        field_simp
      rw [harg, Real.log_exp]
    have hcover_eq : (4 * C / (2 * Real.exp (-s))) * L.cover =
        2 * C * Real.exp s * L.cover := by
      rw [Real.exp_neg]
      field_simp
      ring
    have hdiag_eq : (2 * C + 4 * C * s /
          Real.log (2 / (2 * Real.exp (-s)))) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 =
        6 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
      rw [hlogδ0]
      field_simp
      ring
    rw [hcover_eq, hdiag_eq] at hδ0
    exact hδ0
  -- comparison with the old span coefficient
  obtain ⟨-, -, hexp_span⟩ :=
    Conjectures.Bsd.ClosureHwSpanRecipeFactor.1 L
  have hp_ge : (2 : ℝ) ≤ (L.ret.p.val : ℝ) ^ L.ret.k := by
    have hp2 : (2 : ℝ) ≤ L.ret.p.val := by
      exact_mod_cast L.ret.p.property.two_le
    calc (2 : ℝ) ≤ (L.ret.p.val : ℝ) ^ 1 := by
          simpa using hp2
      _ ≤ (L.ret.p.val : ℝ) ^ L.ret.k :=
          pow_le_pow_right₀ (by linarith only [hp2]) L.ret.hk
  have htwo_sqrt_le : 2 * Real.sqrt (L.ret.p.val : ℝ) ≤
      Real.exp ((logp L.ret.p + L.ret.gap) / 2) := by
    rw [hexp_span]
    have h := mul_le_mul_of_nonneg_right hp_ge hs_pos.le
    linarith only [h]
  have hcoeff_le : 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
        Real.log 2 ≤
      2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log 2 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_div_iff₀ hlog2 hlog2]
    nlinarith only [htwo_sqrt_le, hC, hlog2, mul_pos hC hlog2,
      mul_nonneg (sub_nonneg.mpr htwo_sqrt_le) (mul_pos hC hlog2).le]
  exact ⟨hgen, hcor1, hcor2, hexp_span, htwo_sqrt_le, hcoeff_le⟩
