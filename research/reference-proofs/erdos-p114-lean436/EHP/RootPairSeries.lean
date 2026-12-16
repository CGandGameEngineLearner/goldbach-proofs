module

public import EHP.RootAverageSeries

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped BigOperators ComplexConjugate

namespace EHP

set_option maxHeartbeats 600000

/-- The full double coefficient series for the root average. The
congruence restriction is obtained before any absolute-value estimate. -/
theorem analytic_root_pair_hasSum (n : ℕ) [NeZero n] (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (q : ℂ) (hq : ‖q‖ < 1) :
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0)
      (((∑ ν : ZMod n, ‖H (q*ZMod.stdAddChar ν)‖^2 : ℝ) : ℂ)/(n : ℂ)) := by
  classical
  dsimp only
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  let f : ZMod n → ℕ → ℂ := fun ν j => (q*ZMod.stdAddChar ν)^j*a j
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hs (ν : ZMod n) : HasSum (f ν) (H (q*ZMod.stdAddChar ν)) := by
    apply analytic_taylor_hasSum_on_disk H r hr (hH.mono (closedBall_subset_ball hr1))
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hqr
  have hsc (ν : ZMod n) : HasSum (fun j => conj (f ν j)) (conj (H (q*ZMod.stdAddChar ν))) :=
    (hs ν).map (starRingEnd ℂ) continuous_star
  have hprod (ν : ZMod n) : HasSum (fun jk : ℕ × ℕ => f ν jk.1*conj (f ν jk.2))
      (H (q*ZMod.stdAddChar ν)*conj (H (q*ZMod.stdAddChar ν))) :=
    (hs ν).mul (hsc ν) (summable_mul_of_summable_norm (hs ν).summable.norm (hsc ν).summable.norm)
  have havg := (hasSum_sum (s := Finset.univ) (fun ν _ => hprod ν)).div_const (n : ℂ)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hc (j : ℕ) (ν : ZMod n) : (ZMod.stdAddChar ν : ℂ)^j =
      ZMod.stdAddChar ((j : ZMod n)*ν) := by
    simpa only [nsmul_eq_mul] using (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j ν).symm
  have hterm (jk : ℕ × ℕ) : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2))/(n : ℂ) =
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0 := by
    have he : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2)) =
        ((q^jk.1*a jk.1)*conj (q^jk.2*a jk.2)) *
          ∑ ν : ZMod n, ZMod.stdAddChar ((jk.1 : ZMod n)*ν)*
            conj (ZMod.stdAddChar ((jk.2 : ZMod n)*ν)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      simp only [f, mul_pow, hc, map_mul]
      ring
    rw [he, sum_stdAddChar_mul_conj]
    split_ifs <;> simp [hn]
  simp only [hterm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at havg
  exact havg

end EHP
