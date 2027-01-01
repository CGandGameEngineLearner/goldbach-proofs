
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.RationalData

/-! Boundary nonvanishing. The integer inequality alone permits equality when
the doubled translate has a pole. We exclude this using the reduced rational
function and even prime-power moments. No evaluation at a pole is used. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Filter Topology

variable {V J : Type*} [Fintype J] {a : V → Roots} {q : V → ℝ} {L : ℂ → ℂ}

theorem analytic_order_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (h : f 1 ≠ 0) :
    meromorphicOrderAt f 1 = 0 :=
  (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hf.meromorphicAt).mp
    ⟨_, h, hf.continuousAt.continuousWithinAt.tendsto⟩

namespace RationalData
variable (R : RationalData a L J) (B : Boundary L)

theorem order_identity (t : ℝ) :
    (B.ord t : WithTop ℤ) + meromorphicOrderAt (rationalDen R.D t) 1 =
      meromorphicOrderAt (numerator R.root R.D t) 1 := by
  have hm := (analytic_den R.D t).meromorphicAt
  rw [← B.order, ← meromorphicOrderAt_mul (B.mero t) hm]
  apply meromorphicOrderAt_congr
  apply germ_unique ((B.mero t).mul hm) (analytic_num _ _ _).meromorphicAt
  filter_upwards [self_mem_nhdsWithin] with σ hσ using R.factor t σ hσ

theorem pole_rotation (t : ℝ) (hp : B.ord t < 0) : rotation R.D t = 1 := by
  apply den_zero R.size
  by_contra h
  have e := R.order_identity B t
  rw [analytic_order_zero (analytic_den _ _) h, add_zero] at e
  have hn := (analytic_num R.root R.D t).meromorphicOrderAt_nonneg
  rw [← e, WithTop.coe_nonneg] at hn
  exact hp.not_ge hn

theorem zero_root (t : ℝ) (hz : 0 < B.ord t) : ∃ j, R.root j * rotation R.D t = R.D := by
  have h : numerator R.root R.D t 1 = 0 := by
    by_contra he
    have e := R.order_identity B t
    rw [analytic_order_zero (analytic_num _ _ _) he] at e
    have hpos : 0 < (B.ord t : WithTop ℤ) + meromorphicOrderAt (rationalDen R.D t) 1 := add_pos_of_pos_of_nonneg (WithTop.coe_pos.mpr hz) (analytic_den _ _).meromorphicOrderAt_nonneg
    exact hpos.ne' e
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨j, ?_⟩
  rw [parameter_one R.size, ← mul_div_assoc] at hj
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one R.size).ne')).mp
    (sub_eq_zero.mp hj).symm

include R in
theorem exceptional (t : ℝ) (hp : B.ord (2*t) < 0) : B.ord t ≤ 0 := by
  by_contra! hz
  obtain ⟨j, hj⟩ := R.zero_root B t hz
  have he := R.pole_rotation B _ hp
  rw [rotation_double] at he
  rcases eq_or_eq_neg_of_sq_eq_sq (rotation R.D t) 1 (by simpa using he) with h | h
  · rw [h, mul_one] at hj
    exact R.reduced j hj
  · rw [h, mul_neg_one] at hj
    exact R.no_negative_root j (neg_eq_iff_eq_neg.mp hj)

end RationalData

theorem nonvanishing (E : Euler q a a L) (B : Boundary L) (R : RationalData a L J)
    (t : ℝ) : meromorphicOrderAt (shift L t) 1 ≤ 0 := by
  rw [B.order, ← WithTop.coe_zero, WithTop.coe_le_coe]
  by_contra! hz
  obtain ⟨_, he⟩ := exceptional_only (B.pole_bound E t) (B.simple _) hz
  exact hz.not_ge (R.exceptional B t (by omega))

theorem nonvanishing_regular (E : Euler q a a L) (B : Boundary L) (R : RationalData a L J)
    (t : ℝ) (hc : ContinuousAt (shift L t) 1) : L (1 + t * Complex.I) ≠ 0 := by
  have h := nonvanishing E B R t
  rw [B.order, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
  exact B.nonzero_at_regular t h hc

/-- Restore bad factors regular and nonzero at the boundary. -/
theorem restore_places {M bad : ℂ → ℂ}
    (E : Euler q a a L) (B : Boundary L) (R : RationalData a L J) (t : ℝ)
    (he : shift M t =ᶠ[𝓝[≠] (1 : ℂ)] (shift L t * shift bad t))
    (ha : AnalyticAt ℂ (shift bad t) 1) (hn : shift bad t 1 ≠ 0) :
    meromorphicOrderAt (shift M t) 1 ≤ 0 := by
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul (B.mero t) ha.meromorphicAt,
    analytic_order_zero ha hn, add_zero]
  exact nonvanishing E B R t

end LanglandsAutomorphic.GL2Global
