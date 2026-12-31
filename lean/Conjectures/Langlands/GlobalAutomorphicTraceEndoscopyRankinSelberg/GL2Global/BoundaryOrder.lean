
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.Positivity
import Mathlib.Analysis.Meromorphic.Order

/-! Orders at the boundary are orders of meromorphic germs. Evaluation of a
totalized function at a pole is immaterial. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Filter Topology

theorem approach_one : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (Complex.continuous_ofReal.continuousWithinAt
    (s := Set.Ioi 1) (x := 1)).tendsto, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact show (x : ℂ) ≠ 1 by exact_mod_cast (ne_of_gt (show 1 < x from hx))

/-- Equality on a real right half-interval determines the germ, even at a pole. -/
theorem germ_unique {f g : ℂ → ℂ} (hf : MeromorphicAt f 1) (hg : MeromorphicAt g 1)
    (e : ∀ᶠ x : ℝ in 𝓝[>] 1, f x = g x) : f =ᶠ[𝓝[≠] (1 : ℂ)] g := by
  rcases (hf.sub hg).eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h] with z hz using sub_eq_zero.mp hz
  · obtain ⟨x, hx, hx'⟩ := ((approach_one.eventually h).and e).exists
    exact (hx (sub_eq_zero.mpr hx')).elim

theorem order_le_of_lower {f : ℂ → ℂ} (h : ∀ x : ℝ, 1 < x → 1 ≤ ‖f x‖) :
    meromorphicOrderAt f 1 ≤ 0 := by
  by_contra! he
  have ht := ((tendsto_zero_of_meromorphicOrderAt_pos he).comp approach_one).norm
  have ho : 1 ≤ ‖(0 : ℂ)‖ := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with x hx using h x hx)
  norm_num at ho

variable {V : Type*} {q : V → ℝ} {a : V → Roots} {L : ℂ → ℂ}

theorem Euler.ne_zero (h : Euler q a a L) (t σ : ℝ) (hσ : 1 < σ) : shift L t σ ≠ 0 := by
  intro e
  have hb := h.bound t σ hσ
  norm_num [test341, e] at hb

/-- A boundary continuation with actual finite integer orders. The field `simple`
bounds pole multiplicities, and does not assert nonvanishing. -/
structure Boundary (L : ℂ → ℂ) where
  mero : ∀ t, MeromorphicAt (shift L t) 1
  ord : ℝ → ℤ
  order : ∀ t, meromorphicOrderAt (shift L t) 1 = (ord t : WithTop ℤ)
  simple : ∀ t, -1 ≤ ord t
  pole : ord 0 = -1

def boundaryOf (h : Euler q a a L) (hm : ∀ t, MeromorphicAt (shift L t) 1)
    (hs : ∀ t, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (shift L t) 1)
    (hp : meromorphicOrderAt L 1 = ((-1 : ℤ) : WithTop ℤ)) : Boundary L := by
  have hn (t : ℝ) : meromorphicOrderAt (shift L t) 1 ≠ ⊤ := by
    intro e
    obtain ⟨x, hx, he⟩ := ((approach_one.eventually
      (meromorphicOrderAt_eq_top_iff.mp e)).and self_mem_nhdsWithin).exists
    exact h.ne_zero t x he hx
  let o (t : ℝ) := (meromorphicOrderAt (shift L t) 1).untop (hn t)
  have ho (t : ℝ) : meromorphicOrderAt (shift L t) 1 = (o t : WithTop ℤ) :=
    (WithTop.coe_untop _ _).symm
  refine ⟨hm, o, ho, fun t => WithTop.coe_le_coe.mp ((hs t).trans_eq (ho t)), ?_⟩
  apply WithTop.coe_injective
  rw [← ho, show shift L 0 = L by funext s; simp [shift], hp]

theorem Boundary.order341 (B : Boundary L) (t : ℝ) :
    meromorphicOrderAt (test341 L t) 1 =
    ((3 * B.ord 0 + 4 * B.ord t + B.ord (2*t) : ℤ) : WithTop ℤ) := by
  unfold test341
  rw [meromorphicOrderAt_mul (((B.mero 0).pow 3).mul ((B.mero t).pow 4)) (B.mero _),
    meromorphicOrderAt_mul ((B.mero 0).pow 3) ((B.mero t).pow 4),
    meromorphicOrderAt_pow (B.mero 0), meromorphicOrderAt_pow (B.mero t)]
  simp only [B.order, WithTop.coe_add, WithTop.coe_mul, WithTop.coe_ofNat, Nat.cast_ofNat]

theorem Boundary.pole_bound (B : Boundary L) (h : Euler q a a L) (t : ℝ) :
    -3 + 4 * B.ord t + B.ord (2*t) ≤ 0 := by
  have hb := order_le_of_lower (h.bound t)
  rw [B.order341, ← WithTop.coe_zero, WithTop.coe_le_coe, B.pole] at hb
  omega

theorem exceptional_only {m n : ℤ} (h : -3 + 4*m + n ≤ 0) (hn : -1 ≤ n) (hm : 0 < m) :
    m = 1 ∧ n = -1 := by omega

theorem Boundary.regular_double (B : Boundary L) (h : Euler q a a L) (t : ℝ)
    (hd : 0 ≤ B.ord (2*t)) : B.ord t ≤ 0 := by
  have := B.pole_bound h t
  omega

theorem Boundary.nonzero_at_regular (B : Boundary L) (t : ℝ) (ho : B.ord t ≤ 0)
    (hc : ContinuousAt (shift L t) 1) : L (1 + t * Complex.I) ≠ 0 := by
  have hn := ((B.mero t).analyticAt hc).meromorphicOrderAt_nonneg
  rw [B.order, ← WithTop.coe_zero, WithTop.coe_le_coe] at hn
  have h0 := B.order t
  rw [le_antisymm ho hn, WithTop.coe_zero] at h0
  obtain ⟨c, hne, ht⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (B.mero t)).mpr h0
  change shift L t 1 ≠ 0
  rw [tendsto_nhds_unique hc.continuousWithinAt.tendsto ht]
  exact hne

end LanglandsAutomorphic.GL2Global
