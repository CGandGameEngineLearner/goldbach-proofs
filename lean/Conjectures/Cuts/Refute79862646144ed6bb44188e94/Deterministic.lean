import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Pilot
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # Pathwise elimination of the moving slope

The inputs here are deterministic real sequences, fixed after sampling the
fields and the marked point. There is no independence assumption on that
point, the slope, the intercept, or the exceptional scales.
-/
open Filter
open scoped Topology

noncomputable section
namespace Peres

/-- The cone inequality on 89 percent of a shifted window. -/
def ConeWindows (b C : ℝ) (h g : ℕ → ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop,
    89 * J ≤ 100 * ((Finset.Ico J (2 * J)).filter
      (fun j => abs (h j - b * |g j|) ≤ C)).card

/-- A transverse approximation with a moving slope forces the limiting
line to be close on the scales where the cone inequality holds. -/
theorem one_scale {h g b C τ m w p v : ℝ}
    (hb : b ≤ 1/2) (hp : |p| ≤ b) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hsmall : |m-w| + |v-p| * (2*(C + |w| + τ)) ≤ τ/2)
    (hcone : abs (h - b * |g|) ≤ C)
    (herr : |m - g + p*h| ≤ τ/2) : |g - v*h - w| ≤ τ := by
  have hmw : |m-w| ≤ τ/2 := by
    linarith [show 0 ≤ |v-p| * (2*(C + |w| + τ)) by positivity]
  have hw : |w - g + p*h| ≤ τ := by
    rw [show w - g + p*h = m - g + p*h - (m-w) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hbnd := twoConstraints hb hp (le_refl |w|) hcone hw
  have hh : |h| ≤ 2*(C + |w| + τ) := by linarith [abs_nonneg g]
  rw [show g - v*h - w = ((m-w) - (m - g + p*h)) - (v-p)*h by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg (v-p))
  linarith [abs_sub (m-w) (m-g+p*h)]

/-- The exact finite counting step, using the same tolerance on the whole
window and permitting arbitrary exceptions to the cone bound. -/
theorem window_lower {J : ℕ} {h g p m : ℕ → ℝ} {b C τ v w : ℝ}
    (hJ : 0 < J) (hb : b ≤ 1/2) (hp : ∀ j, |p j| ≤ b)
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hsmall : ∀ j ≥ J, |m j-w| + |v-p j| * (2*(C + |w| + τ)) ≤ τ/2)
    (hcone : 89 * J ≤ 100 * ((Finset.Ico J (2*J)).filter
      (fun j => abs (h j - b * |g j|) ≤ C)).card)
    (hstrip : 2 * ((Finset.Ico J (2*J)).filter
      (fun j => |g j - v * h j - w| ≤ τ)).card < J) :
    τ/10 ≤ (∑ j ∈ Finset.Ico J (2*J), |m j - g j + p j * h j|) / (J : ℝ) := by
  let S := Finset.Ico J (2*J)
  let e : ℕ → ℝ := fun j => |m j - g j + p j * h j|
  let cone := S.filter fun j => abs (h j - b * |g j|) ≤ C
  let strip := S.filter fun j => |g j - v * h j - w| ≤ τ
  let bad := S.filter fun j => τ/2 < e j
  have hs : cone ⊆ strip ∪ bad := by
    intro j hj
    obtain ⟨hj, hgood⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_union.mpr
    by_cases he : τ/2 < e j
    · exact Or.inr (Finset.mem_filter.mpr ⟨hj, he⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hj, one_scale hb (hp j) hC hτ
        (hsmall j (Finset.mem_Ico.mp hj).1) hgood (not_lt.mp he)⟩)
  have hcnt : cone.card ≤ strip.card + bad.card :=
    (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change 89 * J ≤ 100 * cone.card at hcone
  change 2 * strip.card < J at hstrip
  have hc : J ≤ 5 * bad.card := by omega
  have hcr : (J : ℝ) ≤ 5 * (bad.card : ℝ) := by exact_mod_cast hc
  have hnum : (bad.card : ℝ) * (τ/2) ≤ ∑ j ∈ S, e j := by
    calc
      _ = ∑ _j ∈ bad, τ/2 := by simp
      _ ≤ ∑ j ∈ bad, e j := Finset.sum_le_sum fun j hj =>
        (Finset.mem_filter.mp hj).2.le
      _ ≤ ∑ j ∈ S, e j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (J : ℝ))).2
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hcr hτ.le]) hnum



/-- From convergent martingales and strip exclusion to a pointwise lower
bound for the mean transverse error, with no rate of convergence. -/
theorem eventual_error_lower
    {h g p m : ℕ → ℝ} {b C τ v w : ℝ} (hb : b ≤ 1/2)
    (hp : ∀ j, |p j| ≤ b) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hpv : Tendsto p atTop (𝓝 v)) (hmw : Tendsto m atTop (𝓝 w))
    (hcone : ConeWindows b C h g)
    (hstrip : ∀ᶠ J : ℕ in atTop, ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ (J:ℝ)^2 →
      2 * ((Finset.Ico J (2*J)).filter (fun j => |g j - v * h j - w| ≤ τ)).card < J) :
    ∀ᶠ J : ℕ in atTop,
      τ/10 ≤ (∑ j ∈ Finset.Ico J (2*J), |m j - g j + p j * h j|) / (J : ℝ) := by
  have hv : |v| ≤ 1 := by
    have : |v| ≤ b := le_of_tendsto hpv.abs (Eventually.of_forall hp)
    linarith
  have hx : Tendsto (fun k => |m k - w| + |v - p k| * (2 * (C + |w| + τ)))
      atTop (𝓝 0) := by
    simpa using ((hmw.sub (tendsto_const_nhds (x := w))).abs.add
      (((tendsto_const_nhds (x := v)).sub hpv).abs.mul_const (2 * (C + |w| + τ))))
  obtain ⟨k, hk⟩ := eventually_atTop.1
    (hx.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < τ/2)))
  obtain ⟨n, hn⟩ := exists_nat_gt |w|
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop k,
    eventually_ge_atTop n, hcone, hstrip] with J hj hjk hjn hc hs
  have hw : |w| ≤ (J:ℝ)^2 := by
    have hnJ : (n:ℝ) ≤ J := by exact_mod_cast hjn
    have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
    nlinarith
  exact window_lower hj hb hp hC hτ (fun j hjj => hk j (le_trans hjk hjj))
    hc (hs v w hv hw)

end Peres
end
