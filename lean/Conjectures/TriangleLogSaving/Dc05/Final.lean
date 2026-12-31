import Conjectures.TriangleLogSaving.Dc05.Wire
import Conjectures.TriangleLogSaving.Dc05.Nums
import Conjectures.TriangleLogSaving.Dc05.Cost
import Conjectures.TriangleLogSaving.Dc05.Vol
import Conjectures.TriangleLogSaving.Dc05.Prime
import Conjectures.TriangleLogSaving.Dc05.Exceptional

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

-- Logarithmic power estimate adapted from our DB09.
theorem scales (A : ℕ) : ∀ᶠ Y : ℕ in atTop, 100 ≤ log Y ∧ (log Y ^ A)^4 ≤ Y := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(A*4)) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hl.eventually (eventually_ge_atTop 100),
    tendsto_natCast_atTop_atTop.eventually hh] with y hy hi
  change 100 ≤ log y at hy
  have ht : 0 ≤ log y := by linarith
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (show (0:ℝ) ≤ y by positivity), abs_of_nonneg (pow_nonneg (pow_nonneg ht A) 4), pow_mul]
    using And.intro hy hi

theorem abundant (ρ : ℝ) (hr : 0 < ρ) : ∀ᶠ Z : ℕ in atTop, 100 ≤ log Z ∧
    ∀ {N D : ℕ} {X V d δ : ℝ}, Geo Z N D X V d δ → Nice Z N → Price Z N D X V d δ ρ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [scales 11,prime,hl.eventually (eventually_ge_atTop (256/ρ))] with Z hz hp hρ
  refine ⟨hz.1,?_⟩
  intro N D X V d δ g hn
  refine ⟨(logs g g.pos le_rfl le_rfl g.pos le_rfl).1,?_⟩
  intro a b c ha hab hb hc hc'
  obtain ⟨_,hw,hv⟩ := volume g ha hab hb hc hc'
  have ht : log Z ^ 11 ≤ V/2 := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (by linarith [g.wide]) (hz.2.trans g.big)
  have hρ' : 256 ≤ ρ * log Z := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hρ
  exact nums g.large hr hρ' g.vp (by linarith [g.gap,g.wide]) g.prod (tone g)
    g.lower hw (normalized g ha hab hb hc hc') (charged g hn hp hz.2 ha hab hb hc hc') hv

theorem enough (ρ : ℝ) (hr : 0 < ρ) (H : ℕ) (hH : 1 ≤ H) :
    ∀ᶠ K : ℕ in atTop, let Y := 8^K
    (∀ Z : ℕ, Y ≤ Z → 100 ≤ log Z ∧
      ∀ {N D : ℕ} {X V d δ : ℝ}, Geo Z N D X V d δ → Nice Z N → Price Z N D X V d δ ρ) ∧
    let good := fun N : ℕ => ∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Nice Z N
    (((Ico Y (2*Y)).filter (fun N => Even N ∧ ¬good N)).card:ℝ) ≤ Y/(log Y)^H := by
  obtain ⟨y,hy⟩ := eventually_atTop.mp (abundant ρ hr)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8:ℕ))
  filter_upwards [ht.eventually (eventually_ge_atTop y),ht.eventually (exceptional H hH)] with K hY hh
  exact ⟨fun Z hz => hy Z (hY.trans hz),hh⟩

end Wdg
