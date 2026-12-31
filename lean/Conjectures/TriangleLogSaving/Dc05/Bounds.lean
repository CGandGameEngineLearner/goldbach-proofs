import Conjectures.TriangleLogSaving.Dc05.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

variable {Z N D : ℕ} {X V d δ : ℝ}

theorem framed (g : Geo Z N D X V d δ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    7/8*V ≤ pside V b ∧ pside V b ≤ pside V a ∧ pside V a ≤ V ∧
    d ≤ qbot D ∧ qbot D ≤ d+2 ∧ qbot D ≤ qtop D d c ∧ qtop D d c ≤ 8/7*d := by
  have hv := g.vp
  have hd : 100 ≤ d := by linarith [g.wide,g.gap]
  have hi : qbot D ≤ d+2 := by unfold qbot; linarith [g.high]
  refine ⟨?_,?_,?_,?_,hi,le_max_left _ _,max_le ?_ ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ex (ha.trans hab) (hb.trans g.tiny)).2.2.1 hv.le
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hv.le
  · exact mul_le_of_le_one_right hv.le (exp_le_one_iff.mpr (by linarith))
  · unfold qbot; linarith [g.low]
  · linarith
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ex hc (hc'.trans g.tiny)).2.1 (by linarith)

theorem cap (g : Geo Z N D X V d δ) :
    V < Z ∧ 8/7*d < Z ∧ 0 < X := by
  have hv := g.wide
  have hd := g.gap
  have hN : (8:ℝ)*N ≤ 9*Z := by exact_mod_cast g.zn
  rw [g.half,← g.prod] at hN
  rw [← g.prod]
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem pcube (g : Geo Z N D X V d δ) {p : ℕ} (hp : p.Prime)
    (hs : pside V δ ≤ p) : N < p^3 := by
  have h1 : (N:ℝ) ≤ p^3 := by
    rw [← g.cube]
    exact pow_le_pow_left₀ (mul_pos g.vp (exp_pos _)).le hs 3
  have hn : N ≤ p^3 := by exact_mod_cast h1
  have ht := (framed g g.pos le_rfl le_rfl g.pos le_rfl).1
  have h2 : (2:ℝ) < p := by linarith [g.wide]
  have ho := hp.odd_of_ne_two (ne_of_gt (by exact_mod_cast h2 : 2 < p))
  exact hn.lt_of_ne fun h => (Nat.not_even_iff_odd.mpr (ho.pow (n := 3))) (h ▸ g.even)

end Wdg
