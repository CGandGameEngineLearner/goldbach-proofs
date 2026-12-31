import Conjectures.TriangleLogSaving.Gp01.Linear
import Conjectures.TriangleLogSaving.Gp01.Fit
import Conjectures.TriangleLogSaving.Gp01.CubeLaw
import Conjectures.TriangleLogSaving.Gp01.Shell

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

open scoped Topology

theorem coneLaw (a r c d : ℝ) (ha : 0 < a) (hr : 1/2 ≤ r) (hr2 : r ≤ 2)
    (hc : 1/4 ≤ c) (h : c < d) (hd : d ≤ 1) :
    Tendsto (fun x : ℕ => factor a x * (cone a r c d x).card)
      atTop (𝓝 (r^2 * (d^2-c^2))) := by
  apply closeLimit (g := mainMass r c d)
  · have H := (cubeLaw c d hc h hd).const_mul (4*r^2)
    rw [show 4*r^2*((d^2-c^2)/4) = r^2*(d^2-c^2) by ring] at H
    exact H
  intro ε he
  obtain ⟨δ,hδ,hi⟩ := inside ε he
  filter_upwards [fit a r c d δ ha hr hr2 hc h hd hδ, eventually_gt_atTop 1] with x hx hx'
  have hl := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx')
  apply linear _ _ _ _ _ x hx'
  intro p hp
  obtain ⟨hp1,hw,hb,hq,hz⟩ := hx p hp
  exact hi p _ _ _ _ hp1 (by positivity) hl.le hw rfl hb hq hz

theorem result (a : ℝ) (ha : 0 < a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, |factor a x * (pairs a x).card - 3/4| < ε := by
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, 3/4 - ε < (1-t)^2 * ((1-t)^2 - (1/2)^2) := by
    have hc : ContinuousWithinAt (fun t : ℝ => (1-t)^2 * ((1-t)^2 - (1/2)^2)) (Set.Ioi 0) 0 :=
      by fun_prop
    exact hc.eventually (lt_mem_nhds (by dsimp; linarith))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, (1+t)^2 * (1^2 - (1/2-t)^2) < 3/4 + ε := by
    have hc : ContinuousWithinAt (fun t : ℝ => (1+t)^2 * (1^2 - (1/2-t)^2)) (Set.Ioi 0) 0 :=
      by fun_prop
    exact hc.eventually (gt_mem_nhds (by dsimp; linarith))
  obtain ⟨t,ht,h1,h2,h3⟩ := ((eventually_mem_nhdsWithin).and (hl.and (hu.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)))))).exists
  change 0 < t at ht
  have hLo := coneLaw a (1-t) (1/2) (1-t) ha (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  have hUp := coneLaw a (1+t) (1/2-t) 1 ha (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl
  filter_upwards [shells a t ha ht h3,hLo.eventually (lt_mem_nhds h1),
    hUp.eventually (gt_mem_nhds h2), eventually_gt_atTop 1] with x hs hL hU hx
  have hf : 0 ≤ factor a x := by
    have := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
    unfold factor
    positivity
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, add_comm (-ε), add_comm ε]
  exact ⟨lt_of_lt_of_le hL (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.1) hf),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.2) hf) hU⟩

end ConeM
