import Conjectures.TriangleLogSaving.Dc09.Mesh
import Conjectures.TriangleLogSaving.Dc09.Factor

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

theorem psize (g : Region K Z N D X V d δ u) :
    0 < pitch K ∧ pitch K*(K:ℝ)^2 = H ∧ pitch K*(K:ℝ) ≤ u/100 ∧
    1 ≤ wid K u*(log Z)^3 ∧ 0 < wid K u ∧ wid K u ≤ pitch K/2 := by
  have h := g.k
  have hk : 1000000 ≤ (K:ℝ) := by exact_mod_cast h
  have hk0 : 0 < (K:ℝ) := by linarith
  have hu := g.up
  have us := g.us
  have t : 1/2 ≤ H ∧ H ≤ 1 := by
    unfold H
    constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
  have hp : 0 < pitch K := div_pos (by linarith) (sq_pos_of_pos hk0)
  have he : pitch K*(K:ℝ)^2 = H := div_mul_cancel₀ _ (by positivity)
  have hw : pitch K/4 ≤ wid K u := by
    unfold wid
    nlinarith
  refine ⟨hp,he,?_,?_,by linarith,by unfold wid; nlinarith⟩
  · apply le_of_mul_le_mul_right _ hk0
    linarith [g.roomK]
  · have ht : pitch K/4*(K:ℝ)^3 ≤ wid K u*(log Z)^3 := by
      exact mul_le_mul hw (pow_le_pow_left₀ hk0.le g.l _) (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right t.1 hk0.le,congrArg (· * (K:ℝ)) he]

theorem sizeN (g : Region K Z N D X V d δ u) :
    1000*K ≤ u^2*edgeN K δ ∧ (edgeN K δ:ℝ) ≤ u*(K:ℝ)^2 ∧
    (edgeN K δ:ℝ)*pitch K ≤ δ ∧ (1-u)*δ ≤ (edgeN K δ:ℝ)*pitch K := by
  obtain ⟨hp,he,ha,-⟩ := psize g
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by have := g.k;omega)
  have hkp : 0 < (K:ℝ) := by linarith
  have ht : 1/2 ≤ H := by unfold H; linarith [log_two_gt_d9]
  have hu := g.up
  have us := g.us
  let M := ⌊δ / pitch K⌋₊
  have hd := g.pos
  have hl : (edgeN K δ:ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
  have hr : (M:ℝ) ≤ (edgeN K δ:ℝ) + 1 := by
    exact_mod_cast show M ≤ M-1+1 by omega
  have h1 := (le_div_iff₀ hp).mp (hl.trans (Nat.floor_le (div_nonneg hd hp.le)))
  have h2 : δ ≤ ((edgeN K δ:ℝ)+2)*pitch K :=
    (div_le_iff₀ hp).mp (by linarith [show δ / pitch K < (M:ℝ)+1 from Nat.lt_floor_add_one _])
  have h3 : pitch K ≤ u/100 := by nlinarith
  have h4 : 10^6 ≤ u*δ*(K:ℝ) := by
    refine g.roomD.trans ?_
    gcongr
    nlinarith
  have h5 : 2*pitch K ≤ u*δ := by
    apply le_of_mul_le_mul_right _ hkp
    linarith
  have h6 : (1-u)*δ ≤ (edgeN K δ:ℝ)*pitch K := by linarith
  refine ⟨?_, ?_, h1,h6⟩
  · apply le_of_mul_le_mul_right _ hp
    have hc := mul_le_mul_of_nonneg_left h6 (sq_nonneg u)
    have ht1 := mul_le_mul_of_nonneg_right g.roomD (show 0 ≤ 1-u by linarith)
    have ht2 : 1000*pitch K*(K:ℝ)^2 ≤ 1000 := by linarith [show H ≤ 1 by unfold H; linarith [log_two_lt_d9]]
    apply le_of_mul_le_mul_right _ hkp
    linarith [mul_le_mul_of_nonneg_right hc hkp.le]
  · apply le_of_mul_le_mul_right _ hp
    nlinarith [congrArg (u * ·) he, g.small]

end Dike
