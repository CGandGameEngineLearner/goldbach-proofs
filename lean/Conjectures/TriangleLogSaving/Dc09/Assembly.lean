import Conjectures.TriangleLogSaving.Da09.Flow
import Conjectures.TriangleLogSaving.Dc09.Realize
import Conjectures.TriangleLogSaving.Dc09.Charge
import Conjectures.TriangleLogSaving.Dc09.Exchange
import Conjectures.TriangleLogSaving.Dc09.Roof
import Conjectures.TriangleLogSaving.Dc09.Floor
import Conjectures.TriangleLogSaving.Dc09.Peak

-- Uses our earlier verified DA09 layered cut theorem and DC06 prime averages.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem realize (g : Region K Z N D X V d δ u) {t : ℕ}
    (ht : t = flowAsk K N X δ u) (hp : 0 < t) : hit N K D t := by
  have hc := sizeN g
  subst t
  obtain ⟨R,hr,hf⟩ := Lad.layers (2*K) (arcs K Z N V d δ u) (flowAsk K N X δ u)
    (fun U h0 hn => charge g U h0 hn hc.1 hc.2.1 (allOK g) (payCell g U))
  exact exchange g hp (floorNum g).1 R hr hf

theorem estimate : Estimate := by
  intro K Z N D X V d δ u g hd
  have hk := g.k
  have hnr : 0 < normC K N X := by
    have hL : 0 < lengthL K := by
      unfold lengthL
      rw [← g.base]
      linarith [g.large]
    exact div_pos (mul_pos (by linarith [g.one]) g.posX) (by positivity)
  have hopt : 0 ≤ opt (K*δ^2) ∧ opt (K*δ^2) ≤ 1 := by
    constructor
    · unfold opt
      positivity
    · exact min_le_of_right_le (by
        have hu : H ≤ 1 := by unfold H; linarith [log_two_lt_d9]
        have hl : 0 ≤ H := by unfold H; linarith [log_two_gt_d9]
        nlinarith)
  change |val K N ((range (N+1)).sup (fun t => if hit N K ((2^(K-1)*(N/2)-1).sqrt+1) t then t else 0)) X -
      opt (K*δ^2)| ≤ 100*u
  rw [← hd]
  let f := fun t => if hit N K D t then t else 0
  let s := range (N+1)
  have hval : Monotone fun t => val K N t X := by
    intro a b hab
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)) hnr.le
  apply abs_le.mpr
  constructor
  · have ha := floorNum g
    apply neg_le_sub_iff_le_add.mpr
    let k := flowAsk K N X δ u
    have hle : k ≤ s.sup f := by
      by_cases hp : 0 < k
      · have hg : (gold N).card ≤ N := by
          refine (card_le_card (show gold N ⊆ Icc 1 N by
            intro p h
            simp only [gold, fine, mem_filter] at h
            exact h.1.1.1.1)).trans ?_
          rw [Nat.card_Icc]
          omega
        have hm : k ∈ s := mem_range.mpr (Nat.lt_succ_of_le (ha.1.trans hg))
        have hr : k = f k := by simp [f, realize g (t := k) rfl hp]
        exact hr.le.trans (le_sup hm)
      · omega
    have hfinal : opt (K*δ^2) - 100*u ≤ val K N (s.sup f) X := ha.2.trans (hval hle)
    linarith
  · obtain ⟨j,_,hj⟩ := exists_mem_eq_sup s (show s.Nonempty from ⟨0, mem_range.mpr (by omega)⟩) f
    change val K N (s.sup f) X - _ ≤ _
    rw [hj]
    unfold f
    split
    next h => nlinarith [roof g h, g.up]
    next => simp only [val,Nat.cast_zero,zero_mul,zero_div]; linarith [g.up]

end Dike
