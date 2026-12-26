import Conjectures.TriangleLogSaving.Bh03.Assemble
import Conjectures.TriangleLogSaving.Bh03.Alpha
import Conjectures.TriangleLogSaving.Bh03.Axis
import Conjectures.TriangleLogSaving.Bh03.Combine
import Conjectures.TriangleLogSaving.Bh03.Order

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26

private theorem sample_prime {P : ℕ → Bool} {α : ℝ} (hs : SampleBound P α) :
    ExpSmall (fun u => primeMass P α u - mass P α u / 10) := by
  obtain ⟨m,K,h,hK,hf⟩ := hs
  obtain ⟨η,C,hη,hC,hcomb⟩ := combine_finite m K hK.le
  obtain ⟨E,hE,he⟩ := hf η hη
  have he1 : ∀ᶠ u : ℝ in atTop, E u ≤ 1 := by
    obtain ⟨κ,hκ,hκ'⟩ := hE
    filter_upwards [hκ', eventually_ge_atTop (0:ℝ)] with u hu hu'
    exact hu.trans <| Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hκ.le) hu')
  refine (hE.const_mul (mul_nonneg hC.le (by norm_num : (0:ℝ) ≤ 2))).mono ?_
  filter_upwards [he,he1,grid_large] with u hu hu' hgrid
  obtain ⟨hE₀,hY,G,hG,hg⟩ := hu
  have hi : primeMass P α u ≤ mass P α u/10+C*(E u+E u^2) :=
    hcomb (N u) (T u) hgrid.1 hgrid.2 G hG.1 hG.2 (X P α u)
      (fun j => Y P α u (j*h)) (E u) hE₀ hY hg
  have hsq : E u + E u^2 ≤ 2*E u := by nlinarith only [hE₀,hu']
  linarith only [hi,mul_le_mul_of_nonneg_left hsq hC.le]

private theorem sample_contradiction {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (ha : ExpSmall (signedMass P α)) (hi : HighInput P α) : False := by
  have hA := mass_prime edge hα ha
  have hB := sample_prime (sample_bound edge hα (packet_shift edge hi))
  apply mass_not_small edge hα
  refine ((hA.add (hB.const_mul (by norm_num : (0:ℝ) ≤ 8))).const_mul
    (by norm_num : (0:ℝ) ≤ 5)).mono ?_
  filter_upwards with u
  apply le_of_eq
  ring

theorem theorem_of_high (P : ℕ → Bool) (θ C : ℝ) (hθ : θ < 1/4) (hr : Regular P θ C)
    (hh : ∀ α : ℝ, Edge P α → 2*θ < α → HighInput P α) : minCond P θ := by
  obtain ⟨α,edge⟩ := edge_exists P
  rcases le_or_gt α (2*θ) with hu|hu
  · intro s hs
    exact same_order hθ hr edge s (by linarith only [hr.1,hs]) (hu.trans_lt hs)
  · exact False.elim (sample_contradiction edge (by linarith only [hr.1,hu])
      (axis_small hθ hr edge hu) (hh α edge hu))

end BH26
