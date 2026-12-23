import Conjectures.TriangleLogSaving.Mbr10.Repair
import Conjectures.TriangleLogSaving.Mbr10.Loss

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

open AnalyticNumberTheory.RiemannZeta Rounding

def Witness (K : ℕ) (η : ℝ) (U : Finset ℕ) (z : ℕ → ℝ) :=
  ∃ x : ℕ → ℝ, (∀ i ∈ U, x i ∈ Set.Ico (ht K) (2*ht K) ∧ |x i-z i| ≤ 1/log (ht K)) ∧
    (∑ i ∈ U, moment K (x i)) = (∑ i ∈ U, moment K (z i)) ∧
    η/4 * target K ≤ |stat U (ht K) x - stat U (ht K) z|

theorem many (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ η : ℝ, 0 < η ∧ ∃ᶠ K : ℕ in atTop,
      Witness K η (pop Z (ht K)) (height Z) := by
  obtain ⟨d,B,c,hd,hd',hb,hc,hs⟩ := enough_sites Z rh
  obtain ⟨η,he,hg⟩ := fractional_spread hd hd' hb
  refine ⟨η,he,?_⟩
  have hh := tendsto_log_atTop.comp ht_tend
  apply (often_screened level_pos).mp
  filter_upwards [hs,hg,loss hb he,eventually_ge_atTop 2,
    hh.eventually (eventually_gt_atTop 1),hh.eventually (eventually_ge_atTop (100/c))]
    with K hs' hg' hu hk hl ha
  intro hscreen
  have ha' : 100 ≤ c * log (ht K) := (div_le_iff₀' hc).mp ha
  obtain ⟨S,R,h⟩ := hs' hscreen
  obtain ⟨y,hy,hr,hy',hg''⟩ := approximate h hd hd' hk hl.le hg'
  obtain ⟨x,hx,hx',hyx⟩ := repair h hk hl ha' hy hr hy'
  refine ⟨x,hx,hx',?_⟩
  let U := pop Z (ht K)
  have htri := abs_sub_le (stat U (ht K) y) (stat U (ht K) x) (stat U (ht K) (height Z))
  linarith only [htri,hg'',hyx,hu ℕ U h.count]



end MBR
end
