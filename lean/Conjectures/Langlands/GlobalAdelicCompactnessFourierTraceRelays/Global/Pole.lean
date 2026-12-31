import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! A one-sided regularized limit detects a simple meromorphic pole.
All comparisons take place away from the pole. A test factor need only
have a nonzero finite limit on the same approach. -/

noncomputable section
namespace LanglandsBCGlobal.Pole

open Filter Topology

def Simple (L : ℂ → ℂ) : Prop := meromorphicOrderAt L 1 = ((-1 : ℤ) : WithTop ℤ)

def step (s : ℂ) := s - 1

theorem stepAnalytic : AnalyticAt ℂ step 1 := analyticAt_id.sub analyticAt_const

theorem stepOrder : meromorphicOrderAt step 1 = 1 := by
  change meromorphicOrderAt (id ∘ (fun z : ℂ => z - 1)) 1 = 1
  rw [meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt, sub_self, meromorphicOrderAt_id]

variable {L : ℂ → ℂ} {α : Type*} {l : Filter α} [l.NeBot] {z : α → ℂ} {c : ℂ}

theorem shiftOrder (hm : MeromorphicAt L 1) :
    meromorphicOrderAt (L * step) 1 = 0 ↔ Simple L := by
  have e : ((-1 : ℤ) : WithTop ℤ) + 1 = 0 := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [meromorphicOrderAt_mul hm stepAnalytic.meromorphicAt, stepOrder]
  exact ⟨fun h => (WithTop.add_right_inj (by simp : (1 : WithTop ℤ) ≠ ⊤)).mp (h.trans e.symm),
    fun h => by rw [show meromorphicOrderAt L 1 = _ from h, e]⟩

theorem nonnegativeOfLimit (hz : Tendsto z l (𝓝[≠] (1 : ℂ)))
    (hc : Tendsto (fun t => L (z t)) l (𝓝 c)) : 0 ≤ meromorphicOrderAt L 1 := by
  by_contra! neg
  have hi := tendsto_norm_cobounded_atTop.comp
    ((tendsto_cobounded_of_meromorphicOrderAt_neg neg).comp hz)
  obtain ⟨t, h₁, h₂⟩ := ((hi.eventually (eventually_gt_atTop (‖c‖ + 1))).and
    (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))).exists
  exact lt_asymm h₁ h₂

theorem orderZero (hm : MeromorphicAt L 1) (hz : Tendsto z l (𝓝[≠] (1 : ℂ)))
    (hc : Tendsto (fun t => L (z t)) l (𝓝 c)) : meromorphicOrderAt L 1 = 0 ↔ c ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a, ha, hlim⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hm).mpr h
    exact (tendsto_nhds_unique hc (hlim.comp hz)).symm ▸ ha
  · intro ne
    rcases (nonnegativeOfLimit hz hc).eq_or_lt with eq | pos
    · exact eq.symm
    · exact (ne (tendsto_nhds_unique hc
        ((tendsto_zero_of_meromorphicOrderAt_pos pos).comp hz))).elim

theorem simpleIff (hm : MeromorphicAt L 1) (hz : Tendsto z l (𝓝[≠] (1 : ℂ)))
    {A : α → ℂ} {a : ℂ} (ha : Tendsto A l (𝓝 a)) (hu : a ≠ 0)
    (hc : Tendsto (fun t => (z t - 1) * (L (z t) * A t)) l (𝓝 c)) :
    Simple L ↔ c ≠ 0 := by
  have h : Tendsto (fun t => (L * step) (z t)) l (𝓝 (c / a)) := by
    apply (hc.div ha hu).congr'
    filter_upwards [ha.eventually (isOpen_ne.mem_nhds hu)] with t ht
    change (z t - 1) * (L (z t) * A t) / A t = L (z t) * (z t - 1)
    rw [← mul_assoc, mul_div_cancel_right₀ _ ht, mul_comm]
  rw [← shiftOrder hm, orderZero (hm.mul stepAnalytic.meromorphicAt) hz h,
    div_ne_zero_iff, and_iff_left hu]

end LanglandsBCGlobal.Pole
end

end LanglandsBCKit.GlobalInterfaces
