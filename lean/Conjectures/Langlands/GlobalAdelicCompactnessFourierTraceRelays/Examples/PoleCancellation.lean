import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Residues

namespace LanglandsBCKit.GlobalInterfaces

/-! A vanishing local test factor can turn a double pole into a simple
one. In particular the nonzero local limit in the pole test is essential. -/

noncomputable section
namespace LanglandsBCGlobal.Examples

open Filter Topology Pole

theorem modelSimple : Simple step⁻¹ := by
  apply (simpleIff stepAnalytic.meromorphicAt.inv approach
    (tendsto_const_nhds (x := (1 : ℂ))) one_ne_zero (c := 1) ?_).mpr one_ne_zero
  apply tendsto_const_nhds.congr'
  filter_upwards [approach.eventually self_mem_nhdsWithin] with t ht
  change 1 = ((t : ℂ) - 1) * (((t : ℂ) - 1)⁻¹ * 1)
  rw [mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr (show (t : ℂ) ≠ 1 from ht))]

theorem cancellation :
    ∃ L A : ℂ → ℂ, MeromorphicAt L 1 ∧ AnalyticAt ℂ A 1 ∧ A 1 = 0 ∧
      Simple (L * A) ∧ ¬ Simple L := by
  let L := (step⁻¹)^2
  have hm : MeromorphicAt L 1 := stepAnalytic.meromorphicAt.inv.pow 2
  have eq : L * step =ᶠ[𝓝[≠] (1 : ℂ)] step⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : step t ≠ 0 := sub_ne_zero.mpr (show t ≠ 1 from ht)
    change (step t)⁻¹ ^ 2 * step t = (step t)⁻¹
    rw [pow_two, mul_assoc, inv_mul_cancel₀ h, mul_one]
  have p : Simple (L * step) := (meromorphicOrderAt_congr eq).trans modelSimple
  refine ⟨L, step, hm, stepAnalytic, sub_self _, p, fun h => ?_⟩
  have he := ((shiftOrder hm).mpr h).symm.trans p
  exact (by decide : (0 : WithTop ℤ) ≠ ((-1 : ℤ) : WithTop ℤ)) he

end LanglandsBCGlobal.Examples
end

end LanglandsBCKit.GlobalInterfaces
