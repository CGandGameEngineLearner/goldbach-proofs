import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

open Conjectures.Bsd.LowerSeedBridgeV1.Core
open Conjectures.Bsd.BridgeLowerMega

theorem Conjectures.Bsd.LowerLsTorsionIndepBridge : (Conjectures.Bsd.LowerSeedBridgeV1.Core.LsTorsionIndepBridge) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G ι _ _ p
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro h v hv i
      have hz : IsOfFinAddOrder (∑ j, v j • p j) := by rw [hv]; simp
      exact congrFun (h v hz) i
    · intro h v hv
      obtain ⟨n,hn,he⟩ := hv.exists_nsmul_eq_zero
      have hsum : ∑ i, ((n:ℤ) * v i) • p i = 0 := by
        simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul]
        exact he
      funext i
      exact (mul_eq_zero.mp (h _ hsum i)).resolve_left (by positivity)
  · intro a b k P hP
    refine ⟨1, fun _ => 200 * ((k:ℚ)+1), by norm_num, ?_, P, 0, 1, ?_⟩
    · intro i
      push_cast
      nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    · intro w hw h
      rw [hP w hw] at h
      simp at h
  · intro G H ι _ _ _ e p hp
    rw [Fintype.linearIndependent_iff] at hp ⊢
    intro v hv
    apply hp v
    apply e.injective
    simpa only [map_sum, map_zsmul, map_zero, Function.comp_apply] using hv
