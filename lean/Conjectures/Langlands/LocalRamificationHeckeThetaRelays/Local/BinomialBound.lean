import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionOrbit
import Mathlib.Data.Nat.Multiplicity

namespace LanglandsBCKit.LocalInterfaces

/-! On the open unit ball, the mixed terms of the residue power
are strictly smaller than the linear part of the division polynomial.
The estimate uses divisibility in the base ring, even when the
extension has much larger ramification index. -/

noncomputable section
namespace LanglandsBCLocal.Local

open ValuativeRel Finset

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E]
  [Algebra K E] [(valuation K).HasExtension (valuation E)] {π : K}

theorem divisibleChoose (hπ : valuation K π = uniformizer K)
    {i : ℕ} (hi : i ≠ 0) (hu : i < residueSize K) :
    valuation E ((residueSize K).choose i : E) ≤ valuation E (algebraMap K E π) := by
  rw [← map_natCast (algebraMap K E),Valuation.HasExtension.val_map_le_iff (valuation K) (valuation E),hπ,
    le_uniformizer_iff]
  let _ := Fintype.ofFinite (residueField K)
  let c := (residueSize K).choose i
  have he : IsLocalRing.residue (integers K) (c : integers K) = 0 := by
    rw [map_natCast]
    obtain ⟨p,hp,n,prime,hn⟩ := FiniteField.card' (residueField K)
    have hq : residueSize K = p ^ (n : ℕ) := Nat.card_eq_fintype_card.trans hn
    rw [CharP.cast_eq_zero_iff (residueField K) p]
    rw [hq] at hu
    unfold c
    rw [hq]
    exact prime.dvd_choose_pow hi hu.ne
  simpa only [Subring.coe_natCast] using (residueZero K _).mp he

theorem binomialBound (hπ : valuation K π = uniformizer K)
    {a b : E} (ha : valuation E a < 1) (hb : valuation E b ≤ 1) (hn : b ≠ 0) :
    valuation E ((b+a)^residueSize K - a^residueSize K - b^residueSize K) <
      valuation E (algebraMap K E π) * valuation E b := by
  have hq := residueSizeGt K
  have hv := (valuation E).pos_iff.mpr hn
  have hp : 0 < valuation E (algebraMap K E π) := by
    apply (valuation E).pos_iff.mpr
    apply (map_ne_zero_iff _ (algebraMap K E).injective).mpr
    intro e
    rw [e,map_zero] at hπ
    exact uniformizer_ne_zero hπ.symm
  let f := fun i => b ^ i * a ^ (residueSize K - i) * ((residueSize K).choose i : E)
  have split : (b+a)^residueSize K = ((∑ i ∈ range (residueSize K - 1), f (i+1)) +
      a^residueSize K) + b^residueSize K := by
    rw [add_pow,sum_range_succ]
    have he : (∑ i ∈ range (residueSize K), f i) =
        (∑ i ∈ range (residueSize K - 1), f (i+1)) + f 0 := by
      simpa only [Nat.sub_add_cancel hq.le] using sum_range_succ' f (residueSize K - 1)
    change (∑ i ∈ range (residueSize K), f i) + f (residueSize K) = _
    rw [he]
    simp [f]
  rw [split,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  apply (valuation E).map_sum_lt (mul_pos hp hv).ne'
  intro i hi
  have h : i+1 < residueSize K := by
    rw [mem_range] at hi
    omega
  unfold f
  rw [map_mul,map_mul,map_pow,map_pow,mul_comm (valuation E b ^ _ * _)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (divisibleChoose hπ i.succ_ne_zero h) zero_le)
  apply mul_lt_mul_of_pos_left _ hp
  refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos hv _) ?_) ?_
  · exact pow_lt_one₀ zero_le ha (Nat.sub_pos_of_lt h).ne'
  · simpa only [pow_one] using pow_le_pow_of_le_one zero_le hb (show 1 ≤ i+1 by omega)

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
