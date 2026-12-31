import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.UnitLayers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

namespace LanglandsBCKit.LocalInterfaces

/-! A single uniformizer tests all positive lower groups.
The residue-field power contracts a difference inside a residue class.
This avoids a choice of coefficient field or integral generator. -/

noncomputable section
namespace LanglandsBCLocal.Local

open Finset

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

theorem residuePower (y : E) (hy : ValuativeRel.valuation E y ≤ 1) :
    ValuativeRel.valuation E (y - y ^ residueSize E) ≤ ValuativeRel.uniformizer E := by
  let a : integers E := ⟨y,hy⟩
  let _ := Fintype.ofFinite (residueField E)
  rw [ValuativeRel.le_uniformizer_iff, residueSize, Nat.card_eq_fintype_card]
  apply (residueZero E (a - a ^ Fintype.card (residueField E))).mp
  rw [map_sub, map_pow, FiniteField.pow_card, sub_self]

theorem contracts (a b : integers E)
    (h : ValuativeRel.valuation E ((a : E) - b) ≤ ValuativeRel.uniformizer E) :
    ValuativeRel.valuation E ((a : E) ^ residueSize E - (b : E) ^ residueSize E) ≤
      ValuativeRel.uniformizer E * ValuativeRel.valuation E ((a : E) - b) := by
  let _ := Fintype.ofFinite (residueField E)
  let r := IsLocalRing.residue (integers E)
  have e : r a = r b := by
    rw [← sub_eq_zero, ← map_sub]
    exact (residueZero E _).mpr (ValuativeRel.le_uniformizer_iff.mp h)
  let z := ∑ i ∈ range (residueSize E), a ^ i * b ^ (residueSize E - 1 - i)
  have hz : ValuativeRel.valuation E (z : E) ≤ ValuativeRel.uniformizer E := by
    rw [ValuativeRel.le_uniformizer_iff, ← residueZero]
    change r z = 0
    simp only [z, map_sum, map_mul, map_pow, e]
    rw [geom_sum₂_self, residueSize, Nat.card_eq_fintype_card,
      FiniteField.cast_card_eq_zero, zero_mul]
  have eq : (z : E) * ((a : E) - b) = (a : E) ^ residueSize E - (b : E) ^ residueSize E :=
    congrArg (fun x : integers E => (x : E)) (geom_sum₂_mul a b (residueSize E))
  rw [← eq, map_mul]
  exact mul_le_mul_of_nonneg_right hz zero_le

variable {K : Type*} [Field K] [Algebra K E] {s : E ≃ₐ[K] E} {x : E}

theorem uniformizerTest (hx : ValuativeRel.valuation E x = ValuativeRel.uniformizer E)
    (inertia : ∀ z, ValuativeRel.valuation E z ≤ 1 →
      ValuativeRel.valuation E (s z - z) ≤ ValuativeRel.uniformizer E) (i : ℕ) :
    (∀ y : E, ValuativeRel.valuation E y ≤ 1 →
      ValuativeRel.valuation E (s y - y) ≤ ValuativeRel.uniformizer E ^ (i+1)) ↔
      ValuativeRel.valuation E (s x - x) ≤ ValuativeRel.uniformizer E ^ (i+1) := by
  let v := ValuativeRel.valuation E
  let π := ValuativeRel.uniformizer E
  have hπ : π < 1 := ValuativeRel.uniformizer_lt_one
  have int (z : E) (hz : v z ≤ 1) : v (s z) ≤ 1 := by
    simpa only [sub_add_cancel] using v.map_add_le ((inertia z hz).trans hπ.le) hz
  have pos : 0 < v x := hx.symm ▸ ValuativeRel.uniformizer_pos
  have ne : x ≠ 0 := fun h => by rw [h, map_zero] at pos; exact lt_irrefl _ pos
  refine ⟨fun h => h x (hx.le.trans hπ.le), ?_⟩
  induction i with
  | zero => simpa using fun _ : v (s x - x) ≤ π => inertia
  | succ i ih =>
    intro hs y hy
    have prev := ih (hs.trans (pow_le_pow_of_le_one zero_le hπ.le (Nat.le_succ _)))
    let z := (y - y ^ residueSize E) / x
    have hz : v z ≤ 1 := by
      rw [show z = _ from rfl, map_div₀, div_le_iff₀ pos, one_mul, hx]
      exact residuePower y hy
    have eq : y = y ^ residueSize E + x * z := by
      dsimp only [z]
      rw [mul_div_cancel₀ _ ne, add_sub_cancel]
    have step : s y - y = ((s y) ^ residueSize E - y ^ residueSize E) +
        ((s x - x) * s z + x * (s z - z)) := by
      calc
        _ = s (y ^ residueSize E + x * z) - (y ^ residueSize E + x * z) := by rw [← eq]
        _ = _ := by rw [map_add, map_pow, map_mul]; ring
    rw [step]
    apply v.map_add_le
    · have h := contracts (E := E) ⟨s y, int y hy⟩ ⟨y, hy⟩ (inertia y hy)
      rw [pow_succ']
      exact h.trans (mul_le_mul_of_nonneg_left (prev y hy) zero_le)
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hs zero_le).trans
        ((mul_le_mul_of_nonneg_left (int z hz) zero_le).trans_eq (mul_one _))
    · rw [map_mul, hx, pow_succ']
      exact mul_le_mul_of_nonneg_left (prev z hz) zero_le

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
