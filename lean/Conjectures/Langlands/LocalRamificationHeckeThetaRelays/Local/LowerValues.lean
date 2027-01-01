import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralGeneration

namespace LanglandsBCKit.LocalInterfaces

/-! Intrinsic lower displacement on nonidentity elements. There is
no choice of a filtration and no hypothesis on total ramification. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

theorem smaller (a : ValueGroupWithZero E) (m : ℕ) (h : a < uniformizer E ^ m) :
    a ≤ uniformizer E ^ (m+1) := by
  have hp := pow_pos (uniformizer_pos (R := E)) m
  rw [pow_succ', ← div_le_iff₀ hp, le_uniformizer_iff, div_lt_iff₀ hp, one_mul]
  exact h

variable {K : Type*} [Field K] [Algebra K E]

def Depth (s : E ≃ₐ[K] E) (d : ℕ) : Prop :=
  ∀ n : ℕ, (∀ x : E, valuation E x ≤ 1 →
    valuation E (s x - x) ≤ uniformizer E ^ (n+1)) ↔ n < d

theorem maximum {t : E ≃ₐ[K] E} {d : ℕ} (depth : Depth t d)
    (stable : ∀ y : E, valuation E y ≤ 1 → valuation E (t y) ≤ 1) :
    ∃ u : E, valuation E u ≤ 1 ∧ valuation E (t u - u) = uniformizer E ^ d ∧
      ∀ y : E, valuation E y ≤ 1 → valuation E (t y - y) ≤ valuation E (t u - u) := by
  have upper (y : E) (hy : valuation E y ≤ 1) :
      valuation E (t y - y) ≤ uniformizer E ^ d := by
    cases d with
    | zero =>
      rw [pow_zero]
      exact ((valuation E).map_sub _ _).trans (max_le (stable y hy) hy)
    | succ m => exact (depth m).mpr (Nat.lt_succ_self m) y hy
  have hd := mt (depth d).mp (lt_irrefl d)
  push Not at hd
  obtain ⟨u,hu,hlt⟩ := hd
  have he := le_antisymm (upper u hu) (le_of_not_gt (fun e => hlt.not_ge (smaller _ _ e)))
  exact ⟨u,hu,he,fun y hy => (upper y hy).trans_eq he.symm⟩

theorem generatorValue {t : E ≃ₐ[K] E} {d : ℕ} {z : (E ≃ₐ[K] E) → integers E}
    (h : Interpolates z) (hz : (z t : E) = t (z 1)) :
    Depth t d ↔ valuation E ((z t : E) - z 1) = uniformizer E ^ d := by
  constructor
  · intro depth
    obtain ⟨u,hu,he,hm⟩ := maximum depth (fun _ => h.stable t)
    refine le_antisymm ?_ (he.symm.le.trans (h.controls t u hu))
    rw [hz]
    exact (hm _ (z 1).property).trans_eq he
  · intro he n
    have test : (∀ x : E, valuation E x ≤ 1 →
        valuation E (t x - x) ≤ uniformizer E ^ (n+1)) ↔
        valuation E ((z t : E) - z 1) ≤ uniformizer E ^ (n+1) :=
      ⟨fun q => by rw [hz]; exact q _ (z 1).property,fun q x hx => (h.controls t x hx).trans q⟩
    rw [test, he, pow_le_pow_iff_right_of_lt_one₀ uniformizer_pos uniformizer_lt_one]
    exact Nat.succ_le_iff

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E] [IsGalois K E]

theorem coordinates :
    ∃ z : (E ≃ₐ[K] E) → integers E, Interpolates z ∧
      ∀ s g, (s : E ≃ₐ[K] E) (z g) = (z (s*g) : E) := by
  obtain ⟨x,hx,hgen⟩ := integralGenerator (K := K) (E := E)
  have h := interpolation (Valuation.HasExtension.val_map_le_one_iff (valuation K) (valuation E))
    hgen (fun s => preserves s x hx)
  exact ⟨_,h,fun _ _ => rfl⟩

theorem hasDepth (t : E ≃ₐ[K] E) (ht : t ≠ 1) : ∃ d, Depth t d := by
  obtain ⟨z,h,hz⟩ := coordinates (K := K) (E := E)
  have ne : z t - z 1 ≠ 0 := sub_ne_zero.mpr (fun e => ht (h.injective e))
  obtain ⟨d,hd⟩ := valuePower _ ne
  exact ⟨d,(generatorValue h (by rw [hz,mul_one])).mpr hd⟩

theorem lengths : ∃ d : (E ≃ₐ[K] E) → ℕ, d 1 = 0 ∧ ∀ t, t ≠ 1 → Depth t (d t) := by
  classical
  refine ⟨fun t => if ht : t = 1 then 0 else (hasDepth t ht).choose,by simp,?_⟩
  intro t ht
  simp only [dite_eq_right ht]
  exact (hasDepth t ht).choose_spec

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
