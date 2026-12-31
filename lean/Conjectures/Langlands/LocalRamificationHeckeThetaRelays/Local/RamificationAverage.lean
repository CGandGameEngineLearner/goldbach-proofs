import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Displacements
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.RamificationSum
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerGroups

namespace LanglandsBCKit.LocalInterfaces

/-! Convert the sum over lifts into a statement about the two
canonical lower filtrations. The terminal indices may be chosen
independently, and the scale is intrinsic to inertia. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel IsLocalRing Lower

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)]

theorem realizes {n : ℕ} (stop : lower K E n = ⊥) (s : E ≃ₐ[K] E) (hne : s ≠ 1) :
    Depth s (displacement (lower K E) n s) := by
  obtain ⟨d,hd⟩ := hasDepth s hne
  have h (i : ℕ) : s ∈ lower K E i ↔ i < d := hd i
  have hn : d ≤ n := by
    by_contra! ht
    have he := (h n).mpr ht
    rw [stop,Subgroup.mem_bot] at he
    exact hne he
  rw [ofDepth _ s hn h]
  exact hd

variable [Algebra K L] [Algebra L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [(valuation K).HasExtension (valuation L)]

theorem average {n m : ℕ} (up : lower K E n = ⊥) (down : lower K L m = ⊥)
    (t : L ≃ₐ[K] L) (ht : t ≠ 1) :
    Nat.card (lower K L 0) * length (lower K E) (restriction K L E) n t =
      Nat.card (lower K E 0) * displacement (lower K L) m t := by
  let _ := intermediate (K := K) (L := L) (E := E)
  let _ : IsScalarTower (integers K) (integers L) (integers E) :=
    IsScalarTower.of_algebraMap_eq fun u => by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply K L E u
  let _ := Fintype.ofFinite {s : E ≃ₐ[K] E // restriction K L E s = t}
  have he := sumOverLifts (realizes up) (realizes down) t ht
  dsimp only at he
  rw [fiberSum,inertiaOrder K E, Ideal.ramificationIdx_tower
    (maximalIdeal (integers L)) (maximalIdeal (integers E)),inertiaOrder K L, he,Nat.mul_assoc]

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
