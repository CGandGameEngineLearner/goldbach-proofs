import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerValues

namespace LanglandsBCKit.LocalInterfaces

/-! Integer-indexed lower groups constructed from the valued field.
Finiteness of the Galois group bounds all nonidentity depths at once. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel
variable (K E : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E]

def lower (i : ℕ) : Subgroup (E ≃ₐ[K] E) where
  carrier := {s | ∀ x : E, valuation E x ≤ 1 →
    valuation E (s x - x) ≤ uniformizer E ^ (i+1)}
  one_mem' := by intro x _; simp
  mul_mem' {s t} hs ht := by
    intro x hx
    change valuation E (s (t x) - x) ≤ _
    rw [← sub_add_sub_cancel _ (t x) x]
    exact (valuation E).map_add_le (hs _ (preserves t x hx)) (ht x hx)
  inv_mem' {s} hs := by
    intro x hx
    have e := hs (s⁻¹ x) (preserves s⁻¹ x hx)
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x, Valuation.map_sub_swap] at e
    exact e

theorem lowerAnti : Antitone (lower K E) := by
  intro i j hij s hs x hx
  exact (hs x hx).trans (pow_le_pow_of_le_one zero_le uniformizer_lt_one.le
    (Nat.succ_le_succ hij))

theorem inertiaOrder [IsGalois K E] :
    Nat.card (lower K E 0) = (IsLocalRing.maximalIdeal (integers E)).ramificationIdx (integers K) := by
  refine inertiaIndex preserves _ (fun s => ?_)
  change (∀ x, _ → valuation E (s x - x) ≤ uniformizer E ^ (0+1)) ↔ _
  simp only [zero_add,pow_one,le_uniformizer_iff]

theorem lowerEnds [IsGalois K E] : ∃ n, lower K E n = ⊥ := by
  obtain ⟨d,_,hd⟩ := lengths (K := K) (E := E)
  obtain ⟨n,hn⟩ := (Set.finite_range d).bddAbove
  refine ⟨n,le_bot_iff.mp ?_⟩
  intro s hs
  rw [Subgroup.mem_bot]
  by_contra h
  exact (hn (Set.mem_range_self s)).not_gt ((hd s h n).mp hs)

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
