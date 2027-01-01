import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionOrders

namespace LanglandsBCKit.LocalInterfaces

/-! Field-theoretic input for the finite Lubin–Tate cover.
Teichmüller representatives and one primitive division point
generate the extension. No unit action or group order is specified. -/

noncomputable section
namespace LanglandsBCLocal.Local

open ValuativeRel Tower
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E]

theorem fixedDigit {s : E ≃ₐ[K] E} (hs : s ∈ lower K E 0)
    {y : E} (h : y ^ residueSize E = y) : s y = y := by
  have hy : valuation E y ≤ 1 := by
    by_contra! he
    have hq := pow_lt_pow_right₀ he (residueSizeGt E)
    rw [pow_one, ← map_pow,h] at hq
    exact lt_irrefl _ hq
  have hsy := preserves s y hy
  have hd : valuation E (s y - y) ≤ uniformizer E := by
    simpa only [zero_add,pow_one] using hs y hy
  have hc := contracts (⟨s y,hsy⟩ : integers E) (⟨y,hy⟩ : integers E) hd
  change valuation E ((s y)^residueSize E - y^residueSize E) ≤
    uniformizer E * valuation E (s y - y) at hc
  rw [← map_pow,h] at hc
  by_contra hn
  exact (mul_lt_of_lt_one_left ((valuation E).pos_iff.mpr (sub_ne_zero.mpr hn))
    uniformizer_lt_one).not_ge hc

theorem separatesInertia {a : E}
    (gen : IntermediateField.adjoin K (insert a {y : E | y ^ residueSize E = y}) = ⊤) :
    ∀ s ∈ lower K E 0, s a = a → s = 1 := by
  intro s hs he
  ext y
  have hy : y ∈ IntermediateField.adjoin K (insert a {z : E | z ^ residueSize E = z}) := by
    rw [gen]
    trivial
  apply IntermediateField.adjoin_induction K (motive := fun z _ => s z = z) _ _ _ _ _ hy
  · rintro z (rfl|hz)
    · exact he
    · exact fixedDigit hs hz
  · exact s.commutes
  · intro z w _ _ h₁ h₂
    rw [map_add,h₁,h₂]
  · intro z _ h₁
    rw [map_inv₀,h₁]
  · intro z w _ _ h₁ h₂
    rw [map_mul,h₁,h₂]

structure DivisionField (π : K) (x : ℕ → E) (d : ℕ) : Prop where
  orbit : TorsionOrbit π x d
  generation : IntermediateField.adjoin K (insert (x 0) {y : E | y ^ residueSize E = y}) = ⊤

variable [IsGalois K E] {π : K} {x : ℕ → E} {d : ℕ}

theorem DivisionField.ramification (c : DivisionField π x d) :
    valuation E (x 0) = uniformizer E ∧
    Nat.card (lower K E 0) = residueSize K ^ (d+1) - residueSize K ^ d ∧
    ∀ k ≤ d, ∀ i : ℕ, residueSize K ^ k ≤ i → i < residueSize K ^ (k+1) →
      Nat.card (lower K E i) = residueSize K ^ (d-k) := by
  have sep := separatesInertia c.generation
  exact ⟨c.orbit.parameter sep,c.orbit.inertia sep,fun _ hk _ lo hi =>
    c.orbit.lowerCard sep hk lo hi⟩

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
