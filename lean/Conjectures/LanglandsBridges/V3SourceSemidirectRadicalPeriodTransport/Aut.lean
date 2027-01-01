import Mathlib

theorem SD.aut : (by
  classical
  exact
    ∀ (N H E : Type) [Group N] [Group H] [Group E]
      [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
      [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (Γ U : Subgroup N) (Λ V : Subgroup H) (Ξ : Subgroup E) (C : Set N) (F : Set H)
      (m : MeasureTheory.Measure N) (n : MeasureTheory.Measure H)
      [MeasureTheory.Measure.IsHaarMeasure m] [MeasureTheory.Measure.IsMulRightInvariant m]
      [MeasureTheory.Measure.IsHaarMeasure n] [MeasureTheory.Measure.IsMulRightInvariant n]
      (i : N →* E) (j : H →* E) (e : N × H ≃ₜ E),
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    IsClosed (Γ : Set N) → IsOpen (U : Set N) → IsCompact (U : Set N) → Γ ⊓ U = ⊥ →
    IsCompact C → (∀ x : N, ∃ γ ∈ Γ, ∃ c ∈ C, x = γ*c) →
    IsClosed (Λ : Set H) → IsOpen (V : Set H) → IsCompact (V : Set H) → Λ ⊓ V = ⊥ →
    IsCompact F → (∀ y : H, ∃ l₀ ∈ Λ, ∃ c ∈ F, y = l₀*c) →
    (∀ x y, e (x,y) = i x * j y) →
    (∀ y x, ∃ z, j y * i x * (j y)⁻¹ = i z) →
    (∀ x y, i x * j y ∈ Ξ ↔ x ∈ Γ ∧ y ∈ Λ) →
    ∀ l ∈ Λ, ∃ u : MulAut N, Continuous u ∧ Continuous u.symm ∧
      (∀ x, u x ∈ Γ ↔ x ∈ Γ) ∧ ∀ x, j l * i x * (j l)⁻¹ = i (u x)) := by
  classical
  intro N H E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ U Λ V Ξ C F m n _ _ _ _ i j e chart
    hΓ hU hUc hΓU hC hcov hΛ hV hVc hΛV hF hcov' he hn hΞ
  intro l hl
  have h1 (x : N) : e (x,1) = i x := by rw [he,map_one,mul_one]
  have inj : Function.Injective i := by
    intro x y h
    exact congrArg Prod.fst (e.injective ((h1 x).trans (h.trans (h1 y).symm)))
  have ci : Continuous i := by
    rw [show (⇑i) = (fun x => e (x,1)) from (funext h1).symm]
    exact e.continuous.comp (continuous_id.prodMk continuous_const)
  let f (a : H) (x : N) := (e.symm (j a * i x * (j a)⁻¹)).1
  have hf (a : H) (x : N) : j a * i x * (j a)⁻¹ = i (f a x) := by
    obtain ⟨z,hz⟩ := hn a x
    unfold f
    rw [hz, ← h1 z, e.symm_apply_apply, h1]
  have cf (a : H) : Continuous (f a) :=
    continuous_fst.comp (e.symm.continuous.comp ((continuous_const.mul ci).mul continuous_const))
  let u : MulAut N := {
    toFun := f l
    invFun := f l⁻¹
    left_inv := fun x => inj (by rw [← hf, ← hf, map_inv]; group)
    right_inv := fun x => inj (by rw [← hf, ← hf, map_inv]; group)
    map_mul' := fun x y => inj (by rw [map_mul, ← hf, ← hf, ← hf, map_mul]; group) }
  have hi (x) : i x ∈ Ξ ↔ x ∈ Γ := by simpa using hΞ x 1
  have hj : j l ∈ Ξ := by simpa using (hΞ 1 l).mpr ⟨Γ.one_mem,hl⟩
  refine ⟨u,cf l,cf l⁻¹,?_,hf l⟩
  intro x
  change f l x ∈ Γ ↔ x ∈ Γ
  rw [← hi,← hi,← hf]
  exact ⟨fun h => by simpa [mul_assoc] using Ξ.mul_mem (Ξ.inv_mem hj) (Ξ.mul_mem h hj),
    fun h => Ξ.mul_mem (Ξ.mul_mem hj h) (Ξ.inv_mem hj)⟩
