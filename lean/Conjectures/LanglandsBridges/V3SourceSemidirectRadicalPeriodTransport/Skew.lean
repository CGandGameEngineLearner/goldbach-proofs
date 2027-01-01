import Mathlib

import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Aut

open MeasureTheory

set_option maxHeartbeats 400000 in
theorem SD.skew : (by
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
    ∀ (D : Set N) (r : N → D) (μ : MeasureTheory.Measure D)
      (B : Set H) (s : H → B) (ν : MeasureTheory.Measure B),
      chart Γ D r μ → chart Λ B s ν →
      (∀ (u : MulAut N), Continuous u → Continuous u.symm → (∀ x, u x ∈ Γ ↔ x ∈ Γ) →
        ∀ a : N, MeasureTheory.MeasurePreserving (fun d : D => r (u d.val*a)) μ μ) →
      let P := fun z : ↥D × ↥B => i z.1.val * j z.2.val
      ∀ R : E → (↥D × ↥B), Continuous R → (∀ z, R (P z) = z) →
        (∀ x y, R x = R y ↔ x*y⁻¹ ∈ Ξ) →
        ∀ a : E, MeasureTheory.MeasurePreserving (fun z => R (P z*a)) (μ.prod ν) (μ.prod ν)) := by
  classical
  intro N H E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Γ U Λ V Ξ C F m n _ _ _ _ i j e chart hΓ hU hUc hGU hC hc hΛ hV hVc hLV hF hf he hn hΞ
  have ha := SD.aut N H E Γ U Λ V Ξ C F m n i j e
    hΓ hU hUc hGU hC hc hΛ hV hVc hLV hF hf he hn hΞ
  intro D r μ B s ν hD hB hA P R hR hRP hcos a
  obtain ⟨_,_,_,_,hr,_,hp,_⟩ := hD
  obtain ⟨_,_,_,_,hs,_,hq,hb⟩ := hB
  letI : IsProbabilityMeasure μ := hp
  letI : IsProbabilityMeasure ν := hq
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective a
  rw [he]
  let Q := fun z : ↥D × ↥B => R (P z * (i a * j b))
  let g := fun y : B => fun x : D => (Q (x,y)).1
  have hQ : Continuous Q := by
    have hP : Continuous P := by
      have eq : P = fun z => e (z.1.val,z.2.val) := funext fun z => (he _ _).symm
      rw [eq]
      exact e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact hR.comp (hP.mul continuous_const)
  have hstep (y : B) : (∀ x : D, (Q (x,y)).2 = s (y.val*b)) ∧
      MeasurePreserving (g y) μ μ := by
    let t := s (y.val*b)
    let l := (y.val*b*t.val⁻¹)⁻¹
    have hl : l ∈ Λ := Λ.inv_mem (hs _)
    obtain ⟨u,hu,hui,huΓ,hu'⟩ := ha l hl
    obtain ⟨z,hz⟩ := hn y.val a
    have hleft : j l ∈ Ξ := by
      simpa using (hΞ 1 l).mpr ⟨Γ.one_mem,hl⟩
    have eq (x : D) : Q (x,y) = (r (u x.val * u z), t) := by
      let w := u x.val * u z
      let A := P (x,y) * (i a * j b)
      have heq : j l * A = i w * j t.val := by
        have hlt : j t.val = j l * (j y.val * j b) := by
          rw [← map_mul, ← map_mul]
          unfold l
          group
        change j l * (i x.val * j y.val * (i a * j b)) = _
        rw [show w = u (x.val * z) from (map_mul u _ _).symm, ← hu', map_mul i, ← hz, hlt]
        group
      have e1 : R A = R (j l * A) := by
        symm
        apply (hcos _ _).mpr
        rwa [mul_inv_cancel_right]
      have e2 : R (i w * j t.val) = R (P (r w,t)) := by
        apply (hcos _ _).mpr
        change i w * j t.val * (i (r w).val * j t.val)⁻¹ ∈ Ξ
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← map_inv, ← map_mul]
        simpa using (hΞ (w * (r w).val⁻¹) 1).mpr ⟨hr w,Λ.one_mem⟩
      change R A = (r w,t)
      rw [e1, heq, e2, hRP]
    refine ⟨fun x => congrArg Prod.snd (eq x), ?_⟩
    have hg : g y = fun d : D => r (u d.val * u z) := funext fun d => congrArg Prod.fst (eq d)
    rw [hg]
    exact hA u hu hui huΓ (u z)
  have hg : Measurable (Function.uncurry g) := (hQ.comp continuous_swap).fst.measurable
  have hsk := (hb b).skew_product (g := g) hg
    (Filter.Eventually.of_forall fun y => (hstep y).2.map_eq)
  have hw := Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)
  change MeasurePreserving Q _ _
  have eq : Q = (Prod.swap ∘ (fun p : ↥B × ↥D => (s (p.1.val*b), g p.1 p.2))) ∘ Prod.swap := by
    funext z
    exact Prod.ext rfl ((hstep z.2).1 z.1)
  rw [eq]
  exact hw
