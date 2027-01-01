import Mathlib
import Conjectures.LanglandsBridges.BridgeV1CompactOpenPeriodDomain
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Compare
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Reduce
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Skew
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Enhance

open MeasureTheory
set_option maxHeartbeats 600000 in

theorem Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport : (by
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
    (∃ D r μ, chart Γ D r μ) ∧ (∃ B s ν, chart Λ B s ν) ∧ (∃ T t ρ, chart Ξ T t ρ) ∧
    ∀ (D : Set N) (r : N → D) (μ : MeasureTheory.Measure D)
      (B : Set H) (s : H → B) (ν : MeasureTheory.Measure B)
      (T : Set E) (t : E → T) (ρ : MeasureTheory.Measure T),
      chart Γ D r μ → chart Λ B s ν → chart Ξ T t ρ →
      ∃ σ : (↥D × ↥B) ≃ₜ ↥T,
        (∀ x y, σ (x,y) = t (i x.val * j y.val)) ∧
        MeasureTheory.MeasurePreserving σ (μ.prod ν) ρ ∧
        (∀ x y, i x.val * j y.val * (σ (x,y)).val⁻¹ ∈ Ξ) ∧
        ∀ f : E → ℂ, Continuous f → (∀ γ ∈ Ξ, ∀ g, f (γ*g) = f g) →
          ∀ g, (∫ y : ↥B, (∫ x : ↥D, f (i x.val * j y.val * g) ∂μ) ∂ν) =
            ∫ z : ↥T, f (z.val * g) ∂ρ) := by
  classical
  intro N H E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ U Λ V Ξ C F m n _ _ _ _ i j e chart
    hΓ hU hUc hΓU hC hcov hΛ hV hVc hΛV hF hcov' he hn hΞ
  have nd : ∃ D r μ, chart Γ D r μ := by
    obtain ⟨D,r,μ,a,b,c,d,f,g,k,_,l,_⟩ :=
      Conjectures.LanglandsBridges.BridgeV1CompactOpenPeriodDomain N Γ U C m hΓ hU hUc hΓU hC hcov
    exact ⟨D,r,μ,a,b,c,d,f,g,k,l⟩
  have hd : ∃ B s ν, chart Λ B s ν := by
    obtain ⟨B,s,ν,a,b,c,d,f,g,k,_,l,_⟩ :=
      Conjectures.LanglandsBridges.BridgeV1CompactOpenPeriodDomain H Λ V F n hΛ hV hVc hΛV hF hcov'
    exact ⟨B,s,ν,a,b,c,d,f,g,k,l⟩
  have cProd (D : Set N) (B : Set H) : Continuous (fun z : ↥D × ↥B => i z.1.val * j z.2.val) := by
    simp_rw [← he]
    exact e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have red := SD.reduce N H E Γ U Λ V Ξ C F m n i j e hΓ hU hUc hΓU hC hcov hΛ hV hVc hΛV hF hcov' he hn hΞ
  have skew := SD.skew N H E Γ U Λ V Ξ C F m n i j e hΓ hU hUc hΓU hC hcov hΛ hV hVc hΛV hF hcov' he hn hΞ
  refine ⟨nd,hd,?_,?_⟩
  · obtain ⟨D,r,μ,hD⟩ := nd
    obtain ⟨B,s,ν,hB⟩ := hd
    let P := fun z : ↥D × ↥B => i z.1.val * j z.2.val
    haveI : IsProbabilityMeasure μ := hD.2.2.2.2.2.2.1
    haveI : IsProbabilityMeasure ν := hB.2.2.2.2.2.2.1
    obtain ⟨ho,hc,hi,R,cR,rp,_,hr⟩ := red D r μ B s ν hD hB
    have inv := skew D r μ B s ν hD hB (SD.enhance N Γ D r μ hD) R cR rp hr
    exact SD.realize E Ξ _ P R (μ.prod ν) (cProd D B) cR rp hr inv ho hc hi
  · intro D r μ B s ν T t ρ hD hB hT
    let P := fun z : ↥D × ↥B => i z.1.val * j z.2.val
    haveI : IsProbabilityMeasure μ := hD.2.2.2.2.2.2.1
    haveI : IsProbabilityMeasure ν := hB.2.2.2.2.2.2.1
    obtain ⟨ho,hc,hi,R,cR,rp,_,hr⟩ := red D r μ B s ν hD hB
    have inv := skew D r μ B s ν hD hB (SD.enhance N Γ D r μ hD) R cR rp hr
    obtain ⟨u,hu,mp⟩ := SD.compare E Ξ _ P R (μ.prod ν) (cProd D B) cR rp hr inv T t ρ hT
    have ht := hT.2.2.2.2.1
    have err (z : ↥D × ↥B) : P z * (u z).val⁻¹ ∈ Ξ := by rw [hu]; exact ht (P z)
    refine ⟨u, fun x y => hu (x,y), mp, fun x y => err (x,y), ?_⟩
    intro f cf hf g
    haveI : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD.2.1
    haveI : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB.2.1
    have cint : Continuous (fun z => f (P z * g)) := cf.comp ((cProd D B).mul continuous_const)
    have int : Integrable (fun z => f (P z * g)) (μ.prod ν) :=
      cint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq : (fun z => f (P z * g)) = (fun z => f ((u z).val * g)) := by
      funext z
      simpa only [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right] using
        hf _ (err z) ((u z).val * g)
    exact (integral_prod_symm _ int).symm.trans
      ((congrArg (fun w : ↥D × ↥B → ℂ => ∫ z, w z ∂μ.prod ν) eq).trans
        (mp.integral_comp u.toMeasurableEquiv.measurableEmbedding (fun z => f (z.val*g))))
