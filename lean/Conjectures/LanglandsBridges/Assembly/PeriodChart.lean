import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport
import Conjectures.LanglandsBridges.Assembly.PeriodSourceLink

open MeasureTheory Conjectures.LanglandsBridges
namespace LiuSynthesis
noncomputable section

/-- A probability chart on the left quotient by an arithmetic lattice. -/
structure PeriodChart (N : Type) [Group N] [TopologicalSpace N] [MeasurableSpace N]
    (Γ : Subgroup N) where
  domain : Set N
  reduce : N → domain
  μ : Measure domain
  good : IsOpen domain ∧ IsCompact domain ∧ Continuous reduce ∧ (∀ d : domain, reduce d.val = d) ∧
    (∀ x, x * (reduce x).val⁻¹ ∈ Γ) ∧ (∀ x y, reduce x = reduce y ↔ x*y⁻¹ ∈ Γ) ∧
    IsProbabilityMeasure μ ∧ ∀ a : N, MeasurePreserving (fun d : domain => reduce (d.val*a)) μ μ

variable {N H E G : Type} [Group N] [Group H] [Group E] [Group G]
  [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Γ : Subgroup N} {Λ : Subgroup H} {Ξ : Subgroup E}

omit [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N] [BorelSpace N] in
theorem PeriodChart.rightTransport (A : PeriodChart N Γ) (j : N →* G) (Δ : Subgroup G)
    (rat : ∀ γ ∈ Γ, j γ ∈ Δ) (a : G) (ha : a ∈ j.range) :
    ∃ σ : A.domain → A.domain, MeasurePreserving σ A.μ A.μ ∧
      ∀ d, j d.val * a * (j (σ d).val)⁻¹ ∈ Δ := by
  obtain ⟨b,rfl⟩ := ha
  refine ⟨_,A.good.2.2.2.2.2.2.2 b,?_⟩
  intro d
  simpa only [map_mul,map_inv] using rat _ (A.good.2.2.2.2.1 (d.val*b))

/-- Pass from abstract semidirect quotient coordinates to exactly the ambient
arithmetic relation and product probability law used in the first-period proof. -/
theorem PeriodChart.tower (U : Subgroup N) (V : Subgroup H) (C : Set N) (F : Set H)
    (m : Measure N) (n : Measure H) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    [n.IsHaarMeasure] [n.IsMulRightInvariant]
    (i : N →* E) (j : H →* E) (e : N × H ≃ₜ E)
    (hΓ : IsClosed (Γ : Set N)) (hU : IsOpen (U : Set N)) (hc : IsCompact (U : Set N))
    (sep : Γ ⊓ U = ⊥) (hC : IsCompact C) (cover : ∀ x : N, ∃ γ ∈ Γ, ∃ c ∈ C, x = γ*c)
    (hΛ : IsClosed (Λ : Set H)) (hV : IsOpen (V : Set H)) (hd : IsCompact (V : Set H))
    (sepH : Λ ⊓ V = ⊥) (hF : IsCompact F) (coverH : ∀ y : H, ∃ l ∈ Λ, ∃ c ∈ F, y = l*c)
    (he : ∀ x y, e (x,y) = i x * j y) (hn : ∀ y x, ∃ z, j y * i x * (j y)⁻¹ = i z)
    (hΞ : ∀ x y, i x * j y ∈ Ξ ↔ x ∈ Γ ∧ y ∈ Λ)
    (k : E →* G) (Δ : Subgroup G) (rat : ∀ γ ∈ Ξ, k γ ∈ Δ) :
    Nonempty (PeriodChart N Γ) ∧ Nonempty (PeriodChart H Λ) ∧ Nonempty (PeriodChart E Ξ) ∧
    ∀ (A : PeriodChart N Γ) (B : PeriodChart H Λ) (T : PeriodChart E Ξ),
      ∃ σ : A.domain × B.domain → T.domain, MeasurePreserving σ (A.μ.prod B.μ) T.μ ∧
        ∀ d t, k (i d.val) * k (j t.val) * (k (σ (d,t)).val)⁻¹ ∈ Δ := by
  classical
  obtain ⟨⟨D,r,μ,da⟩,⟨B,s,ν,db⟩,⟨T,t,ρ,dt⟩,transport⟩ :=
    V3SourceSemidirectRadicalPeriodTransport N H E Γ U Λ V Ξ C F m n i j e hΓ hU hc sep hC cover
      hΛ hV hd sepH hF coverH he hn hΞ
  refine ⟨⟨⟨D,r,μ,da⟩⟩,⟨⟨B,s,ν,db⟩⟩,⟨⟨T,t,ρ,dt⟩⟩,?_⟩
  intro a b z
  obtain ⟨σ,_,mp,rel,_⟩ := transport _ _ _ _ _ _ _ _ _ a.good b.good z.good
  refine ⟨σ,mp,?_⟩
  intro x y
  simpa only [map_mul,map_inv] using rat _ (rel x y)

#print axioms PeriodChart.rightTransport
#print axioms PeriodChart.tower
end
end LiuSynthesis
