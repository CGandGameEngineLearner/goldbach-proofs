import New.Congruences.FirstOrder.RitterWeiss
import New.Congruences.BrumerStark.RibetExtensionMap

/-! # The local class comparison on the Ritter–Weiss module

Apply the comparison on cyclic place generators to the Tate square itself. Equality of each
local cohomology class allows a separate coboundary, which can be absorbed by changing the
chosen lift of that place. -/

namespace ERH.DKRibet

open LinearMap Submodule New.OddPart.RitterWeiss

variable {R G V ι L₀ L₁ G₀ G₁ : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]

/-- Both squares of DK (125) commute. The arithmetic inputs are the identification of
the place term, the reciprocity map on classes, and the equality (84) of each local
extension class with the restriction of the Ribet class modulo a B⁰-valued coboundary.
The choice of a preimage of each place generator uses the Tate-square exact sequence. -/
theorem nabla_surjects_of_local_classes (P : TateSquare R L₀ L₁ G₀ G₁)
    (χ : G →* Rˣ) (H : ι → Subgroup G) (κ : G → V) (lines : ι → V)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : R) • (-lines v) - (-lines v))
    (hgen : span R (Set.range κ ∪ Set.range lines) = ⊤)
    (places : ker (onCokernels P) ≃ₗ[R] (∀ v, R ⧸ placeIdeal χ H v))
    (α : (ker P.glob ⧸ range (onKernels P)) →ₗ[R] V)
    (hα : α.range = span R (Set.range κ))
    (hP2 : ∀ v, ∀ x : Nabla P, places (placeProjection P x) = Pi.single v 1 →
      ∃ c ∈ span R (Set.range κ), ∀ g : H v, ∃ a,
        classInclusion P a = ((χ g.val : R) - 1) • x ∧
        α a = κ g.val + ((χ g.val : R) - 1) • c) :
    ∃ (β : Nabla P →ₗ[R] V)
      (γ : (∀ v, R ⧸ placeIdeal χ H v) →ₗ[R] (V ⧸ span R (Set.range κ))),
      Function.Surjective β ∧ Function.Surjective γ ∧ β.comp (classInclusion P) = α ∧
      (span R (Set.range κ)).mkQ.comp β = γ.comp (places.toLinearMap.comp (placeProjection P)) := by
  classical
  let π := places.toLinearMap.comp (placeProjection P)
  have hπ : Function.Surjective π := places.surjective.comp (placeProjection_surjective P)
  choose x hx using fun v ↦ hπ (Pi.single v 1)
  choose c hc hcl using fun v ↦ hP2 v (x v) (hx v)
  choose b hb using fun v ↦ (hα ▸ hc v : c v ∈ α.range)
  let e v := x v - classInclusion P (b v)
  have hexact : range (classInclusion P) = ker π := by
    rw [range_classInclusion]
    ext n
    change placeProjection P n = 0 ↔ places (placeProjection P n) = 0
    exact places.map_eq_zero_iff.symm
  have he (v) : π (e v) = Pi.single v 1 := by
    have hz : π (classInclusion P (b v)) = 0 := mem_ker.mp
      (hexact ▸ (show classInclusion P (b v) ∈ range (classInclusion P) from ⟨b v, rfl⟩))
    simp [e, hx, hz]
  have hk : ker (classInclusion P) ≤ ker α := by
    rw [LinearMap.ker_eq_bot.mpr (classInclusion_injective P)]
    exact bot_le
  have hclass (v) (g : H v) : ∃ a, classInclusion P a = ((χ g.val : R) - 1) • e v ∧
      α a = κ g.val := by
    obtain ⟨a, ha, hκ⟩ := hcl v g
    refine ⟨a - ((χ g.val : R) - 1) • b v, ?_, ?_⟩
    · simp only [e, map_sub, map_smul, ha, smul_sub]
    · simp [map_sub, map_smul, hκ, hb]
  obtain ⟨β, γ, hβ, hγ, hl, hr, _⟩ :=
    exists_ribet_extension_map χ H κ lines hloc hgen (classInclusion P) π hexact α hα hk e he hclass
  exact ⟨β, γ, hβ, hγ, hl, hr⟩

end ERH.DKRibet
