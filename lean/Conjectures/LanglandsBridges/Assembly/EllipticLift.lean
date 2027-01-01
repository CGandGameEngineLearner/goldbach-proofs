import Conjectures.LanglandsBridges.Assembly.EllipticPeriods
namespace V1Assembly
open LiuAssembly LiuSynthesis
variable {G W I H Δ L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] [Group H] [Group Δ] [Group L] {α : Δ →* MulAut H}
def EllipticLift (ρ : L →* SemidirectProduct H Δ α) (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W) : Prop :=
  ∀ (D : Type) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G)),
    Elliptic ρ →
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (A : ReducedAction α E),
    SplitAction (A.ad.comp ρ) → ExcursionPeriods ρ A d f →
    (∀ i, (d i).average J ho f = 0) ∧
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G], TwoSidedHaar G →
    ∀ (Λ : Type) [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
      (deg : G →* Λ) (χ : Λ →* ℂˣ) (S : Set G),
    let Ξ := Subgroup.closure S
    Continuous deg → Γ ≤ deg.ker → Ξ ≤ Subgroup.center G →
    (∀ z ∈ Ξ, deg z = 1 → z = 1) →
    CentralTests S J n p c (χ.comp deg) →
    SiegelCover J Ξ d →
    ∃ s : W →ₗ[ℂ] V,
      (∀ w, q (s w) = w) ∧
      (∀ g w, (s (π g w)).val = rightTranslate G g (s w).val) ∧
      let A := LinearMap.range (V.subtype.comp s)
      A ≤ periodKernel (fun i => (d i).period) ∧
      (∀ h ∈ A, ∀ g, rightTranslate G g h ∈ A) ∧
      (∀ h ∈ A, h ≠ 0 → Submodule.span ℂ (Set.range fun g => rightTranslate G g h) = A) ∧
      (s v).val ≠ 0 ∧ (∀ j ∈ J, rightTranslate G j (s v).val = (s v).val) ∧
      (∀ i, ∑ j, rightTranslate G (p i j) (s v).val = c i • (s v).val)



theorem ellipticLift (ρ : L →* SemidirectProduct H Δ α)
    (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W)
    (hf : f ∈ smoothQuotient Γ) (fix : ∀ j ∈ J, rightTranslate G j f = f)
    (lift : SiegelLift Γ J n p c f V π q v) :
    EllipticLift ρ Γ J n p c f V π q v := by
  unfold EllipticLift
  intro D d ho he E _ _ _ A split action
  have lc : f ∈ locallyConstantQuotient Γ := by
    refine ⟨hf.1,?_⟩
    have hh := hf.2.comp (fun z => z 1)
    exact (show (fun a => rightTranslate G a f 1) = f from
      funext fun a => congrArg f (one_mul a)) ▸ hh
  have zero (i) : (d i).average J ho f = 0 := by
    rw [(d i).average_eq J ho f lc (fun j hj x => congrFun (fix j hj) x)]
    exact ellipticPeriods ρ he A split d f action i
  exact ⟨zero,lift D d ho zero⟩
#print axioms ellipticLift
end V1Assembly
