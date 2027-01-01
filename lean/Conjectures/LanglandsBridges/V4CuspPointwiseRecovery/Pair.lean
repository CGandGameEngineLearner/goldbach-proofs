import Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
open HFD.Cyclic
namespace CPR
open scoped Pointwise
set_option maxHeartbeats 400000 in
theorem pairing (A Y : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (Δ : Subgroup A) (J : ℕ → Subgroup A) (shell : ℕ → Finset A)
    (C : Subring ℂ) (χ : Δ →* Cˣ) (ν : A →* ℂˣ)
    (p : A → Y) (act : A → Y → Y) (μ : MeasureTheory.Measure Y)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (hp : Topology.IsQuotientMap p)
    (hpΔ : ∀ x y, p x = p y ↔ x*y⁻¹∈Δ)
    (ha : ∀ a, MeasureTheory.MeasurePreserving (act a) μ μ)
    (hap : ∀ a x, act a (p x) = p (x*a))
    (hν : Continuous ν) (hχ : ∀ δ : Δ, ‖((χ δ).val : ℂ)‖ = ‖(ν δ.val : ℂ)‖)
    (V : Submodule ℂ (A → ℂ))
    (hc : ∀ g∈V, ∀ δ : Δ, ∀ x, g (δ.val*x) = ((χ δ).val : ℂ) * g x)
    (hsm : ∀ g∈V, IsLocallyConstant (fun a => T a g))
    (hJ : ∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A))
    (hbase : ∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L)
    (hs : ∀ t, ∀ g∈V, (∀ a∈J t, T a g = g) → ∀ x, g x ≠ 0 →
      ∃ δ : Δ, ∃ y∈shell t, ∃ j∈J t, x = δ.val*y*j) :
    ∃ (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (a : A → ℝ),
      (∀ x : V, x ≠ 0 → 0 < (P x x).re) ∧ (∀ x y, P x y = star (P y x)) ∧
      (∀ g, 0 < a g) ∧
      (∀ g (x y u z : V), u.val = T g x.val → z.val = T g y.val →
        P u z = (a g : ℂ) * P x y) := by
  let χ' : Δ →* ℂˣ := (Units.map C.subtype.toMonoidHom).comp χ
  have hV : ∀ g ∈ V, Continuous g ∧ (∀ δ : Δ, ∀ x, g (δ.val*x) = (χ' δ : ℂ) * g x) ∧
      ∃ s : Set A, IsCompact s ∧ ∀ x, g x ≠ 0 → ∃ δ : Δ, ∃ y ∈ s, x = δ.val*y := by
    intro g hg
    obtain ⟨t,ht⟩ := level g (hsm g hg) J hbase
    refine ⟨?_,hc g hg, (shell t : Set A) * (J t : Set A),
      (shell t).finite_toSet.isCompact.mul (hJ t).2, ?_⟩
    · have h := (hsm g hg).comp (fun f => f 1)
      simpa only [Function.comp_def,T,one_mul] using h.continuous
    · intro x hx
      obtain ⟨δ,y,hy,j,hj,eq⟩ := hs t g hg ht x hx
      exact ⟨δ,y*j,⟨y,hy,j,hj,rfl⟩,eq.trans (mul_assoc _ _ _)⟩
  obtain ⟨P,hP,hstar,htr,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing A Y Δ p μ act ν χ' V
      hp hpΔ ha hap hν hχ hV
  exact ⟨P, fun g => ‖(ν g : ℂ)‖ ^ 2,hP,hstar,fun g =>
    pow_pos (norm_pos_iff.mpr (ν g).ne_zero) 2,htr⟩
end CPR