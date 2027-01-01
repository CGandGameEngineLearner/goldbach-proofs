import Conjectures.LanglandsBridges.Assembly.AdelicFlagOfRational
import Conjectures.LanglandsBridges.BridgeV1AdelicRationalFlagVectors
namespace V1Assembly.TraceRoute
open Conjectures.LanglandsBridges
set_option maxHeartbeats 3600000
theorem adelicFlag {G N : Type} [Group G] [Group N] [TopologicalSpace G]
    (P Γ : Subgroup G) (e : N →* G)
    (I F : Type) [Nonempty I] [Field F] (K : I → Type) [∀ i, NormedField (K i)]
    (O : ∀ i, Subring (K i)) [Fact (∀ i, IsOpen (O i : Set (K i)))]
    (p : ℕ) [Fact p.Prime] [CharP F p] (J : Type) [Fintype J] :
    let A := RestrictedProduct K (fun i => (O i : Set (K i))) Filter.cofinite
    ∀ (d : F →+* A) (ρ : Representation A G (J → A)) (v : J → F),
    let u := fun j => d (v j)
    v ≠ 0 → (∀ g : G, g ∈ P ↔ ∃ c : A, ρ g u = c • u) →
    Continuous (fun g => ρ g u) → (∀ n : N, ∃ k : ℕ, e n ^ (p^k) = 1) →
    (∀ i x, x ∈ O i ↔ ‖x‖ ≤ 1) →
    (∀ x : F, x ≠ 0 → ∃ s : Finset I, (∀ i ∉ s, ‖d x i‖ = 1) ∧
      (∏ i ∈ s, ‖d x i‖) = 1) →
    (∀ g ∈ Γ, ∀ j k, ρ g (@Pi.single J (fun _ => A) _ (Classical.typeDecidableEq J) k (1 : A)) j ∈ Set.range d) →
    AffineFlag P Γ e := by
  classical
  intro A d ρ v u nz stab cont pow unit prod mat
  obtain ⟨cl,dis,_,rat⟩ := (BridgeV1AdelicRationalFlagVectors I F K O unit d prod).2.2 J
  exact adelicFlagOfRational P Γ e I F K O p J d ρ v nz stab cont pow cl dis (rat G Γ ρ v mat)
#print axioms adelicFlag
end V1Assembly.TraceRoute
