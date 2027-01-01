import Conjectures.LanglandsBridges.Assembly.StabAssembly
namespace V1Assembly.TraceRoute
set_option maxHeartbeats 2600000
theorem adelicFlagOfRational {G N : Type} [Group G] [Group N] [TopologicalSpace G]
    (P Γ : Subgroup G) (e : N →* G)
    (I F : Type) [Nonempty I] [Field F] (K : I → Type) [∀ i, NormedField (K i)]
    (O : ∀ i, Subring (K i)) [Fact (∀ i, IsOpen (O i : Set (K i)))]
    (p : ℕ) [Fact p.Prime] [CharP F p] (J : Type) [Fintype J] :
    let A := RestrictedProduct K (fun i => (O i : Set (K i))) Filter.cofinite
    ∀ (d : F →+* A) (ρ : Representation A G (J → A)) (v : J → F),
    let S := Set.range (fun x : J → F => fun j => d (x j))
    let u := fun j => d (v j)
    v ≠ 0 → (∀ g : G, g ∈ P ↔ ∃ c : A, ρ g u = c • u) →
    Continuous (fun g => ρ g u) → (∀ n : N, ∃ k : ℕ, e n ^ (p^k) = 1) →
    IsClosed S → IsDiscrete S → (∀ g ∈ Γ, ρ g u ∈ S) → AffineFlag P Γ e := by
  classical
  intro A d ρ v S u nz stab cont pow cl dis rat
  let : IsReduced A := by
    constructor
    rintro x ⟨n,hn⟩
    apply Subtype.ext
    funext i
    apply eq_zero_of_pow_eq_zero (n := n)
    change (x i)^n = 0
    rw [← RestrictedProduct.pow_apply,hn]
    rfl
  let : Nontrivial A := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨0,1,fun eq => (zero_ne_one : (0 : K i) ≠ 1) (congrArg (fun x : A => x i) eq)⟩
  let : CharP A p := charP_of_injective_ringHom d.injective p
  refine ⟨A,J → A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    p,inferInstance,inferInstance,ρ,u,S,?_,stab,cont,pow,cl,dis,rat⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have h : IsUnit (u j) := (isUnit_iff_ne_zero.mpr (show v j ≠ 0 from hj)).map d
  intro a b eq
  exact h.mul_right_cancel (congrFun eq j)
#print axioms adelicFlagOfRational
end V1Assembly.TraceRoute
