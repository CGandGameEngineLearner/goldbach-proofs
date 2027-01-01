import Conjectures.LanglandsBridges.Assembly.EllipticFixed
import Conjectures.LanglandsBridges.BridgeV2ReducedAdjointExponential
namespace V1Assembly
open LiuJordan Conjectures.LanglandsBridges
set_option maxHeartbeats 4000000
variable {H Δ L : Type} [Group H] [Group Δ] [Group L] {α : Δ →* MulAut H}

def MatrixDirections (Y : Realization (SemidirectProduct H Δ α))
    (ρ : L →* SemidirectProduct H Δ α) : Prop :=
  let B := SemidirectProduct H Δ α
  let M := Matrix (Fin Y.n) (Fin Y.n) ℂ
  ∀ V : Submodule ℂ M,
    (∀ g x, x ∈ V → (Y.ι g).val * x * (Y.ι g).inv ∈ V) →
    (∀ x ∈ V, (∀ g, x * (Y.ι g).val = (Y.ι g).val * x) → x = 0) →
    (∀ x ∈ V, ∃ g ∈ neutral α, (Y.ι g).val = NormedSpace.exp x) →
    ∃ A : ReducedAction α V,
      (∀ g x, (A.ad g x).val = (Y.ι g).val * x.val * (Y.ι g).inv) ∧
      (∀ x, (Y.ι (A.exp x)).val = NormedSpace.exp x.val) ∧
      (Elliptic ρ → ∀ x, (∀ w, A.ad (ρ w) x = x) → x = 0) ∧
      ∀ (S : Set B) (X : M) (x : V),
        (∀ g, (X - x.val) * (Y.ι g).val = (Y.ι g).val * (X - x.val)) →
        (∃ g, X * (Y.ι g).val ≠ (Y.ι g).val * X) →
        (∀ g ∈ S, ∀ t : ℂ, NormedSpace.exp (t • X) * (Y.ι g).val =
          (Y.ι g).val * NormedSpace.exp (t • X)) →
        x ≠ 0 ∧ ∀ g ∈ S, ∀ t : ℂ, A.exp (t • x) * g = g * A.exp (t • x)

theorem matrixDirections (Y : Realization (SemidirectProduct H Δ α))
    (ρ : L →* SemidirectProduct H Δ α) : MatrixDirections Y ρ := by
  unfold MatrixDirections
  intro B M V stable red lift
  obtain ⟨ad,e,conj,mat,pow,fix,zero,dir⟩ :=
    BridgeV2ReducedAdjointExponential B (neutral α) Y.n Y.ι V Y.faithful stable red lift
  let A : ReducedAction α V := ⟨ad,e,fun x => (mat x).1,pow,fix,zero⟩
  refine ⟨A,conj,fun x => (mat x).2,fun he => ellipticFixed ρ he A,?_⟩
  intro S X x diff nz commute
  obtain ⟨hx,hg⟩ := dir X x diff nz
  exact ⟨hx,fun g h => (fix g x).mp ((hg g).mpr (commute g h))⟩
#print axioms BridgeV2ReducedAdjointExponential
#print axioms matrixDirections
end V1Assembly
