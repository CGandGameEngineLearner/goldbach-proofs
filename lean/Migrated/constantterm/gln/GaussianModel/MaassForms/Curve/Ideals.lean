-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Ideals.Jets
import GaussianModel.MaassForms.Curve.Ideals.Values

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E E' A B : Divisor G P} {ε : ℝ}

section

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P}

theorem Var.h0_K_le (m : T ∈ v.frames) (ψ : Profile G) (w) :
    v.h0 (T.K (ψ.about v.pt)) w ≤ T.unit * (max (T.width - ψ.mass) 0 * max (w - ψ.mass) 0) := Ideals.h0_K_le v m ψ w
end

namespace Var.IsFunctionFieldOf

variable [World Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P} {X Y Y' : Ω.Sub ι}

include W in
theorem slopes_jets (M : ℝ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width ≤ M →
    GaussianFoundations.h0 (T.K (α.about v.pt)) (T.K 0) (-T.width) + GaussianFoundations.h1 (T.K (α.about v.pt)) (T.K 0) (-T.width) ≤ ε * T.unit * α.mass :=
  Ideals.slopes_jets W M p

include W in
theorem sections_quotient (m : T ∈ v.frames) (s : IsSubbundlePair Y' Y) (o' : On T.sitesᶜ Y') (o : On T.sitesᶜ Y) (d : v.Div E) (d' : v.Div E')
    (j : Disjoint E E') (e : E'.mass = E.mass) :
    |exc ((v.Γ T Y ⊓ (T.K E).pow ι ⊔ v.Γ T Y') ⊓ (v.Γ T Y ⊓ (T.K E').pow ι ⊔ v.Γ T Y')) (v.Γ T Y') / T.unit - GaussianFoundations.h0 Y' Y (T.width - 2 * E.mass)| ≤
      2 * v.h1 Y' (T.width - E.mass) := by
  have h := Ideals.sections_quotient W m s o' o d d' j e
  rw [abs_sub_comm, abs_of_nonneg h.1]; exact h.2

variable [Sheaves Ω]

end Var.IsFunctionFieldOf

end Maass.Curve
