import CompactComponents137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def compactRank : Set SL := {s | s.val.conjTranspose * s.val = 1}

def UniformBound (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ R : ℝ, ∀ (Q : LocalWD D B) (φ : W × SL →* B.G), Completes Q φ →
    BoundedWeil (B := B) φ → ∃ g : B.G, g.val ∈ B.J ∧
    (∀ w, ‖(GLop m (g * φ (w,1) * g⁻¹).val).val‖ ≤ R) ∧
    ∀ s ∈ compactRank, ‖(GLop m (g * φ (1,s) * g⁻¹).val).val‖ ≤ R

def RankBound (m : ℕ) : Prop :=
  ∀ R : ℝ, ∃ (S : ℝ) (n : ℕ) (k : Fin n → Kind m),
    ∀ f : Kind m, (∀ s ∈ compactRank, ‖(GLop m (f.f s)).val‖ ≤ R) →
      ∃ (i : Fin n) (u : (End ℂ (Fin m → ℂ))ˣ), u ∈ ball m S ∧ ∀ s, f.f s = orbitMap (k i) u s

def baseKind (Q : LocalWD D B) (φ : W × SL →* B.G) (h : Completes Q φ) :
    Kind m where
  f := B.G.subtype.comp (φ.comp (MonoidHom.inr W SL))
  N := Q.N
  exp := h.1.2
  regular := h.2.2

def shifted (k : Kind m) (u : (End ℂ (Fin m → ℂ))ˣ) : Kind m where
  f := orbitMap k u
  N := conjMap u k.N
  exp := orbit_exp k u
  regular := orbit_regular k u

theorem in_ball (R : ℝ) (φ : W × SL →* B.G) (g : B.G)
    (h : ∀ w, ‖(GLop m (g * φ (w,1) * g⁻¹).val).val‖ ≤ R) (w : W) :
    (g * φ (w,1) * g⁻¹).val ∈ ball m R := by
  refine ⟨h w,?_⟩
  change ‖((GLop m (g * φ (w,1) * g⁻¹).val)⁻¹).val‖ ≤ R
  rw [← map_inv,← Subgroup.coe_inv,mul_inv_rev,mul_inv_rev,inv_inv,← map_inv]
  simpa [mul_assoc] using h w⁻¹

#print axioms in_ball
#print axioms shifted
