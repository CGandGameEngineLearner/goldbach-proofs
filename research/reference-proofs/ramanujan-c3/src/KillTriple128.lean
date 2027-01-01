import TwistedVelocity128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

def AlgebraicSL : Prop :=
  ∀ l : End ℂ V →ₗ[ℂ] ℂ, ∃ p : MvPolynomial Coord ℂ, ∀ s : SL,
    l (action φ s) = MvPolynomial.eval (entries s) p

theorem kill_triple (op : Q.openOrbit) (hz : Q.N = 0) (hi : D.degree.ker ≤ Q.r.ker)
    (hc : ∀ s, Commute u (φ s))
    (hf : Q.r D.frob = u * φ (diagonal (D.half D.frob)))
    (hj : ∀ s, (φ s).val ∈ B.J) (ha : AlgebraicSL φ) :
    ∀ z, φ (diagonal z) = 1 := by
  have hd (l : End ℂ V →ₗ[ℂ] ℂ) : Differentiable ℂ (fun t => l (action φ (upper t))) := by
    obtain ⟨p,hp⟩ := ha l
    simp_rw [hp]
    exact smooth_entries p
  obtain ⟨X,hX⟩ := velocity_of_smooth _ hd
  obtain ⟨ht,he⟩ := twisted_velocity Q φ u hi hc hf hj X hX
  have h0 : X = 0 := by
    apply open_zero Q op hz
    intro t
    obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (End ℂ V) B.J
    refine ⟨(hL _).mp (L.smul_mem t ((hL _).mpr ht)),fun w => ?_⟩
    rw [map_smul,he,smul_comm]
  subst X
  apply diagonal_trivial
  intro t
  exact Subtype.ext (Units.ext (upper_const (action φ) hX t))

#print axioms kill_triple
