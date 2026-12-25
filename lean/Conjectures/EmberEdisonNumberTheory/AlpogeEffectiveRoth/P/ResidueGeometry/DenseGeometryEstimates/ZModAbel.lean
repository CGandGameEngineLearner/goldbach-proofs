import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory RadialMetricAction

private theorem monoSubmoduleInjectiveEq {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {z : W.M.F} (hz : IsFixedByStabilizer Z z) (t : LeadInlCarrier A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aevalEqU t.indAInProof).mono (submoduleInjective A Z)
  have subringInProof_8 := hz.mono (submoduleInjective_2 A Z)
  have n := hy.isCentered D t.indAInProof_2
  have xEqZero := hy.eqv.aevalEqU t.indAInProof_2
  exact ⟨by rw [(distIdentity_3 t.indepInProof_8 n xEqZero fx subringInProof_8).2, boxMidIdentityEq (y D)],
    by rw [boxMidIdentityEq (x A), (distIdentity_3 t.indepInProof_8 n xEqZero subringInProof_8 fx).2]⟩

private theorem distLeA {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {z : W.M.F} {a : ℝ} (hz : IsFixedByStabilizer Z z) (h : DistSubmoduleCondition a x y) (t : LeadInlCarrier A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(monoSubmoduleInjectiveEq hx hy hz (t.left Prod.fst)).1, (monoSubmoduleInjectiveEq hx hy hz t).1]
  exact (distBound_17 _ _ _).trans (h _ _ t.valuationIdentity_2)

private theorem distLeB {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : IsFixedByStabilizer Z z) (h : IndepDistCondition b y Z f z) (t : LeadInlCarrier A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(monoSubmoduleInjectiveEq hx hy hz (t.right f)).2, (monoSubmoduleInjectiveEq hx hy hz t).2]
  exact (distBound_17 _ _ _).trans (h _ t.indAInProof_2 t.valueEqZero_69)

theorem zModAbel : PrimeNeZeroCondition_26 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have zMod_8 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : IsFixedByStabilizer (pairVariables E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aevalEqU (shift hE hi f).1).mono (dependsOnGt (fun q : Γ × Δ => q.1 + f q.2) (pairVariables E Z))
  have subringInProof_8 := hz.mono (submoduleInjective_2 E Z)
  rw [← (distIdentity_3 t.indepInProof_8 (hy.isCentered D t.indAInProof_2) (hy.eqv.aevalEqU t.indAInProof_2) ((submoduleMatrixIsClosed _).1.box _ f₁ _ subringInProof_8)
    ((submoduleMatrixIsClosed _).1.box _ ((hx.aevalEqU hE).mono (submoduleInjective E Z)) _ subringInProof_8)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    distLeA hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    distLeB hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    distLeA hx hy hz h (t.right f)
  have s₄ := distLeB hx hy hz h' t (x := x) (A := E)
  rw [zMod_8] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end Arithmetic.E.DenseGeometryEstimates
