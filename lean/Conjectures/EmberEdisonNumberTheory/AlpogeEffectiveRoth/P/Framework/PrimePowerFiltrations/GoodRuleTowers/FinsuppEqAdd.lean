module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.StarIdentity

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem submoduleMatrix_48 {Z : MixedSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, IsFixedByStabilizer Z (y v)) (s) : IsFixedByStabilizer Z (fibZMod p C y s) := fun g hg => by
  rw [actSubmoduleGt]
  exact DupNamespaceIsDenseTheory.memMapInvFunEq C (fun v hvImpl => hy v hvImpl g hg) s

def finsuppEqAdd (x y : PrimePowerFiltrationRule W n) (s : OnePoint (ZMod p)) (E : MixedSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  lab x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem natDegreeEqAlgebraMap (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : PrimePowerFiltrationRule W n, finsuppEqAdd x y s = fun E => starIdentity x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : PrimePowerFiltrationRule W n}
theorem eqvInProof_14 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (finsuppEqAdd x y s) := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he]
  exact (eqvStarIdentity hx hy).comp (uniqueApplySymmApply e.toEquiv)

variable [W.IsDense]
theorem matrixCondition_17 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (s) {E} (hE : IsUniformLocal E) : IsPolarToInvariants (finsuppEqAdd x y s E) := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he]
  exact (starIdentity_8 hx hy).isCentered _ (hE.comp (uniqueApplySymmApply e.toEquiv))
theorem starIdentityHx (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s) := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he, he]
  exact compDefMapAddGt e (starIdentity_6 hx hy hx' hy' h₁ h₂)
theorem indAllHx (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y') {s}
    (h : Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he, he] at h
  exact indAllInProof hx hy hx' hy' (compDefAddEquiv e h)

theorem traceEqZero_2 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (MixedSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsUniformLocal (pairVariables E E') →
      fibZMod p C (fun v => X v E ⊞₂ Y v E') s = fibZMod p C (fun v => X v E) s ⊞₂ fibZMod p C (fun v => Y v E') s)
    {Φ Ψ : (MixedSampleSpace → Γ) → W.M.F} (resInProof_6 : ∀ E, IsUniformLocal E → IsPolarToInvariants (Φ E)) (matrixCondition_99 : ∀ E, IsUniformLocal E → IsPolarToInvariants (Ψ E))
    (mvPolynomialBound_4 : ∀ E, IsUniformLocal E → IsPolarToInvariants (fibZMod p C (fun v => X v E) s) ∧ aevalEqRange W θ (fibZMod p C (fun v => X v E) s) = Φ E)
    (ratFunc_6 : ∀ E, IsUniformLocal E → aevalEqRange W θ (fibZMod p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', IsUniformLocal (pairVariables E E') →
      aevalEqRange W θ (fibZMod p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨topInProof_2, hAddIdentity_51⟩ := mvPolynomialBound_4 E hE.computableGt
    have isOpenMemTarget := distLeLamSubmodule hE.computableGt hE.pEqZero (submoduleMatrix_48 (fun v _ => (hX v).aevalEqU hE.computableGt) s)
      (submoduleMatrix_48 (C := C) (fun v _ => (hY v).aevalEqU hE.snd) s) θ topInProof_2 (hAddIdentity_51 ▸ resInProof_6 E hE.computableGt)
    rw [hAddIdentity_51, ratFunc_6 E' hE.snd, (matrixConditionIffPolynomialIff _).1 (matrixCondition_99 E' hE.snd), valueEqZero_8, mul_zero, ← add E E' hE] at isOpenMemTarget
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm isOpenMemTarget (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.addGt fun c => c)]
  exact congrArg (fun z => aevalEqRange W θ (fibZMod p C z s)) (funext fun v => le v E E' hE)

end ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
