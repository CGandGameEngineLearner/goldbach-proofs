import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.PrimesSubmoduleMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleConditionDisjointCondition

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

private theorem isUnitZMod_7 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem locIdentity_31 {Γ : Type} (g h : subgroupEquiv) (X : MixedSampleSpace → Γ) :
    moveVar (g * h * g⁻¹) (moveVar g X) = moveVar g (moveVar h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section ValuationFilterCondition
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def matrixDep_15 (u c : ι → ZMod N) : (matrixInProof_2 dep → ZMod N) →+ (matrixInProof_2 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.FamElimInrDepNilData.submatrixIdentity β) * v (β, true)
    | (β, true) => u (G.FamElimInrDepNilData.submatrixIdentity β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem surjectiveMatrixDep_2 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (matrixDep_15 (dep := dep) u c) := by
  intro w
  let x : FamElimInrDepNilData dep → ZMod N := fun β => ((hu (G.FamElimInrDepNilData.submatrixIdentity β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.FamElimInrDepNilData.submatrixIdentity β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.FamElimInrDepNilData.submatrixIdentity β) * x β + c (G.FamElimInrDepNilData.submatrixIdentity β) * x β = w (β, false)
    ring
  · change u (G.FamElimInrDepNilData.submatrixIdentity β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem matrixDepIdentity_7 (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ)
    (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) (ω : MixedSampleSpace) :
    (fun α => matrixDep_9 q PrimrecConstCondition z E α ω) =
      matrixDep_15 (fun l => (q : ZMod N) ^ PrimrecConstCondition l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end ValuationFilterCondition

theorem locZModFinrankIdentity {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : RootAckPrimesLogSizesData d n) {dep : ι → ℕ} {F : matrixInProof_2 dep → submoduleInProof_63} {z : ι → ℤ}
    {g : subgroupEquiv} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : ExplicitBoundsCondition (submoduleInProof_91 g F) (G.finrankIdentity dep z F) p')
    (hy : DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 S F y e (p + p') m) : DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, zModAddBound, locZMod_2, zModCongrF, -⟩ :=
      submoduleConditionLocMeasure
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P hPW logHeightInProof_8 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have hgEImpl := zModAddBound _ (submoduleInProof_91 g F) (G.finrankIdentity dep z F) _ p p' (locZMod_2 _ F E p hE hF g) hoff
  let Φ := matrixDep_15 (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.finrankIdentity dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.FamElimInrDepNilData.submatrixIdentity β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW logHeightInProof_8 _ <|
    zModCongrF _ (G.finrankIdentity dep z F) (fun α => moveVar g (E α)) (p + p') F Φ hgEImpl
      (surjectiveMatrixDep_2 _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((locIdentity_31 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y from ArithmeticGaussianGeometry.resIdentity_5 P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem depZModGt (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ) (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : IsUniformLocal fun ω α => E α ω) :
    IsUniformLocal fun ω α => matrixDep_9 q PrimrecConstCondition z E α ω := by
  have hs := surjectiveMatrixDep_2 (dep := dep) (fun l => (q : ZMod N) ^ PrimrecConstCondition l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype _ hs) using 1
  funext ω
  exact matrixDepIdentity_7 PrimrecConstCondition z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem finrankIdentityIdentity_17 (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ) (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ PrimrecConstCondition l * y l = z l) :
    G.finrankIdentity dep y (matrixDep_9 q PrimrecConstCondition 0 E) = matrixDep_9 q PrimrecConstCondition z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω +
        y (G.FamElimInrDepNilData.submatrixIdentity β) * ((q : ZMod N) ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * E (β, true) ω) =
      E (β, false) ω + (z (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace DepPrimesMatrixDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)

theorem levelIsExact (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ) :
    a.LevelSubgroupEquivCondition (a.primesSubmoduleMatrix z s t b) := by
  intro P hP realInProof_31 E hE h hh
  have hF := depZModGt a.naturalInProof_13 z E (isUnitZMod_7 realInProof_31 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => moveVar h (matrixDep_9 a.q a.naturalInProof_13 z E α)) =
      matrixDep_9 a.q a.naturalInProof_13 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change moveVar h (E (β, false)) ω + _ * moveVar h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * moveVar h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.hResIdentity P (matrixDep_9 a.q a.naturalInProof_13 z E) (G.wt dep s t)).step b) =
    (K.level.hResIdentity P (matrixDep_9 a.q a.naturalInProof_13 z E) (G.wt dep s t)).step b
  rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hz.zMod_5 _ _ h hF, hfix]

theorem evalGt_22 {α : Type} (U : α → primesSubmodule A n (matrixInProof_2 dep)) (x : submoduleInProof_6 α)
    (hU : ∀ i, a.LevelSubgroupEquivCondition (U i)) :
    a.LevelSubgroupEquivCondition fun P E => x.eval fun i => U i P E := by
  intro P hP realInProof_31 E hE h hh
  induction x with
  | atom i => exact hU i P hP realInProof_31 E hE h hh
  | sup x y ihx ihy => exact (SubmoduleSystem.Hom.appIdentity_3 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (SubmoduleSystem.Hom.appIdentity _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end DepPrimesMatrixDepData

end ExplicitBounds.PrimeLevels
