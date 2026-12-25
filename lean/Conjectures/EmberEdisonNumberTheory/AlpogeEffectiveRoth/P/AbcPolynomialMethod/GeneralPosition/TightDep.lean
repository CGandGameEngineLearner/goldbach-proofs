import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightAtom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.Matrix

open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

section tightInProof
variable {ι : Type} (dep : ι → ℕ)

abbrev FamElimInrDepNilData : Type := PrimePowerModules.WittCoordinatePolynomials.elimInr dep

def FamElimInrDepNilData.submatrixIdentity {dep : ι → ℕ} (β : FamElimInrDepNilData dep) : ι := β.1.1

def FamElimInrDepNilData.matrixDep {dep : ι → ℕ} (β : FamElimInrDepNilData dep) : ℕ := β.1.2

abbrev matrixInProof_2 : Type := FamElimInrDepNilData dep × Bool

def finrankIdentity {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : matrixInProof_2 dep → M) : matrixInProof_2 dep → M
  | (β, false) => E (β, false) + y (FamElimInrDepNilData.submatrixIdentity β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0) : matrixInProof_2 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = FamElimInrDepNilData.matrixDep q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def subgroupEquivEval [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : FamElimInrDepNilData dep => FamElimInrDepNilData.submatrixIdentity β ∈ T).card

structure DepTightData (V : Type) where
  y : V
  s : FamElimInrDepNilData dep → ℝ≥0
  t : FamElimInrDepNilData dep → ℝ≥0
  β : ℝ

variable {dep}

def DepTightData.map {V V' : Type} (f : V → V') (x : DepTightData dep V) : DepTightData dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def prodGt_2 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p}
    {n : ℕ} (ζ : Ultralimits.BotStepLinesCases W n) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ)
    (x : DepTightData dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (finrankIdentity dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def pointInProof {V V' : Type} (f : V → V') : IhCases ι V → IhCases ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace UltrafilterTendstoAtTopRepData
variable (dep) (s : UltrafilterTendstoAtTopRepData) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def integralIdentity (β : FamElimInrDepNilData dep) (α : ℝ) : DepTightData dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def aevalEqRange (ω : ι → ℝ≥0) (γ : ℝ) : DepTightData dep V := ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), γ * s.N⟩

def isOpenMemTarget (z : V) (T : Finset ι) (θ : ℝ) : DepTightData dep V :=
  ⟨z, fun β => if FamElimInrDepNilData.submatrixIdentity β ∈ T then 1 else 0, 0, subgroupEquivEval dep T * s.A - θ * s.N⟩

def depInProof_7 (β : FamElimInrDepNilData dep) : submoduleInProof_6 (DepTightData dep V) := .atom (integralIdentity dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : submoduleInProof_6 (DepTightData dep V) :=
  match (Finset.univ : Finset (FamElimInrDepNilData dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .submoduleInProof_118 (depInProof_7 dep s β) (l.map (depInProof_7 dep s))

def idealMvPowerSeries : submoduleInProof_6 (DepTightData dep V) :=
  M dep s ⊓ .submoduleInProof_45 (.atom (aevalEqRange dep s 1 1)) ((Finset.univ : Finset (FamElimInrDepNilData dep)).toList.map fun β =>
    .atom (integralIdentity dep β (s.A + s.ε * s.N)))

def S : IhCases ι V → submoduleInProof_6 (DepTightData dep V)
  | .t z T θ => (M dep s ⊓ .atom (isOpenMemTarget dep s z T θ)) ⊔ idealMvPowerSeries dep s
  | .c ω γ => (M dep s ⊓ .atom (aevalEqRange dep s ω γ)) ⊔ idealMvPowerSeries dep s

end UltrafilterTendstoAtTopRepData

end tightInProof

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def subInProof_4 (s : UltrafilterTendstoAtTopRepData) (ζ : Ultralimits.BotStepLinesCases W n) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : submoduleInProof_6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (prodGt_2 ζ E σ)

end Mod

end Arithmetic.G
