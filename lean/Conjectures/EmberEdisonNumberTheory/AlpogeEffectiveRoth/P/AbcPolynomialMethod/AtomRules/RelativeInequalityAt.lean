import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable (T : Arithmetic.FinDecDepRulesData)

def Pt : Type := T.V × Bool
instance : Zero (Pt T) := ⟨(T.o, false)⟩
abbrev RelativeInequalityAt : Type := G.DepTightData T.dep (Pt T)
def RelativeInequalityAt.SubringLamCondition (m : ℕ) (a : RelativeInequalityAt T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def RelativeInequalityAt.DistCondition (a : RelativeInequalityAt T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def RelativeInequalityAt.relativeInequalityAt_2 : Option T.V → RelativeInequalityAt T → Prop
  | some z, a => a.y = (z, true) ∨ RelativeInequalityAt.DistCondition T a
  | none, a => a.y.2 = false
def up (s : UltrafilterTendstoAtTopRepData) (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) : submoduleInProof_6 (RelativeInequalityAt T) :=
  x.accCard fun a => G.UltrafilterTendstoAtTopRepData.S T.dep s (G.pointInProof (fun v => ((v, b) : Pt T)) a)

structure RelativeInequalityAtArithmeticData (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : CompleteRankLattice 𝔏]
  val : RelativeInequalityAt T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  ixImpl : Arithmetic.SubmoduleAtomRulesData T.ι T.V → Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V → 𝔏 → 𝔏 → ℝ
  hEvalNonneg : ∀ x x' : submoduleInProof_6 (RelativeInequalityAt T), 0 ≤ io (x.eval val) (x'.eval val)
  finBound_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', ixImpl r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * RealValuedLattice.rel S S'
  addBound_25 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', ixImpl r f S S'' ≤ ixImpl r f S S' + ixImpl r f S' S''
  valuationPrimesLeAdd_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : submoduleInProof_6 (RelativeInequalityAt T)) S, ixImpl r f (x.eval val ⊔ x'.eval val) S ≤
    ixImpl r f (x.eval val) S + ixImpl r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  valuationPrimesLeAdd : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : submoduleInProof_6 (RelativeInequalityAt T)) S, ixImpl r f S (x.eval val ⊓ x'.eval val) ≤
    ixImpl r f S (x.eval val) + ixImpl r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : submoduleInProof_6 (RelativeInequalityAt T)), x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) → subalgebraMvPolynomial_2 x ≤ w → Ψ v (x.eval val) ≤ ε
  fromColsBound : ∀ v (x x' : submoduleInProof_6 (RelativeInequalityAt T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  valuationPrimesMulVecLin : ∀ v a, RelativeInequalityAt.SubringLamCondition T m a → RelativeInequalityAt.relativeInequalityAt_2 T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ixImpl r f (val (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ))
    (val (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))) ≤ ε
  bLeFinrank : ∀ r ∈ T.rules, ∀ x x' : submoduleInProof_6 (RelativeInequalityAt T), x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) → x'.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) → x.ForAllDataInProof (RelativeInequalityAt.relativeInequalityAt_2 T (some r.z)) →
    x'.ForAllDataInProof (RelativeInequalityAt.relativeInequalityAt_2 T none) → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * RealValuedLattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => ixImpl r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] RelativeInequalityAtArithmeticData.rk

def RelativeInequalityAtArithmeticData.DepForAllDataCondition_2 {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RelativeInequalityAtArithmeticData T s m dp w ε)
    (𝒲 : List (submoduleInProof_6 (RelativeInequalityAt T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n))
    (submoduleZMod_12 : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |RealValuedLattice.val (x.eval L.val) -
    RealValuedLattice.val ((x.map (G.DepTightData.map fun v : Pt T => submoduleZMod_12 v.1)).eval (G.prodGt_2 ζ E σ))| ≤ subalgebraMvPolynomial_2 x * ε

variable {T}
structure OrderReductionHypotheses (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) : Prop where
  wf : T.ArithmeticBoundConditionCondition
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  subsetAdjoinInlMem : 1 ≤ m * s.N

variable (T)
def RelativeInequalityAtArithmeticData.ev {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RelativeInequalityAtArithmeticData T s m dp w ε) (b : Bool)
    (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end Arithmetic.E.AtomRulesTheory
