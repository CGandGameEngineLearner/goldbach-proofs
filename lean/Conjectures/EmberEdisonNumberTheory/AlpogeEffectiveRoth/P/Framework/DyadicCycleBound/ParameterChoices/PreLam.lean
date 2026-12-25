module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SignTypeDivLeDivLeft
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SignType
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ValFrameCellsData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ValFrameCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure FrameElimCondition where
  (a e K n₀ cp : ℕ)
structure PreData where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure PowBoundAddBoundLamSqLeData where
  (T' l H π b q ratFuncSubmodule SubmoduleMatrixCondition matrixInProof_10 k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co MatrixSubmoduleMvPolynomialCondition no γ₁ mvPolynomialInProof_119 σ₁ q₁ I₂ Ci logCondition_4 subringInProof_24 γ₂ hAddIdentity σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ logCondition_3 logCondition_2 logCondition_6 logCondition_5 Λ submoduleInProof_29 x₂ d kkImpl W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n pointSubmodule c₁ c c₂ g m₁ m₃ bbImpl w modularFormEta : ℕ)
  valuePos_26 : 0 < D

namespace PowBoundAddBoundLamSqLeData
variable (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData)
abbrev T := P.T' + (P.l + 1)
abbrev TwoNegCondition := Fin P.W₀ × zMod (P.T₂ + P.l₂)
abbrev lstMvPolynomial := Lst (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.mvPolynomialInProof_119 (P.l + 1) (0 + k.a + 1)
abbrev lst := lstCardFactorial (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev lstLst := P.lstMvPolynomial k ⊕ P.lst k × zMod (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev lst_2 := Lst (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.hAddIdentity P.l₂ (P.α k + k.a + 1) ⊕
  lstCardFactorial (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × zMod P.l₂
abbrev matrixLst (ε : zMod P.T' × zMod (P.l + 1) ≃+ zMod P.T)
    (ψ : (zMod P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → zMod P.T × Fin (P.H + 1) × Fin P.π →
      zMod P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.ratFuncSubmodule))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.SubmoduleMatrixCondition × Bool ⊕ Fin P.matrixInProof_10 ↪ zMod P.T) : MatrixSubmoduleSrcData :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.ratFuncSubmodule, P.SubmoduleMatrixCondition, P.matrixInProof_10, P.k₀, ε, P.TwoNegCondition, P.lstMvPolynomial k, P.lst k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def frameFrame := P.i₁ k + (P.H + 1) * P.k₁ k
def frameInProof : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.logCondition_3 else if j < P.frameFrame k then P.logCondition_2 else P.h,
  P.D, P.s, P.Δ, P.valuePos_26⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def preInProof := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def linearIndependentCond := 2 ^ (k.a * P.I₂) * P.n₂ k
def linearIndependentCond_2 := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.hAddIdentity + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def linearIndependentInProof (b : Bool) := cond b P.logCondition_5 P.logCondition_6
def cardSubmodule := 2 ^ (P.T₂ + P.l₂) * card (P.lstLst k)
def logHeightLeFinrank_2 (b : Bool) := 2 * P.linearIndependentInProof b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.linearIndependentCond k +
  10 ^ 6 * (P.linearIndependentInProof b * card (P.lst_2 k) + P.cardSubmodule k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def submoduleMvPolynomial := P.W₀ * P.logCondition_6 + P.submoduleInProof_29 * P.logCondition_5
def mvPolynomialInProof_9 := card P.TwoNegCondition * card (P.lst k) * 2 ^ (P.l + 1)
def p₁ : AddBoxData := ⟨0, 0, P.mvPolynomialInProof_9 k, 0, P.mvPolynomialInProof_9 k⟩
def p₂ : AddBoxData := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.logHeightLeFinrank_2 k false + P.logCondition_6 * card (P.lst_2 k) + P.linearIndependentCond k + (k.e * P.I₂ + 1) * P.T) +
    P.submoduleInProof_29 * (P.logHeightLeFinrank_2 k true + P.logCondition_5 * card (P.lst_2 k) + P.linearIndependentCond k + P.cardSubmodule k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.linearIndependentCond k + P.logCondition_6 * card (P.lst_2 k) + 3 * P.T) +
    P.submoduleInProof_29 * (P.linearIndependentCond k + P.cardSubmodule k + P.logCondition_5 * card (P.lst_2 k) + 3 * P.T)⟩
def p₃ : AddBoxData := ⟨1, P.submoduleMvPolynomial * P.kkImpl, 10 * (P.submoduleMvPolynomial * P.kkImpl + 1), 0, P.submoduleMvPolynomial * P.kkImpl + 1⟩
def pre : AddBoxData := P.p₁ k + (P.p₂ k + P.p₃)
def subringInProof := Nat.log 2 P.T + 1
def submoduleInProof_41 (u : ℕ) : AddBoxData := cInProof_2 k4.C₂ k4.K P.subringInProof P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def lamSubmodule := P.linearIndependentCond k + P.cardSubmodule k
def cbImpl : AddBoxData := ⟨P.lam, P.z ^ 2 * P.lam * k4.K * P.v, P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def powBoundCastInjective : AddBoxData := P.submoduleInProof_41 k4 (2 ^ (P.l + 1)) + (P.submoduleInProof_41 k4 (P.lamSubmodule k) + P.cbImpl k4)
def p : AddBoxData := P.powBoundCastInjective k k4 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.frameFrame k + 1 + (P.H + 1) * (P.p k k4).epImpl
abbrev VsImpl (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.valInProof_6 (P.frameFrame k + 1) ((P.H + 1) * (P.p k k4).epImpl) φ).mprInProof (Val.valInProof_6 0 (P.frameFrame k + 1) (signType_6 P.d))
end PowBoundAddBoundLamSqLeData

structure IdealIndRenameBindData (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) : Prop where
  oneMemPow : 1 ≤ P.I₁
  powBoundInProof : 0 + 3 ≤ 2 ^ P.I₁
  oneBound : 1 ≤ P.Co
  mulBoundInProof_4 : k.K * P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition
  powBoundInProof_18 : k.n₀ * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.no
  powDivisibility_2 : P.no ∣ 2 ^ (P.l + 1)
  mulLePow_13 : k.K * P.no ≤ 2 ^ (P.l + 1)
  addBound_44 : k.K * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) * P.no ≤ P.D₁
  oneBound_53 : 1 ≤ P.γ₁
  powBoundInProof_69 : P.γ₁ ≤ 2 ^ P.I₁
  addLtMvPolynomial : 6561 + k.a * P.I₁ < 2 ^ P.mvPolynomialInProof_119
  powBoundInProof_122 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  mvPolynomialBound_5 : 6561 + k.a * P.I₁ + P.mvPolynomialInProof_119 ≤ P.q₁
  addBound_84 : 0 + k.a + 1000 ≤ P.q₁
  addBound_77 : P.l + 1 ≤ P.q₁
  matrixBound_31 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) ≤ P.y
  powBoundInProof_152 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  powBoundInProof_147 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  powBoundInProof_130 : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))) + 3) + P.s ≤ P.logCondition_3
  smallInProof_2 : (signType_4 k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l + 1)).SignIdentityWittVectorCondition P.logCondition_3 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  matrixLeCard_3 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  y1Impl : 1 ≤ P.y
  D0Impl : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.logCondition_3
  HH : P.logCondition_3 ≤ P.logCondition_2
  l1 : 0 < P.q
  l2Impl : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  expLeNorm : (P.H + 1) * P.π + P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10 ≤ 2 ^ P.T
  logLeMul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ratFuncSubmodule
  addBound_3 : P.ratFuncSubmodule ≤ (P.H + 1) * P.π
  addLePow_2 : P.H + 1 ≤ 2 ^ P.b
  powerSeriesCardLe : P.b ≤ P.T
  powerSeries : 10 ^ 8 ≤ P.T
  b1Impl : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  b2Impl : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.SubmoduleMatrixCondition * 2 ^ P.T)
  b3Impl : card (P.lst k) ≤ 2 ^ P.T
  b4Impl : (P.k₀ + k.e * P.I₁ + P.SubmoduleMatrixCondition + P.matrixInProof_10 + (P.H + 1) * (P.π + card P.TwoNegCondition *
      (2 ^ (k.a * P.I₁ + 1) + card (P.lstMvPolynomial k) + card (P.lst k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.mvPolynomialInProof_119 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.pointSubmodule
  pointSubmoduleLePow : P.pointSubmodule ≤ 2 ^ P.T
  i1Impl : 1 ≤ P.I₂
  i2Impl : P.α k + 3 ≤ 2 ^ P.I₂
  i3Impl : 1 ≤ P.Ci
  i4Impl : k.K * P.Ci ≤ P.logCondition_4
  powBoundInProof_12 : k.n₀ * (P.Ci + P.logCondition_4) ^ 3 ≤ P.subringInProof_24
  powDivisibility : P.subringInProof_24 ∣ 2 ^ P.l₂
  mulLePow_6 : k.K * P.subringInProof_24 ≤ 2 ^ P.l₂
  addBound_23 : k.K * (P.Ci + P.logCondition_4) * P.subringInProof_24 ≤ P.D₁
  oneBound_24 : 1 ≤ P.γ₂
  powBoundInProof_48 : P.γ₂ ≤ 2 ^ P.I₂
  powStrictBound_4 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.hAddIdentity
  oneBound_20 : 1 ≤ P.y₂ k
  cardBound_23 : card (P.lstLst k) ≤ P.y₂ k
  powBoundInProof_110 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  powBoundInProof_102 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  powBoundInProof_98 : P.c₂ + P.W₀ * 2 ^ P.T * P.linearIndependentCond k * (4 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)) + 3) + P.s ≤ P.logCondition_2
  smallInProof : (signType_4 k.K P.Ci P.logCondition_4 P.l₂).SignIdentityWittVectorCondition P.logCondition_2 (P.W₀ * 2 ^ P.T * P.linearIndependentCond k) P.σ₂
  cardLePow_8 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.lstLst k) * 2 ^ P.T₂)) ≤ P.logCondition_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  powBoundInProof_119 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.logCondition_5 * 2 ^ (k.a * P.I₂ + 1)
  linearIndependentLePow : ∀ b, 2 * (P.linearIndependentInProof b * (2 ^ (k.a * P.I₂ + 1) + card (P.lst_2 k)) + P.cardSubmodule k + 1) ≤ 2 ^ P.Λ
  powStrictBound_6 : P.linearIndependentCond k < 2 ^ P.Λ
  powBoundInProof_109 : P.q₂ k ≤ 2 ^ P.Λ
  mulLeSubmodule : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.submoduleInProof_29 * 2 ^ P.T)
  submoduleBound_16 : (P.W₀ + P.submoduleInProof_29 + 1) * P.T ^ 5 ≤ P.x₂
  powBoundInProof_129 : P.x₂ ≤ 2 ^ P.T
  mulLePow_23 : P.W₀ * P.linearIndependentCond k ≤ 2 ^ P.T
  mvPolynomialBound_8 : P.c + P.mvPolynomialInProof_9 k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.linearIndependentCond_2 k + P.linearIndependentCond_2 k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.lst_2 k) + (P.frameFrame k + 1) * (P.d + 1) + 3 ≤ P.kkImpl
  mulLePow : 2 * P.submoduleMvPolynomial ≤ P.W₃ * 2 ^ (2 * P.kkImpl)
  valuationIdentity_8 : P.c + (P.mvPolynomialInProof_9 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.submoduleMvPolynomial * P.kkImpl + 1) * 2 ^ P.T + P.s ≤ P.logCondition_2
  x1 : 1 ≤ P.C₀
  x2Impl : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀'
  powBoundInProof_2 : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  powBoundInProof_8 : P.Δ ≤ P.v₀ * 2 ^ P.T
  valuePos_6 : 0 < P.n
  powBoundAddBoundLe : P.n ≤ P.T
  mulLePow_7 : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  powBoundInProof_43 : 512 * k4.C ^ 2 ≤ P.C₀
  powBoundInProof_63 : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀'
  addBound_49 : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D
  powBoundInProof_88 : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1)
  cardBound_24 : (card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) * 2 ^ (P.l + 1) ≤ P.v
  powBoundInProof_93 : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v
  mulBoundInProof_31 : k4.C₂ * P.v₀ ≤ P.v
  mulLePow_18 : k4.C₂ * P.v ≤ 2 ^ P.T
  powLeLamSubmodule : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.lamSubmodule k
  submoduleBound_12 : (P.W₀ + P.submoduleInProof_29) * P.lamSubmodule k ≤ P.v
  lamSubmoduleBound : 2 ^ (3 * P.T / 4 + k4.C₂) * P.lamSubmodule k ≤ P.v
  logLamLe_2 : P.kkImpl ≤ P.T
  powBoundInProof_106 : P.kkImpl ^ 2 ≤ P.z ^ k4.e'
  logLamLe : k4.C₃ ≤ P.z
  logLeLam : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam
  logBound_56 : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  powBoundInProof_111 : P.W₃ * 2 ^ (2 * P.kkImpl) * (P.kkImpl + 1) ≤ P.v
  powBoundInProof_103 : 2 ^ (P.T / 2 + 2 * P.kkImpl + P.kt) * P.T ^ k4.C₃ ≤ P.v
  mulBoundInProof_30 : k4.C₃ * P.v₀ ≤ P.v
  lamLePow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  topSetoidLe : 2 ≤ P.kkImpl
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → ValFrameCellsData (P.matrixLst k ε ψ cn) (P.VsImpl k k4 φ) (P.frameInProof k) (P.p k k4) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k k4) P.h P.h₀ P.pointSubmodule (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.preInProof k) P.g P.m₁ P.m₃
    P.bbImpl P.w P.modularFormEta

end
end ArithmeticProofFramework.DyadicCycleBound
