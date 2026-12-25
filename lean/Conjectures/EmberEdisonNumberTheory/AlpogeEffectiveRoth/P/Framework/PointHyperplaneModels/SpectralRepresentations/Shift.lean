module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
variable {A B C W X Y Z : PointHyperplaneModel a}

theorem matrixIdentityEq_4 (A B : PointHyperplaneModel a) : pairing A B = pairing B A := matrixIdentity _ _
theorem tendstoGtAtTop_9 (A : PointHyperplaneModel a) : pairing A A = radius (A.f 0) ^ 2 := matrixEqPow _
theorem valueNonneg_76 (A : PointHyperplaneModel a) : 0 ≤ pairing A A := by rw [tendstoGtAtTop_9]; positivity
theorem mulIdentity_49 (c : ℝ≥0) (A B : PointHyperplaneModel a) : pairing (c • A) B = c * pairing A B := matrixIdentity_4 c _ _
theorem mulIdentity_86 (c : ℝ≥0) (A B : PointHyperplaneModel a) : pairing A (c • B) = c * pairing A B := matrixIdentity_2 c _ _
theorem eqvEqvEq {A' B' : PointHyperplaneModel a} (h : Eqv A A') (h' : Eqv B B') : pairing A B = pairing A' B' := by
  rw [pairing, h.1, h'.1]
theorem eqvInProof_2 (A : PointHyperplaneModel a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqvInProof (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqvE (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqvSmul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem eqvInProof_23 {Z' : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (h' : IsBoxSum X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem xIdentitySmul (h : Compatible A B) (c : ℝ≥0) : Compatible (c • A) B := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul c 1
theorem boxCondition (h : Compatible A B) (c : ℝ≥0) : Compatible A (c • B) := (xIdentitySmul h.symm c).symm
theorem addIdentity_161 (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) : pairing W Z = pairing W X + pairing W Y := by
  rw [matrixIdentityEq_4 W, matrixIdentityEq_4 W, matrixIdentityEq_4 W, h.tendstoGtAtTop_4 hX hY]
theorem boxCondition_8 (h : IsBoxSum X Y Z) : Compatible Z X := h.topBoxCondition (topConstSmul X) h.1.symm
theorem eqvInProof_22 (h : IsBoxSum X Y Z) : Compatible Z Y := h.topBoxCondition h.1 (topConstSmul Y)

theorem distEqAdd (A B : PointHyperplaneModel a) : dist (A.f 0) (B.f 0) ^ 2 = pairing A A + pairing B B - 2 * pairing A B := by
  rw [integrableOnEqIoi, tendstoGtAtTop_9, tendstoGtAtTop_9]
theorem distIdentity_48 (h : Compatible A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, A.matrixEqMatrixEq (eventuallyGtAtTopMono 0),
    B.matrixEqMatrixEq (eventuallyGtAtTopMono 0), h.matrixEqIntegral_3 (eventuallyGtAtTopMono 0)]
theorem eqvInProof_16 (h : Compatible A B) (h0 : pairing A A + pairing B B - 2 * pairing A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← distEqAdd] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((distIdentity_48 h).trans hf)⟩
theorem boxCondition_2 {X' Y' Z' : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (hZImpl : Eqv Z Z') :
    IsBoxSum X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← hZImpl.1, h.2.1], by rw [← hX.2, ← hY.2, ← hZImpl.2, h.2.2]⟩
theorem boxCondition_9 (hAB : Compatible A B) (hAC : Compatible A C) (hBC : Compatible B C) (h₁ : pairing C A = pairing A A + pairing B A)
    (h₂ : pairing C B = pairing A B + pairing B B) (h₃ : pairing C C = pairing A C + pairing B C) : IsBoxSum A B C := by
  have hs := boxConditionBox hAB
  refine boxCondition_2 hs (eqvInProof_2 _) (eqvInProof_2 _) (eqvInProof_16 (hs.topBoxCondition hAC hBC) ?_)
  rw [hs.tendstoGtAtTop_4 hAC hBC, hs.tendstoGtAtTop_4 (boxCondition_8 hs).symm (eqvInProof_22 hs).symm,
    addIdentity_161 hs (topConstSmul A) hAB.symm, addIdentity_161 hs hAB (topConstSmul B)]
  linarith [matrixIdentityEq_4 A C, matrixIdentityEq_4 B C]
theorem boxConditionGe (h : Compatible A B) : IsBoxSum A ((0 : ℝ≥0) • B) A :=
  ⟨boxCondition h 0, by simp, by simp⟩
theorem eqvGe (h : Compatible A B) (h0 : pairing A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqvInProof_16 (boxCondition h 0) (by simpa [mulIdentity_49, mulIdentity_86] using h0)
theorem boxCondition_7 {P D D' V R R' : PointHyperplaneModel a} (h : IsBoxSum P D R) (h' : IsBoxSum P D' R') (hV : IsBoxSum R V R') :
    IsBoxSum D V D' := by
  have hCardLeR := (boxCondition_8 hV).symm
  have hP : ∀ {W}, Compatible P W → Compatible R W → Compatible R' W → Compatible D W ∧ Compatible V W ∧ Compatible D' W ∧
      pairing D' W = pairing D W + pairing V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.topBoxCondition_2 h₁ h₂
    have hV' := hV.topBoxCondition_2 h₂ h₃
    have hD' := h'.topBoxCondition_2 h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.tendstoGtAtTop_4 h₁ hD, hV.tendstoGtAtTop_4 h₂ hV', h'.tendstoGtAtTop_4 h₁ hD']
  have a₁ := hP (topConstSmul P) (boxCondition_8 h) (boxCondition_8 h')
  have a₂ := hP (boxCondition_8 h).symm (topConstSmul R) hCardLeR.symm
  have a₃ := hP (boxCondition_8 h').symm hCardLeR (topConstSmul R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact boxCondition_9 b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendstoGtLim {E : Type*} [MetricSpace E] [RadialMetricAction E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => conePairing (x n) (y n)) atTop (𝓝 (conePairing x' y')) := by
  simpa only [Function.comp_def] using (continuousGtMatrix.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendstoGeDist {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuousGt.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def subfieldInProof_3 (A : ℕ → PointHyperplaneModel a) (B : PointHyperplaneModel a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem constIdentity_4 (B : PointHyperplaneModel a) : subfieldInProof_3 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem subfieldInProof_3.tendstoGtAtTop_4 {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) (W : PointHyperplaneModel a) :
    Tendsto (fun n => pairing (A n) W) atTop (𝓝 (pairing B W)) :=
  tendstoGtLim h.1 tendsto_const_nhds
theorem subfieldInProof_3.tendstoGtAtTop_9 {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) :
    Tendsto (fun n => PointHyperplaneModel.pairing (A n) (A n)) atTop (𝓝 (PointHyperplaneModel.pairing B B)) :=
  tendstoGtLim h.1 h.1
theorem subfieldInProof_3.shift {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) (k : ℕ) : subfieldInProof_3 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem limIdentity_2 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → PointHyperplaneModel a} (hc : Tendsto c atTop (𝓝 c')) (h : subfieldInProof_3 A B) :
    subfieldInProof_3 (fun n => c n • A n) (c' • B) :=
  ⟨(RadialMetricAction.continuousGe.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (RadialMetricAction.continuousGe.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem subfieldInProof_61 {X Y Z : ℕ → PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel a} (h : ∀ n, IsBoxSum (X n) (Y n) (Z n))
    (h' : IsBoxSum X' Y' Z') (hX : subfieldInProof_3 X X') (hY : subfieldInProof_3 Y Y') : subfieldInProof_3 Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendstoGeDist hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendstoGeDist hX.2 hY.2
theorem eventuallyAtTopLeAddLeft {X Y : ℕ → PointHyperplaneModel a} {X' Y' : PointHyperplaneModel a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (ecInProof_2 : ∀ m n, Compatible (X m) (X n)) (hXY : ∀ m n, Compatible (X m) (Y n)) (ecInProof_3 : ∀ m n, Compatible (Y m) (Y n))
    (hX : subfieldInProof_3 X X') (hY : subfieldInProof_3 Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.ecInProof (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => ecInProof_2 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => ecInProof_3 _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem addBound_148 {R D π : PointHyperplaneModel a} (hX : IsBoxSum R D X) (hA : IsBoxSum R C A) (eqvInProof_52 : Compatible X A) (hR : Compatible R π)
    (eqvInProof_57 : Compatible X π) (eqvInProof_59 : Compatible A π) : submonoidInProof_7 X A π ≤ (pairing X π - pairing A π) / 2 + pairing C π := by
  have hD := hX.topBoxCondition_2 hR eqvInProof_57
  have hC := hA.topBoxCondition_2 hR eqvInProof_59
  have hXR := boxCondition_8 hX
  have hXC := (hA.topBoxCondition_2 hXR.symm eqvInProof_52.symm).symm
  have h := submonoidBound (boxConditionGe (topConstSmul X)) hA hXR hXC (xIdentitySmul hXR 0) (xIdentitySmul hXC 0) π
  rw [submonoidIdentity_2 hX hD, submonoidIdentity _ C, submonoidIdentity_2 (boxConditionGe hXC.symm).symm hC] at h
  linarith [hX.tendstoGtAtTop_4 hR hD, hA.tendstoGtAtTop_4 hR hC]
theorem powIdentity_368 (h : A.IsStarExtremal) : A.S ^ 2 = (p - 1) ^ 2 * pairing A A / 2 := by
  classical
  have h₁ := (topConstSmul A).matrixIdentity_87 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, matrixEqPow] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem addBound_180 [IsAlgClosed K] (hM : M.mass = 1) {P R : PointHyperplaneModel a} (hP : P.IsStarExtremal) (hR : R.IsStarExtremal)
    (h : Compatible P R) : (p + 1) * pairing P R ≤ p * pairing P P + pairing R R := by
  have h₁ := completionIdentityBound hM P hR
  have h₂ : P.S ^ 2 ≤ completionIdentity P R ^ 2 := pow_le_pow_left₀ (valueNonneg _) h₁ 2
  rw [powIdentity_368 hP, completionIdentityEqPow h, ← tendstoGtAtTop_9, ← tendstoGtAtTop_9] at h₂
  linarith

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
