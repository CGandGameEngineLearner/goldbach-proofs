module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StepCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (c : BinaryForms.TopIntSmulSubData M)

theorem sIdentity_31 (x : M.F) : L2Filtration.PairingsCancelOnSteps c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration x) := fun _ => c.topIntSub _
theorem xIdentity_69 {x : M.F} (h : L2Filtration.PairingsCancelOnSteps c.z c.z' x) : c.valueNonnegPolynomialLe.mapFiltration x = x :=
  L2Filtration.ext (funext fun a => c.sIdentity_8 (h a))

theorem posNNReal {x : M.F} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    L2Filtration.PairingsCancelOnSteps c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := stepBoundInProof_22 hx (Λ • c.z) s
  rw [L2Filtration.stepBoundInProof h₀] at low high
  refine infEqLeftSupEqLeft c.topInProof fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem fixTopEq {x : M.F} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.valueNonnegPolynomialLe.mapFiltration x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.valueNonnegPolynomialLe.mapFiltration (Λ • c.z) = Λ • c.z := by rw [c.valueNonnegPolynomialLe.continuousContinuousEq_2, xIdentity_69 c c.topInProof.constSmul]
  rw [← xIdentity_69 c (posNNReal c hx h₀ hΛ), c.valueNonnegPolynomialLe.continuousContinuousEq, fix]
  rw [fix, matrixIdentity_2, matrixIdentity_2, c.lawEq]

theorem boxMatrixEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration c.z) (d.mapFiltration c.z')) {x : M.F} {B : ℝ≥0}
    (hx : L2Filtration.LowStepFtopData x B) (hip : conePairing (d.mapFiltration x) (d.mapFiltration c.z) = conePairing x c.z)
    (hk : L2Filtration.PairingsCancelOnSteps (d.mapFiltration c.z) (d.mapFiltration c.z') (d.mapFiltration x)) : d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  obtain ⟨comapBoundZeroLeOneLe, hMatrixIdentity_9, -⟩ := matrixIdentity_36 d hd (sIdentity_31 c x)
  have box : ∀ (Λ : ℝ≥0) {y}, conePairing (d.mapFiltration y) (d.mapFiltration c.z) = conePairing y c.z →
      d.mapFiltration (y ⊞₂ Λ • c.z) = d.mapFiltration y ⊞₂ Λ • d.mapFiltration c.z := fun Λ y hy => by
    rw [d.continuousContinuousEq, d.continuousContinuousEq_2]
    rw [d.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, hy]
  refine (hd.smul (2 * B + 1)).equivEqZero (hd.smulStepCondition comapBoundZeroLeOneLe _) (hd.smulStepCondition hk _) ?_
  rw [← box _ hip, ← box _ hMatrixIdentity_9, fixTopEq c hx (by positivity) (by push_cast; linarith)]

theorem clipStepConditionEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration c.z) (d.mapFiltration c.z')) {x : M.F}
    (hip : conePairing (d.mapFiltration x) (d.mapFiltration c.z) ≤ conePairing x c.z) (hk : L2Filtration.PairingsCancelOnSteps (d.mapFiltration c.z) (d.mapFiltration c.z') (d.mapFiltration x)) :
    d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  have clip : ∀ A : ℝ≥0, d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration (x.truncate A)) = d.mapFiltration (x.truncate A) := fun A => by
    refine boxMatrixEq c d hd (L2Filtration.lowIteEqLeft x A) ?_ (((stepCondition_12 A x).valueNonnegPolynomialLe d).comapBound hd hk)
    rw [matrixIdentity, matrixIdentity (x.truncate A)]
    exact (stepCondition_12 A x).lawEq d (by rwa [matrixIdentity, matrixIdentity c.z])
  have lim := L2Filtration.tendstoGeAtTop x
  exact tendsto_nhds_unique ((((d.lipschitzWithInProof_2.continuous.comp c.valueNonnegPolynomialLe.lipschitzWithInProof_2.continuous).tendsto x).comp lim).congr clip)
    ((d.lipschitzWithInProof_2.continuous.tendsto x).comp lim)

theorem appIdentity_33 {G : Type} [Group G] (a : Action G M) (g : G) (h : a.smul g c.z = c.z) (h' : a.smul g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.valueNonnegPolynomialLe.app ι ((a.hom g).app ι S) = (a.hom g).app ι (c.valueNonnegPolynomialLe.app ι S) := by
  have sum : ∀ {y : M.F}, a.smul g y = y → ∀ t,
      (a.hom g).app ι (BinaryForms.piSubspace fun _ => y.step t) = BinaryForms.piSubspace fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toAction.subInProof_109 g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).app_comap _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toAction.subInProof_109 g ι) _).symm
  rw [SubmoduleSystem.Action.appIdentity_26, (a.hom g).appIdentity, (a.hom g).appIdentity_3, (a.hom g).appIdentity, sum h, sum h, sum h']

structure ZIdentityComapBoundClipData (b b' : M.F) (k : ℕ) (c : BinaryForms.TopIntSmulSubData M) : Prop where
  z : c.z = BinaryForms.roundedTruncation (k * k) ((k : ℝ≥0) • b)
  comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps b b' x → L2Filtration.PairingsCancelOnSteps c.z c.z' x

theorem existsComapBoundInvInv {b b' : M.F} (h : L2Filtration.IsOpposite b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, ZIdentityComapBoundClipData b b' k c := by
  obtain ⟨c, -, hz, comapBound⟩ := BinaryForms.cellIff h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, L2Filtration.natAbsEqX] at hz
  exact ⟨c, hz, fun x hx a => comapBound _ (hx a)⟩

theorem zIdentityIdentity_5 (d : FiniteMassSubmoduleSystem.LaxHom M N) (R : ℕ) (x : M.F) : d.mapFiltration (BinaryForms.roundedTruncation R x) = BinaryForms.roundedTruncation R (d.mapFiltration x) :=
  congrArg (L2Filtration.discretize 1 0 one_pos) (L2Filtration.stepIdentityApplyIteEq_2 _ _ _ R x)

namespace ZIdentityComapBoundClipData
variable {c} {b b' : M.F} {k : ℕ} (hc : ZIdentityComapBoundClipData b b' k c) (h : L2Filtration.IsOpposite b b') (hk : k ≠ 0)
include hc hk

theorem subInProof_65 : StepCondition_7 c.z b := fun a => by
  rw [hc.z, BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem filterLeDist : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass / k + dist b (b.truncate k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.truncate k) ≤ √M.mass / k := by
    have := L2Filtration.distLeMul (θ := 0) one_pos ((k : ℝ≥0) • b.truncate k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.truncate k)]
    rw [RadialMetricAction.distIdentity, hc.z, BinaryForms.roundedTruncation, Nat.cast_mul, mulIdentity_191 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.truncate k)]

omit hk in
include h in
theorem comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps b b' c.z ∧ L2Filtration.PairingsCancelOnSteps b b' c.z' :=
  matrixNonposMatrixIdentity h c.topInProof (hc.comapBound b h.constSmul) (hc.comapBound b' h.constSmulConst)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  distIdentity_75 h (c.topInProof.smul _) (h.smulStep (hc.comapBoundZeroLeOneLe h).2 _) (c.topInProof.smulStepCondition (hc.comapBound b h.constSmul) _)

theorem valueNonnegPolynomialLe (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration b) (d.mapFiltration b')) :
    ∃ e, ZIdentityComapBoundClipData (d.mapFiltration b) (d.mapFiltration b') k e ∧ e.z = d.mapFiltration c.z ∧ e.z' = d.mapFiltration c.z' := by
  obtain ⟨e, he⟩ := existsComapBoundInvInv hd hk
  have hz : e.z = d.mapFiltration c.z := by rw [he.z, hc.z, zIdentityIdentity_5, d.continuousContinuousEq_2]
  obtain ⟨comapBoundZeroLeOneLe, hip, -⟩ := matrixIdentity_36 d hd (hc.comapBoundZeroLeOneLe (matrixIdentityMatrixBound d hd)).2
  have topInProof : L2Filtration.IsOpposite (d.mapFiltration c.z') (d.mapFiltration c.z) :=
    matrixIdentity_124 d c.topInProof.symm ((hc.subInProof_65 hk).lawEq d hip.le).le
  exact ⟨e, he, hz, (wIdentity_10 e.topInProof (hz ▸ topInProof.symm) (he.comapBound _ comapBoundZeroLeOneLe)).symm⟩

theorem clipStepConditionEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration b) (d.mapFiltration b')) {x : M.F}
    (hip : conePairing (d.mapFiltration x) (d.mapFiltration b) ≤ conePairing x b) (hx : L2Filtration.PairingsCancelOnSteps (d.mapFiltration b) (d.mapFiltration b') (d.mapFiltration x)) :
    d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.valueNonnegPolynomialLe hk d hd
  exact DistLeCoePosTheory.clipStepConditionEq c d (hz ▸ hz' ▸ e.topInProof) ((hc.subInProof_65 hk).lawEq d hip).le (hz ▸ hz' ▸ he.comapBound _ hx)

omit hk in
include h in
theorem isLocalRingIdentity {G : Type} [Group G] (a : Action G M) (g : G) (hb : a.smul g b = b) (hb' : a.smul g b' = b') :
    a.smul g c.z = c.z ∧ a.smul g c.z' = c.z' := by
  have hz : a.smul g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (L2Filtration.discretize 1 0 one_pos) ((coneIdentity_6 _ _ _ _).trans (congrArg _ (coneIdentity_2 _ _ _ _)))
  have topInProof : L2Filtration.IsOpposite (a.smul g c.z) (a.smul g c.z') := (coneInProof_5 _ _).2 c.topInProof
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps (a.smul g b) (a.smul g b') (a.smul g c.z') := (coneInProof_4 _ _).2 (hc.comapBoundZeroLeOneLe h).2
  rw [hz] at topInProof
  rw [hb, hb'] at comapBoundZeroLeOneLe
  exact ⟨hz, wIdentity_10 c.topInProof topInProof (hc.comapBound _ comapBoundZeroLeOneLe)⟩
end ZIdentityComapBoundClipData

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
