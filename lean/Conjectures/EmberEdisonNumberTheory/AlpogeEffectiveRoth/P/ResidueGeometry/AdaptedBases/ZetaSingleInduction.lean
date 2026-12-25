module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.VolumeIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.MeasurableSpace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

def submoduleZMod_57 (z : σ → ℤ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) : σ × Bool → MixedSampleSpace → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def submoduleZMod_56 (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def fractionRingSubring (ζ : Ultralimits.BotStepLinesCases W n) (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (submoduleZMod_57 z E) (submoduleZMod_56 n j s t)
private theorem submoduleZModIdentity_27 (z : σ → ℤ) (s t : σ → ℝ≥0) : fractionRingSubring ζ j E z s t = ζ (submoduleZMod_57 z E) (submoduleZMod_56 n j s t) := rfl

structure CardSubMembershipCondition (ζ : Ultralimits.BotStepLinesCases W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) where
  ex : ValuationSubringMvPolynomial ζ κ
  lt : ∀ β, j β < n
  valuationIdentity_2 : IsUniformLocal fun ω α => E α ω
  b : SubmoduleZModSubfieldModulesData ζ κ j E

theorem submoduleSubfield_44 {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (X : SubfieldActSubgroupZModModulesData m Ω κ) : L2Filtration.IsOpposite (X.ζ (isHomogeneousMemAlgebraMap (basisVec 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  addEqSpan (p := p) (basisVec 1) ▸ (X.bGt.toSubfieldSubringMassModulesData.spanGt_3 1).topInProof 1

section Plane
variable {m : ℕ}
private theorem spanSubring (v : VectorModPow p m) : ModulesCondition (.span _ {v} : subringInProof_5 p m) := .inl (Submodule.fg_span_singleton v)
private theorem subringInProof_294 (l : ℕ) : ModulesCondition (hyp 1 l : subringInProof_5 p m) := .inr (filterUpwardsEventuallyNeAtTop 1 l)
private theorem submoduleSubfieldMemSubring_2 {l l' : ℕ} (ne : l ≠ l') : basisVec l ∈ (hyp 1 l' : subringInProof_5 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem isComplSpan_2 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {basisVec 0 + w • basisVec 1} : subringInProof_5 p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := addIdentity_117 (1 : stableGLModPow p m) w
  have statement_eq_proof_type : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := isComplSpan g 0
  rwa [zero, statement_eq_proof_type] at this
end Plane

namespace CardSubMembershipCondition
variable (d : CardSubMembershipCondition ζ κ j E)
def prodIdentity_5 (β : σ) (z : ZMod (p ^ (j β + 1))) : MatrixZModCondition W.M := ((d.b.X β).finsuppEqAdd z).map (d.b.logLeNatAbs β)
def uEqToLex (β : σ) : MatrixZModCondition W.M := MatrixZModCondition.map (d.b.logLeNatAbs β) ⟨_, _, submoduleSubfield_44 (d.b.X β)⟩
structure ZIdentityComapBoundClipData (C : MeasurableSpaceMeasureFinCellData (subringInProof σ) (W.M.Sub Unit)) : Prop where
  hCellEqProdIdentity : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.prodIdentity_5 β 0).up.step a
  hCellEqProdIdentity_2 : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.prodIdentity_5 β 0).totalDegreeIffEval.step a
  hCellEqStep : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.uEqToLex β).up.step a
  hCellEqStep_2 : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.uEqToLex β).totalDegreeIffEval.step a
  comapBound : ∀ S, (∀ β, (d.prodIdentity_5 β 0).MeasurableSetCellCondition S ∧ (d.uEqToLex β).MeasurableSetCellCondition S) → C.MeasurableSetCellCondition S

private abbrev Z (β : σ) (N : subringInProof_5 p (j β)) : W.M.F := isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ N)

private theorem prodIdentityEqSpan (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.prodIdentity_5 β w).up = d.Z β (.span _ {basisVec 0 + w • basisVec 1}) := by
  rw [← addEqSpan]
  exact congrArg (isHomogeneousInProof (d.b.logLeNatAbs β)) ((d.b.X β).algebraMapEqFinrank w)
private theorem prodIdentityEqSpan_2 (β : σ) : (d.prodIdentity_5 β 0).up = d.Z β (.span _ {basisVec 0}) := by
  rw [prodIdentityEqSpan, zero_smul, add_zero]
private theorem prodIdentityIdentity_3 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.prodIdentity_5 β w).totalDegreeIffEval = d.Z β (hyp 1 0) := rfl
private theorem spanIdentity_116 (β : σ) : (d.uEqToLex β).up = d.Z β (.span _ {basisVec 1}) := by
  rw [← addEqSpan]
  rfl
private theorem zetaEq (β : σ) : (d.uEqToLex β).totalDegreeIffEval = d.Z β (hyp 1 1) := rfl

private theorem coneMatrixIdentity {β : σ} {A A' N : subringInProof_5 p (j β)} (o : L2Filtration.IsOpposite ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : L2Filtration.PairingsCancelOnSteps ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    L2Filtration.PairingsCancelOnSteps (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FiniteMassSubmoduleSystem.coneInProof_5 _ _ o).sEqStep _).2 ?_
  rw [FiniteMassSubmoduleSystem.matrixIdentity_43, FiniteMassSubmoduleSystem.matrixIdentity_43]
  exact (o.sEqStep _).1 h

private theorem supportIdentityHA {β β' : σ} (ne : β ≠ β') {A A' : subringInProof_5 p (j β)} {N : subringInProof_5 p (j β')} (hA : ModulesCondition A)
    (hA' : ModulesCondition A') (hN : ModulesCondition N) (o : L2Filtration.IsOpposite (d.Z β A) (d.Z β A')) :
    L2Filtration.PairingsCancelOnSteps (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.sEqStep _).2 ?_
  rw [d.b.supportIdentity β' β N A ne.symm hN hA, d.b.supportIdentity β' β N A' ne.symm hN hA', add_zero]

private theorem prodIdentity_62 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : subringInProof_5 p (j β')} (hN : ModulesCondition N) :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.Z β' N) := by
  have o := (d.prodIdentity_5 β w).topInProof
  rw [MatrixZModCondition.DifferentiableOnIccCondition, prodIdentityEqSpan, prodIdentityIdentity_3] at *
  exact d.supportIdentityHA ne (spanSubring _) (subringInProof_294 0) hN o

private theorem prodIdentity_63 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : subringInProof_5 p (j β)} (hN : ModulesCondition N)
    (e : N ≤ hyp 1 0 ∨ basisVec 0 + w • basisVec 1 ∈ N) : (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.Z β N) := by
  have bGt := (d.b.X β).bGt.toSubfieldSubringMassModulesData
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (basisVec 0 + w • basisVec 1 : VectorModPow p (j β))
  rw [MatrixZModCondition.DifferentiableOnIccCondition, prodIdentityEqSpan, prodIdentityIdentity_3]
  refine d.coneMatrixIdentity (bGt.topInProof (.inl fg) (subringInProof_294 0) (isComplSpan_2 w)) ?_
  rcases e with e | e
  · exact bGt.comapBoundHA fg (filterUpwardsEventuallyNeAtTop 1 0) (isComplSpan_2 w) hN (.inr e)
  · exact bGt.comapBoundHA_2 fg (filterUpwardsEventuallyNeAtTop 1 0) (isComplSpan_2 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem specIdentity_2 : L2Filtration.TopComapBoundConstData (fun α : σ × Bool => d.Z α.1 (.span _ {basisVec α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).bGt.toSubfieldSubringMassModulesData.spanGt_3 1
  have topInProof := fun α : σ × Bool => FiniteMassSubmoduleSystem.coneInProof_5 _ (d.b.logLeNatAbs α.1 Unit) ((frame α.1).topInProof α.2.toNat)
  refine ⟨topInProof, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).comapBound b.toNat b'.toNat).imp (d.coneMatrixIdentity ((frame β).topInProof _)) (d.coneMatrixIdentity ((frame β).topInProof _))
  · exact ⟨d.supportIdentityHA ne (spanSubring _) (subringInProof_294 _) (spanSubring _) (topInProof (β, b)),
      d.supportIdentityHA ne (spanSubring _) (subringInProof_294 _) (subringInProof_294 _) (topInProof (β, b))⟩

theorem cellIff : ∃ C, d.ZIdentityComapBoundClipData C := by
  obtain ⟨C, coord, comapBound⟩ := d.specIdentity_2.cellIff
  let π : (σ × Bool → ℝ) → subringInProof σ := fun x β => (x (β, false), x (β, true))
  have measurableGtENNReal : Measurable π := by fun_prop
  refine ⟨C.comapSubmodule π measurableGtENNReal, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => comapBound S (fun ⟨β, b⟩ => ?_) _ (measurableGtENNReal hE)⟩
  · exact d.prodIdentityEqSpan_2 β ▸ (coord (β, false) a).1
  · exact d.spanIdentity_116 β ▸ (coord (β, true) a).1
  · have comapBoundZeroLeOneLe := hS β
    rw [MatrixZModCondition.MeasurableSetCellCondition, MatrixZModCondition.MeasurableSetCellCondition, prodIdentityEqSpan_2, spanIdentity_116] at comapBoundZeroLeOneLe
    cases b
    exacts [comapBoundZeroLeOneLe.1, comapBoundZeroLeOneLe.2]
def C : MeasurableSpaceMeasureFinCellData (subringInProof σ) (W.M.Sub Unit) := d.cellIff.choose
theorem cellIff_2 : d.ZIdentityComapBoundClipData d.C := d.cellIff.choose_spec

include d in
theorem submoduleZModGt_8 (z : σ → ℤ) : IsUniformLocal fun ω α => submoduleZMod_57 z E α ω := by
  let mvPolynomialDvdAeval : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → mvPolynomialDvdAeval z (mvPolynomialDvdAeval z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [mvPolynomialDvdAeval, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [mvPolynomialDvdAeval]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨mvPolynomialDvdAeval z, mvPolynomialDvdAeval (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.valuationIdentity_2.comp (uniqueApplySymmApply e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [submoduleZMod_57, e, mvPolynomialDvdAeval]

private theorem submoduleZModIdentity_24 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    fractionRingSubring ζ j E z s t = ζ (fun _ : Unit => submoduleZMod_57 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [submoduleZModIdentity_27, zeta.sub _ i _ (d.submoduleZModGt_8 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change submoduleZMod_56 n j s t ((β, b), k) = _
    rw [submoduleZMod_56, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [submoduleZMod_56, e, ite_eq_right ne, ite_self]

theorem singleEqProdIdentity_2 (z : σ → ℤ) (β : σ) : fractionRingSubring ζ j E z (Pi.single β 1) 0 = (d.prodIdentity_5 β (z β)).up := by
  have line := d.b.zMod_27 β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [polynomialIdentityEqZMod (d.lt β), map_intCast, addEqSpan] at line
  rw [d.submoduleZModIdentity_24 z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], prodIdentityEqSpan]
  exact line.symm
theorem singleIdentity_38 (z : σ → ℤ) (β : σ) : fractionRingSubring ζ j E z 0 (Pi.single β 1) = (d.uEqToLex β).up := by
  rw [d.submoduleZModIdentity_24 z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.pairInProof β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem addIdentity_143 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    fractionRingSubring ζ j E z (s + s') (t + t') = fractionRingSubring ζ j E z s t ⊞₂ fractionRingSubring ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [submoduleZModIdentity_27, submoduleZModIdentity_27, submoduleZModIdentity_27, ← zeta.add _ _ _ (d.submoduleZModGt_8 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [submoduleZMod_56, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem zetaSmulEq (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    fractionRingSubring ζ j E z (c • s) (c • t) = c • fractionRingSubring ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [submoduleZModIdentity_27, submoduleZModIdentity_27, ← zeta.smul _ _ _ (d.submoduleZModGt_8 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [submoduleZMod_56, Pi.smul_apply]
  split_ifs <;> simp

private theorem originSum (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.prodIdentity_5 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.uEqToLex β).up)) (s t : σ → ℝ≥0) : P s t (fractionRingSubring ζ j E z s t) := by
  have origin : fractionRingSubring ζ j E z 0 0 = 0 := by simpa using d.zetaSmulEq z 0 0 0
  have sum : ∀ s t s' t', P s t (fractionRingSubring ζ j E z s t) → P s' t' (fractionRingSubring ζ j E z s' t') →
      P (s + s') (t + t') (fractionRingSubring ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.addIdentity_143 z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (fractionRingSubring ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.singleEqProdIdentity_2 z β, ← d.zetaSmulEq, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (fractionRingSubring ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.singleIdentity_38 z β, ← d.zetaSmulEq, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem lamInProof_4 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (fractionRingSubring ζ j E z s t) := by
  have o := (d.prodIdentity_5 β w).topInProof
  refine d.originSum z (P := fun s _ y => s β = 0 → (d.prodIdentity_5 β w).DifferentiableOnIccCondition y) (fun _ => o.constInProof_4 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.smulStep ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.stepInProof (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [RadialMetricAction.valueEqZero_3]
      exact o.constInProof_4 0
    · exact o.smulStep (d.prodIdentityEqSpan β' _ ▸ d.prodIdentity_62 ne w (spanSubring _)) c
  · rw [spanIdentity_116]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prodIdentity_63 β w (spanSubring _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 one_ne_zero)))
    · exact d.prodIdentity_62 ne w (spanSubring _)
theorem prodIdentity_15 {β β' : σ} (h : β ≠ β') (w w') :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').up ∧ (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').totalDegreeIffEval :=
  ⟨d.prodIdentityEqSpan β' w' ▸ d.prodIdentity_62 h w (spanSubring _), d.prodIdentity_62 h w (subringInProof_294 0)⟩

private theorem containsSpecialLinearIdentity : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.subMembership (f β) = (d.prodIdentity_5 β 0).up ∧ d.C.subMembership (-f β) = (d.prodIdentity_5 β 0).totalDegreeIffEval) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.subMembership (g β) = (d.uEqToLex β).up ∧ d.C.subMembership (-g β) = (d.uEqToLex β).totalDegreeIffEval := by
  choose f hf using fun β => MeasurableSetIciMeasureRealComplTheory.fEqSubMembership d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.cellIff_2.hCellEqProdIdentity β a, d.cellIff_2.hCellEqProdIdentity_2 β a⟩
  choose g hg using fun β => MeasurableSetIciMeasureRealComplTheory.fEqSubMembership d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.cellIff_2.hCellEqStep β a, d.cellIff_2.hCellEqStep_2 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem cellEqSpan (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ morGt ω β} = (d.Z β (.span _ {basisVec 0} ⊔ .span _ {basisVec 1})).step a ∧
      d.C.cell {ω | a ≤ -morGt ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.containsSpecialLinearIdentity
  obtain ⟨⟨efImpl, primeInProof, fd⟩, eg, isUnitDet_2, valuationLtOne⟩ := h β
  have bGt := (d.b.X β).bGt.toSubfieldSubringMassModulesData
  have measurableGtENNReal : Measurable fun ω : subringInProof σ => morGt ω β := (measurable_pi_apply β).comp measurableMorGt
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => morGt ω β := (Lp.coeFn_add _ _).trans (efImpl.add eg)
  have le : (.span _ {basisVec 1} : subringInProof_5 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 one_ne_zero)
  have le' : (.span _ {basisVec 0} : subringInProof_5 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 zero_ne_one)
  constructor
  · rw [← d.C.subMembershipEqCell _ measurableGtENNReal e, d.C.subMembershipIdentity, primeInProof, isUnitDet_2, prodIdentityEqSpan_2, spanIdentity_116, ← FiniteMassSubmoduleSystem.coneIdentity,
      bGt.modHNEq (spanSubring (basisVec 0)) (spanSubring _) ((isComplSpan 1 0).disjoint.mono_right le)]
  · rw [← d.C.subMembershipEqCell _ measurableGtENNReal.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.subMembershipIdentity, fd, valuationLtOne, prodIdentityIdentity_3, zetaEq,
      ← FiniteMassSubmoduleSystem.coneIdentity, bGt.modHNEq_2 (subringInProof_294 0) (subringInProof_294 1)
        ((isComplSpan 1 0).codisjoint.symm.mono_right le')]

theorem prodIdentityCell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.prodIdentity_5 β w).MeasurableSetCellCondition (d.C.cell (morGt ⁻¹' F)) := by
  have finsuppEqAdd : ∀ β', ModulesCondition (.span _ {basisVec 0} ⊔ .span _ {basisVec 1} : subringInProof_5 p (j β')) := fun _ => (spanSubring _).submoduleEqTop (spanSubring _)
  have sumMemSubmodule_2 : ∀ β', ModulesCondition (hyp 1 0 ⊓ hyp 1 1 : subringInProof_5 p (j β')) := fun _ => (subringInProof_294 0).degreeOfLeN (subringInProof_294 1)
  refine (d.prodIdentity_5 β w).topInProof.botTop_2.cellMembership d.C measurableMorGt (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cellEqSpan β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prodIdentity_63 β w (finsuppEqAdd β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.prodIdentity_62 ne w (finsuppEqAdd β') a
  · rw [(d.cellEqSpan β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prodIdentity_63 β w (sumMemSubmodule_2 β) (.inl inf_le_left) a
    · exact d.prodIdentity_62 ne w (sumMemSubmodule_2 β') a
theorem stepEqCell (s t : σ → ℝ≥0) (c : ℝ) : (fractionRingSubring ζ j E 0 s t).step c = d.C.cell {ω | c ≤ natDegreeNeEval s t ω} := by
  obtain ⟨f, g, h⟩ := d.containsSpecialLinearIdentity
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] natDegreeNeEval s t ∧ d.C.subMembership u = fractionRingSubring ζ j E 0 s t := by
    refine d.originSum 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] natDegreeNeEval s t ∧ d.C.subMembership u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [natDegreeNeEval]), d.C.subMembershipEqZero⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, euImpl, rfl⟩ ⟨u', hHyIdentity, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (euImpl.add hHyIdentity)).trans (.of_forall fun ω => ?_), d.C.subMembershipIdentity u u'⟩
      simp only [natDegreeNeEval, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.subMembershipIdentity_2, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', natDegreeNeEval, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.subMembershipIdentity_2, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', natDegreeNeEval, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, euImpl, hu⟩ := level
  rw [← hu, d.C.subMembershipEqCell u (measurableInProof_4 s t) euImpl]

include d in
private theorem singleIdentity_82 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    fractionRingSubring ζ j E (z + Pi.single β c) s t = fractionRingSubring ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [submoduleZModIdentity_27, submoduleZModIdentity_27, ← zeta.mvPolynomialDvdAeval (submoduleZMod_57 z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.submoduleZModGt_8 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [submoduleZMod_57, add_mul, add_assoc]
      · simp [submoduleZMod_57, ne]
    · simp [submoduleZMod_57]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [submoduleZMod_56, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem aevalEqU (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : fractionRingSubring ζ j E z s t = fractionRingSubring ζ j E 0 s t := by
  have shift : ∀ z', fractionRingSubring ζ j E (z' + z) s t = fractionRingSubring ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.singleIdentity_82 z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    ∀ s t c, g ((fractionRingSubring ζ j E 0 s t).step c) = (fractionRingSubring ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.submoduleZModGt_8 0).1 (d.submoduleZModGt_8 z).1 (ExportDependsOnTheory.bothInProof (d.submoduleZModGt_8 0) (d.submoduleZModGt_8 z))
  have frame : (fun α => moveVar g (submoduleZMod_57 0 E α)) = submoduleZMod_57 z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(subgroupSub_2 ⟨W.act, W.rank_act⟩ g).1, W.rank_act g Unit, fun s t c => ?_⟩
  rw [submoduleZModIdentity_27, submoduleZModIdentity_27, ← frame, ← zeta.zMod_5 _ _ g (d.submoduleZModGt_8 0)]
  rfl
end CardSubMembershipCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
