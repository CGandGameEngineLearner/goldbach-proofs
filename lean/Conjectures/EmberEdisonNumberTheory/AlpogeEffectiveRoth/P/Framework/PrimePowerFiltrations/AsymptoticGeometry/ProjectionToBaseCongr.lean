module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OrderDualCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.IRenamingCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
structure SmulBoxSpanDisjointUnionRightData (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def succBoxMem (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => succBoxMem u i ⊞₂ u i
def spanToList (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • succBoxMem u N
def boxSum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def grpOver (u : ℕ → X) (N : ℕ) : X := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def subMembership (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem succAddIdentityEq_3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RadialMetricAction.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RadialMetricAction.succBoxMem, ih]
private theorem addIdentity_487 (u : ℕ → X) (n : ℕ) : spanToList u (n + 1) = distLimUnder u n := by
  rw [spanToList, succAddIdentityEq_3, addIdentity_52, Nat.cast_succ]

theorem SmulBoxSpanDisjointUnionRightData.projIdentitySmul {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) : IsClosedConvexNonempty 𝒦 :=
  ⟨hc, projIdentity_7 h.smul h.box, 0, h.zero⟩
theorem SmulBoxSpanDisjointUnionRightData.existsCharZeroIsAlgClosed_2 {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) : SmulBoxSpanDisjointUnionRightData (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (RadialMetricAction.continuousGe.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuousGt hx hy h.box⟩
theorem matrixBound_29 (u : X) : SmulBoxSpanDisjointUnionRightData {x | 0 ≤ conePairing u x} ∧ IsClosed {x | 0 ≤ conePairing u x} :=
  ⟨⟨(matrixEqZero u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (matrixIdentity_2 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (matrixBound u x y)⟩,
    isClosed_le continuous_const (continuousGtMatrix.comp (.prodMk_right u))⟩
theorem projIdentity {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ conePairing z (proj 𝒦 z) = radius (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, conePairing z u ≤ conePairing (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, conePairing z u - radius u ^ 2 / 2 ≤ radius (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ radius (proj 𝒦 z) ^ 2 - (2 * conePairing z u - radius u ^ 2) := by
  obtain ⟨self, le⟩ := projIdentity_6 (h.projIdentitySmul hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ radius (proj 𝒦 z) ^ 2 - (2 * conePairing z u - radius u ^ 2) := fun u hu => by
    rw [integrableOnEqIoi, matrixIdentity u]
    linarith [le u hu]
  exact ⟨projMembership (h.projIdentitySmul hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem projectionToBase_congr {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, conePairing z u = conePairing z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, isOpenMemTarget⟩ := projIdentity h hc z
  obtain ⟨mem', self', -, -, valuationIff_2⟩ := projIdentity h hc z'
  have h₁ := isOpenMemTarget _ mem'
  have h₂ := valuationIff_2 _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem grpOverMembership (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), conePairing (u i) z) / (N + 1) ≤ conePairing (grpOver u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (grpOver u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), radius (u i) ^ 2) / (N + 1) - radius (grpOver u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (grpOver u N) (grpOver u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsClosedConvexNonempty 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → grpOver u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := sumEqPow _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ distBound_58 _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => kMembership_3 _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (grpOver u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * radius (grpOver u N) ^ 2 +
      1 / (N + 1 : ℝ) * radius (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * conePairing (u i) (grpOver u N)) := fun i => by
    rw [integrableOnEqIoi, matrixIdentity]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = radius (grpOver u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * conePairing (u i) (distBoundInter _ _ u)) = _
  rw [self]; ring
theorem rangeLeMatrix (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, conePairing z (u i) ≤ conePairing z (succBoxMem u N) :=
  succAddIdentityEq_3 u N ▸ RadialMetricAction.rangeLeMatrix z u N
theorem matrixBound_2 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (boxSum s u) := by
  rw [← Finset.sum_map_toList, boxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (matrixBound z _ _)
theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanToList u N) (spanToList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanToList, succBoxMem] using h0
  | succ n =>
    rw [addIdentity_487, addIdentity_487]
    exact distLeR_3 n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem SmulBoxSpanDisjointUnionRightData.spanInProof {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 := ILeSqrtOfSqLeTheory.foldrMemK h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem distBound_7 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, boxSum, boxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (distBound _ _ _ _).trans (add_le_add_right ih _)
theorem spanIdentity_4 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : boxSum (insert a s) u = u a ⊞₂ boxSum s u :=
  ILeSqrtOfSqLeTheory.foldrIdentity h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem starIdentity {starIdentityIsClosed_2 starIdentityIsClosed_3 starIdentityIsClosed : Set X} (h₀ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed_2) (c₀ : IsClosed starIdentityIsClosed_2) (h₁ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed_3) (c₁ : IsClosed starIdentityIsClosed_3)
    (h₂ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed) (c₂ : IsClosed starIdentityIsClosed) (h : ∀ y ∈ starIdentityIsClosed, proj starIdentityIsClosed_3 y ∈ starIdentityIsClosed_2) (u : X) :
    radius (proj starIdentityIsClosed_3 u) ^ 2 + radius (proj starIdentityIsClosed u) ^ 2 ≤ radius u ^ 2 + radius (proj starIdentityIsClosed_2 u) ^ 2 := by
  have four := distBound_101 (h₁.projIdentitySmul c₁) u (proj starIdentityIsClosed u)
  have isOpenMemTarget := pow_le_pow_left₀ dist_nonneg (distBound_14 (h₀.projIdentitySmul c₀) u (h _ (projMembership (h₂.projIdentitySmul c₂) u))) 2
  rw [ILeSqrtOfSqLeTheory.distEqProj (h₁.projIdentitySmul c₁) h₁.smul, ILeSqrtOfSqLeTheory.distEqProj (h₂.projIdentitySmul c₂) h₂.smul] at four
  rw [ILeSqrtOfSqLeTheory.distEqProj (h₀.projIdentitySmul c₀) h₀.smul] at isOpenMemTarget
  linarith
end Cone

section G
variable {X : Type} [MulAction mixedRenamingGroup X] {Γ Δ Θ : Type}
def IsFixedByStabilizer (Z : MixedSampleSpace → Γ) (y : X) : Prop := ∀ g : mixedRenamingGroup, moveVar g Z = Z → g • y = y
def IsRenamingInvariant (y : X) : Prop := ∀ g : mixedRenamingGroup, g • y = y
def RenamingDisjointCondition (I : Finset MixedAlphabetIndex) (y : X) : Prop :=
  ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Renaming g.1 I' → Disjoint I I' → g • y = y
def FamElimInrDepNilData.subringInProof_3 (B : FamElimInrDepNilData) (y : X) : Prop := RenamingDisjointCondition B.I (B.g⁻¹ • y)
def SubmoduleMatrixSubmoduleSize_2 (y : X) : Prop := ∃ I, RenamingDisjointCondition I y
def SubmoduleMatrixSubmoduleSize (y : X) : Prop := ∃ I, IsFixedByStabilizer (submoduleSize I) y
def Eqv [Fintype Γ] (x : (MixedSampleSpace → Γ) → X) : Prop := ∀ (g : mixedRenamingGroup) (E : MixedSampleSpace → Γ), IsUniformLocal E → g • x E = x (moveVar g E)
open Classical in
def locInProof_3 (E₀ : MixedSampleSpace → Γ) (y : X) (E : MixedSampleSpace → Γ) : X := if h : ∃ g : mixedRenamingGroup, moveVar g E₀ = E then h.choose • y else y

private theorem subringIffEval (B : FamElimInrDepNilData) (y : X) : B.subringInProof_3 y ↔ ∀ g : mixedRenamingGroup, ILeSqrtOfSqLeTheory.ICondition B.existsArithmeticAbelianHeights B.evalEqFderiv g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := ILeSqrtOfSqLeTheory.valuationBoundIffRenaming.1 ((ILeSqrtOfSqLeTheory.moveIffMul B.g g).1 hg)
    simpa using ILeSqrtOfSqLeTheory.mulSmulMulInvCancelLeftEq (h _ I' hI' hd)
  · intro h g I' hg hd
    refine ILeSqrtOfSqLeTheory.mulSmulMulInvCancelLeftEq (h _ ((ILeSqrtOfSqLeTheory.moveIffMul B.g _).2 (ILeSqrtOfSqLeTheory.valuationBoundIffRenaming.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem IsFixedByStabilizer.mono {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : IsDeterminedBy Z Z') : IsFixedByStabilizer Z' y :=
  fun g hg => h g (ILeSqrtOfSqLeTheory.locEqZ hZImpl hg)
theorem IsFixedByStabilizer.smul {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (g : mixedRenamingGroup) : IsFixedByStabilizer (moveVar g Z) (g • y) :=
  fun k hk => ILeSqrtOfSqLeTheory.mulSmulMulInvCancelLeftEq (h _ (by rw [ILeSqrtOfSqLeTheory.locIdentity_4, ILeSqrtOfSqLeTheory.locIdentity_4, hk, ILeSqrtOfSqLeTheory.eIdentity]))
theorem IsRenamingInvariant.aevalEqU {y : X} (h : IsRenamingInvariant y) (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z y := fun g _ => h g
theorem IsFixedByStabilizer.impMono {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : Loc Z) : SubmoduleMatrixSubmoduleSize y :=
  hZImpl.imp fun _ hI => h.mono (ILeSqrtOfSqLeTheory.submoduleSize_2 hI)
theorem IsFixedByStabilizer.renamingZIdentity {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) {I : Finset MixedAlphabetIndex} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) :
    RenamingDisjointCondition I y := fun g _ hg hd => h g (Renaming.zIdentity_2 hg hd.symm hZImpl)
theorem IsFixedByStabilizer.on {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) {B : FamElimInrDepNilData} (hZImpl : B.SetoidKerCondition Z) : B.subringInProof_3 y :=
  (subringIffEval B y).2 fun g hg => h g (setoidIff_2.2 fun ω => hZImpl (hg.1 ω))
theorem RenamingDisjointCondition.mono {I J : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition I y) (hJImpl : I ⊆ J) : RenamingDisjointCondition J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left hJImpl)
theorem RenamingDisjointCondition.elimNeZero {I I₁ I₂ : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition (I ∪ I₁) y) {g : mixedRenamingGroup} (hg : EquivPermCondition g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : RenamingDisjointCondition (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := ILeSqrtOfSqLeTheory.existsIRenaming hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact ILeSqrtOfSqLeTheory.mulSmulMulInvCancelLeftEq (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem RenamingDisjointCondition.renaming {I : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition I y) {g : mixedRenamingGroup} (hg : Renaming g.1 I) :
    RenamingDisjointCondition I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← ILeSqrtOfSqLeTheory.mulIdentity_242 hg hk hd, mul_smul, h k I' hk hd]
theorem FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft {B : FamElimInrDepNilData} {y : X} (h : B.subringInProof_3 y) : SubmoduleMatrixSubmoduleSize_2 y := by
  obtain ⟨J, hJImpl⟩ := B.g.2
  have := (RenamingDisjointCondition.mono h (Finset.subset_union_left (s₂ := J))).renaming (hJImpl.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem IsFixedByStabilizer.monoSubsetUnionLeft {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : Loc Z) : SubmoduleMatrixSubmoduleSize_2 y := hZImpl.imp fun _ hI => h.renamingZIdentity hI
theorem FamElimInrDepNilData.subringIff_2 {B B' : FamElimInrDepNilData} (h : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (h' : B.evalEqFderiv = B'.evalEqFderiv) (y : X) : B.subringInProof_3 y ↔ B'.subringInProof_3 y := by
  rw [subringIffEval, subringIffEval, h, h']
theorem Eqv.aevalEqU [Fintype Γ] {x : (MixedSampleSpace → Γ) → X} (h : Eqv x) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) : IsFixedByStabilizer E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (MixedSampleSpace → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : SubmoduleCondition_3 f) :
    Eqv fun E : MixedSampleSpace → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem locIdentity_6 {E₀ : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer E₀ y) (g : mixedRenamingGroup) : locInProof_3 E₀ y (moveVar g E₀) = g • y := by
  have ex : ∃ k : mixedRenamingGroup, moveVar k E₀ = moveVar g E₀ := ⟨g, rfl⟩
  have keep : moveVar (g⁻¹ * ex.choose) E₀ = E₀ := by rw [ILeSqrtOfSqLeTheory.locIdentity_4, ex.choose_spec, ILeSqrtOfSqLeTheory.eIdentity]
  rw [locInProof_3, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem eqvEqY [Fintype Γ] {E₀ : MixedSampleSpace → Γ} {y : X} (h₀ : IsUniformLocal E₀) (h : IsFixedByStabilizer E₀ y) :
    Eqv (locInProof_3 E₀ y) ∧ locInProof_3 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (locIdentity_6 h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← ILeSqrtOfSqLeTheory.locIdentity_4, locIdentity_6 h, locIdentity_6 h, mul_smul]

variable [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
def projFixedByStabilizer (Z : MixedSampleSpace → Γ) (u : X) : X := proj {y | IsFixedByStabilizer Z y} u
def polynomialIff (u : X) : X := proj {y | IsRenamingInvariant y} u
def projMatrix (I : Finset MixedAlphabetIndex) (u : X) : X := proj {y | RenamingDisjointCondition I y} u
def IsPolarToInvariants (x : X) : Prop := ∀ p : X, IsRenamingInvariant p → conePairing x p ≤ 0

variable [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
theorem valueEqZero_4 (g : mixedRenamingGroup) : g • (0 : X) = 0 := by
  rw [← RadialMetricAction.valueEqZero_3 (0 : X), smul_comm, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
theorem isometrySmulLipschitzWithEq (g : mixedRenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  boxMidEq (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem matrixIdentity_11 (g : mixedRenamingGroup) (x y : X) : conePairing (g • x) (g • y) = conePairing x y :=
  matrixIdentity_120 (isometry_smul X g) (valueEqZero_4 g) x y
theorem spanIdentity_2 (g : mixedRenamingGroup) {σ : Type} (s : Finset σ) (u : σ → X) : g • boxSum s u = boxSum s fun i => g • u i := by
  rw [boxSum, boxSum]
  induction s.toList with
  | nil => exact valueEqZero_4 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, isometrySmulLipschitzWithEq, ih]
theorem projIdentity_15 (g : mixedRenamingGroup) {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  projIdentity_5 (isometry_smul X g) h u
theorem isClosedIdentity_2 (S : Set mixedRenamingGroup) : SmulBoxSpanDisjointUnionRightData {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => valueEqZero_4 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem submoduleMatrixIsClosed (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData {y : X | IsFixedByStabilizer Z y} ∧ IsClosed {y : X | IsFixedByStabilizer Z y} := isClosedIdentity_2 {g | moveVar g Z = Z}
theorem isClosedInProof_2 : SmulBoxSpanDisjointUnionRightData {y : X | IsRenamingInvariant y} ∧ IsClosed {y : X | IsRenamingInvariant y} := by
  simpa [IsRenamingInvariant] using isClosedIdentity_2 (X := X) Set.univ
theorem isClosedInProof (I : Finset MixedAlphabetIndex) : SmulBoxSpanDisjointUnionRightData {y : X | RenamingDisjointCondition I y} ∧ IsClosed {y : X | RenamingDisjointCondition I y} := by
  have e : {y : X | RenamingDisjointCondition I y} = {y | ∀ g ∈ {g : mixedRenamingGroup | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ isClosedIdentity_2 _
theorem subringIsClosed (B : FamElimInrDepNilData) : SmulBoxSpanDisjointUnionRightData {y : X | B.subringInProof_3 y} ∧ IsClosed {y : X | B.subringInProof_3 y} := by
  simp only [subringIffEval]
  exact isClosedIdentity_2 {g | ILeSqrtOfSqLeTheory.ICondition B.existsArithmeticAbelianHeights B.evalEqFderiv g}
private theorem mulActionFixedPoints_2 (Z : MixedSampleSpace → Γ) : IsClosedConvexNonempty {y : X | IsFixedByStabilizer Z y} := (submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
private theorem isClosedDistSmul (I : Finset MixedAlphabetIndex) : IsClosedConvexNonempty {y : X | RenamingDisjointCondition I y} :=
  (isClosedInProof I).1.projIdentitySmul (isClosedInProof I).2
private theorem distSmulHgEq (g : mixedRenamingGroup) (x : X) : radius (g • x) = radius x := by rw [radius, radius, ← dist_smul g x 0, valueEqZero_4]
private theorem projIdentity_26 {g : mixedRenamingGroup} {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (projIdentity_15 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem projIdentity_18 {g : mixedRenamingGroup} {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← projIdentity_26 h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (projMembership h u)]
theorem locIdentity_3 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) (u : X) : g • projFixedByStabilizer Z u = projFixedByStabilizer (moveVar g Z) (g • u) := by
  refine (projIdentity_15 g (mulActionFixedPoints_2 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact IsFixedByStabilizer.smul hx g
  · exact ⟨g⁻¹ • y, ILeSqrtOfSqLeTheory.eIdentity g Z ▸ IsFixedByStabilizer.smul hy g⁻¹, smul_inv_smul g y⟩
theorem polynomialIffIdentity (g : mixedRenamingGroup) (u : X) : polynomialIff (g • u) = polynomialIff u ∧ g • polynomialIff u = polynomialIff u :=
  have cc := (isClosedInProof_2 (X := X)).1.projIdentitySmul isClosedInProof_2.2
  ⟨projIdentity_18 cc (fun _ hy => hy g) u, projMembership cc u g⟩
theorem projMonoEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) (u : X) : projFixedByStabilizer Z u = projFixedByStabilizer Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => IsFixedByStabilizer.mono hy h, fun hy => IsFixedByStabilizer.mono hy h'⟩)
theorem polynomialIffIdentity_2 (c : Γ) (u : X) : projFixedByStabilizer (fun _ => c) u = polynomialIff u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => IsRenamingInvariant.aevalEqU hy _⟩)
theorem matrixConditionIffPolynomialIff (x : X) : IsPolarToInvariants x ↔ polynomialIff x = 0 := by
  obtain ⟨mem, self, le, -⟩ := projIdentity (isClosedInProof_2 (X := X)).1 isClosedInProof_2.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | IsRenamingInvariant y} x = 0 from h] using le p hp⟩
  exact iffDistEqZeroDistIdentity.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem IsPolarToInvariants.g {x : X} (h : IsPolarToInvariants x) (g : mixedRenamingGroup) : IsPolarToInvariants (g • x) :=
  fun p hp => by rw [← hp g, matrixIdentity_11]; exact h p hp
theorem IsPolarToInvariants.smul {x : X} (h : IsPolarToInvariants x) (c : ℝ≥0) : IsPolarToInvariants (c • x) :=
  fun p hp => (matrixIdentity_4 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem isClosedMatrixCondition_2 : IsClosed {x : X | IsPolarToInvariants x} := by
  simp only [IsPolarToInvariants, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuousGtMatrix.comp (.prodMk_left p)) continuous_const

structure DepConditionCondition (I I₁ : Finset MixedAlphabetIndex) (σ : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex) : Prop where
  disjointInProof_8 : Disjoint I I₁
  elimNeZero : ∀ i, EquivPermCondition (σ i) I₁ (J i)
  indepFunGt : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjointSpan : Pairwise fun i i' => Disjoint (J i) (J i')
theorem integralEqSum {I I₁ : Finset MixedAlphabetIndex} (h : Disjoint I I₁) (I₀ : Finset MixedAlphabetIndex) :
    ∃ σ J, DepConditionCondition I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, elimNeZero, indepFunGt, disjointSpan⟩ := ILeSqrtOfSqLeTheory.disjointGt I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at indepFunGt
  exact ⟨σ, J, ⟨h, elimNeZero, fun i => Finset.disjoint_union_right.2 ⟨(indepFunGt i).2.1, (indepFunGt i).1⟩, disjointSpan⟩,
    fun i => (indepFunGt i).2.2⟩
private theorem projMatrixIdentity_2 {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) (u : X) :
    g • projMatrix I u = projMatrix I (g • u) :=
  projIdentity_26 (isClosedDistSmul I) (fun _ hy => RenamingDisjointCondition.renaming hy hg)
    (fun _ hy => RenamingDisjointCondition.renaming (g := g⁻¹) hy hg.fderivIdentity) u
private theorem projMatrixIdentity_4 {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    projMatrix I (g • u) = projMatrix I u := projIdentity_18 (isClosedDistSmul I) (fun _ hy => hy g I' hg hd) u
private theorem projMatrixIdentity_3 {I I₁ I₂ : Finset MixedAlphabetIndex} {u : X} (hu : RenamingDisjointCondition (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : projMatrix (I ∪ I₂) u = projMatrix I u := by
  have intermediateFieldAlgebraicNumbers : ILeSqrtOfSqLeTheory.IRenamingCondition (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | RenamingDisjointCondition (I ∪ J) y} = ILeSqrtOfSqLeTheory.renamingDisjoint X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [projMatrix, projMatrix, set, this, ILeSqrtOfSqLeTheory.projIdentity_10 valueEqZero_4 intermediateFieldAlgebraicNumbers hu off]
private theorem DepConditionCondition.matrixInProof_15 {I I₁ σ J} (h : DepConditionCondition I I₁ σ J) {u : X} (hu : RenamingDisjointCondition (I ∪ I₁) u) :
    ILeSqrtOfSqLeTheory.OrderDualCondition (fun i => σ i • u) (projMatrix I u) := fun N i => by
  have indepFunGt := fun j => Finset.disjoint_union_right.1 (h.indepFunGt j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjointInProof_8, (indepFunGt j).1.symm⟩
  have overLine : ∀ j, RenamingDisjointCondition (I ∪ J j) (σ j • u) := fun j => hu.elimNeZero (h.elimNeZero j) (off j)
  let sumMemSubmodule_2 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, isClosedDistSmul (I ∪ sumMemSubmodule_2), (isClosedInProof _).1.smul, fun j hj hji => (overLine j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (projMatrixIdentity_3 (overLine i) (Finset.disjoint_union_right.2 ⟨(indepFunGt i).1, ?_⟩)).trans
    (projMatrixIdentity_4 (h.elimNeZero i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.disjointSpan (Finset.ne_of_mem_erase hj).symm
private theorem distLePow_39 {x : ℕ → X} {p : X} {r : ℝ} (h : ILeSqrtOfSqLeTheory.OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (spanToList x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [addIdentity_487, Nat.cast_succ]
  exact h.eNNRealLeBall hr n
theorem projMatrixIdentity {I I₁ : Finset MixedAlphabetIndex} (hd : Disjoint I I₁) {Z : MixedSampleSpace → Γ} {Z₁ : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (dependsOnInProof_15 : DependsOn Z₁ (I₁ : Set MixedAlphabetIndex)) {u : X} (hu : IsFixedByStabilizer (pairVariables Z Z₁) u) :
    projMatrix I u = projFixedByStabilizer Z u := by
  refine (projIdentity_4 (mulActionFixedPoints_2 Z) (isClosedDistSmul I) (fun _ hy => IsFixedByStabilizer.renamingZIdentity hy hZImpl) fun g hg => ?_).symm
  obtain ⟨J, hJImpl⟩ := g.2
  obtain ⟨σ, I₁', indepFunGt, hσ⟩ := existsDisjoint I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at indepFunGt
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, indepFunGt.2.1.symm⟩
  have existsMatrixFull : DependsOn (moveVar σ Z₁) (I₁' : Set MixedAlphabetIndex) := by
    simpa using hσ.dependsOnInProof_4 (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using dependsOnInProof_15)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [ILeSqrtOfSqLeTheory.locIdentity_12 σ Z, ILeSqrtOfSqLeTheory.locIdentity_12 g (moveVar σ Z), Renaming.zIdentity_2 hσ.renaming.1 off.symm hZImpl, hg,
      Renaming.zIdentity_2 hJImpl indepFunGt.2.2.symm existsMatrixFull])
  have overLine : RenamingDisjointCondition (I ∪ I₁') (σ • u) := (hu.renamingZIdentity (ILeSqrtOfSqLeTheory.dependsOnInProof hZImpl dependsOnInProof_15)).elimNeZero hσ off
  have e : projMatrix I u = projMatrix (I ∪ J) (σ • u) := by
    rw [projMatrixIdentity_3 overLine (Finset.disjoint_union_right.2 indepFunGt.2), projMatrixIdentity_4 hσ.renaming.1 off]
  change g • projMatrix I u = projMatrix I u
  rw [e, projMatrixIdentity_2 (hJImpl.mono Finset.subset_union_right), fixed]
theorem projMatrixEqPolynomialIff {I₁ : Finset MixedAlphabetIndex} {u : X} (hu : RenamingDisjointCondition I₁ u) : projMatrix ∅ u = polynomialIff u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem mvPolynomialNeAeval {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : ConditionallyIndependent Z Z' E) (hE : IsDeterminedBy E Z) {u : X}
    (hu : IsFixedByStabilizer Z' u) : projFixedByStabilizer Z u = projFixedByStabilizer E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.algebraicNumbersEqConj hE hI
  have hSubmoduleMatrixEqSmul : IsFixedByStabilizer (pairVariables E (submoduleSize I₁)) (g • u) := (hu.smul g).mono fn
  have hInfLeRightIdentity : IsFixedByStabilizer (pairVariables Z (submoduleSize I₁)) (g • u) :=
    hSubmoduleMatrixEqSmul.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [locIdentity_3, locIdentity_3, keep, ILeSqrtOfSqLeTheory.locEqZ hE keep, ← projMatrixIdentity hd hI (ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I₁) hInfLeRightIdentity,
    projMatrixIdentity hd (ILeSqrtOfSqLeTheory.dependsOnInProof_6 hE hI) (ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I₁) hSubmoduleMatrixEqSmul]
theorem polynomialIffIdentity_4 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {u : X} (hu : IsFixedByStabilizer Z' u) : projFixedByStabilizer Z u = polynomialIff u :=
  (mvPolynomialNeAeval (ILeSqrtOfSqLeTheory.usedGt h) (fun _ _ _ => rfl) hu).trans (polynomialIffIdentity_2 () u)
theorem projLoc {I I₀ : Finset MixedAlphabetIndex} (hd : Disjoint I I₀) {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) {u : X}
    (hu : RenamingDisjointCondition I u) :
    proj {y : X | ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), moveVar g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      projFixedByStabilizer Z u := by
  have intermediateFieldAlgebraicNumbers : ILeSqrtOfSqLeTheory.IRenamingCondition (fun g _ => moveVar g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.zIdentity_2 hσ hS.symm hZImpl
    change moveVar σ⁻¹ (moveVar g (moveVar σ Z)) = Z
    rw [keep, show moveVar g Z = moveVar σ Z from hg.trans keep.symm, ILeSqrtOfSqLeTheory.eIdentity]
  refine (ILeSqrtOfSqLeTheory.projIdentity_10 valueEqZero_4 intermediateFieldAlgebraicNumbers hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem projIdentityRenamingZIdentity {I : Finset MixedAlphabetIndex} {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (u : X) :
    RenamingDisjointCondition I (projFixedByStabilizer Z u) := (projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 u).1.renamingZIdentity hZImpl
theorem distLePow_17 {I I₁ σ J} (h : DepConditionCondition I I₁ σ J) {u : X} (hu : RenamingDisjointCondition (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (spanToList (fun i => σ i • u) N) (projMatrix I u) ^ 2 ≤ radius u ^ 2 / N :=
  distLePow_39 (h.matrixInProof_15 hu) (fun i => (distSmulHgEq (σ i) u).le) hN
structure SubmoduleKeepLocDisjointUnionRight (Z : MixedSampleSpace → Γ) (arithmeticRoth : ℕ → MixedSampleSpace → Δ) (g : ℕ → mixedRenamingGroup) : Prop where
  keep : ∀ i, moveVar (g i) Z = Z
  move : ∀ i, moveVar (g i) (arithmeticRoth 0) = arithmeticRoth i
  ind : ∀ i, Indep (arithmeticRoth i) (pairVariables Z fun ω (l : Fin i) => arithmeticRoth l ω)
theorem distLeTendsto {Z : MixedSampleSpace → Γ} {arithmeticRoth : ℕ → MixedSampleSpace → Δ} {g} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g) {u : X} (hu : IsFixedByStabilizer (pairVariables Z (arithmeticRoth 0)) u) :
    (∀ N : ℕ, 0 < N → dist (spanToList (fun i => g i • u) N) (projFixedByStabilizer Z u) ^ 2 ≤ radius u ^ 2 / N) ∧
    Tendsto (grpOver fun i => g i • u) atTop (𝓝 (projFixedByStabilizer Z u)) := by
  have matrixInProof_15 : ILeSqrtOfSqLeTheory.OrderDualCondition (fun i => g i • u) (projFixedByStabilizer Z u) := fun N i => by
    have fix : ∀ j, IsFixedByStabilizer (pairVariables Z (arithmeticRoth j)) (g j • u) := fun j => by
      simpa only [ILeSqrtOfSqLeTheory.locIdentity_12, h.keep, h.move] using hu.smul (g j)
    have fn : IsDeterminedBy Z (ILeSqrtOfSqLeTheory.elimInr_4 Z arithmeticRoth i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, mulActionFixedPoints_2 (ILeSqrtOfSqLeTheory.elimInr_4 Z arithmeticRoth i (N + 1)), (submoduleMatrixIsClosed _).1.smul,
      fun j hj hji => (fix j).mono (ILeSqrtOfSqLeTheory.elimInr_34 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (mvPolynomialNeAeval (ILeSqrtOfSqLeTheory.locMono (ILeSqrtOfSqLeTheory.indepElimInr h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact projIdentity_18 (mulActionFixedPoints_2 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => distLePow_39 matrixInProof_15 (fun i => (distSmulHgEq (g i) u).le) hN,
    matrixInProof_15.tendstoGtRange fun i => (distSmulHgEq (g i) u).le⟩
theorem distLePow_16 (S : Subgroup mixedRenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (spanToList (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ radius u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := isClosedIdentity_2 (X := X) (S : Set mixedRenamingGroup)
  have isOpenMemTarget := distBound_14 (cone.1.projIdentitySmul cone.2) u cone.1.zero
  simp only [addIdentity_487, e]
  refine (distBound_76 (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact isOpenMemTarget
theorem existsDistProj {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset MixedAlphabetIndex) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I' → g • y = y} u) (projFixedByStabilizer Z u) ≤ ε := by
  have cc : ∀ I : Finset MixedAlphabetIndex, IsClosedConvexNonempty {y : X | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := isClosedIdentity_2 (X := X) {g | moveVar g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.projIdentitySmul cone.2
  have e : ⋂ I : Finset MixedAlphabetIndex, {y : X | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I → g • y = y} = {y | IsFixedByStabilizer Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendstoGtProj cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (mulActionFixedPoints_2 Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end ArithmeticProofFramework.ResidueGeometry
