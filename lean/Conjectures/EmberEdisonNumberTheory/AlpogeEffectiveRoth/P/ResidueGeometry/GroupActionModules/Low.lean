module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.Box

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry
variable {p m : ℕ}

def low (p m d : ℕ) : subringInProof_5 p m := Finsupp.supported _ _ (Set.Iio d)

def SubgroupZModFinrankIdentityCondition (a : VectorModPow p m) : Prop := ∃ g : stableGLModPow p m, ResidueGeometry.column g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : subringInProof_5 p m} {g g' : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ}

theorem iffIffFgFiniteOfFinite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem lowIff : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact iffIffFgFiniteOfFinite.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem AtTopCondition_4.notLowIffMem (h : AtTopCondition_4 N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := lowIff.1 fg
  obtain ⟨l, mem, factorialBound⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (basisVec l : VectorModPow p m).support := by simpa using AddOrderOfCoeIsComplIffTheory.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 factorialBound)

theorem AtTopCondition_4.mono (h : AtTopCondition_4 N) (le : N ≤ N') : AtTopCondition_4 N' := Eventually.mono h fun _ hl => le hl
theorem AtTopCondition_4.degreeOfLeN (h : AtTopCondition_4 N) (h' : AtTopCondition_4 N') : AtTopCondition_4 (N ⊓ N') := h.and h'
theorem ofForallFilterUpwards : AtTopCondition_4 (⊤ : subringInProof_5 p m) := .of_forall fun _ => trivial
theorem filterUpwardsEventuallyGeAtTop (g : stableGLModPow p m) (d : ℕ) : AtTopCondition_4 (signIdentity g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed factorialBound
  exact Submodule.subset_span ⟨l, factorialBound, fixed⟩

theorem filterUpwardsEventuallyNeAtTop (g : stableGLModPow p m) (l : ℕ) : AtTopCondition_4 (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem submoduleFgSpanSingleton (a : VectorModPow p m) (i : ℕ) : (isHomogeneousMemAlgebraMap a i).FG := Submodule.fg_span_singleton _
theorem submoduleFgISup (g : stableGLModPow p m) (j : Fin d → ℕ) : (wittVector_3 g j).FG := Submodule.fg_iSup _ fun _ => submoduleFgSpanSingleton _ _
theorem lowInProof (d : ℕ) : (low p m d).FG := lowIff.2 ⟨d, le_rfl⟩
theorem leLowIff (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := lowIff.1 h
  exact lowIff.2 ⟨d, le.trans le'⟩

theorem ModulesCondition.submoduleEqTop (h : ModulesCondition N) (h' : ModulesCondition N') : ModulesCondition (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem ModulesCondition.degreeOfLeN (h : ModulesCondition N) (h' : ModulesCondition N') : ModulesCondition (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (leLowIff h inf_le_left)
  · exact h'.imp (fun h' => leLowIff h' inf_le_right) h.degreeOfLeN

theorem ArithmeticCondition.inlInr_11 (h : ArithmeticCondition g N) : ModulesCondition N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (submoduleFgISup g j)
  · exact .inr ((filterUpwardsEventuallyGeAtTop g d).mono le_sup_right)

theorem FinrankIdentityCondition.inlInr_11 {l : ℕ} (h : FinrankIdentityCondition g l N) : ModulesCondition N := h.imp And.left And.left
private theorem lowEqAdd (d : ℕ) : low p m d = wittVector_3 1 fun _ : Fin d => m + 1 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqSpan_2, low, Finsupp.supported_eq_span_single]
  rfl

private theorem isComplGtAdd_2 (g : stableGLModPow p m) (d : ℕ) : IsCompl (wittVector_3 g fun _ : Fin d => m + 1) (signIdentity g d) := by
  simpa only [AddOrderOfCoeIsComplIffTheory.wittVectorEqSpan_2, signIdentity, Set.compl_Iio] using AddOrderOfCoeIsComplIffTheory.isComplSpan_3 g (Set.Iio d)

private theorem isComplLow_2 (d : ℕ) : IsCompl (low p m d) (signIdentity 1 d) := lowEqAdd (p := p) (m := m) d ▸ isComplGtAdd_2 1 d

theorem cEqLow (h : ∀ l, d ≤ l → basisVec l ∈ C) : C = C ⊓ low p m d ⊔ signIdentity 1 d := by
  have le : signIdentity 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (isComplLow_2 d).sup_eq_top, inf_top_eq]

theorem isComplLow (d : ℕ) : IsCompl (low p m d) (signIdentity 1 d) :=
  isComplLow_2 d

theorem isComplSpan (g : stableGLModPow p m) (l : ℕ) : IsCompl (.span _ {ResidueGeometry.column g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using AddOrderOfCoeIsComplIffTheory.isComplSpan_3 g {l}

theorem isComplGtAdd (g : stableGLModPow p m) (d : ℕ) : IsCompl (wittVector_3 g fun _ : Fin d => m + 1) (signIdentity g d) :=
  isComplGtAdd_2 g d

theorem nIdentity_2 (N : subringInProof_5 p m) : valuationStrictBound 1 N = N :=
  Submodule.map_id N

theorem mulIdentity_18 (g g' : stableGLModPow p m) (N : subringInProof_5 p m) : valuationStrictBound (g * g') N = valuationStrictBound g (valuationStrictBound g' N) :=
  Submodule.map_comp _ _ N

theorem submoduleMapSupEq : valuationStrictBound g (N ⊔ N') = valuationStrictBound g N ⊔ valuationStrictBound g N' := Submodule.map_sup _ _ _
theorem submoduleMapInfEq : valuationStrictBound g (N ⊓ N') = valuationStrictBound g N ⊓ valuationStrictBound g N' := Submodule.map_inf _ g.1.injective
theorem moveEqBot : valuationStrictBound g (⊥ : subringInProof_5 p m) = ⊥ := Submodule.map_bot _

theorem spanIdentity_21 (s : Set (VectorModPow p m)) : valuationStrictBound g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem spanIdentityImageSingletonEq (a : VectorModPow p m) (i : ℕ) : valuationStrictBound g (isHomogeneousMemAlgebraMap a i) = isHomogeneousMemAlgebraMap (g.1 a) i := by
  rw [isHomogeneousMemAlgebraMap, spanIdentity_21, Set.image_singleton, map_smul, isHomogeneousMemAlgebraMap]

theorem mulIdentity_282 : valuationStrictBound g (wittVector_3 g' j) = wittVector_3 (g * g') j := by
  rw [wittVector_3, valuationStrictBound, Submodule.map_iSup]
  exact iSup_congr fun l => spanIdentityImageSingletonEq _ _

theorem mulIdentity_72 (l : ℕ) : valuationStrictBound g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, spanIdentity_21, ← Set.image_comp]
  rfl

theorem iffNIdentityInvMulCancel : (valuationStrictBound g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← nIdentity_2 N, ← inv_mul_cancel g, mulIdentity_18]
  exact h.map _

theorem iffEventuallyCongrEventually : AtTopCondition_4 (valuationStrictBound g N) ↔ AtTopCondition_4 N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = basisVec l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem ModulesCondition.valuationStrictBound (h : ModulesCondition N) (g : stableGLModPow p m) : ModulesCondition (valuationStrictBound g N) := h.imp iffNIdentityInvMulCancel.2 iffEventuallyCongrEventually.2

theorem FinrankIdentityCondition.valuationStrictBound {l : ℕ} (h : FinrankIdentityCondition g' l N) (g : stableGLModPow p m) : FinrankIdentityCondition (g * g') l (valuationStrictBound g N) := by
  refine h.imp (fun h => ⟨iffNIdentityInvMulCancel.2 h.1, ?_⟩) fun h => ⟨iffEventuallyCongrEventually.2 h.1, _, h.2, rfl⟩
  rw [← mulIdentity_72]
  exact Submodule.map_mono h.2

private theorem lowBound_7 (h : stableGL.ActsBelow g d) : valuationStrictBound g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, spanIdentity_21]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem lowIdentity_7 (g : stableGLModPow p m) : ∀ᶠ d in atTop,
    valuationStrictBound g (low p m d) = low p m d ∧ signIdentity g d = signIdentity 1 d ∧ (wittVector_3 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [stableGL.atTopSubgroup g, stableGL.atTopSubgroup g⁻¹] with d h h'
  have comapBound : valuationStrictBound g (low p m d) = low p m d := by
    refine le_antisymm (lowBound_7 h) ?_
    conv_lhs => rw [← nIdentity_2 (low p m d), ← mul_inv_cancel g, mulIdentity_18]
    exact Submodule.map_mono (lowBound_7 h')
  refine ⟨comapBound, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← comapBound, lowEqAdd, mulIdentity_282, mul_one]

theorem addEqSpan (a : VectorModPow p m) : isHomogeneousMemAlgebraMap a (m + 1) = .span _ {a} := by simp [isHomogeneousMemAlgebraMap]
theorem botIdentity_11 (a : VectorModPow p m) : isHomogeneousMemAlgebraMap a 0 = ⊥ := by
  rw [isHomogeneousMemAlgebraMap, AddOrderOfCoeIsComplIffTheory.zModEqZero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem powDvdPowZModLe (a : VectorModPow p m) {i i' : ℕ} (h : i ≤ i') : isHomogeneousMemAlgebraMap a i ≤ isHomogeneousMemAlgebraMap a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem valueNeZero_288 (g : stableGLModPow p m) (l : ℕ) : reduceModP (ResidueGeometry.column g l) ≠ 0 := fun zero => by
  have submoduleInProof_89 : (p : ZMod (p ^ (m + 1))) ^ m • ResidueGeometry.column g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := AddOrderOfCoeIsComplIffTheory.zModIff_5.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at submoduleInProof_89
  exact AddOrderOfCoeIsComplIffTheory.zModNeZero_12 le_rfl submoduleInProof_89

theorem iffLinearIndependentUniqueIffVal {a : VectorModPow p m} : SubgroupZModFinrankIdentityCondition a ↔ reduceModP a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ valueNeZero_288 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := derivationIdentity (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem finrankIdentity_4 (g : stableGLModPow p m) (l : ℕ) : SubgroupZModFinrankIdentityCondition (ResidueGeometry.column g l) :=
  iffLinearIndependentUniqueIffVal.2 (valueNeZero_288 g l)

set_option linter.unusedVariables false in
theorem valueEqZero_195 (hj : ∀ l, j l ≤ m + 1) {a : VectorModPow p m} : a ∈ wittVector_3 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.piFinsetGtIcc]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), AddOrderOfCoeIsComplIffTheory.zModIff_3] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, AddOrderOfCoeIsComplIffTheory.zModIff_3] using h.2 l (not_lt.1 hl)

theorem zModDivisibility (hj : ∀ l, j l ≤ m + 1) {a : VectorModPow p m} {i : ℕ} (hi : i ≤ m + 1) : isHomogeneousMemAlgebraMap a i ≤ wittVector_3 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, valueEqZero_195 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [AddOrderOfCoeIsComplIffTheory.zModIff_2 (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← AddOrderOfCoeIsComplIffTheory.zModIff_3, AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl, Nat.sub_sub_self hi]

theorem transLeLt {d' : ℕ} (h : d ≤ d') :
    wittVector_3 g j = wittVector_3 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem addIdentity_208 {d' : ℕ} (h : d ≤ d') : wittVector_3 g j ⊔ signIdentity g d =
    (wittVector_3 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ signIdentity g d' := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.signIdentityEqBox, AddOrderOfCoeIsComplIffTheory.signIdentityEqBox, AddOrderOfCoeIsComplIffTheory.boxIdentity_3, AddOrderOfCoeIsComplIffTheory.boxIdentity_3]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem addIdentity_229 (hj : ∀ l, j l ≤ m + 1) :
    (wittVector_3 g j ⊔ signIdentity g d) ⊓ (wittVector_3 g fun _ : Fin d => m + 1) = wittVector_3 g j := by
  have le : wittVector_3 g j ≤ wittVector_3 g fun _ : Fin d => m + 1 := iSup_mono fun l => powDvdPowZModLe _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (isComplGtAdd_2 g d).symm.inf_eq_bot, sup_bot_eq]

private theorem castSuccIdentity_16 (j : Fin (d + 1) → ℕ) :
    wittVector_3 g j = (wittVector_3 g fun l : Fin d => j l.castSucc) ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l)) (Fin.last d)

private theorem leAntisymmISupLeEq_2 (i i' : ℕ) : wittVector_3 g ![i, i'] = isHomogeneousMemAlgebraMap (ResidueGeometry.column g 0) i ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem addIdentity_117 (g : stableGLModPow p m) (s) : ∃ g' : stableGLModPow p m, ResidueGeometry.column g' 0 = ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1 ∧
    (∀ l, l ≠ 0 → ResidueGeometry.column g' l = ResidueGeometry.column g l) ∧ subringInProof_63 g s = wittVector_3 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := AddOrderOfCoeIsComplIffTheory.zModIdentity_3 (p := p) (m := m) s
  have zero' : ResidueGeometry.column (g * t) 0 = ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have hSdiffSubsetIdentity : ∀ l, l ≠ 0 → ResidueGeometry.column (g * t) l = ResidueGeometry.column g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', hSdiffSubsetIdentity, ?_⟩
  rw [leAntisymmISupLeEq_2, addEqSpan, zero', hSdiffSubsetIdentity 1 one_ne_zero, isHomogeneousMemAlgebraMap, Nat.add_sub_cancel_left, pow_one, subringInProof_63, Submodule.span_insert]

theorem submoduleIdentity_29 (g : stableGLModPow p m) : (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1} : subringInProof_5 p m) = wittVector_3 g ![m + 1, m + 1] := by
  rw [leAntisymmISupLeEq_2, addEqSpan, addEqSpan, Submodule.span_insert]

theorem submoduleNeZero_2 (h : A.FG ∨ AtTopCondition_4 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : subringInProof_5 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := iffIffFgFiniteOfFinite.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : signIdentity 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((isComplLow_2 d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (lowInProof d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem valueEqZero_595 (h : A ≤ N) : logbToAddSubgroup A N = 0 := by
  rw [logbToAddSubgroup, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem addSubgroupInfRelIndexLeftEq (A N : subringInProof_5 p m) : logbToAddSubgroup A (A ⊓ N) = logbToAddSubgroup A N := by
  rw [logbToAddSubgroup, logbToAddSubgroup, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem submoduleSupToAddSubgroupEq (A N : subringInProof_5 p m) : logbToAddSubgroup (A ⊔ N) N = logbToAddSubgroup A N := by
  rw [logbToAddSubgroup, logbToAddSubgroup, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem nIdentity_11 {N'' : subringInProof_5 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ AtTopCondition_4 N'') :
    logbToAddSubgroup N N'' = logbToAddSubgroup N N' + logbToAddSubgroup N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := submoduleNeZero_2 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logbToAddSubgroup, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem botIdentity_10 (h : N.FG) (h' : N'.FG) : logbToAddSubgroup (N ⊔ N') ⊥ + logbToAddSubgroup (N ⊓ N') ⊥ = logbToAddSubgroup N ⊥ + logbToAddSubgroup N' ⊥ := by
  rw [nIdentity_11 bot_le le_sup_right (.inl (h.sup h')), nIdentity_11 (N := N) bot_le inf_le_left (.inl h), submoduleSupToAddSubgroupEq,
    addSubgroupInfRelIndexLeftEq]
  ring

private theorem botEqI_2 (g : stableGLModPow p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : logbToAddSubgroup (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i) ⊥ = i := by
  have codeInProof_3 : ∀ x : VectorModPow p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (ResidueGeometry.column g l)) := fun c c' e => by
    have : g.1 (c • basisVec l) = g.1 (c' • basisVec l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (ResidueGeometry.column g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [AddOrderOfCoeIsComplIffTheory.addOrderOfEqPow hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [logbToAddSubgroup, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, isHomogeneousMemAlgebraMap, codeInProof_3, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem botEqSum (hj : ∀ l, j l ≤ m + 1) : logbToAddSubgroup (wittVector_3 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [valueEqZero_595 (A := wittVector_3 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (wittVector_3 g fun l : Fin d => j l.castSucc) ≤ wittVector_3 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => powDvdPowZModLe _ (hj _)
    have high : isHomogeneousMemAlgebraMap (ResidueGeometry.column g d) (j (Fin.last d)) ≤ signIdentity g d :=
      ((powDvdPowZModLe _ (hj _)).trans (addEqSpan _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have cNePow := botIdentity_10 (submoduleFgISup g fun l : Fin d => j l.castSucc) (submoduleFgSpanSingleton (ResidueGeometry.column g d) (j (Fin.last d)))
    rw [((isComplGtAdd_2 g d).disjoint.mono low high).eq_bot, valueEqZero_595 le_rfl, add_zero, ← castSuccIdentity_16,
      ih fun l => hj _, botEqI_2 g d (hj _)] at cNePow
    rw [cNePow, Fin.sum_univ_castSucc]

theorem botEqI {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) : logbToAddSubgroup (isHomogeneousMemAlgebraMap a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact botEqI_2 g 0 hi

theorem botIdentity_23 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logbToAddSubgroup N A' = logbToAddSubgroup (N ⊓ A) ⊥ ∧ logbToAddSubgroup ⊤ (N ⊔ A') = logbToAddSubgroup A N := by
  constructor
  · have disjointSpan : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← addSubgroupInfRelIndexLeftEq N A']
    conv_lhs => enter [1]; rw [hN]
    rw [submoduleSupToAddSubgroupEq, ← addSubgroupInfRelIndexLeftEq, disjointSpan]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, submoduleSupToAddSubgroupEq, ← addSubgroupInfRelIndexLeftEq, meet, addSubgroupInfRelIndexLeftEq]

end ArithmeticProofFramework.PrimePowerModules
