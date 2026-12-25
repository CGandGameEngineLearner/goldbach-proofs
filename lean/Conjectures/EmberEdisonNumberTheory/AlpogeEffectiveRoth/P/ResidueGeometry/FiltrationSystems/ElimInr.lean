module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.Forms
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

def logHeightLeFinrank_3 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijectiveGtPolynomialIdentity {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (lowDigits p j x, logHeightLeFinrank_3 p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (logHeightLeFinrank_3 p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [lowDigits, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : subringInProof_5 p m}

abbrev elimBind (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : MixedAlphabetIndex := coordIndex (p ^ (m + 1)) (ι l)

def elimInr_4 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset MixedAlphabetIndex := (coordIndices (p ^ (m + 1)) ι d).erase (elimBind p m ι l)

omit [Fact p.Prime] in
theorem disjointElimBind : Disjoint {elimBind p m ι l} (elimInr_4 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem elimBindMemElimInr {k : ℕ} (hk : k < d) (ne : k ≠ l) : elimBind p m ι k ∈ elimInr_4 p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (RenamingSupportSingleSubsetTheory.iffBoth.1 e)), RenamingSupportSingleSubsetTheory.iffDisjointDisjointRight.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem elimInrEqRangeImage (hl : l < d) : elimInr_4 p m ι l d ∪ {elimBind p m ι l} = coordIndices (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (RenamingSupportSingleSubsetTheory.iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem dependsOnSubmoduleSubfield {I : Finset MixedAlphabetIndex} (h : elimBind p m ι l ∈ I) : DependsOn (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (I : Set MixedAlphabetIndex) := by
  rw [isHomogeneousIdentity, basisVec, finsuppEqCoord]
  exact RenamingSupportSingleSubsetTheory.dependsOnCoord_2 h

omit [Fact p.Prime] in
theorem valueEqZero_529 {a : VectorModPow p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem dependsOnElimInr (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (submoduleZMod_58 ι N) (elimInr_4 p m ι l d : Set MixedAlphabetIndex) := fun ω ω' e => funext fun a => by
  simp only [submoduleZMod_58, isHomogeneousIdentity, linearForm]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (RenamingSupportSingleSubsetTheory.dependsOnCoord_2 (elimBindMemElimInr ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (valueEqZero_529 (h' a.2))

theorem elimBindSubmoduleSubfield : (FamElimInrDepNilData.cardLeMul {elimBind p m ι l}).Is (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := by
  rw [isHomogeneousIdentity, basisVec, finsuppEqCoord]
  exact coordInProof (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem submoduleSubfield_7 : SubgroupZModFinrankIdentityCondition (basisVec l : VectorModPow p m) := finrankIdentity_4 1 l

theorem submoduleZModSubmoduleSubfield : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := lowDependsOn submoduleSubfield_7

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : SubringLamCondition p γ lam)
namespace PrimePowerFiltrationSystem
include ok

theorem existsCommuteStab {n j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : ∃ y, IsPolarToInvariants y ∧ IsFixedByStabilizer E y ∧
    S.G γ n j E ⊞₂ y = lam • entropyFiltration W E ∧
    ∀ j' ≤ j, lam * conePairing (S.G γ n j' E) (entropyFiltration W E) ≤ conePairing (S.G γ n j' E) (S.G γ n j E) + conePairing (S.G γ n j' E) y := by
  have bij := bijectiveGtPolynomialIdentity (p := p) hj
  have two : IsUniformLocal (pairVariables (lowDigits p j ∘ E) (logHeightLeFinrank_3 p n j ∘ E)) := ExportDependsOnTheory.submoduleIndep hE (.ofBijective _ bij)
  obtain ⟨u₁, lamSubmodule, ind⟩ := indepIff.1 two
  have co := S.lamInProof_15 ok.pf lam j
  have hLamEqLamSubmodule : IsPolarToInvariants (lam • entropyFiltration W (logHeightLeFinrank_3 p n j ∘ E)) := (matrixCondition lamSubmodule.1).smul lam
  have submoduleZMod_2 : IsFixedByStabilizer (logHeightLeFinrank_3 p n j ∘ E) (lam • entropyFiltration W (logHeightLeFinrank_3 p n j ∘ E)) := (submoduleMatrixIsClosed _).1.smul lam _ (submoduleMatrix_3 lamSubmodule.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (lowDigits p j ∘ E) := fun j' h => by rw [← S.addIdentityFilterEq h hj]
  have eqvRefl := fun j' (h : j' ≤ j) => S.eqvReflSubmoduleMatrix ok.pf h
  refine ⟨S.co γ lam j (lowDigits p j ∘ E) ⊞₂ lam • entropyFiltration W (logHeightLeFinrank_3 p n j ∘ E),
    (polynomialIffMatrixCondition ind (co.isCentered _ u₁) (co.eqv.aevalEqU u₁) submoduleZMod_2).2 hLamEqLamSubmodule,
    (submoduleMatrixIsClosed E).1.box _ ((co.eqv.aevalEqU u₁).mono (ExportDependsOnTheory.dependsOnGt E _)) _ (submoduleZMod_2.mono (ExportDependsOnTheory.dependsOnGt E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, boxMidIdentityEq, boxMidIdentityEq (S.co _ _ _ _),
      ← (distIdentity_3 ind.symm hLamEqLamSubmodule submoduleZMod_2 (co.eqv.aevalEqU u₁) ((eqvRefl j le_rfl).eqv.aevalEqU u₁)).2, boxMidIdentityEq (S.co _ _ _ _),
      S.lamIdentity_10 ok.pf ok.le u₁, ← boxIdentity, boxMidIdentityEq, ← (entropyFiltration_pair_and_orthogonal_of_indep ind).1]
    exact congrArg _ (leAntisymmSetoidBoundEq (ExportDependsOnTheory.dependsOnGt E fun x => (lowDigits p j x, logHeightLeFinrank_3 p n j x))
      fun _ _ e => bij.1 e)
  · have lower := matrixBound (S.G γ n j' E) (S.co γ lam j (lowDigits p j ∘ E)) (lam • entropyFiltration W (logHeightLeFinrank_3 p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [matrixIdentity _ (entropyFiltration W E), S.matrixEqMul_2 ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.matrixEqLam ok.pf ok.le h u₁, matrixEqZero_3 ind ((eqvRefl j' h).isCentered _ u₁) ((eqvRefl j' h).eqv.aevalEqU u₁) submoduleZMod_2] at lower
    linarith

theorem submoduleSubfieldBound (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    L2Filtration.IsOpposite (S.G γ (m + 1) j (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) o ∧ IsPolarToInvariants o ∧ RenamingDisjointCondition {elimBind p m ι l} o ∧
      ∀ j' ≤ j, L2Filtration.PairingsCancelOnSteps (S.G γ (m + 1) j (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) o (S.G γ (m + 1) j' (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.existsCommuteStab ok hj (submoduleZModSubmoduleSubfield (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.eqvReflSubmoduleMatrix ok.pf (h.trans hj)).eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := l))).on elimBindSubmoduleSubfield.ge
  obtain ⟨topInProof, hN', hcovInProof, comapBound⟩ := pointSubmoduleMatrixCondition ⟨hN, fix.on elimBindSubmoduleSubfield.ge⟩ (on j le_rfl) (by rw [sum, elimBindSubmoduleSubfield.top])
  refine ⟨_, topInProof, hN', by simpa [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul] using hcovInProof, fun j' h => comapBound _ (on j' h) ?_⟩
  rw [elimBindSubmoduleSubfield.top]
  exact prod j' h

theorem spanEqLam (hl : l < d) :
    (boxSum (Finset.range d) fun k => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))) =
      S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) ⊞₂
        boxSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m)) := by
  have co := S.lamInProof_15 ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 (matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))) fun k => ⟨co.isCentered _ submoduleZModSubmoduleSubfield, co.eqv.aevalEqU submoduleZModSubmoduleSubfield⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact spanIdentity_4 flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem elimInrLam (hl : l < d) (signIdentity : ∀ k, d ≤ k → basisVec k ∈ N) (mem : basisVec l ∈ N) :
    RenamingDisjointCondition (elimInr_4 p m ι l d) (S.wittVectorLow γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := elimInr_4 p m ι l d
  set E := isHomogeneousIdentity ι (basisVec l : VectorModPow p m)
  have hLowIdentity_8 : N₀.FG := leLowIff (lowInProof d) (inf_le_left.trans inf_le_right)
  have line : isHomogeneousMemAlgebraMap (basisVec l) (m + 1) ≤ N ⊓ low p m d := by
    rw [addEqSpan, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1)) (hyp 1 l) := addEqSpan (basisVec l : VectorModPow p m) ▸ isComplSpan 1 l
  have split : S.wittVector_4 γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.wittVector_4 γ ι N₀ := by
    rw [← S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl, S.wittVectorIdentity_15 ok.pf (submoduleFgSpanSingleton _ _) hLowIdentity_8,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.wittVectorEqZero ok.pf, boxEqTop, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.lamInProof_15 ok.pf lam (m + 1)
  have top := S.eqvReflSubmoduleMatrix ok.pf (le_refl (m + 1))
  have sum := S.lamIdentity_10 ok.pf ok.le (submoduleZModSubmoduleSubfield (ι := ι) (l := l) (m := m))
  have submoduleMatrixEvalIdentity : IsFixedByStabilizer (submoduleSize J) (S.wittVector_4 γ ι N₀) := (S.matrixConditionEqBot ok.pf hLowIdentity_8).2.1.mono
    (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7 (dependsOnElimInr (inf_le_left.trans inf_le_right) inf_le_right))
  set C := boxSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))
  have isCartanSubalgebraEqC : IsFixedByStabilizer (submoduleSize J) C := (submoduleMatrixIsClosed _).1.spanInProof fun k hk => (co.eqv.aevalEqU submoduleZModSubmoduleSubfield).mono
    (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7 (dependsOnSubmoduleSubfield
      (elimBindMemElimInr (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have hSubmoduleMatrixEqSmul : DependsOn E ({elimBind p m ι l} : Finset MixedAlphabetIndex) := dependsOnSubmoduleSubfield (Finset.mem_singleton_self _)
  have ind : Indep E (submoduleSize J) := indepInProof hSubmoduleMatrixEqSmul (ExportDependsOnTheory.dependsOnSubmoduleSize J) disjointElimBind
  have o := ((submoduleSize_3 (W := W) (coordIndices (p ^ (m + 1)) ι d)).smul lam).symm
  have vIdentity_4 : ∀ {y : W.M.F}, IsFixedByStabilizer E y → RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) y := fun h =>
    (h.renamingZIdentity hSubmoduleMatrixEqSmul).mono (elimInrEqRangeImage hl ▸ Finset.subset_union_right)
  have hAddEqFromBlocks : ∀ {y : W.M.F}, IsFixedByStabilizer (submoduleSize J) y → RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) y := fun h =>
    (h.renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)).mono (Finset.erase_subset _ _)
  have comapBoundZeroLeOneLe := fun {y : W.M.F} (h : RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) y) =>
    ((submoduleSize_3 _).smulStepCondition h.comapBound lam).symm
  have cone := (isClosedInProof (X := W.M.F) (coordIndices (p ^ (m + 1)) ι d)).1
  have succPowSuccEq := (submoduleMatrixIsClosed _).1.box _ submoduleMatrixEvalIdentity _ isCartanSubalgebraEqC
  have zMemF : IsFixedByStabilizer E (lam • entropyFiltration W E) := (submoduleMatrixIsClosed _).1.smul lam _ (submoduleMatrix_3 ⟨_, hSubmoduleMatrixEqSmul⟩)
  have drop : negCoordinateFiltration W J = entropyFiltration W E ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (m + 1)) ι d) := by
    rw [unionIdentity disjointElimBind.symm, elimInrEqRangeImage hl, ← elimBindSubmoduleSubfield.top]
    rfl
  rw [S.lamEqWittVector_2 ok signIdentity, split, spanRange_6, S.spanEqLam ok hl,
    ← o.elimShiftEq (comapBoundZeroLeOneLe (cone.box _ (vIdentity_4 (top.eqv.aevalEqU submoduleZModSubmoduleSubfield)) _ (hAddEqFromBlocks submoduleMatrixEvalIdentity)))
      (comapBoundZeroLeOneLe (cone.box _ (vIdentity_4 (co.eqv.aevalEqU submoduleZModSubmoduleSubfield)) _ (hAddEqFromBlocks isCartanSubalgebraEqC))),
    (distIdentity_2 ind (top.isCentered _ submoduleZModSubmoduleSubfield) (co.isCentered _ submoduleZModSubmoduleSubfield) (sum ▸ (matrixCondition ⟨_, hSubmoduleMatrixEqSmul⟩).smul lam)
      (top.eqv.aevalEqU submoduleZModSubmoduleSubfield) (co.eqv.aevalEqU submoduleZModSubmoduleSubfield) submoduleMatrixEvalIdentity isCartanSubalgebraEqC).2.2, sum, boxMidIdentityEq (lam • entropyFiltration W E),
    o.elimShiftEq (comapBoundZeroLeOneLe (hAddEqFromBlocks succPowSuccEq)) (comapBoundZeroLeOneLe (vIdentity_4 zMemF)), ← boxIdentity, ← drop]
  exact (isClosedInProof J).1.box _ (succPowSuccEq.renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)) _
    ((isClosedInProof J).1.smul lam _ (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J))

theorem existsElimInrLam (h : FinrankIdentityCondition 1 l N) : ∃ d, RenamingDisjointCondition (elimInr_4 p m ι l d) (S.wittVectorLow γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    exact ⟨d, S.lamEqWittVector fg ▸ (S.matrixConditionEqBot ok.pf fg).2.1.renamingZIdentity (dependsOnElimInr hd le)⟩
  · obtain ⟨d, signIdentity, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.elimInrLam ok hl signIdentity mem⟩

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
