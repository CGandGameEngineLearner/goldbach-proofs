import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_24

theorem coordInProof_10 {q l : ℕ} {J : Finset MixedAlphabetIndex} (h : coordIndex q l ∈ J) : IsDeterminedBy (coordVar q l) (submoduleSize J) :=
  ILeSqrtOfSqLeTheory.submoduleSize_2 ((dependsOnCoord q l).mono (by simpa using h))

theorem keyInProof_3 {g : mixedRenamingGroup} {J : Finset MixedAlphabetIndex} (h : Renaming g.1 J) : IsDeterminedBy (moveVar g (submoduleSize J)) (submoduleSize J) :=
  fun ω ω' e => by
    have key := (ILeSqrtOfSqLeTheory.iffRenaming.1 h.fderivIdentity).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem succStepLt_2 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hJImpl : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hq2Impl : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [hq2Impl (b + 1)] : 0 < q (b + 1))
      have factorialBound : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hJImpl (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem powIdentity_17 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex} {u : W.M.F} {e m J : ℝ} (hJImpl : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2Impl : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : mixedRenamingGroup, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, moveVar γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : MixedSampleSpace → Γ) (S : Γ → ℤ) (τ : mixedRenamingGroup), Indep T (submoduleSize (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → moveVar τ (submoduleSize I) = submoduleSize I →
        moveVar τ (c.X n) = mvPolynomialPolynomial_2 (c.X n) (S ∘ T) →
        eventProbability (fun ω => moveVar τ (moveVar γ (c.X (n - r))) ω ≠ mvPolynomialPolynomial_2 (moveVar γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.ackMembership _, by simp, fun k _ => rfl, fun T S τ _ _ _ hPowNeLeftNeZeroOfMul => ?_⟩
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun ω h => ?_).trans (le_of_eq (by simp [eventProbability]) : eventProbability (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, ILeSqrtOfSqLeTheory.locEqZ_2, hPowNeLeftNeZeroOfMul]
    simp [mvPolynomialPolynomial_2]
  | succ r ih =>
    intro hr
    obtain ⟨γ, hCardIdentity_18, hPowIdentity_38, hAevalIdentity_44, hGamEqMeasurableRealToNNReal⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have hknImpl : k < n := by omega
    have hk1Impl : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, hknImpl⟩
    let B := c.box i
    have naturalInProof_3 : B.naturalInProof_3 = c.idx k := (c.topIdentity i).1
    have naturalInProof_2 : B.naturalInProof_2 = c.idx (k + 1) := (c.topIdentity i).2
    have mvPolynomialInl : moveVar (B.g p) (c.X k) = mvPolynomialPolynomial_2 (c.X k) fun ω => (p : ℤ) * lieLeNorm (c.X (k + 1)) ω := by
      have := B.mvPolynomialInl p
      rw [naturalInProof_3, naturalInProof_2] at this
      simpa using this
    have sub : ({coordIndex (q k) B.naturalInProof_3, coordIndex (q (k + 1)) B.naturalInProof_2} : Finset MixedAlphabetIndex) ⊆ insert (c.name n) I := by
      rw [naturalInProof_3, naturalInProof_2]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k hknImpl)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, hCardIdentity_18.mul ((B.supportEqAlgebraMap p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [ILeSqrtOfSqLeTheory.locIdentity_4]
      have hNeInProof : c.name k' ∉ ({coordIndex (q k) B.naturalInProof_3, coordIndex (q (k + 1)) B.naturalInProof_2} : Finset MixedAlphabetIndex) := by
        rw [naturalInProof_3, naturalInProof_2]
        have a1 := PrimeNeZeroCondition_24.succStepLt_2 hJImpl hq hq2Impl (show k' < k by omega) (by omega)
        have a2 := PrimeNeZeroCondition_24.succStepLt_2 hJImpl hq hq2Impl (show k' < k + 1 by omega) (by omega)
        have b1Impl := hq2Impl k
        have b2Impl := hq2Impl (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [MvPolynomialReflMoveIntegerCases.name, coordIndex] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [MvPolynomialReflMoveIntegerCases.name, coordIndex] at this
          omega
      rw [Renaming.zIdentity_2 (B.supportEqAlgebraMap p) (Finset.disjoint_singleton_right.2 hNeInProof) (dependsOnCoord _ _)]
      exact hAevalIdentity_44 k' (by omega)
    · intro Γ T S τ hT hS hSiegelEqBy hPowNeLeftNeZeroOfMul
      set Y := moveVar γ (c.X (k + 1)) with hY
      have hValuationEqBy_4 : moveVar γ (c.X k) = c.X k := hAevalIdentity_44 k (by omega)
      have hFixingSubgroupEqMemFixingSubgroup : moveVar τ (c.X k) = c.X k := vIdentity hSiegelEqBy (PrimeNeZeroCondition_24.coordInProof_10 (hI k hknImpl))
      have form : moveVar (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * lieLeNorm Y ω : ℤ) : ZMod (q k)) := by
        rw [ILeSqrtOfSqLeTheory.locIdentity_4, mvPolynomialInl]
        funext ω
        have := congrFun hValuationEqBy_4 ω
        simp only [moveVar, Function.comp_apply, mvPolynomialPolynomial_2] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have hHSIdentity_3 := hGamEqMeasurableRealToNNReal T S τ hT hS' hSiegelEqBy hPowNeLeftNeZeroOfMul
      rw [hk1Impl] at hHSIdentity_3
      have hCoordIdentity_3 : IsUniformLocal Y := (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl (k + 1)) _).locInProof γ
      have hInsertEqBy : IsDeterminedBy Y (submoduleSize (insert (c.name n) I)) := by
        have hinImpl : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact ENNRealIsDenseTheory.zInProof_2 (DependsOnIndATheory.locInProof_14 (PrimeNeZeroCondition_24.coordInProof_10 hinImpl) γ)
          (PrimeNeZeroCondition_24.keyInProof_3 hCardIdentity_18)
      have hIndepIdentity_30 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm hInsertEqBy (ExportDependsOnTheory.dependsOnGt T fun g => (p : ℤ) ^ r * S g)
      have hHSIdentity_4 := submoduleZModLePow hCoordIdentity_3 hIndepIdentity_30 hS'
      have hAddEqBy_30 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (PrimeNeZeroCondition_24.succStepLt_2 hJImpl hq hq2Impl h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have qPos : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [hq2Impl (k + 1)] : 0 < q (k + 1))
      have hNameInProof : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ qPos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun ω h => ?_).trans ((ENNRealIsDenseTheory.addBound_10 hHSIdentity_3 (hHSIdentity_4.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : moveVar τ (fun ω => c.X k ω + (((p : ℤ) * lieLeNorm Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * lieLeNorm (moveVar τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun hFixingSubgroupEqMemFixingSubgroup ω
        simp only [moveVar, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have e3Impl : lieLeNorm (moveVar τ Y) ω = lieLeNorm Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [lieLeNorm]
        rw [show moveVar τ Y ω = mvPolynomialPolynomial_2 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [mvPolynomialPolynomial_2, e3Impl]
      push_cast
      ring

theorem insertName {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex} {u : W.M.F} {e m J : ℝ} (hJImpl : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2Impl : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : IsFixedByStabilizer (submoduleSize I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (realInProof_56 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ submoduleSize (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    PderivGtCondition (submoduleSize (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := submoduleSize (insert (c.name n) I) with hZImpl
  have hinImpl : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, hCardIdentity_18, hPowIdentity_38, -, hGamEqMeasurableRealToNNReal⟩ := powIdentity_17 c hJImpl hq hq2Impl hI he hm (n - i) (by omega)
  rw [hinImpl] at hGamEqMeasurableRealToNNReal
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have hdivImpl : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have hSubmoduleSizeIdentity_3 : IsUniformLocal Z := submoduleSize_4 _
  have hIndepIdentity_33 : Indep (moveVar γ Z) T := Indep.mono hT.symm (keyInProof_3 hCardIdentity_18) (ExportDependsOnTheory.submoduleInjectiveSubmodule T)
  obtain ⟨γ₁, hLoc_3, hLoc_2⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (hSubmoduleSizeIdentity_3.1.evalEqZero hT.1) ((hSubmoduleSizeIdentity_3.locInProof γ).1.evalEqZero hT.1)
    (ExportDependsOnTheory.extIffHE hT.symm hIndepIdentity_33 (ExportDependsOnTheory.bothInProof hSubmoduleSizeIdentity_3 (hSubmoduleSizeIdentity_3.locInProof γ)) fun _ => rfl)
  have hIndepIdentity_36 : Indep (c.X n) (submoduleSize I) :=
    indepInProof (dependsOnCoord _ _) (ExportDependsOnTheory.dependsOnSubmoduleSize I) (Finset.disjoint_singleton_left.2 hnI)
  have hIndepIdentity_31 : Indep (pairVariables (c.X n) (submoduleSize I)) T :=
    Indep.mono hT.symm (ENNRealIsDenseTheory.zInProof (coordInProof_10 (Finset.mem_insert_self _ _))
      (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 (Finset.subset_insert _ _))) (ExportDependsOnTheory.submoduleInjectiveSubmodule T)
  have hIndepIdentity_37 : Indep (c.X n) (pairVariables T (submoduleSize I)) :=
    Indep.mono (indepGt_2 hIndepIdentity_36 hIndepIdentity_31) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, hPowNeLeftNeZeroOfMul, hCoreEqBy⟩ := addIdentity_34 (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl n) _) hIndepIdentity_37
    (ENNRealIsDenseTheory.zInProof_2 (ExportDependsOnTheory.dependsOnGt T fun g => ((S' g : ℤ) : ZMod (q n)))
      (ExportDependsOnTheory.submoduleInjective T (submoduleSize I)))
  have hMulBound_29 : moveVar τ T = T := funext fun ω => congrArg Prod.fst (congrFun hCoreEqBy ω)
  have hSiegelEqBy : moveVar τ (submoduleSize I) = submoduleSize I := funext fun ω => congrArg Prod.snd (congrFun hCoreEqBy ω)
  have hBlockTriangularEqMatrix : moveVar γ₁⁻¹ T = T := by
    calc moveVar γ₁⁻¹ T = moveVar γ₁⁻¹ (moveVar γ₁ T) := by rw [hLoc_2]
      _ = T := zIdentity_8 γ₁ T
  have h1 : moveVar γ₁ (c.X i) = moveVar γ (c.X i) := by
    rw [← hx]
    show x ∘ moveVar γ₁ Z = x ∘ moveVar γ Z
    rw [hLoc_3]
  have hGt_2 : IsUniformLocal (c.X i) := AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl i) _
  have hJ0Impl : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [ILeSqrtOfSqLeTheory.locIdentity_4, ILeSqrtOfSqLeTheory.locIdentity_4, hLoc_2, hMulBound_29, hBlockTriangularEqMatrix]
  · have hDLeG : mvPolynomialPolynomial_2 (c.X i) (S ∘ T) = moveVar γ₁⁻¹ (mvPolynomialPolynomial_2 (moveVar γ₁ (c.X i)) (S ∘ T)) := by
      calc mvPolynomialPolynomial_2 (c.X i) (S ∘ T) = mvPolynomialPolynomial_2 (moveVar γ₁⁻¹ (moveVar γ₁ (c.X i))) (S ∘ moveVar γ₁⁻¹ T) := by rw [zIdentity_8, hBlockTriangularEqMatrix]
        _ = moveVar γ₁⁻¹ (mvPolynomialPolynomial_2 (moveVar γ₁ (c.X i)) (S ∘ T)) := rfl
    have monoIterateAddApply : Loc fun ω => moveVar τ (moveVar γ₁ (c.X i)) ω ≠ mvPolynomialPolynomial_2 (moveVar γ₁ (c.X i)) (S ∘ T) ω :=
      AbsSubLeExpectEqSumDivCardTheory.locGt ((hGt_2.locInProof γ₁).locInProof τ).1 ((hGt_2.locInProof γ₁).1.evalEqZero hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, ILeSqrtOfSqLeTheory.locIdentity_4, ILeSqrtOfSqLeTheory.locIdentity_4, hDLeG]
    rw [show (fun ω => moveVar γ₁⁻¹ (moveVar τ (moveVar γ₁ (c.X i))) ω ≠ moveVar γ₁⁻¹ (mvPolynomialPolynomial_2 (moveVar γ₁ (c.X i)) (S ∘ T)) ω) =
      moveVar γ₁⁻¹ (fun ω => moveVar τ (moveVar γ₁ (c.X i)) ω ≠ mvPolynomialPolynomial_2 (moveVar γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      locIdentity_2 γ₁⁻¹ monoIterateAddApply, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [hdivImpl]; exact (hS ω).1
    have key := hGamEqMeasurableRealToNNReal T S' τ hT hS' hSiegelEqBy hPowNeLeftNeZeroOfMul
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext hdivImpl] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans realInProof_56
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJImpl.le) (by norm_num)
  · have hMonoIdentity_7 : IsFixedByStabilizer Z u := hu.mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 (Finset.subset_insert _ _))
    have hNameInProof_4 : γ₁ • u = γ • u := by
      have := hMonoIdentity_7 (γ⁻¹ * γ₁) (by rw [ILeSqrtOfSqLeTheory.locIdentity_4, hLoc_3, zIdentity_8])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have hSupportedEqBy : τ • u = u := hu τ hSiegelEqBy
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, hNameInProof_4]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, hSupportedEqBy, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, RadialMetricAction.distIdentity]
    have a0 : (0 : ℝ) ≤ a := a.2
    have mvPolynomialNeZero_2 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem valuePos_79 {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : ResidueGeometry.IsAdmissibleWindow p η l) :
    0 < toNNRealSubmodule_2 η l ∧ ((l / toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) ≤ 2 := by
  have l2Impl : (2 : ℝ) ≤ l := h.two_le_l
  have mulBoundInProof_2 : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt, h.eta_pos]
  have valuePos_9 : 0 < lo η l := by linarith
  have coe : ((toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ valuePos_9.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact valuePos_9, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ valuePos_9]
  linarith

theorem insertGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex}
    {u : W.M.F} (hparImpl : ResidueGeometry.IsAdmissibleWindow p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : IsFixedByStabilizer (submoduleSize I) u)
    (hA : HermiteCondition L c I δ u) (nameInProof_2 : PrimeNeZeroCondition_6) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ submoduleSize (insert (c.name n) I) = c.X i) :
    idealMvPolynomial_2 (submoduleSize (insert (c.name n) I)) x ((l / toNNRealSubmodule_2 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := submoduleSize (insert (c.name n) I) with hZImpl
  have hMonoIdentity_7 : IsFixedByStabilizer Z u := hu.mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 (Finset.subset_insert _ _))
  obtain ⟨E', hEImpl, hHEZMod⟩ := isRatLeSqrt (Fin n → ZMod (p ^ n)) (submoduleSize_4 (insert (c.name n) I)).1
  let xs : (MixedSampleSpace → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => toNNRealSubmodule_2 η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : MixedSampleSpace → Fin n → ZMod (p ^ n)}, IsUniformLocal E → ∀ k, IsUniformLocal fun ω => E ω k :=
    fun {E} hE k => ((iffCardSubmoduleIndep (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : MixedSampleSpace → Fin n → ZMod (p ^ n)}, IsUniformLocal E → ∀ k, IsPolarToInvariants (xs E k) ∧ IsFixedByStabilizer (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).isCenteredEquivariant.isCentered _ (PrimeCharPCondition_3.polynomialIdentity_4 (Nat.sub_le _ _) (comp hE k))).smul _,
      submoduleMatrix_7 (((L.good (n - k)).isCenteredEquivariant.eqv.aevalEqU (PrimeCharPCondition_3.polynomialIdentity_4 (Nat.sub_le _ _) (comp hE k))).mono
        (ExportDependsOnTheory.dependsOnGt (fun ω => E ω k) (lowDigits p (n - k)))) _⟩
  have hNameInProof_3 : projFixedByStabilizer Z u = u := IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) hMonoIdentity_7
  have proj : ∀ {E : MixedSampleSpace → Fin n → ZMod (p ^ n)}, IsUniformLocal E → Indep E Z →
      projFixedByStabilizer (pairVariables (fun ω => E ω i) Z) (univInProof L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE hEZ
    have lamNatAbs := ((iffCardSubmoduleIndep (E := fun k ω => E ω k)).1 hE).2
    have peel : univInProof L n E = xs E i ⊞₂ boxSum (Finset.univ.erase i) (xs E) :=
      nameInProof_2 lamNatAbs (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, spanInProof_19, hmem, hN⟩ := matrixConditionMembership lamNatAbs (hxs hE)
    have topInProof_2 : IsPolarToInvariants (boxSum (Finset.univ.erase i) (xs E)) :=
      hN _ (SmulBoxSpanDisjointUnionRightData.spanInProof ⟨spanInProof_19.zero, spanInProof_19.smul, spanInProof_19.box⟩ fun k _ => hmem k)
    have fMemRange : IsFixedByStabilizer (fun ω (β : {β // β ≠ i}) => E ω β) (boxSum (Finset.univ.erase i) (xs E)) :=
      SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have hIndepGtIdentity := IsDenseEqvTheory_2.indepGt_2 (E := fun k ω => E ω k) hE i
    have hIndepIdentity_29 : Indep (pairVariables (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono hEZ (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    rw [peel, indepGtMonoEq hIndepGtIdentity hIndepIdentity_29 (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) (hxs hE i).1 (hxs hE i).2 topInProof_2 fMemRange hMonoIdentity_7,
      hNameInProof_3]
  have hSubmoduleIdentity_23 : IsDeterminedBy (fun ω (k : Fin n) => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := coordInProof_10 (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [submoduleInProof_2, lieLeNorm]
    rw [hk]
  obtain ⟨hF₀, hShiftHE⟩ := ENNRealIsDenseTheory.shift hEImpl hHEZMod hSubmoduleIdentity_23
  have hF : IsUniformLocal fun ω (k : Fin n) => E' ω k + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X k)) ω := hF₀
  have logHeightInProof_10 : Indep (fun ω (k : Fin n) => E' ω k + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X k)) ω) Z := hShiftHE
  have singleInProof_50 : IsDeterminedBy (fun ω => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X i)) ω) Z := fun ω ω' e => congrFun (hSubmoduleIdentity_23 ω ω' e) i
  have congr : ∀ w : W.M.F, projFixedByStabilizer (pairVariables (fun ω => E' ω i + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X i)) ω) Z) w =
      projFixedByStabilizer (pairVariables (fun ω => E' ω i) Z) w := fun w => projMonoEq
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3Impl := singleInProof_50 ω ω' e2
      simp only at e3Impl
      exact Prod.ext (show E' ω i + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X i)) ω = E' ω' i + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X i)) ω' by
        rw [e1, e3Impl]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3Impl := singleInProof_50 ω ω' e2
      simp only at e3Impl
      rw [e3Impl] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' hEImpl (Indep.mono hHEZMod (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF logHeightInProof_10, ← proj hEImpl hHEZMod, congr]
    exact (distBound_12 _ _ _).trans above
  set E₀ : MixedSampleSpace → ZMod (p ^ (n - i)) := lowDigits p (n - i) ∘ fun ω => E' ω i with distInProof_12
  have hSubmoduleIdentity_32 : (lowDigits p (n - i) ∘ fun ω => E' ω i + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have hNameInProof_2 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, distInProof_12, hNameInProof_2, submoduleInProof_2, lieLeNorm, Int.cast_natCast]
    rw [polynomialIdentityIdentity_2 (Nat.sub_le _ _), PrimeCharPCondition_3.polynomialIdentityEqV (Nat.sub_le _ _)]
  obtain ⟨hLogEqLogPos_2, xMemDetLog_2⟩ := valuePos_79 hparImpl
  have hSubLeIdentity : IsUniformLocal E₀ := PrimeCharPCondition_3.polynomialIdentity_4 (Nat.sub_le _ _) (comp hEImpl i)
  have hAlgebraicIndependentIdentity_3 : Indep E₀ Z :=
    Indep.mono hHEZMod (fun ω ω' e => by simp only [distInProof_12, Function.comp_apply, e]) (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  refine hEHi (eqvSmul (L.good _).isCenteredEquivariant.eqv l) (submoduleMatrix_7 hMonoIdentity_7 _) hSubLeIdentity hAlgebraicIndependentIdentity_3 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / toNNRealSubmodule_2 η l) • u = (l / toNNRealSubmodule_2 η l) • (toNNRealSubmodule_2 η l • y ⊞₂ u) := fun y => by
    rw [boxIdentity, smul_smul, div_mul_cancel₀ _ hLogEqLogPos_2.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, RadialMetricAction.distIdentity]
  have keyImpl : dist (toNNRealSubmodule_2 η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (toNNRealSubmodule_2 η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← hSubmoduleIdentity_32]
    exact key
  calc ((l / toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) * _ ≤ ((l / toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left keyImpl (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right xMemDetLog_2 d0

end PrimeNeZeroCondition_24

theorem insertNameValuePos (nameInProof_2 : PrimeNeZeroCondition_6) : PrimeNeZeroCondition_24 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum hparImpl hq hq2Impl hI hnI hu hA he hm realInProof_56 i x hx
  have hJImpl : 1 < J := by nlinarith [hnum.existsNeZeroInjective.2.1, hnum.existsNeZeroInjective.2.2]
  exact ⟨PrimeNeZeroCondition_24.insertName c hJImpl hq hq2Impl hI hnI hu he hm realInProof_56 i x hx (PrimeNeZeroCondition_24.valuePos_79 hparImpl).2,
    PrimeNeZeroCondition_24.insertGtMul L c hparImpl hI hu hA nameInProof_2 i x hx⟩

end Arithmetic.E.DenseGeometryEstimates
