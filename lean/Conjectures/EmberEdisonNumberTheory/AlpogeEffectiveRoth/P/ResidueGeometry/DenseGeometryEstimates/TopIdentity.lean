import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_43

theorem distBound_28 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (s : Finset σ) (x y : σ → X) :
    dist (boxSum s x) (boxSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [boxSum, boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem evalAddMonoidHomZModGt {k N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin k → ZMod N} (hE : IsUniformLocal E) (a : Fin k) :
    IsUniformLocal fun ω => E ω a :=
  hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem zModAddMonoidHom {n N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin (n + 1) → ZMod N} (hE : IsUniformLocal E) (i : Fin n) (v : ℤ) :
    IsUniformLocal (submoduleZMod_26 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (cardEqFintypeCardCardSubtype φ surj)

theorem succStepLt {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hJImpl : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hq2Impl : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hJImpl (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast hq2Impl (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem nameDistinct {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {J : ℝ} (hJImpl : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2Impl : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := hq2Impl a
  have := hq2Impl b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := succStepLt hJImpl hq hq2Impl h' hb
    omega
  · have := succStepLt hJImpl hq hq2Impl h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem univIdentity_25 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l) (h : ResidueGeometry.IsAdmissibleWindow p η l)
    {F : MixedSampleSpace → Fin n → ZMod (p ^ n)} (hF : IsUniformLocal F) (g : mixedRenamingGroup) : g • univInProof L n F = univInProof L n (moveVar g F) := by
  rw [univInProof, univInProof, spanIdentity_2]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).matrixGtIndicatorBase h (Nat.sub_le n a)).1.eqv g _ (evalAddMonoidHomZModGt hF a)]
  rfl

theorem distBound_162 {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l)
    (h : ResidueGeometry.IsAdmissibleWindow p η l) (hN : NumberFieldLogHeightCondition p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : MixedSampleSpace → ZMod (p ^ n)}
    (hA : IsUniformLocal A) (hC : IsUniformLocal C) (hτ : eventProbability (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (toNNRealSubmodule_2 η l • (L.G j).up n A) (toNNRealSubmodule_2 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).matrixGtIndicatorBase h hj
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJImpl
  have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have inlInProof_57 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hi0Impl hi 3
    norm_num at this ⊢
    linarith
  have m := distLeBinEntropy_2 (eqvSmul r.1.eqv (toNNRealSubmodule_2 η l)) (valuationIffComap.1 (r.2.2.1.smul (toNNRealSubmodule_2 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.existsNeZeroInjective.1.trans hN.existsNeZeroInjective.2.2
  have hlo : (toNNRealSubmodule_2 η l : ℝ) ≤ l := by
    rw [toNNRealSubmodule_2, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.binEntropyBound
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have analyticAtInProof : (0 : ℝ) ≤ toNNRealSubmodule_2 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end PrimeNeZeroCondition_43

theorem topIdentity_10 : PrimeNeZeroCondition_43 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hq2Impl hI hu hA hvImpl hE dependsOnInProof_18
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have hSumNeZero := (c.topIdentity i).1
  have hLLeY := (c.topIdentity i).2
  set g := (c.box i).g v with hg
  have hAevalIdentity_4 : Renaming g.1 I := by
    refine ((c.box i).supportEqAlgebraMap v).mono ?_
    rw [hSumNeZero, hLLeY]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → moveVar g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).mvPolynomialInl_2 v
      rw [hLLeY] at this
      rcases a with ⟨a, ha2Impl⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.zIdentity_2 ((c.box i).supportEqAlgebraMap v) ?_ (dependsOnCoord _ _)
      rw [hSumNeZero, hLLeY, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl ha' a.2.le hi1⟩
  have hSubmoduleSubfieldIdentity_2 : moveVar g (c.X i) = mvPolynomialPolynomial_2 (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω := by
    have := (c.box i).mvPolynomialInl v
    rw [hSumNeZero, hLLeY] at this
    exact this
  have hUnitGt : ∀ a : ℕ, a ≤ n → IsDeterminedBy (c.X a) (submoduleSize I) := fun a ha =>
    ILeSqrtOfSqLeTheory.submoduleSize_2 ((dependsOnCoord _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      IsDeterminedBy (fun ω a => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X (f a))) ω) (submoduleSize I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((lieLeNorm (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((lieLeNorm (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [lieLeNorm, lieLeNorm, hUnitGt _ (hf a) ω ω' e]
  have hB : IsUniformLocal (submoduleZMod_26 E i v) := PrimeNeZeroCondition_43.zModAddMonoidHom hE i v
  have hBI : Indep (submoduleZMod_26 E i v) (submoduleSize I) :=
    ENNRealIsDenseTheory.indepInProof_3 dependsOnInProof_18 fun ω ω' e => by unfold submoduleZMod_26; rw [e]
  have adicAbvInProof : IsDeterminedBy (submoduleSize I) (moveVar g⁻¹ (submoduleSize I)) := by
    have d : IsDeterminedBy (moveVar g (submoduleSize I)) (submoduleSize I) :=
      ILeSqrtOfSqLeTheory.submoduleSize_2 (ExportDependsOnTheory.dependsOnInProof_5 hAevalIdentity_4 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [zIdentity_8] using DependsOnIndATheory.locInProof_14 d g⁻¹
  have hF : IsUniformLocal (moveVar g⁻¹ (submoduleZMod_26 E i v)) := hB.locInProof g⁻¹
  have hFI : Indep (moveVar g⁻¹ (submoduleZMod_26 E i v)) (submoduleSize I) := ENNRealIsDenseTheory.indepInProof_2 (hBI.locInProof g⁻¹) adicAbvInProof
  set F' : MixedSampleSpace → Fin n → ZMod (p ^ n) := fun ω a => moveVar g⁻¹ (submoduleZMod_26 E i v) ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω with submoduleZMod_137
  have hF' : IsUniformLocal F' := (ENNRealIsDenseTheory.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, PrimeNeZeroCondition_43.univIdentity_25 L hP hF' g, PrimeNeZeroCondition_43.univIdentity_25 L hP hF g,
    zIdentity_7] at key
  have hC : ∀ ω a, moveVar g F' ω a = submoduleZMod_26 E i v ω a + submoduleInProof_2 _ (lieLeNorm (moveVar g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (zIdentity_7 g (submoduleZMod_26 E i v)) ω) a]
    rfl
  have hAU : IsUniformLocal (submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v) :=
    PrimeNeZeroCondition_43.zModAddMonoidHom (ENNRealIsDenseTheory.shift hE dependsOnInProof_18 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v ω a) =
      fun ω => moveVar g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [submoduleZMod_26, ha]
  have hNeInProof : c.name i ≠ c.name (i + 1) := PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω :=
    ENNRealIsDenseTheory.indepInProof_2 (AbsSubLeExpectEqSumDivCardTheory.indepCoord hNeInProof) fun ω ω' e => by simp only [lieLeNorm, e]
  have hInrGt_2 := submoduleZModLePow (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [lieLeNorm]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have logHeightLeFinrank : ∀ ω, submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v ω i ≠ moveVar g F' ω i →
      lieLeNorm (mvPolynomialPolynomial_2 (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω) ω ≠ lieLeNorm (c.X i) ω + (v : ℤ) * lieLeNorm (c.X (i + 1)) ω := by
    intro ω hNeInProof heq
    apply hNeInProof
    rw [hC, hSubmoduleSubfieldIdentity_2]
    have e1 : lieLeNorm (c.X (i.castSucc : ℕ)) ω = lieLeNorm (c.X i) ω := rfl
    have e2 : lieLeNorm (c.X (i.succ : ℕ)) ω = lieLeNorm (c.X (i + 1)) ω := rfl
    simp only [submoduleZMod_26, submoduleInProof_2, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have hDegreeOfNeZero : (0 : ℝ) < q i := by
      have := hq2Impl i
      exact_mod_cast (by omega : 0 < q i)
    have hq1Impl := hq i i.2
    have hJ0Impl : 0 < J := by linarith
    have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Impl.le
    have hOneBound_48 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one hi0Impl hOneBound_48 (by norm_num : 3 ≤ 5)
      have := pow_nonneg hi0Impl 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ hDegreeOfNeZero]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe logHeightLeFinrank).trans (hInrGt_2.trans bound)
  refine (dist_triangle _ (univInProof L n (moveVar g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((distBound_17 _ _ _).trans ((PrimeNeZeroCondition_43.distBound_28 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact PrimeNeZeroCondition_43.distBound_162 L hP hN (Nat.sub_le _ _) (PrimeNeZeroCondition_43.evalAddMonoidHomZModGt hAU i)
    (PrimeNeZeroCondition_43.evalAddMonoidHomZModGt (hF'.locInProof g) i) hτ

end Arithmetic.E.DenseGeometryEstimates
