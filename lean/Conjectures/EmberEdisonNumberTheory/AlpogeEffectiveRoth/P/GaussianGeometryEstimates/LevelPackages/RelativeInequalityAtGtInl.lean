import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelConditionIff
set_option maxRecDepth 100000

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem levelFieldIdentity (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (m : ℕ) (g : subgroupEquiv)
    (hoff : ExplicitBoundsCondition (submoduleInProof_91 g R.Z) (submoduleInProof_211 (univInProof K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    DependsOnRenamingTheory.SubmoduleZModCondition_30 K.level R.I R.fieldIdentity g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : matrixInProof_2 dep → submoduleInProof_63 :=
      fun β ω => submoduleInProof_211 (univInProof K dep τ u) R.Z (matrixDep_6 K dep τ β) ω
  have hπ : 0 < K.π := h.arithmeticOrder.1
  obtain ⟨B, hB, hallImpl⟩ := (LevelLevelData.levelInProof_3 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (submoduleCondition_16 R.Z (depInProof_35 K dep) 0 R.hElimGt Function.Embedding.inr)
    (fun α => (depBound_10 h (.inr α)).2) (cardBound_13 h hs).2.2).1
  have hDepGt : ExplicitBoundsCondition L (submoduleInProof_91 g R.fieldIdentity) (K.π / 4) :=
    submoduleCondition_13 _ _ _ (submoduleCondition_11 _ _ _ hoff fun β v => v (matrixDep_6 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have realInProof_31 : P ≠ q := fun e => logHeightInProof_8 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, distInProof_12⟩ := hallImpl P hP fun h => logHeightInProof_8 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (DependsOnRenamingTheory.lawLocSubMass submoduleConditionLocMeasure maxConditionCardCondition
      SubalgebraDifferentiableOnCondition.leRflHyPrimes).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInr α) R.disjointSpan distInProof_12
  let U := (isUnitZMod_3 realInProof_31 n).unit ^ m
  let f : FamElimInrDepNilData dep → (DepCarrier_2 K dep → ℤ) → ℤ := fun β => (univEqInl hs u β).choose
  let Y : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → DepCarrier_2 K dep → ℤ :=
    fun c x => R.Z (.inl x) (extendByZero R.I c)
  let w : matrixInProof_2 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity α.1)
  let s : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → matrixInProof_2 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I →
      (matrixInProof_2 dep → ZMod ((P : ℕ) ^ n)) ≃ (matrixInProof_2 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := ResidueGeometry.Indep.mvPolynomialDvdAeval hE.1 hind e
  let E₁ : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (ResidueGeometry.submoduleSize R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (ResidueGeometry.submoduleSize R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity (R.dependsOnInl x) ω
      change s (ResidueGeometry.submoduleSize R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, submoduleInProof_211, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (univEqInl hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (ResidueGeometry.submoduleSize R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, submoduleInProof_211, matrixDep_6, univInProof]
  have hCoeffMemExpBound : ZModCondition_2 ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hMonoIdentity := locZMod _ (submoduleInProof_91 g R.fieldIdentity) E₁ _ (addBoundAddLeAdd _ _ _ E₁ K.π (K.π /
      4) hCoeffMemExpBound hDepGt)
    (fun β => (R.hElimGt.1 (matrixDep_6 K dep τ β)).locInProof g) g⁻¹
  have hback : submoduleInProof_91 g⁻¹ (submoduleInProof_91 g R.fieldIdentity) = R.fieldIdentity := by
    funext β
    change moveVar (g⁻¹ * g) (R.fieldIdentity β) = R.fieldIdentity β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoIdentity
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), explicitBounds_70 _ _ _ _ _ hMonoIdentity (by linarith), ?_⟩
  have hfix : (fun ω α => moveVar g⁻¹⁻¹ (moveVar g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem mulLeLog_17 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) (l : ι) :
    τ l * K.J ≤ (m * depInProof_29 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * depInProof_29 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := oneLePow_4 hs l
  have inlInProof_57 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (depInProof_29 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.powBoundInProof_37 (i := 0) (j := 13) (by norm_num)
  have hJImpl : (K.Q : ℝ) ^ 13 * K.levelInProof_2 = K.J := h.powIdentity_81
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.powIdentity_64 K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.levelInProof_2 :=
    h.powBoundInProof_113 h.valuePos_3.le (by norm_num)
  have hX := h.powLeLog.1
  have hL := h.valuePos_36
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.powStrictBound_3 13).le inlInProof_57]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.levelInProof_2)) hx0 (by positivity)]

private theorem expDep (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) {z : ι → ℤ}
    (hz : ExpCondition_31 K q (fun l => m * depInProof_29 K τ l) z) (β : FamElimInrDepNilData dep) :
    |(z (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ)| * Real.exp (depInProof_35 K dep (.inr (β, true)) + K.realInProof_15) ≤
      Real.exp (depInProof_35 K dep (matrixDep_6 K dep τ (β, false))) := by
  set r := depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)
  have hW : depInProof_35 K dep (matrixDep_6 K dep τ (β, false)) = K.realInProof_22 + r * K.levelInProof_2 :=
    depEqAdd β (oneLePow_4 hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (oneLePow_4 hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have hpowImpl : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.levelInProof_2) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.powLeLog.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show depInProof_35 K dep (.inr (β, true)) = K.realInProof_15 from rfl]
  calc |(z (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ)| * Real.exp (K.realInProof_15 + K.realInProof_15)
      ≤ Real.exp (r * K.levelInProof_2) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.realInProof_15 + K.realInProof_15) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.realInProof_22 + r * K.levelInProof_2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.powLeLog.2.2.2.1]

theorem relativeInequalityAtGtInl (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    (∀ l, τ l * K.J ≤ (m * depInProof_29 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * depInProof_29 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → subgroupEquiv, mv 0 = 1 ∧
        ∀ z, ExpCondition_31 K q (fun l => m * depInProof_29 K τ l) z →
          ExplicitBoundsCondition (submoduleInProof_91 (mv z) R.Z) (submoduleInProof_211 (depInProof_52 K dep τ z) R.Z) K.π ∧
            ExplicitBoundsCondition (submoduleInProof_91 (mv z) R.fieldIdentity) (G.finrankIdentity dep z R.fieldIdentity) K.π := by
  refine ⟨hg.mulLeLog_17 h hs, ?_⟩
  have hsep : InjectiveTopCondition (fun β : FamElimInrDepNilData dep => matrixDep_6 K dep τ (β, false))
      fun β => (.inr (β, true) : DepCarrierDepCarrier K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (injectiveDep hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (injectiveDep hs e)).2⟩
  have hex : ∀ z, ∃ g : subgroupEquiv, ExpCondition_31 K q (fun l => m * depInProof_29 K τ l) z →
      ExplicitBoundsCondition (submoduleInProof_91 g R.Z) (submoduleInProof_211 (depInProof_52 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : ExpCondition_31 K q (fun l => m * depInProof_29 K τ l) z
    · obtain ⟨g, hg'⟩ := h.existsSubgroupEquivTopBot (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) hsep hs.hCardBound_10
        R.hElimGt (hg.expDep h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.arithmeticOrder.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : ExplicitBoundsCondition (submoduleInProof_91 (if z = 0 then 1 else (hex z).choose) R.Z)
      (submoduleInProof_211 (depInProof_52 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : submoduleInProof_211 (depInProof_52 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [submoduleInProof_211, depInProof_52, topBot_5]
      rw [e, show submoduleInProof_91 1 R.Z = R.Z from rfl]
      simp [ExplicitBoundsCondition, ResidueGeometry.eventProbability, h.arithmeticOrder.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.finrankIdentity dep z R.fieldIdentity =
      fun α ω => submoduleInProof_211 (depInProof_52 K dep τ z) R.Z (matrixDep_6 K dep τ α) ω := by
    funext α ω
    have e := congrFun (depEqFinrankIdentity hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.finrankIdentity, DepSubmoduleDisjointSpanDepData.fieldIdentity, submoduleInProof_211] using e.symm
  rw [e]
  exact submoduleCondition_11 _ _ _ key fun α v => v (matrixDep_6 K dep τ α)

end ValuationCondition_4

end ExplicitBounds.PrimeLevels
