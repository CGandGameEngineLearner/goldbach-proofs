module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatTsubAddMin

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0

section Seq
variable {Γ : Type} [Fintype Γ]
def SubmoduleSubmoduleIndepCondition (E : ℕ → MixedSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsUniformLocal fun ω α => E (i α) ω
variable {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E)
include hE
theorem SubmoduleSubmoduleIndepCondition.evalEqZero {a b : ℕ} (h : a ≠ b) : IsUniformLocal (pairVariables (E a) (E b)) :=
  submoduleIndep (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem SubmoduleSubmoduleIndepCondition.addGt_11 : ∃ g, SubmoduleKeepLocDisjointUnionRight (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    algebraicNumbersEqConj (hE.evalEqZero (a := 0) (b := 1) (by simp)) (hE.evalEqZero (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indepGt_2 (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section ModelValuationSubringCondition
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem SubmoduleSubmoduleIndepCondition.tendstoGtAtTop_56 {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E) {z : (MixedSampleSpace → Γ) → (MixedSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : mixedRenamingGroup) L L', IsUniformLocal (ResidueGeometry.pairVariables L L') → g • z L L' = z (moveVar g L) (moveVar g L')) :
    Tendsto (grpOver fun i => z (E 0) (E (i + 1))) atTop (𝓝 (projFixedByStabilizer (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.addGt_11
  have h01Impl := hE.evalEqZero (a := 0) (b := 1) (by simp)
  have fix : IsFixedByStabilizer (ResidueGeometry.pairVariables (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ h01Impl, show moveVar g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show moveVar g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (distLeTendsto hg fix).2
  simp only [hz _ _ _ h01Impl, hg.keep] at this
  exact this.congr fun N => unfoldFderivEqEq fun i _ => congrArg _ (hg.move i)
def submoduleEqv (c : ℝ≥0) (y : (MixedSampleSpace → Γ) → W.M.F) (L L' : MixedSampleSpace → Γ) : W.M.F := y L' ⊞₂ c • entropyFiltration W fun ω => L ω + L' ω
theorem submoduleEqvIdentity {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : mixedRenamingGroup) (L L' : MixedSampleSpace → Γ) (h : IsUniformLocal (pairVariables L L')) :
    g • submoduleEqv c y L L' = submoduleEqv c y (moveVar g L) (moveVar g L') := by
  rw [submoduleEqv, isometrySmulLipschitzWithEq, smul_comm, hy g _ (submoduleHASubmodule h), locIdentity g (submoduleHASubmodule (addGt_2 h)).1]
  rfl
theorem SubmoduleSubmoduleIndepCondition.tendstoGtSubmoduleEqv {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E) {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (grpOver fun i => submoduleEqv c y (E 0) (E (i + 1))) atTop (𝓝 (shiftProj W c y (E 0))) := by
  rw [addIdentity_17 hy c (hE.evalEqZero (a := 0) (b := 1) (by simp))]
  exact hE.tendstoGtAtTop_56 (submoduleEqvIdentity hy c)
end ModelValuationSubringCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}
theorem zModEqZero_3 : digitAt p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [digitAt]
theorem zModEqOne_6 : digitAt p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [digitAt, ZMod.val_one]
def zMod_137 (D : PrimeDigitModel W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  zMod_59 D β (zMod_71 p n ∘ L') ⊞₂ zMod_59 D (fun _ _ => c) fun ω => zMod_71 p n (L ω) + zMod_71 p n (L' ω)

variable [W.IsDense] (D : PrimeDigitModel W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i))
omit [W.IsDense] in
theorem zModGt {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal (pairVariables (zMod_71 p n ∘ L) (zMod_71 p n ∘ L')) := submoduleIndep h ((zMod_71 p n).prodCongr (zMod_71 p n))
omit [W.IsDense] in
theorem zModIdentity_105 (β : ℕ → ℝ → ℝ≥0) (L : MixedSampleSpace → ZMod (p ^ n)) : zMod_59 D β (zMod_71 p n ∘ L) = digitFiltration D n β L := by
  rw [zMod_59, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem zModEqSpan_3 (β : ℕ → ℝ → ℝ≥0) (L L' : MixedSampleSpace → ZMod (p ^ n)) : zMod_137 D c β L L' =
    boxSum (Finset.range n) (fun i => D.weightedFiltration (β i) (digitAt p i ∘ L')) ⊞₂
      boxSum (Finset.range n) fun i => D.weightedFiltration (fun _ => c) fun ω => digitAt p i (L ω) + digitAt p i (L' ω) := by
  rw [zMod_137, zModIdentity_105]
  exact congrArg _ (zModEqSpan D fun _ => rfl)
include hβ
theorem zModIdentity_96 (g : mixedRenamingGroup) (L L' : MixedSampleSpace → ZMod (p ^ n)) (h : IsUniformLocal (pairVariables L L')) :
    g • zMod_137 D c β L L' = zMod_137 D c β (moveVar g L) (moveVar g L') := by
  rw [zMod_137, isometrySmulLipschitzWithEq]
  exact congrArg₂ _ ((zMod_66 D hβ).eqv g _ (submoduleHASubmodule (zModGt h)))
    ((zMod_66 D fun _ => IsBoundedWeight.const c).eqv g _ (submoduleHASubmodule (addGt_2 (zModGt h))))
theorem zModIdentity_100 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, β i μ ≤ ϱ) {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    projFixedByStabilizer L (zMod_137 D c β L L') = digitFiltration D n ((fun _ _ => c) ⊓ β) L := by
  rw [← zModIdentity_105, ← zModIdentity_44 D hβ (fun _ => IsBoundedWeight.const c) h0 hLamBound_3 (zModGt h)]
  exact projMonoEq (fun _ _ e => (zMod_71 p n).injective e) (fun _ _ e => congrArg (zMod_71 p n) e) _

theorem spanUnivSubmoduleEqv (hp : 3 ≤ p) {x : PrimePowerFiltrationRule W (n + 1)} (hx : Eqv x)
    (isOpenMemTarget : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (n + 1) L) (x L) (digitFiltration D (n + 1) β L)) {L L' : MixedSampleSpace → ZMod (p ^ (n + 1))}
    (h : IsUniformLocal (pairVariables L L')) : IsAsymptotic (spanUniv_4 W (n + 1) ![L, L']) (submoduleEqv c x L L') (zMod_137 D c β L L') := by
  have hE : IsUniformLocal fun ω α => ![L, L'] α ω := by
    convert submoduleIndep h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := submoduleHASubmodule (addGt_2 h)
  have e₀ : natDegreeNeEval (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [natDegreeNeEval]
  have e₁ : natDegreeNeEval (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [natDegreeNeEval]
  have := chartImpl (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => IsBoundedWeight.const c⟩) ![x L', c • entropyFiltration W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.aevalEqU (submoduleHASubmodule h), e₁.symm ▸ (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ isOpenMemTarget L' (submoduleHASubmodule h), e₁.symm ▸ leAntisymmTransEq_2 (t := 0) ?_⟩) hp
  · rw [spanIdentity_6, spanIdentity_6] at this
    have d₀ : ∀ i, submoduleZMod_14 i (!![0, 1; 1, 1] 0) ![L, L'] = digitAt p i ∘ L' := fun i => by
      funext ω
      simp [submoduleZMod_14, natDegreeNeEval, zModEqZero_3, zModEqOne_6]
    have d₁ : ∀ i, submoduleZMod_14 i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => digitAt p i (L ω) + digitAt p i (L' ω) := fun i => by
      funext ω
      simp [submoduleZMod_14, natDegreeNeEval, zModEqOne_6]
    simp only [d₀, d₁] at this
    rw [zModEqSpan_3]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • entropyFiltration W _) ⊞₂ _ = digitFiltration D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (spanRangeIdentity (γ := fun _ => 1) (fun _ => IsBoundedWeight.const 1) hβ c hS).2.1, spanRangeIdentity_2 hS]

omit [W.IsDense] in
theorem zMod_122 {Ξ hyInProof_2 : W.M.F} (topInProof : L2Filtration.IsOpposite Ξ hyInProof_2) {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L'))
    (comapBound : ∀ i < n, ∀ y, IsFixedByStabilizer (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) y → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) :
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (zMod_137 D c β L L') := by
  have cone := (coneSmul W.mass topInProof).cone
  have valuationIdentity_2 : ∀ i < n, IsUniformLocal (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) := fun i hi => indepIff.2
    ⟨(submoduleSubmoduleHA h).comp (zModZMod hi), (submoduleHASubmodule h).comp (zModZMod hi),
      (indepInProof_6 h).mono (fun _ _ e => congrArg (digitAt p i) e) fun _ _ e => congrArg (digitAt p i) e⟩
  rw [zModEqSpan_3]
  refine cone.box _ (cone.spanInProof fun i hi => ?_) _ (cone.spanInProof fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact comapBound i hi _ (((D.eqv _ (hβ i)).aevalEqU (submoduleHASubmodule (valuationIdentity_2 i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact comapBound i hi _ (((D.eqv _ (IsBoundedWeight.const c)).aevalEqU (submoduleHASubmodule (addGt_2 (valuationIdentity_2 i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem spanUnivEqMatrix_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : IsFixedByStabilizer (E a) x) (hy : IsFixedByStabilizer (E a) y) :
    asymptoticDist (spanUniv_4 W n E) x y = asymptoticDist (truncEntropySum W n (E a)) x y := by
  obtain ⟨valuationIdentity_2, ind⟩ := iffCardSubmoduleIndep.1 hE
  have basic : ∀ α, IsPolarToInvariants (truncEntropySum W n (E α)) ∧ IsFixedByStabilizer (E α) (truncEntropySum W n (E α)) := fun α => by
    obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit (valuationIdentity_2 α).1
    obtain ⟨B, hB, -⟩ := (valuationIdentity_2 α).rangeIdentity hZImpl.symm
    exact (matrixSpanRange (D := D) (valuationIdentity_2 α) hB).2.1
  obtain ⟨𝒦, flat, mem, topInProof_2⟩ := matrixConditionMembership ind basic
  rw [spanUniv_4, ← Finset.insert_erase (Finset.mem_univ a), spanIdentity_4 flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine iInfCongrConeEq (indepGt_2 hE a).symm (topInProof_2 _ ((smulBox flat).spanInProof fun α _ => mem α))
    ((submoduleMatrixIsClosed _).1.spanInProof fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem logHeightLeFinrank_3 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, β i μ ≤ ϱ) {x : PrimePowerFiltrationRule W (n + 1)} (hx : Eqv x)
    (isOpenMemTarget : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (n + 1) L) (x L) (digitFiltration D (n + 1) β L))
    {E : ℕ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : SubmoduleSubmoduleIndepCondition E) :
    radius (shiftProj W c x (E 0)) ^ 2 +
      asymptoticDist (truncEntropySum W (n + 1) (E 0)) (shiftProj W c x (E 0)) (digitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        radius (digitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have h01Impl := hE.evalEqZero (a := 0) (b := 1) (by simp)
  have lim := hE.tendstoGtAtTop_56 (zModIdentity_96 D c hβ)
  rw [zModIdentity_100 D c hβ h0 hLamBound_3 h01Impl] at lim
  refine powBoundInProof_89 (hE.tendstoGtSubmoduleEqv hx c) lim fun N => ?_
  have hN : IsUniformLocal fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.rangeIdentity hZImpl.symm
  obtain ⟨hyInProof_2, topInProof, -, -, -, comapBound⟩ := existsSpanUnivMatrixCondition_2 (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, hyInProof_2, topInProof, fun i hi => ⟨?_, ?_⟩, (spanUnivEqMatrix_2 D hN 0 ((eqvInProof_6 hx c).aevalEqU (submoduleSubmoduleHA h01Impl))
    ((spanRange_5 fun i => (IsBoundedWeight.const c).min (hβ i).1).eqv.aevalEqU (submoduleSubmoduleHA h01Impl))).ge⟩
  · exact zMod_122 D c hβ topInProof (hE.evalEqZero (by simp)) fun m hm y hy => comapBound m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.evalEqZero (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (MixedSampleSpace → ZMod (p ^ (n + 1))) → (MixedSampleSpace → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : mixedRenamingGroup) L L', IsUniformLocal (pairVariables L L') → g • z L L' = z (moveVar g L) (moveVar g L')) →
        IsFixedByStabilizer (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show moveVar g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show moveVar g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (spanUnivIff (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (submoduleEqvIdentity hx c)) (fix _ (zModIdentity_96 D c hβ))).2 ?_
    convert spanUnivSubmoduleEqv D c hβ hp hx isOpenMemTarget h using 2
    funext b
    fin_cases b <;> rfl

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
