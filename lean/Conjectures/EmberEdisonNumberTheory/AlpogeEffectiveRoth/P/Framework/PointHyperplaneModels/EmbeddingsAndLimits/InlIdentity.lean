module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem mulIdentity_194 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    rank (S ⊓ T) = rank S * rank T := by
  have inj : ∀ x, arithmeticAction M.W (selImpl K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((arithmeticActionIdentity_7 _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← submoduleSystemIdentity_12 _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.selIff.trans (Iff.trans ⟨?_, fun hx => ?_⟩ iffAndCongrSwap.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem ceilNonposCastOne (U : M.Sub Unit) : IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num), L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]

theorem arithmeticActionIdentity_112 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction M.W (monomialRow (homogeneousCoords v) 2) (arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [arithmeticActionIdentity_4, matrixIdentity_38]
  cases v <;> simp [arithmeticActionEqSum, monomialRow, toZeroMatrix, homogeneousCoords]

theorem xLeStep {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (monomialRow (homogeneousCoords v) 2) ≤ U) :
    X ≤ (piSubspace fun j : Fin 2 => (L2Filtration.ofLatticeElement U).step ((1 : ℕ) - j)).map (symPowMatrix (toZeroMatrix v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := arithmeticActionIdentity_112 (M := M) v
  have unit := (matrixNeZero_2 (g := toZeroMatrix v) (by simp [matrixEqOne_2]) 2).isUnit
  have e : arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2) (arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2)⁻¹ x) = x := by
    rw [arithmeticActionIdentity_4, Matrix.mul_nonsing_inv _ unit, arithmeticActionEqEval]
  refine ⟨_, (iffEquivIdentity _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [L2Filtration.stepEqS_2, Pi.smul_def, hc] using this
  · simp [L2Filtration.stepEqTop]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem stepBoundInProof_25 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (monomialRow (homogeneousCoords v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (monomialRow (homogeneousCoords s) 2) ≤ (frobeniusLimit p N (fun v => L2Filtration.ofLatticeElement (Λ v)) s).step (N.card - 1) := by
  set D := dataOfPoints N (fun v => L2Filtration.ofLatticeElement (Λ v)) 1
  have idx : D.sectionCoeffCountAt (N.card - 1) = 2 := by
    have : D.sumR = N.card := by simp [D, Data.sumR, dataOfPoints]
    rw [Data.sectionCoeffCountAt, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [rangeConditionDataEq p N _ s fun v _ => ceilNonposCastOne (Λ v), onePointData, Data.stepIdentity_4, idx, D.isSaturatedIdentity 2 (valueNeZero_4 s)]
  refine Sub.monoIdentity _ (le_trans (le_iInf fun v => ?_) (D.leRflMonotoneLe le_rfl))
  simpa only [D, dataOfPoints, (ceilNonposCastOne _).zIdentity] using xLeStep (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def subInProof_138 (M : FiniteMassSubmoduleSystem.{0} K) : (finsuppEqAdd M).Sub (Fin 2) :=
  (flat (M := M.toSubmoduleSystem)).symm (Sub.columnImage (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def aevalNeIdeal (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) : (finsuppEqAdd M).Sub Unit := (subInProof_138 M).map (monomialRow (homogeneousCoords s) 2)

def inlIdentity (s : OnePoint K) : Fin 2 → K := ![(homogeneousCoords s).2, (homogeneousCoords s).1]

theorem inlIdentityIff_2 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (aevalNeIdeal M s).1 ↔ ∃ w : M.W, x = fun _ k => inlIdentity s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      arithmeticAction (Fin 2 → M.W) (monomialRow (homogeneousCoords s) 2) y = fun _ k => inlIdentity s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [arithmeticActionEqSum, monomialRow, inlIdentity]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.scalarColumnImageIff.1 (flatIff.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, flatIff.2 (Sub.scalarColumnImageIff.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem inlIdentityNeZero {s s' : OnePoint K} (h : s ≠ s') : inlIdentity s 0 * inlIdentity s' 1 - inlIdentity s 1 * inlIdentity s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [inlIdentity, homogeneousCoords, sub_eq_zero, eq_comm]

theorem botIdentity_20 {s s' : OnePoint K} (h : s ≠ s') : aevalNeIdeal M s ⊓ aevalNeIdeal M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := inlIdentityIff_2.1 hx.1
  obtain ⟨w', e⟩ := inlIdentityIff_2.1 hx.2
  have : (inlIdentity s 0 * inlIdentity s' 1 - inlIdentity s 1 * inlIdentity s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (inlIdentity s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (inlIdentityNeZero h)).1 this
  exact Sub.subIff_3.2 (funext fun _ => funext fun _ => smul_zero _)

theorem flatSubEq (hM : M.mass = 1) (s : OnePoint K) : rank (aevalNeIdeal M s) = 1 / 2 := by
  have e : flat (M := M.toSubmoduleSystem) (κ := Fin 2) (aevalNeIdeal M s) = Sub.columnImage (fun q => inlIdentity s q.2) ⊤ := Sub.ext fun x => by
    refine flatIffElim.trans (inlIdentityIff_2.trans (Iff.trans ?_ Sub.scalarColumnImageIff.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (flatInProof_5 (aevalNeIdeal M s)).trans ?_
  rw [e, Sub.columnImage, submoduleSystemIdentity_12, ← FiniteMassSubmoduleSystem.mass, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, inlIdentity s k ≠ 0 := by cases s <;> simp [inlIdentity, homogeneousCoords]
  exact funext fun _ => by simpa [arithmeticActionEqSum, hk] using congrFun hx ((), k)

theorem oneIdentity_43 (hM : M.mass = 1) : (finsuppEqAdd M).mass = 1 := by
  rw [FiniteMassSubmoduleSystem.mass, ← (zMod_33 M).appEqTop, zModApp, ← FiniteMassSubmoduleSystem.mass, hM]

theorem compLeftInProof (f : Module.End K M.W) (s : OnePoint K) : (aevalNeIdeal M s).DerivationIntermediateFieldCondition (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := inlIdentityIff_2.1 hx
  exact inlIdentityIff_2.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
