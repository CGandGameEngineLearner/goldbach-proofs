module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MonotoneMapRelIff

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem genIdentity_14 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.hom φ hφ (submonoidEnd_2.gen Λ f 𝔟 h) = submonoidEnd_2.gen Λ f (𝔟.hom φ) ((𝔟.iffAlgebraMapISupCongr φ hφ).2.1.2 h) :=
  submonoidEnd_2.ext fun _ => (𝔟.appIdentity_5 φ hφ _).symm

section monotoneInProof_97
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem existsOnePointRingHom (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.down f = OnePoint.map ψ := by rw [Frobenius.down, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem submonoidEndIdentity_10 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s) (𝔟 : SaturatedFamily M)
    (h : 𝔟.HasFiniteDegree) : submonoidEnd_2.algebraMapInProof_7 γ (submonoidEnd_2.gen Λ f 𝔟 h) = submonoidEnd_2.gen Λ f (𝔟.algebraMapInProof_7 γ') ((𝔟.algebraMapIdentity_32 γ').2.1.2 h) := submonoidEnd_2.ext fun s => by
  change 𝔟.fiber (homogeneousCoords (Λ.down f (γ • s))) = (𝔟.algebraMapInProof_7 γ').fiber (homogeneousCoords (Λ.down f s))
  obtain ⟨u, hu, e⟩ := depIdentityEq γ' (Λ.down f s)
  rw [𝔟.algebraMapEqAdd, e, 𝔟.matrixMatrixIdentityEq _ hu, hγ]
end monotoneInProof_97

omit [Infinite K] in
theorem algebraMapNeZero_3 (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c c' : TopIntSmulSubData M} {F F' : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem comapBound (x : submonoidEnd_2 Λ M) : L2Filtration.PairingsCancelAt c.z c.z' (F x) := by
  refine c.topInProof.supClosedInclusion.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, isOpenMemTarget⟩ := xMembership_9 j x ε hε
  refine ⟨_, ?_, (hF.rankBound _ _).trans_lt isOpenMemTarget⟩
  have comapBoundZeroLeOneLe := 𝔟.submonoidEndComapBound (matrixNeZero_3 (Λ.down (j + i) s)) (c.smul (Λ.q ^ i))
  rw [L2Filtration.PairingsCancelAt, smulIdentity_3, smulIdentity_2, matrixIdentity_2, matrixIdentity_2, ← mul_add, mul_eq_zero] at comapBoundZeroLeOneLe
  rw [hF.gen]
  exact comapBoundZeroLeOneLe.resolve_left (by exact_mod_cast algebraMapNeZero_3 i)

theorem aevalIff (hz : c.z = 0) (x : submonoidEnd_2 Λ M) : F x = x.1 s := by
  refine xMembershipSubBoundEq j F.mono (submonoidEnd_2.ev s).mono hF.val (submonoidEnd_2.aevalEqEval_2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, subInProof_82, 𝔟.submonoidEndAevalIffEq (matrixNeZero_3 _) _ (by rw [smulIdentity_3, hz, RadialMetricAction.valueEqZero_10])]
  change _ = 𝔟.fiber (homogeneousCoords (Λ.down (j + i) s))
  rcases onePointAddNegEqZeroEq (Λ.down (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.matrixMatrixIdentityEq _ (neg_ne_zero.2 one_ne_zero)]

theorem succImpl : OnePointSubmonoidEndSubGenData (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact hzEq _ (by rw [smulIdentity_9, pow_add, pow_one, mul_comm]) (by rw [smulIdentity_5, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m)) : OnePointSubmonoidEndSubGenData j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.submonoidEndIsomorphicEq (matrixNeZero_3 _) _ (matrixNeZero_3 _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smulIdentity_3, smulIdentity_3, hz, natAbsIdentity_9 (algebraMapNeZero_3 i), Int.cast_mul, Int.cast_natCast]
  · rw [smulIdentity_2, smulIdentity_2, hz', natAbsIdentity_9 (algebraMapNeZero_3 i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem isomorphicImpl (hF' : OnePointSubmonoidEndSubGenData j s c F') (x : submonoidEnd_2 Λ M) : F x = F' x :=
  xMembershipSubBoundEq j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem algebraMapInProof_7 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : OnePointSubmonoidEndSubGenData j t c F') (e : s = γ • t) (x : submonoidEnd_2 Λ M) :
    F' (submonoidEnd_2.algebraMapInProof_7 γ x) = F x := by
  refine xMembershipSubBoundEq j (F := fun x => F' (submonoidEnd_2.algebraMapInProof_7 γ x)) (F'.mono.comp (submonoidEnd_2.algebraMapInProof_7 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (submonoidEnd_2.algebraMapIdentity_53 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := existsOnePointRingHom (Λ := Λ) γ (j + i)
  rw [submonoidEndIdentity_10 γ hγ, hF'.gen, hF.gen, e, subInProof_82, subInProof_82, algebraMapIdentity_29, hγ]

theorem hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {d : TopIntSmulSubData N} {G : submonoidEnd_2 Λ N →o N.Sub Unit}
    (hG : OnePointSubmonoidEndSubGenData j s d G) (hz : d.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : d.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') (x : submonoidEnd_2 Λ M) :
    G (submonoidEnd_2.hom φ hφ x) = φ.app Unit (F x) := by
  refine xMembershipSubBoundEq j (L := N.Sub Unit) (F := fun x => G (submonoidEnd_2.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (submonoidEnd_2.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (submonoidEnd_2.submonoidEndAppEq φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [genIdentity_14, hG.gen, hF.gen]
  refine 𝔟.appHz (matrixNeZero_3 _) _ φ hφ _ ?_ ?_
  · rw [smulIdentity_3, smulIdentity_3, hz, FiniteMassSubmoduleSystem.mapFiltration, FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.lipschitzWithMkOneEq]
  · rw [smulIdentity_2, smulIdentity_2, hz', FiniteMassSubmoduleSystem.mapFiltration, FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.lipschitzWithMkOneEq]

theorem mulBoundInProof_54 (hF' : OnePointSubmonoidEndSubGenData j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, LowOrbitRangeActionData A B (c.z.step a) ∧ LowOrbitRangeActionData A B (c.z'.step a) ∧ LowOrbitRangeActionData A B (c'.z.step a) ∧
      LowOrbitRangeActionData A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : submonoidEnd_2 Λ M) :
    RealValuedLattice.rankDistance (F x) (F' x) ≤ 4 * FiniteMassSubmoduleSystem.rank B := by
  refine RealValuedLattice.cBound_5 (xMembership_9 j) (f := fun x => RealValuedLattice.rankDistance (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y isOpenMemTarget => ?_⟩) ?_ x
  · linarith [RealValuedLattice.relBound_4 (F x) (F y) (F' x), RealValuedLattice.relBound_4 (F y) (F' y) (F' x), hF.rankBound x y,
      hF'.rankBound y x, RealValuedLattice.supCommInfCommEq y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (algebraMapNeZero_3 i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.stepLeMul (matrixNeZero_3 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smulIdentity_3, smulIdentity_2, L2Filtration.stepBoundInProof hq]
    exacts [hs _, he _]

end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
