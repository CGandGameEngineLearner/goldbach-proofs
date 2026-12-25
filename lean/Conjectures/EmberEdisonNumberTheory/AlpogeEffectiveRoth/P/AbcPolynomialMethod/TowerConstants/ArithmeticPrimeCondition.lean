import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.ArithmeticLeTotalDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SubmoduleEqAevalDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExistsDepFinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ZModMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.IdealBoundLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.EvalGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.AevalDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBounds
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 atomSupEq)

def ArithmeticPrimeCondition_3 (T : FinDecDepRulesData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) (𝒲 : List (submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic.intLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic.E.AdmLogSmallRulesData T Q J q y e →
    ∃ L : AtomRulesTheory.RelativeInequalityAtArithmeticData T s m (fun v l => Arithmetic.intLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
          (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) ∧
          ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.DepForAllDataCondition_2 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q' : ℕ} {𝒲 : List (submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T))}

theorem filterVarArithmetic_2 (K : ExplicitBounds.PrimeLevels.LevelLevelData d T.n) (hK : K.BaseAlgebraMapCondition) (hT : AtomRulesTheory.OrderReductionHypotheses T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hsum : (𝒲.map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3) :
    ArithmeticPrimeCondition_3 T s m Q' K.J 𝒲 := by
  have hN : K.AddBoundPowBoundLevelLamLevelData := hK.levelInProof_4
  obtain ⟨hsh, hlen, -⟩ := ExplicitBounds.PrimeLevels.depEqMul (K := K) (explicitBounds_69 hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.subsetAdjoinInlMem
    norm_num [h0] at this
  have hMLeIntermediateField : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM hlpImpl
  have hMatrixDistinct : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (ExplicitBounds.expBound_17 hlpImpl).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le))
  obtain ⟨a, haM, rulesInProof_11⟩ := hK.existsDepFinrankBound hsh (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM hMatrixDistinct
  refine ⟨a.q, a.q.2, haM, (hN.logPos a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ExplicitBounds.PrimeLevels.aevalDistinctEqSmall T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.idealBoundLevel hK hsh
  obtain ⟨L, hL⟩ := V.submoduleEqAevalDistinct T s m Q' y e hK (explicitBounds_69 hT) hQ hQ' hy fun r hr =>
    rulesInProof_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨carrierValue L, ?_⟩
  let g : AtomRulesTheory.RelativeInequalityAt T → G.DepTightData T.dep (T.ι → ℤ) :=
    G.DepTightData.map fun v : AtomRulesTheory.Pt T => ExplicitBounds.PrimeLevels.aevalDistinct_3 a.q a.naturalInProof_13 y e v.1
  have hok : ∀ x ∈ 𝒲.map (·.map g), x.ForAllDataInProof a.DepConditionCondition_24 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact submoduleInProof_6.ForAllDataInProof.accCard (q := fun i => a.DepConditionCondition_24 (g i)) (fun i hi => (submoduleInProof_6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have heightLeFinrank : ((𝒲.map (·.map g)).map subalgebraMvPolynomial_2).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, atomSupEq, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realInProof_31, hPowBound_76, E, hE, hred⟩ :=
    V.zModMembership_8 hN hsh (𝒲.map (·.map g)) M hok heightLeFinrank hM hMatrixDistinct
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => realInProof_31 (Subtype.ext hq.symm)
  have hσ := hN.levelLamLeLevel
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.hResIdentity P, K.levelInProof_5,
    ExplicitBounds.PrimeLevels.matrixDep_9 a.q a.naturalInProof_13 0 E, ?_, ?_,
    ExplicitBounds.PrimeLevels.depZModGt a.naturalInProof_13 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact realInProof_31 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact hPowBound_76 hd
  · rw [hN.levelIdentity_2]
    exact K.level.isExact P hPW
  · have h2 : 100 * (K.Q : ℝ) ≤ K.levelLam := by
      simpa using (hN.powBoundInProof_37 (i := 1) (j := 60) (by norm_num)).trans hN.hPowLeLevelLam
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    linarith [hσ.1, hN.starPos]
  · calc K.levelInProof_5 ^ 3 ≤ K.levelLam ^ 3 :=
          pow_le_pow_left₀ hN.levelPos.le (by linarith [hσ.2, hN.levelLamPos]) 3
      _ ≤ _ := (hN.logPos P hPW).1
  · intro y' hy' x hx
    have hpowImpl : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.finrankIdentity T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (ExplicitBounds.PrimeLevels.matrixDep_9 a.q a.naturalInProof_13 0 E) =
          ExplicitBounds.PrimeLevels.matrixDep_9 a.q a.naturalInProof_13 (ExplicitBounds.PrimeLevels.aevalDistinct_3 a.q a.naturalInProof_13 y e v) E :=
      fun v => ExplicitBounds.PrimeLevels.finrankIdentityIdentity_17 a.naturalInProof_13 _ E hunit _ fun l =>
        hpowImpl (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYInProof : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realInProof_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powStrictBound_3 4) (by positivity), negYInProof]
      nlinarith [mul_le_mul_of_nonneg_left realInProof_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E) =
        (x.map (G.DepTightData.map fun v : AtomRulesTheory.Pt T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.prodGt_2 (K.level.hResIdentity P) (ExplicitBounds.PrimeLevels.matrixDep_9 a.q a.naturalInProof_13 0 E) K.levelInProof_5) := by
      rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.hResIdentity P F (G.wt T.dep i.s i.t)).step (i.β * K.levelInProof_5))
        (hfr i.y.1).symm
    rw [atomSupEq] at hb
    have hL' : RealValuedLattice.val (x.eval (carrierValue L).val) =
        RealValuedLattice.val ((x.map g).eval V.subInProof_29) := hL x
    rwa [hL', ← h2]

theorem filterVarArithmetic {S : ExplicitBounds.RootAckPrimesLogSizesData d T.n} {b C : ℕ} {J t : ℝ} (pre : ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3))
    (hT : AtomRulesTheory.OrderReductionHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m))
    (hsum : (𝒲.map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3) : ArithmeticPrimeCondition_3 T s m Q' J 𝒲 :=
  filterVarArithmetic_2 (ExplicitBounds.PrimeLevels.levelInProof_6 S b J t (100 * m ^ 3))
    ⟨pre.levelInProof_4, pre.levelInProof_7, pre.levelInProof_9, pre.levelInProof_10⟩
    hT rfl tol hw hsum

end Arithmetic.AbcPolynomialMethod
