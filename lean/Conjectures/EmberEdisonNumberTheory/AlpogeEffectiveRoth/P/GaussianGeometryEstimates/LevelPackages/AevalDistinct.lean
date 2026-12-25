import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.PrimesSubmoduleMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogFinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RuleUnfold

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic Arithmetic.E
open Arithmetic.G (FamElimInrDepNilData)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 oneBound_17)

def aevalDistinct_3 {ι V : Type} (q : ℕ) (PrimrecConstCondition : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (PrimrecConstCondition l - e v l)

private theorem sumBound_81 {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem depEqMul {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : Arithmetic.FinDecDepRulesData} {K : LevelLevelData d
    T.n}
    {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ} (hyp : DepSmallCondition.ArithmeticPowBoundExpBoundValueData T s m) (hQ : K.Q = 100 * m ^ 3) :
    DepCardDepData K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.valueInProof_2.card
  have hm : 0 < m := hk.2.2.trans_le hyp.submoduleMatrixBound
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have hLogIdentity_18 : T.k ≤ K.Q := hyp.submoduleMatrixBound.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.valueInProof_2.dep, hyp.oneBound_60, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (FamElimInrDepNilData T.dep) ≤ Fintype.card T.ι * T.n :=
          DepSmallCondition.cardBound_46 T.dep T.n fun l => (hyp.valueInProof_2.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.submoduleMatrixBound) (hk.2.1.trans hyp.submoduleMatrixBound)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBound_17 _
      _ ≤ T.k := hyp.valueInProof_2.size
      _ ≤ K.Q := hLogIdentity_18
  · have hrule := hyp.valueInProof_2.rule r hr
    have hK := hrule.2.1
    unfold SubmoduleAtomRulesData.K at hK
    rw [submoduleInProof_6.forAllData] at hK
    have hc : (IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k :=
      ((submoduleInProof_6.atomIff _ _).1 hK.1).1
    have hS : (IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k :=
      (submoduleInProof_6.atomIff _ _).1 (by simpa only [SubmoduleAtomRulesData.S] using hrule.1)
    simp only [IhCases.SubringLamCondition] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBound := hrule.2.2 f hf
    have ht : (IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k :=
      ((DepSmallCondition.ruleUnfold_2 T hyp.valueInProof_2 r hr).2 f hf).2
    simp only [IhCases.SubringLamCondition] at ht
    have hPowIdentity_180 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLogIdentity_18
    refine ⟨hOverBound.1, mul_nonneg hOverBound.2 s.valuePos_7.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.expBound_3 hOverBound.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem aevalDistinctEqSmall {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : Arithmetic.FinDecDepRulesData) {K : LevelLevelData d T.n}
    (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hQ' : K.Q ^ 12 ≤ Q') (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.naturalInProof_13 l) ∧ (∀ v, a.NatAbsMinCondition (aevalDistinct_3 a.q a.naturalInProof_13 y e v)) ∧
      aevalDistinct_3 a.q a.naturalInProof_13 y e T.o = 0 ∧
      ∀ v ∈ T.small, ExpCondition_19 K a.q a.naturalInProof_13 (aevalDistinct_3 a.q a.naturalInProof_13 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have hq0Impl : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have hPolynomialIdentity_5 : (0 : ℝ) < Q' := (h.powStrictBound_3 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : Arithmetic.intLogHeight (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ hPolynomialIdentity_5]
      linarith [(hvImpl.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.valuePos_3.le (h.powStrictBound_3 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (Arithmetic.intLogHeight (y v l)) := by
          rw [Arithmetic.intLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Impl]
  have he : ∀ v l, e v l ≤ a.naturalInProof_13 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (hvImpl.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.naturalInProof_13 l * Real.log q := (a.hMulLeLog_3 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.naturalInProof_13 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [aevalDistinct_3, hvImpl.zero], fun v hs => ?_⟩
  · calc |((aevalDistinct_3 a.q a.naturalInProof_13 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.naturalInProof_13 l - e v l) := by
          simp [aevalDistinct_3, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.naturalInProof_13 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.naturalInProof_13 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := hvImpl.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [aevalDistinct_3, h0]⟩

end ExplicitBounds.PrimeLevels
