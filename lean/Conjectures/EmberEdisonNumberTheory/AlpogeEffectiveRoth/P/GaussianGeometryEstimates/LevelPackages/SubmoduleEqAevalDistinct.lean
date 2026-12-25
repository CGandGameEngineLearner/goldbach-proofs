import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.AevalDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogFinrankLeDegLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ZModMembership

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework Arithmetic Arithmetic.E
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem logIdentity_17 (x : ℤ) : Arithmetic.intLogHeight x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic.intLogHeight]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic.intLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem sumIdentity_250 {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumIdentity_250 F l]
    simp

private theorem logFinrankLeLevel {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n} {m : ℕ}
    (h : K.AddBoundPowBoundLevelLamLevelData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.logFinrank_3 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.levelInProof_5 * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.levelInProof_5 * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.levelLamLeLevel.1
  have hlam := h.oneLeLevelLam
  have hJImpl : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.powBoundInProof_37 (by norm_num : 2 < 60)).trans h.powBoundInProof_9
  have negYInProof : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have hJ0Impl := h.valuePos_3
  have hSigEqMulLeMulOfNonnegRight : 57 / 100 * (K.levelLam * K.J) ≤ K.levelInProof_5 * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ hJ0Impl.le
  rw [negYInProof] at hJImpl
  rw [LevelLevelData.logFinrankEqLevelLam, negYInProof, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.levelLam / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.levelLam * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem sumBound_233 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ matrixMvPolynomial_41 E ε : ℝ}
    (hσ : 0 < σ) (hJImpl : 0 < J) (h6Impl : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - matrixMvPolynomial_41 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJImpl
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at h6Impl
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem DepPrimesMatrixDepData.IterateClass.submoduleEqAevalDistinct {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : Arithmetic.FinDecDepRulesData)
    {K : LevelLevelData d T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} (V : a.IterateClass) (s :
        PrimePowerModules.UltrafilterTendstoAtTopRepData)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.BaseAlgebraMapCondition)
    (hyp : DepSmallCondition.ArithmeticPowBoundExpBoundValueData T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) (rulesInProof_11 : ∀ r ∈ T.rules, a.IntegralIdentityFrameCondition r.ω) :
    ∃ L : DepSmallCondition.NumberFieldOrderReductionCondition T s m (fun v l => Arithmetic.intLogHeight (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : submoduleInProof_6 (DepSmallCondition.DepCarrier T), RealValuedLattice.val (x.eval L.value) =
        RealValuedLattice.val ((x.map (G.DepTightData.map fun v : DepSmallCondition.ExplicitBoundsCarrier_8 T =>
          aevalDistinct_3 a.q a.naturalInProof_13 y e v.1)).eval V.subInProof_29) := by
  have hU := h.levelInProof_4
  obtain ⟨hs, -, hOneBound_44⟩ := depEqMul (K := K) hyp hQ
  obtain ⟨-, hadm, hz, finsuppSingle_53⟩ := aevalDistinctEqSmall T a Q' y e hU hQ' hvImpl
  obtain ⟨hErrBound, hByIdentity_194⟩ := logFinrankLeLevel hU hQ
  have hc : 0 < K.levelInProof_5 * K.J := mul_pos hU.levelPos hU.valuePos_3
  have hε : 0 ≤ K.logFinrank_3 2 * K.J := mul_nonneg (hU.logFinrankPos 2).le hU.valuePos_3.le
  set polynomialInProof : DepSmallCondition.DepCarrier T → G.DepTightData T.dep (T.ι → ℤ) :=
    G.DepTightData.map fun v : DepSmallCondition.ExplicitBoundsCarrier_8 T => aevalDistinct_3 a.q a.naturalInProof_13 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (aevalDistinct_3 a.q a.naturalInProof_13 y e)
  have hptImpl : ∀ o, a.NatAbsMinCondition (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have injectiveWord : ∀ x : submoduleInProof_6 (DepSmallCondition.DepCarrier T), A.IsStepGenerated (x.eval
      fun b => V.subInProof_29 (polynomialInProof b)) := by
    intro x
    induction x with
    | atom b => exact ArithmeticGaussianGeometry.actApp _ ((V.repInProof_3 _ _).2 _)
    | sup x x' ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemSup ih ih'
    | inf x x' ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemInf ih ih'
  have hok : ∀ {b}, DepSmallCondition.DepCarrier.NatAbsMinCondition T m b → a.DepConditionCondition_24 (polynomialInProof b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have hSubmoduleDepCarrier : ∀ {x : submoduleInProof_6 (DepSmallCondition.DepCarrier T)}, x.ForAllDataInProof (DepSmallCondition.DepCarrier.NatAbsMinCondition T m)
      → (x.map polynomialInProof).ForAllDataInProof a.DepConditionCondition_24 :=
    fun hx => submoduleInProof_6.ForAllDataInProof.accCard (q' := a.DepConditionCondition_24) (g := fun b => submoduleInProof_6.atom (polynomialInProof b)) (fun _ hb => hok hb) hx
  have hzeroImpl : ∀ s t β, polynomialInProof ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.DepTightData.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTightData T.dep (T.ι → ℤ))) hz
  have hexpImpl : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.levelInProof_5 := fun r hr f hf =>
    mul_nonneg ((hOneBound_44 r hr).2 f hf).2.1 hU.levelPos.le
  have hPrimeNatAbs : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((hvImpl.mvPolynomialIffValuation r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.subInProof_29 (polynomialInProof b)
    slope := fun o S => a.degLog (pt o) S / (K.levelInProof_5 * K.J)
    carrierInProof_8 := fun S S' => PrimesStepTheory.logInProof_60 A a.q S S' / (K.levelInProof_5 * K.J)
    arithmeticCarrier := fun r f S S' =>
      AtomToRealNonnegTheory.logFactorization_2 A (y r.z f.ϖ).natAbs (f.g * s.N * K.levelInProof_5) S S' /
          (K.levelInProof_5 * K.J)
    hCarrierNonneg :=
        fun x x' => div_nonneg (PrimesStepTheory.sumCongrMatrixBound.primesInProof_12 A d a.q a.Λ _ _ (injectiveWord x)
          (injectiveWord x')).1 hc.le
    rulesInProof_2 := fun r hr f hf S S' => by
      have h1 := (AtomToRealNonnegTheory.atomExpExpNonpos.1 A (y r.z f.ϖ).natAbs _ S S' (hexpImpl r hr f hf)).2
      rw [div_le_iff₀ hc, logIdentity_17]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.valuePos_3.ne']
    hSMembership := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (AtomToRealNonnegTheory.atomExpExpNonpos.2.1 A _ _ S S' S'' (hexpImpl r hr f hf))
          hc.le
    hSubmoduleMembership_2 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimesStepTheory.sumCongrMatrixBound.logFactorization_2 A d a.q _ _ (injectiveWord x)
          (injectiveWord x')).2.1 _ _ S
        (hexpImpl r hr f hf) (hPrimeNatAbs r hr f hf)).1 hc.le
    hSubmoduleMembership := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimesStepTheory.sumCongrMatrixBound.logFactorization_2 A d a.q _ _ (injectiveWord x)
          (injectiveWord x')).2.1 _ _ S
        (hexpImpl r hr f hf) (hPrimeNatAbs r hr f hf)).2 hc.le
    maxLeAdd := fun o x hx hw => by
      have h1 := V.degLogLeLogFinrank hU hs (pt o) (x.map polynomialInProof) (hptImpl o) (hSubmoduleDepCarrier hx)
        (by rw [PrimePowerModules.WittCellGeometry.atomSupEq, hQ]; omega)
      rw [submoduleInProof_6.evalIdentity_17] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    submoduleDepCarrier_2 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (PrimesStepTheory.sumCongrMatrixBound.primesInProof_12 A d a.q (a.move (pt o) • a.Λ) _ _ (injectiveWord x) (injectiveWord
            x')).2 hc.le
      have h4 : 4 / (K.levelInProof_5 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 hByIdentity_194
      simp only [add_div] at h1
      simp only [DepPrimesMatrixDepData.degLog]
      linarith
    hSlopeBound := fun o b hb hf => by
      have hcaseImpl : (polynomialInProof b).y = pt o ∨ ((polynomialInProof b).y = 0 ∧ (polynomialInProof b).s ≤ (polynomialInProof b).t) ∨
          (pt o = 0 ∧ ExpCondition_19 K a.q a.naturalInProof_13 (polynomialInProof b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ DepSmallCondition.DepCarrier.DistCondition T b) with h1 | ⟨h0, hst⟩
          · left
            change aevalDistinct_3 a.q a.naturalInProof_13 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change aevalDistinct_3 a.q a.naturalInProof_13 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.logFinrankLeDegLog hU hs (pt o) (polynomialInProof b) (hptImpl o) (hok hb) hcaseImpl
      rw [le_div_iff₀ hc]
      linarith
    rulesInProof := fun r hr f hf => by
      obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := (hOneBound_44 r hr).2 f hf
      have hpos := ((hvImpl.mvPolynomialIffValuation r hr).1 f hf).1
      have h1 := V.logBound_177 h hs (aevalDistinct_3 a.q a.naturalInProof_13 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.subgroupEquivEval T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) hDepPos_3
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 hgQImpl
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : polynomialInProof (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : DepSmallCondition.ExplicitBoundsCarrier_8 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.subgroupEquivEval T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨aevalDistinct_3 a.q a.naturalInProof_13 y e T.o,
          fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.subgroupEquivEval T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.DepTightData T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ hCutEqMin => by
      obtain ⟨hω, -⟩ := hOneBound_44 r hr
      have hw' : subalgebraMvPolynomial_2 (x.map polynomialInProof) + subalgebraMvPolynomial_2 (x'.map polynomialInProof) ≤ K.Q := by
        rw [PrimePowerModules.WittCellGeometry.atomSupEq, PrimePowerModules.WittCellGeometry.atomSupEq, hQ]
        omega
      have hEval_5 : ∀ l, r.ω l ≠ T.τ l → aevalDistinct_3 a.q a.naturalInProof_13 y e r.z l = 0 :=
          fun l hl => by
        rcases hvImpl.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [aevalDistinct_3, h0, zero_mul]
      have hL := V.logLeLevel hU hs (aevalDistinct_3 a.q a.naturalInProof_13 y e r.z) r.ω (r.γ * s.N)
          (x.map polynomialInProof)
        (x'.map polynomialInProof) (hadm r.z) (rulesInProof_11 r hr) hω hEval_5 (hSubmoduleDepCarrier hx) (hSubmoduleDepCarrier hx') hw'
        (fun β => by rw [submoduleInProof_6.evalIdentity_17, ← hzeroImpl]; exact hβ β)
        (by rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, ← hzeroImpl]; exact hCutEqMin)
      rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have hAevalEqPow := (hvImpl.mvPolynomialIffValuation r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h1))
      have h6Impl := (PrimesStepTheory.sumCongrMatrixBound.logFactorization_2 A d a.q _ _ (injectiveWord x) (injectiveWord x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.levelInProof_5)
        (fun i => hexpImpl r hr _ (List.getElem_mem i.2)) (fun i => hPrimeNatAbs r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← logIdentity_17] at h6Impl
      have key := sumBound_233 (κ := Fin r.pl.length)
          (fun i => Arithmetic.intLogHeight (y r.z r.pl[i].ϖ))
        (fun i => AtomToRealNonnegTheory.logFactorization_2 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.levelInProof_5)
          (x.eval fun b => V.subInProof_29 (polynomialInProof b)) (x'.eval fun b => V.subInProof_29 (polynomialInProof b)))
        (fun i => r.pl[i].g * s.N) hU.levelPos hU.valuePos_3
        (R := RealValuedLattice.rel (x.eval fun b => V.subInProof_29 (polynomialInProof b))
          (x'.eval fun b => V.subInProof_29 (polynomialInProof b)))
        h6Impl hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [hErrBound, hε])
      rw [← sumIdentity_250, ← sumIdentity_250]
      exact key }, fun x => congrArg RealValuedLattice.val (submoduleInProof_6.evalIdentity_17 V.subInProof_29 polynomialInProof x).symm⟩

end ExplicitBounds.PrimeLevels
