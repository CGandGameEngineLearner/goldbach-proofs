import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.ZModInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl)

section MonotoneColIsModularLatticeData
variable {n : ℕ} {q : ℕ → ℕ}

private theorem arithmeticNe {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (hNeInProof : q ≠ q') : coordIndex q l ≠ coordIndex q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [coordIndex] at this
  omega

private def addIdentity_54 (hq : ∀ i, 2 ≤ q i) (hNeInProof : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : MvPolynomialReflMoveIntegerCases n q where
  idx := idx
  box i := Classical.choose (jStrictBound (hq i) (hq (i + 1)) (arithmeticNe (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hNeInProof i i.2)))
  topIdentity i := Classical.choose_spec (jStrictBound (hq i) (hq (i + 1)) (arithmeticNe (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hNeInProof i i.2)))

private theorem idxNotMemI (hq : ∀ i, 2 ≤ q i) (hNeInProof : ∀ i < n, q i ≠ q (i + 1)) (c : MvPolynomialReflMoveIntegerCases n q) (I : Finset MixedAlphabetIndex) :
    ∃ c' : MvPolynomialReflMoveIntegerCases n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := iNotMem (q n) I
  refine ⟨addIdentity_54 hq hNeInProof fun i => if i < n then c.idx i else l, fun i hi => by simp [addIdentity_54, hi], ?_⟩
  simpa [MvPolynomialReflMoveIntegerCases.name, addIdentity_54] using hl

private theorem nameCoordGt {c : MvPolynomialReflMoveIntegerCases n q} {I : Finset MixedAlphabetIndex} (h : ∀ i < n, c.name i ∈ I) :
    IsDeterminedBy (fun ω (i : Fin n) => c.X i ω) (submoduleSize I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [MvPolynomialReflMoveIntegerCases.X, coordVar, MvPolynomialReflMoveIntegerCases.name] at this ⊢
  rw [this]
end MonotoneColIsModularLatticeData

section nameInProof_12
variable [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n a : ℕ} {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {T : ArithmeticFamLowNameData a 𝒮}
  {c c' : MvPolynomialReflMoveIntegerCases n (size n s)} {I : Finset MixedAlphabetIndex} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem ratMono (h : MvPolynomialSmallAevalIsLeftData d T c I u uo R B ς e δ) {R' B' ratMono_2 e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (renamingInProof_10 : ς ≤ ratMono_2) (he : e ≤ e') (hδ : δ ≤ δ') : MvPolynomialSmallAevalIsLeftData d T c I u uo R' B' ratMono_2 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono renamingInProof_10 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem ratMem (h : MvPolynomialSmallAevalIsLeftData d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    MvPolynomialSmallAevalIsLeftData d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [MvPolynomialReflMoveIntegerCases.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + submoduleInProof_2 _ (lieLeNorm (c'.X i)) ω) = fun ω i => E ω i + submoduleInProof_2 _ (lieLeNorm (c.X i)) ω := by
      funext ω i
      simp only [MvPolynomialReflMoveIntegerCases.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def SizeLamCondition (d : ArakelovDegree A) (T : ArithmeticFamLowNameData a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : MvPolynomialReflMoveIntegerCases n (size n s)) (I : Finset MixedAlphabetIndex) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    MvPolynomialSmallAevalIsLeftData d T c I u uo (s.lam * sumIffAeval s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.tiImpl 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ radius u ^ 2 + k * (rankLeMinpoly n a s ^ 2 / 2) ≤ (s.lam * sumIffAeval s / 10) ^ 2
end nameInProof_12

private theorem cardBound_18 {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (h6Impl : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (hk0Impl : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have ht0Impl : 0 < t := by linarith
  have hPowEqLeTrans_17 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos ht0Impl 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have hPresheafIdentity : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have hl1Impl : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := h6Impl.trans hε2
  have idealMembershipAddBound : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have hPowEqGcongr : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have existsDenCast : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos ht0Impl 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have hKlEqLog : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hltInProof : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos ht0Impl 4]
  · rw [le_div_iff₀ ht0Impl]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos ht0Impl 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos ht0Impl 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn hKlEqLog (by linarith) ht0Impl.le
    have ht1Impl : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have hLogEqLogNonneg_7 : 1 ≤ l := by nlinarith
    have htlImpl : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem sizeBound {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem arithmeticLeRfl_2 (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition) (nameInProof_9 : PrimeNeZeroCondition_19)
    (nameInProof_7 : SubringArithmeticCondition_5) : SubringArithmeticCondition_6 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, h6Impl, -, -, -, heightLeFinrank, differentiableOnEqExp⟩ := resInProof_19 hadm
  have hT : (10 : ℝ) ^ 6 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans hadm.ok.1
  have ht0Impl : 0 < sumIffAeval s := by linarith
  have hl : sumIffAeval s ≤ s.lam := by simpa using hadm.ok.powLeLam (a := 1) (by have := K.hAddLeAl; omega)
  have hJImpl : s.lam ^ 5 ≤ s.J := hadm.ok.lamBound_13 (by have := K.hBeBound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans hJImpl
  have hPowEqOneLePow_38 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < inlEqOne n a s := pow_pos (inv_pos.2 ht0Impl) _
  have hSubMemPow : inlEqOne n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 ht0Impl.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ)).trans hadm.ok.1
  have hti : s.tiImpl 3 = s.lam⁻¹ ^ 3 := rfl
  have hUnfoldIdentity : rankLeMinpoly n a s = inlEqOne n a s * s.lam / sumIffAeval s := rfl
  have hnum := fun k hk => cardBound_18 (by linarith) hε0 hSubMemPow h6Impl hn1 hnt (Nat.cast_nonneg k) hk
  have hq2Impl : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.algebraMapIdentity n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := hq2Impl i; omega⟩
  have hstep2 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.logHeightLeFinrank_2 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.logHeightLeFinrank_2 n 10 (3 * n + 51 - i)
    rw [e]
    exact heightLeFinrank _
  have hstepImpl : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := hstep2 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have hNeInProof : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := hstep2 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast hq2Impl (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.logHeightLeFinrank_2 n 10) := monotone_nat_of_le_succ fun k => by
      have := heightLeFinrank k
      have : (s.logHeightLeFinrank_2 n 10 k : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.logHeightLeFinrank_2 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := idxNotMemI hq2Impl hNeInProof (addIdentity_54 hq2Impl hNeInProof fun _ => 0) ∅
  obtain ⟨c₁, hc₁, hUnivImage_3⟩ := idxNotMemI hq2Impl hNeInProof c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [MvPolynomialReflMoveIntegerCases.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have hZImpl : Loc Z := (ExportDependsOnTheory.locSubmoduleSize I₁).rootSharpMordellConjecture (nameCoordGt mem₁)
  have hH : H Z ≤ sumIffAeval s ^ 2 / 400 := by
    refine (Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hZImpl).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ sumIffAeval s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, logHeightLeFinrank⟩ := Arithmetic.ScaleRegime.isRatBound_2 hd 1 (by have := K.hBeBound; omega)
  obtain ⟨w, hw, withZeroInProof⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 logHeightLeFinrank s hadm.ok Z hZImpl (by nlinarith)
  set ℓ := toNNRealSubmodule_2 (subringMembership s) s.lamIdentity
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ subringMembership s := by unfold subringMembership; positivity
    have hGLeLamIdentity : ((s.lamIdentity : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (subringMembership s) s.lamIdentity).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, hGLeLamIdentity]
    exact max_le (by nlinarith) (by linarith)
  have hF : radius (entropyFiltration A.toGaussianGeometry Z) ≤ sumIffAeval s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [radius_sq_entropyFiltration_eq_entropy hZImpl]; nlinarith) (by positivity)).2
  have start : SizeLamCondition d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • entropyFiltration (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (submoduleMatrix_3 hZImpl).mono (nameCoordGt mem₁) g hg]
    · refine EvalGtNcardCondition.filterCondition (by simp) fun p => ⟨?_, ?_⟩
      · rw [ArithmeticGaussianGeometry.resIdentity, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.rangeStepEq _ hZImpl, ← resIdentity_4 p.1 hZImpl, RadialMetricAction.distIdentity]
        have h1 := (distBound_3 p.1 w _).trans withZeroInProof
        have h2 : s.lam * s.tiImpl 1 = 1 := by
          rw [Sc.tiImpl, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.reduceFiltration p.1 w) (y := A.reduceFiltration p.1 (entropyFiltration A.toGaussianGeometry Z))]
      · have := nameInProof_9 (T.low p) c₁ (resInProof_18 hadm p).1 (resInProof_18 hadm p).2.1 hstepImpl hq2Impl mem₁
        convert this using 2
        simp
    · exact hUnivImage_3
    · have hw' : radius w ≤ sumIffAeval s / 20 + s.tiImpl 1 := by
        have : radius w ≤ radius (entropyFiltration A.toGaussianGeometry Z) + dist w (entropyFiltration A.toGaussianGeometry Z) :=
          (dist_triangle w (entropyFiltration A.toGaussianGeometry Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.tiImpl 1 ≤ sumIffAeval s / 20 := by simpa [Sc.tiImpl] using hinv
      have h3 : radius (ℓ • w) ≤ s.lam * sumIffAeval s / 10 := by
        rw [valuationIdentity_3]
        nlinarith [ℓ.2, valueNonneg w]
      have h4 := pow_le_pow_left₀ (valueNonneg _) h3 2
      push_cast
      linarith
  have bound : ∀ k, SizeLamCondition d T k → 50 * inlEqOne n a s ^ 2 * k ≤ sumIffAeval s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (rankLeMinpoly n a s ^ 2 / 2) * (100 * sumIffAeval s ^ 2) ≤ (s.lam * sumIffAeval s / 10) ^ 2 * (100 * sumIffAeval s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (radius u)]) (by positivity)
    have h2 : (k : ℝ) * (rankLeMinpoly n a s ^ 2 / 2) * (100 * sumIffAeval s ^ 2) = 50 * inlEqOne n a s ^ 2 * k * s.lam ^ 2 := by
      rw [hUnfoldIdentity]; field_simp; ring
    have h3 : (s.lam * sumIffAeval s / 10) ^ 2 * (100 * sumIffAeval s ^ 2) = sumIffAeval s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine sizeBound ⌊sumIffAeval s ^ 4 / (50 * inlEqOne n a s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, etaInProof_2, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, renamingInProof_10, hBoundInProof_13, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, etaInProof_2, hN⟩)
  rw [← hUnfoldIdentity] at hΨ hτ
  rw [← hti] at renamingInProof_10 hBoundInProof_13
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have sqrtLog_7 : radius u ≤ 3 / 2 * s.lam * sumIffAeval s := by
    have h2 : radius u ^ 2 ≤ (s.lam * sumIffAeval s / 10) ^ 2 := by nlinarith [mul_nonneg hk0Impl (sq_nonneg (rankLeMinpoly n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) ht0Impl
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' nameInProof_3 hst hdec hper using nameInProof_7 T hd hadm hS (by linarith) (by linarith) sqrtLog_7 etaInProof_2
  by_cases hbig : ∃ i, rankLeMinpoly n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨c', hc', hHcInsert⟩ := idxNotMemI hq2Impl hNeInProof c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, nameInProof_3 i,
      ratMem (ratMono (hst i) ?_ ?_ ?_ ?_ ?_) hc', hHcInsert, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [hdec i]
  · left
    have finsuppSingle_53 : ∀ i, Ψ i ≤ rankLeMinpoly n a s ^ 2 := fun i => not_lt.1 fun h => hbig ⟨i, h⟩
    have inlInProof_57 : 0 ≤ rankLeMinpoly n a s := by linarith
    refine ⟨c, I, u, uo, ratMono hS (by linarith) (by linarith) hBoundInProof_13 (by linarith) (by linarith), etaInProof_2,
      (EvalGtNcardCondition.mulGt_4 hper).mono renamingInProof_10 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (finsuppSingle_53 i)).trans_eq (Real.sqrt_sq inlInProof_57)
    linarith

end Arithmetic.E.DenseGeometryEstimates
