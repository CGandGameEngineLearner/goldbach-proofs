module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.WideSupInfAssocOfLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IteratedPreimage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
open Set

private def depInProof_6 (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurableSetDep_2 (J i : ℕ) : MeasurableSet (depInProof_6 J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem mulLtAdd_3 {J i : ℕ} (hJImpl : 0 < J) {q : ℝ × ℝ} (h : q ∈ depInProof_6 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJImpl
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have eyImpl : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, eyImpl]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem pairwiseGtDep {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => depInProof_6 J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := mulLtAdd_3 i.pos h
  obtain ⟨k', h₃, h₄⟩ := mulLtAdd_3 i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem submoduleIdentity_20 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ depInProof_6 J i) {m : ℤ}
    (hm : m = maxMin_11 R' (Q * J * (a + b) + 0)) :
    maxMin_11 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      maxMin_11 R (Q * -b + (i : ℕ) / J) := by
  have hJImpl : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos hJImpl, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, maxMinIdentity_3 hV] at hm
  rw [maxMinIdentity_3 (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    maxMinIdentity_3 (bound (by rwa [abs_neg]) (by positivity) ((div_le_one hJImpl).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] {Λ : Frobenius K} {α α' β β' : M.F}

omit [Infinite K] in
theorem ComapBoundStepData.matrixIdentityHnEq (H : ComapBoundStepData α α' β β') : L2Filtration.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') ∧ L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α ∧
    L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.stepInProof_3.matrixNonposMatrixIdentity_2 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2
  have k₁ := (H.stepInProof_3.sEqStep _).1 k.1
  have k₂ := (H.stepInProof_3.sEqStep _).1 k.2
  obtain ⟨o, par⟩ := RadialMetricAction.matrixIdentityHnEq H.stepInProof_3 H.hValueEqZero_2 k₁ k₂
  exact ⟨o, (L2Filtration.IsOpposite.sEqStep o _).2 (par _ k₁ ((H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constSmul)),
    (L2Filtration.IsOpposite.sEqStep o _).2 (par _ k₂ ((H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constSmulConst))⟩

omit [Infinite K] in
theorem ComapBoundStepData.supportMonomial_6 (H : ComapBoundStepData α α' β β') {κ θ R e} (he : SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    L2Filtration.PairingsCancelOnSteps e.z e.z' (supportMonomial_3 p H.hValueEqZero_2 j τ ϱ).z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' (supportMonomial_3 p H.hValueEqZero_2 j τ ϱ).z' :=
  (supportMonomialGe p H.hValueEqZero_2 j τ ϱ).topComapBound e.topInProof (he.comapBound H.matrixIdentityHnEq.2.1) (he.comapBound H.matrixIdentityHnEq.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : L2Filtration.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def matrixAckMembership (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurableSetInProof_17 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (matrixAckMembership a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem tendstoGtReal_4 (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (matrixAckMembership a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (matrixAckMembership a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurableSetInProof_17 ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, matrixAckMembership a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem stepLeReal_2 (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : submonoidEnd Λ M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : BinaryForms.TopIntSmulSubData M} (he : SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : SupportMonomialComapBoundStepStep e c fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    RealValuedLattice.rankDistance ((ξ.subInProof_12 j s c).step t) ((ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (matrixAckMembership a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' depInProof_6 J i) := by
  have measureInProof_2 := Φ.measurableGtENNReal ha
  have submoduleInProof_8 := Φ.measurableGtENNReal hb
  let k : ℤ → ℤ := fun m => if m ∈ mulMemLinearMap e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := existsIntMono (R := ϱ * p ^ j + (mulMemLinearMap e).sup fun m => (k m).natAbs) e
    (fun m => supportMonomial_11 (supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (supportMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le (by
      by_cases hm : m ∈ mulMemLinearMap e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => supportMonomial_12 (H.supportMonomial_6 he j _ ϱ) _
  rw [← topHcEq j s hc hc' ξ (fun t => he.comapBound (hξ t)) fun m => H.supportMonomial_6 he j _ ϱ]
  have maxIdentity := he.maxIdentity (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, maxMin_11 (2 * J * (ϱ * p ^ j)) x ∈ mulMemLinearMap e := fun x => by
    rw [mulMemLinearMap, he.range]
    exact maxMinMemIcc _ x
  refine (hc'.maxIdentity maxIdentity (fun ω => mem _) fun m => ((supportMonomialGe p H.hValueEqZero_2 j _ ϱ).maxIdentity ha ha').shift (k m)).stepLeReal
    ((supportMonomialGe p hβ j _ ϱ).maxIdentity hb' (by simpa only [neg_neg] using hb))
    ((measurableSetInProof_17 measureInProof_2 submoduleInProof_8 ϱ).union ((measurableSetDep_2 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [matrixAckMembership, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact submoduleIdentity_20 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem tBound_3 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem supportMonomialDistinct (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ξ : submonoidEnd Λ M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ realInProof_75 J : ℕ, 0 < J ∧ ∀ ϱ ≥ realInProof_75, ∀ j, ∃ (e : BinaryForms.TopIntSmulSubData M) (c : Fin J → BinaryForms.TopIntSmulSubData M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, SupportMonomialComapBoundStepStep e (c i) fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.stepInProof_3.matrixNonposMatrixIdentity_2 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2
  have comm : L2Filtration.TopComapBoundConstData (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.stepInProof_3, H.hValueEqZero_2], fun i j => by
      cases i <;> cases j
      exacts [⟨H.stepInProof_3.constSmul, H.stepInProof_3.constSmulConst⟩, swap, H.comapBound, ⟨H.hValueEqZero_2.constSmul, H.hValueEqZero_2.constSmulConst⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.repGt_2
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((L2Filtration.tendstoGtDist_2 ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, hArithmeticActionMemA⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, hJImpl⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJImpl
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ := eventually_atTop.1
    ((tendstoGtReal_4 (ν := ν) (Φ.measurableGtENNReal ha) (Φ.measurableGtENNReal hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨realInProof_75, J, Nat.cast_pos.1 hJ₀, fun ϱ hLamBound_3 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := existsCellIffInvNeZero H.matrixIdentityHnEq.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => existsIntMono e
    (fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (supportMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le)
    fun m => H.supportMonomial_6 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' depInProof_6 J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have measureInProof_2 := Φ.measurableGtENNReal ha
    have submoduleInProof_8 := Φ.measurableGtENNReal hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurableSetDep_2 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (pairwiseGtDep ne).preimage _
    rwa [Φ.realEqRank, show totalRank (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := L2Filtration.distBound_77 (stepLeReal_2 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [L2Filtration.distIdentity_58 (ξ.matrixIdentityMatrixEq_2 j s _), L2Filtration.distIdentity_58 (ξ.matrixIdentityMatrixEq_2 j s _), ← hB] at h₁
    have h₂ : ν.real (matrixAckMembership (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (hEventuallyAtTop ϱ hLamBound_3) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := tBound_3 (measureReal_nonneg (μ := ν) (s := matrixAckMembership (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at hJImpl
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left hArithmeticActionMemA hJ₀.le]

end ArithmeticProofFramework.ResidueGeometry
