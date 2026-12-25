import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open scoped NNReal

variable {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}

private theorem mBound_27 (h : ArithmeticPowBoundExpBoundValueData T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.valueInProof_2.card.2.2.trans_le h.submoduleMatrixBound)

private theorem powBoundInProof_1420 (h : ArithmeticPowBoundExpBoundValueData T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := mBound_27 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem oneLePow_26 (h : ArithmeticPowBoundExpBoundValueData T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (mBound_27 h)

private theorem submatrixIdentityEqL_2 (h : T.ArithmeticBoundConditionCondition) (l : T.ι) : ∃ β : G.FamElimInrDepNilData T.dep, G.FamElimInrDepNilData.submatrixIdentity β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem depLePow_12 (h : T.ArithmeticBoundConditionCondition) (U : Finset T.ι) : G.subgroupEquivEval T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.FamElimInrDepNilData T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem hlevel_2 (h : ArithmeticPowBoundExpBoundValueData T s m) {a : DepCarrier T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (hExpBound_9 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (hlevel : |a.β| ≤ 2 * (m : ℝ) ^ 3) : DepCarrier.NatAbsMinCondition T m a :=
  ⟨hle, hExpBound_9, hlevel, fun _ => hy ▸ h.valueInProof_2.zero⟩

private theorem singleDep (β β' : G.FamElimInrDepNilData T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.FamElimInrDepNilData T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeInProof <;> simp [*]

private theorem integralIdentityDep (h : ArithmeticPowBoundExpBoundValueData T s m) (β : G.FamElimInrDepNilData T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    DepCarrier.NatAbsMinCondition T m (G.UltrafilterTendstoAtTopRepData.integralIdentity T.dep β α) ∧ DepCarrier.DistCondition T (G.UltrafilterTendstoAtTopRepData.integralIdentity T.dep β α) :=
  ⟨hlevel_2 h rfl (fun β' => ⟨singleDep β β', singleDep β β'⟩)
    ⟨β, .inl (by simp [G.UltrafilterTendstoAtTopRepData.integralIdentity])⟩ hα, rfl, le_rfl⟩

private theorem singleDistCondition (h : ArithmeticPowBoundExpBoundValueData T s m) (β : G.FamElimInrDepNilData T.dep) :
    DepCarrier.NatAbsMinCondition T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      DepCarrier.DistCondition T (⟨0, 0, Pi.single β 1, 0⟩ : DepCarrier T) :=
  ⟨hlevel_2 h rfl (fun β' => ⟨zero_le_one, singleDep β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem depDistCondition (h : ArithmeticPowBoundExpBoundValueData T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (hExpBound_9 : ∃ l, 1 / 2 ≤ ω l) (linkInProof_2 : 0 ≤ γ) (hγ : γ ≤ m) :
    DepCarrier.NatAbsMinCondition T m (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s ω γ) ∧
      DepCarrier.DistCondition T (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := hExpBound_9
  obtain ⟨β, rfl⟩ := submatrixIdentityEqL_2 h.valueInProof_2 l
  refine ⟨hlevel_2 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right linkInProof_2 h.expBound_3
  have := oneLePow_26 h
  exact powBoundInProof_1420 h (x := γ * s.N) (by nlinarith [s.valuePos_7]) (by linarith)

private theorem depInProof_118 (h : ArithmeticPowBoundExpBoundValueData T s m) {y : ExplicitBoundsCarrier_8 T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    DepCarrier.NatAbsMinCondition T m (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := submatrixIdentityEqL_2 h.valueInProof_2 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.UltrafilterTendstoAtTopRepData.isOpenMemTarget]
    split_ifs <;> simp
  · simp [G.UltrafilterTendstoAtTopRepData.isOpenMemTarget, hl]
  have hnb : (G.subgroupEquivEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (depLePow_12 h.valueInProof_2 U).trans (Nat.pow_le_pow_left h.submoduleMatrixBound 2)
  have hA : (G.subgroupEquivEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.powBoundInProof_5 s.cartanMatrixPosDef.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.expBound_3
  have := mul_nonneg (Nat.cast_nonneg (G.subgroupEquivEval T.dep U)) s.cartanMatrixPosDef.le
  have := mul_nonneg hθ₀ s.valuePos_7.le
  exact powBoundInProof_1420 h (by simp only [G.UltrafilterTendstoAtTopRepData.isOpenMemTarget]; linarith)
    (by simp only [G.UltrafilterTendstoAtTopRepData.isOpenMemTarget]; nlinarith)

private theorem depGtDistCondition_2 (h : ArithmeticPowBoundExpBoundValueData T s m) :
    (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (DepCarrier T)).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) := by
  have := oneLePow_26 h
  have hβ (β : G.FamElimInrDepNilData T.dep) : (G.UltrafilterTendstoAtTopRepData.depInProof_7 T.dep s β : submoduleInProof_6 (DepCarrier T)).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) :=
    ⟨integralIdentityDep h β (powBoundInProof_1420 h (by linarith [s.cartanMatrixPosDef])
      (by linarith [h.powBoundInProof_5])), singleDistCondition h β⟩
  obtain ⟨l⟩ := h.valueInProof_2.ne
  obtain ⟨β₀, -⟩ := submatrixIdentityEqL_2 h.valueInProof_2 l
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (submoduleInProof_6.submoduleIffForAllData ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem depGtDistCondition_3 (h : ArithmeticPowBoundExpBoundValueData T s m) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s : submoduleInProof_6 (DepCarrier T)).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) := by
  have hm := mBound_27 h
  obtain ⟨l⟩ := h.valueInProof_2.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.cardDepLe, h.expBound_3, s.ε_pos, s.valuePos_7]
  have := oneLePow_26 h
  refine ⟨depGtDistCondition_2 h, (submoduleInProof_6.forAllData ..).2 ⟨depDistCondition h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => integralIdentityDep h β ?_⟩⟩
  exact powBoundInProof_1420 h (by nlinarith [s.cartanMatrixPosDef, s.ε_pos, s.valuePos_7])
    (by linarith [h.powBoundInProof_5])

theorem depGtDistCondition (h : ArithmeticPowBoundExpBoundValueData T s m) :
    (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (DepCarrier T)).ForAllDataInProof
        (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) ∧
      (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s : submoduleInProof_6 (DepCarrier T)).ForAllDataInProof
        (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) :=
  ⟨depGtDistCondition_2 h, depGtDistCondition_3 h⟩

theorem distConditionMono : ArithmeticSubmoduleCondition_2 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.submoduleMatrixBound
  have hfix (a : DepCarrier T) (ha : DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) :
      DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (depGtDistCondition_2 h).mono hfix
  have hO := (depGtDistCondition_3 h).mono hfix
  refine submoduleInProof_6.ForAllDataInProof.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, depInProof_118 h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, hExpBound_9, linkInProof_2, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (depDistCondition h hω hExpBound_9 linkInProof_2 (hγ.trans hk))⟩, hO⟩

theorem distConditionInr : ArithmeticAtomCondition := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : DepCarrier T) (ha : DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.DistCondition T a) :
      DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(depGtDistCondition_2 h).mono hfix, depInProof_118 h hU hθ₀ (hθ.trans (by exact_mod_cast h.submoduleMatrixBound))
    nofun, .inl rfl⟩, (depGtDistCondition_3 h).mono hfix⟩

end ExplicitBounds.DepSmallCondition
