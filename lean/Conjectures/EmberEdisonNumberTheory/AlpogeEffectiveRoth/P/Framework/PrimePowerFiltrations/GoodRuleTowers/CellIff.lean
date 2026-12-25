module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsComplMem

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {L : Type*} [CompleteRankLattice L]

theorem stepIdentity_60 (x : L2Filtration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem stepEqIoi (x : L2Filtration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem stepIdentity_76 (x : L2Filtration L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem stepEqBot_11 (x : L2Filtration L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem stepEqTop_8 (x : L2Filtration L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem stepMemSublattice {K : Sublattice L} (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (comapBound : ∀ S ∈ K, L2Filtration.PairingsCancelAt x x' S) (a : ℝ) :
    x.step a ∈ sublatticeInProof K := by
  have dense : Dense {t | 0 < x.rankMeasure {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← stepIdentity_60 x (fun n => (mem n).1) lim]
  refine sublatticeMembership closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.rankMeasure {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.isComplLinearMap null, fun S hS => (h.sEqStep_2 S).1 (comapBound S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω L)

theorem cellIdentity_10 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cellIdentity fun n => hE _, ← he.iInf_comp]

theorem valueEqZero_544 {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.hCellEqReal E hE, h, CompleteRankLattice.val_bot])

theorem cellIdentity_9 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := valueEqZero_544 C (hE.inter hF) (by rw [C.hCellIdentity E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := valueEqZero_544 C (hE.union hF).compl (by
    have c := C.isComplCell (hE.union hF)
    rw [C.hCellIdentity_2 E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cellBound hF hE.compl ?_).antisymm (C.cellBound hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem eRealEqStep (x : L2Filtration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E measurableGtENNReal cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (measurableGtENNReal q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← stepIdentity_76]
  simp only [← cell]
  rw [← cellIdentity_10 C fun q : {q : ℚ // (q : ℝ) < a} => measurableGtENNReal q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem submoduleEqDep (x : L2Filtration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, measurableGtENNReal, cell⟩ := eRealEqStep C x hx
  have hMeasurableSetEqMeasurableSetLe : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const measurableGtENNReal
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    valueEqZero_544 C (.iInter fun n => hMeasurableSetEqMeasurableSetLe n) (by
      simp only [C.cellIdentity fun n : ℕ => hMeasurableSetEqMeasurableSetLe n, cell, stepEqBot_11])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    valueEqZero_544 C (MeasurableSet.iUnion fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n)).compl (by
      have c := C.isComplCell (MeasurableSet.iUnion fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n))
      simp only [C.cellIdentity_2 fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n), cell, stepEqTop_8] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, measurableGtENNReal.ereal_toReal, fun a => ?_⟩
  have hMeasurableSetEqMeasurableSetLe_2 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const measurableGtENNReal.ereal_toReal
  rw [← cell]
  refine (C.cellBound hMeasurableSetEqMeasurableSetLe_2 (hMeasurableSetEqMeasurableSetLe a) ?_).antisymm (C.cellBound (hMeasurableSetEqMeasurableSetLe a) hMeasurableSetEqMeasurableSetLe_2 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cellEqStep {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurableGtENNReal : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hMeasurableSetEqMeasurableSetLe : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const measurableGtENNReal
  have compl := (h.symm.isComplMemIoi a).symm
  rw [← stepEqIoi x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cellIdentity_2 hMeasurableSetEqMeasurableSetLe] at compl
  rw [← e, cellIdentity_9 C (.iUnion hMeasurableSetEqMeasurableSetLe) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem cellIff {J : Type} {x x' : J → L2Filtration L} (h : L2Filtration.TopComapBoundConstData x x') :
    ∃ C : MeasurableSpaceMeasureFinCellData (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, L2Filtration.PairingsCancelAt (x j) (x' j) S) → C.MeasurableSetCellCondition S := by
  have weierstrassPIdentity := fun j => (h.topInProof j).supClosedInclusion
  let K : Sublattice L :=
    { carrier := {S | ∀ j, L2Filtration.PairingsCancelAt (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (weierstrassPIdentity j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (weierstrassPIdentity j).2.2.2.1 (hS j) (hT j) }
  have closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K := fun S hS j =>
    (weierstrassPIdentity j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.comapBound i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.comapBound i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := sublatticeInProof_3 (K := K) (fun j => (weierstrassPIdentity j).1) (fun j => (weierstrassPIdentity j).2.1) closed
  have step := fun j a => cells _ (stepMemSublattice closed (h.topInProof j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have stepIdentity_8 := fun j a =>
    cells _ (stepMemSublattice closed (h.topInProof j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f measurableGtENNReal cell using fun j => submoduleEqDep C (x j) (step j)
  exact ⟨C.comapSubmodule (fun ω j => f j ω) (Measurable.of_eval measurableGtENNReal),
    fun j a => ⟨cell j a, cellEqStep C (h.topInProof j) (stepIdentity_8 j) (measurableGtENNReal j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval measurableGtENNReal hE)⟩

end ArithmeticProofFramework.ValBotCellTheory
