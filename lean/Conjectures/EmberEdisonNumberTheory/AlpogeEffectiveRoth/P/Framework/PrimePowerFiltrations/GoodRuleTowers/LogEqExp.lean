module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {B : Type*} [BooleanAlgebra B]

def orderIdeal (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def logEqExp (b : B) : Set (orderIdeal B) := {I | b ∉ I.1}

theorem topEqUniv : logEqExp (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem botEqEmpty : logEqExp (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem lowerSubset {a b : B} (h : a ≤ b) : logEqExp a ⊆ logEqExp b := fun I ha hb => ha (I.1.lower h hb)

theorem unionIdentity_17 (a b : B) : logEqExp (a ⊔ b) = logEqExp a ∪ logEqExp b := by
  ext I
  simp only [logEqExp, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem interIdentity_5 (a b : B) : logEqExp (a ⊓ b) = logEqExp a ∩ logEqExp b :=
  (subset_inter (lowerSubset inf_le_left) (lowerSubset inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem isComplComplEqEq (a : B) : logEqExp aᶜ = (logEqExp a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (interIdentity_5 _ _).symm.trans (by rw [inf_compl_eq_bot, botEqEmpty, bot_eq_empty])
  · exact (unionIdentity_17 _ _).symm.trans (by rw [sup_compl_eq_top, topEqUniv, top_eq_univ])

theorem rootSdiffEqEq (a b : B) : logEqExp (a \ b) = logEqExp a \ logEqExp b := by
  rw [_root_.sdiff_eq, interIdentity_5, isComplComplEqEq, Set.sdiff_eq]

theorem existsOrderIdeal {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ logEqExp (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem bEqBot {b : B} (h : logEqExp b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := existsOrderIdeal (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem aLeB_22 {a b : B} (h : logEqExp a ⊆ logEqExp b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (bEqBot (by rw [rootSdiffEqEq, Set.sdiff_eq_empty.2 h]))

theorem injectiveOrderIdeal : Function.Injective (logEqExp : B → Set (orderIdeal B)) :=
  fun _ _ h => (aLeB_22 h.le).antisymm (aLeB_22 h.ge)

theorem isSetRingRange : IsSetRing (range (logEqExp : B → Set (orderIdeal B))) where
  empty_mem := ⟨⊥, botEqEmpty⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, unionIdentity_17 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, rootSdiffEqEq a b⟩

instance : MeasurableSpace (orderIdeal B) := .generateFrom (range logEqExp)

theorem measurableSetInProof_11 (b : B) : MeasurableSet (logEqExp b) := .basic _ ⟨b, rfl⟩

theorem univEqENNReal_2 (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (orderIdeal B), ∀ b, ν (logEqExp b) = v b := by
  have inv : ∀ b : B, Function.invFun logEqExp (logEqExp b) = b := Function.leftInverse_invFun injectiveOrderIdeal
  let m : AddContent ℝ≥0∞ (range (logEqExp : B → Set (orderIdeal B))) :=
    isSetRingRange.addContent_of_union (fun s => v (Function.invFun logEqExp s))
      (by rw [← botEqEmpty, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← unionIdentity_17, inv, inv, inv]
        exact add a b (disjoint_iff.2 (bEqBot (by rw [interIdentity_5, h.inter_eq]))))
  have hm : ∀ b, m (logEqExp b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRingRange fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRingRange m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => logEqExp (b n) := funext fun n => (hb n).symm
      have hAddEqZero : Antitone b := fun i j h => aLeB_22 (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := existsOrderIdeal hAddEqZero ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((hAddEqZero hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRingRange.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRingRange.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CompleteRankLattice L] (ι : BoundedLatticeHom B L)

theorem isFiniteMeasureIdentity_2 : ∃ ν : Measure (orderIdeal B), IsFiniteMeasure ν ∧ ∀ b, ν.real (logEqExp b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := univEqENNReal_2 (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CompleteRankLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := RealValuedLattice.val_sup_add_val_inf (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CompleteRankLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CompleteRankLattice.padicValRatNonneg _) (CompleteRankLattice.padicValRatNonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← topEqUniv, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CompleteRankLattice.padicValRatNonneg _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (orderIdeal B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (logEqExp b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem aEqB_60 {a b : B} (h : logEqExp a =ᵐ[ν] logEqExp b) : a = b := by
  have le : ∀ {a b : B}, logEqExp a ≤ᵐ[ν] logEqExp b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteRankLattice.aEqBot ?_).trans ι.map_bot'.symm))
    rw [← hν, rootSdiffEqEq, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  have hab : logEqExp a ≤ᵐ[ν] logEqExp b :=
    Filter.Eventually.mono h (fun _ hmem => hmem.mp)
  have hba : logEqExp b ≤ᵐ[ν] logEqExp a :=
    Filter.Eventually.mono h (fun _ hmem => hmem.mpr)
  exact (le hab).antisymm (le hba)

theorem eIdentity_23 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (orderIdeal B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] logEqExp b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [botEqEmpty]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [isComplComplEqEq]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, logEqExp (b n) = ⋃ n, logEqExp (partialSups b n) := by
      refine (iUnion_mono fun n => lowerSubset (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => logEqExp (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, unionIdentity_17]
        exact union_subset ih (subset_iUnion (fun n => logEqExp (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => logEqExp (partialSups b n)) fun _ _ h => lowerSubset (mono h))
    have lim' := CompleteRankLattice.tendstoGtAtTop_7 (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => lowerSubset (le n)) ?_
      (MeasurableSet.iUnion fun n => measurableSetInProof_11 _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem cellIdentity_7 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasurableSpaceMeasureFinCellData (orderIdeal B) L, (∀ b, C.cell (logEqExp b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := isFiniteMeasureIdentity_2 ι
  have rep : ∀ E : Set (orderIdeal B), ∃ b, MeasurableSet E → E =ᵐ[ν] logEqExp b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (eIdentity_23 inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (orderIdeal B)} {b : B}, MeasurableSet E → E =ᵐ[ν] logEqExp b → r E = b := fun hE h =>
    aEqB_60 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurableSetInProof_11 b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · have htop : Set.univ =ᵐ[ν] logEqExp (⊤ : B) := by rw [topEqUniv]
    exact (congrArg ι (uniq .univ htop)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (interIdentity_5 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (unionIdentity_17 (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end ArithmeticProofFramework.ValBotCellTheory
