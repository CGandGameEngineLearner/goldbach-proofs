module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IUnionIicEqIioOfLtOfTendstoSumTheory
open ArithmeticProofFramework.ResidueGeometry

section PlaceSumIdentityCondition
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem rangeIdentity_100 (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurableSetInProof_9 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [rangeIdentity_100]
  exact .iUnion fun k => hm k

theorem summableGtReal (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData X L)

theorem cellBound_3 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := by
  apply C.cellBound hE hF
  exact Filter.Eventually.of_forall fun x hx => h (show x ∈ E from hx)

theorem cellIdentity_12 {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cellEqBot]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cellIdentity_2 fun n => hE (g n)

theorem cellIdentity_4 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cellBound_3 C (hm k) (measurableSetInProof_9 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [rangeIdentity_100, cellIdentity_12 C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem cellEqTop (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.hCellEqTop] using (cellIdentity_4 C hm hc Set.univ).symm

theorem tendstoGtCell (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have measurableGtENNReal := measurableSetInProof_9 hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    cellBound_3 C (measurableGtENNReal _) (measurableGtENNReal _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.hCellEqTop, ← top_le_iff, ← cellEqTop C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (CompleteRankLattice.tendstoGtAtTop_7 mono).const_sub (C.ν.real Set.univ)
  rw [top, C.hCellEqReal _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.hCellEqReal _ (measurableGtENNReal _), C.hCellEqReal _ (measurableGtENNReal _).compl, measureReal_compl (measurableGtENNReal _)]
end PlaceSumIdentityCondition

theorem genMeasurableSpace {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have measurableGtENNReal : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E measurableGtENNReal fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (measurableGtENNReal n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [CompleteRankLattice L]

theorem cellIdentity_6 {C C' : MeasurableSpaceMeasureFinCellData ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  genMeasurableSpace (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cellEqBot, C'.cellEqBot])
    (by rw [C.hCellEqTop, C'.hCellEqTop])
    (fun E hE h => by rw [C.cellIdentity_2 hE, C'.cellIdentity_2 hE, iSup_congr h])
    (fun E hE h => by rw [C.cellIdentity hE, C'.cellIdentity hE, iInf_congr h]) hE

theorem cellIdentity_5 (C : MeasurableSpaceMeasureFinCellData ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cellBound_3 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cellIdentity_2 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e φ : M.toSubmoduleSystem.subalgebraEnd}

theorem leAntisymmSubmoduleSystemEq {a : K} (ha : a ≠ 0) (φ : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (a • φ) = integrableGtNorm φ :=
  le_antisymm (SubmoduleSystem.Sub.smulMemLe a φ ⊤)
    ((congrArg integrableGtNorm (inv_smul_smul₀ ha φ)).ge.trans (SubmoduleSystem.Sub.smulMemLe a⁻¹ (a • φ) ⊤))

theorem uEqV_3 {J : Type} {π : J → M.toSubmoduleSystem.subalgebraEnd} (top : ⨆ j, integrableGtNorm (π j) = ⊤) {u v : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← botIff, integrableGtNorm, ← top, FiniteMassSubmoduleSystem.subIdentity_11]
  exact iSup_eq_bot.2 fun j => by rw [← mulIdentity_48, sub_mul, h, sub_self, botIff]

theorem tBound_5 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toSubmoduleSystem.subalgebraEnd}
    (lim : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.subInProof_3 (ψ n) ≤ T) : S.subInProof_3 φ ≤ T := by
  refine FiniteMassSubmoduleSystem.aLeB_4 (T := fun n => integrableGtNorm (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (SubmoduleSystem.Sub.addBound_11 _ _ S).trans (sup_le_sup (h n) (submoduleSystemSubLe _ S))

theorem commuteInProof_8 (he : e * e = e) (h₁ : Stab φ (integrableGtNorm e)) (h₂ : Stab φ (integrableGtNorm (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (mulIff he).1 ((mulIdentity_48 φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (mulIff (IsIdempotentElem.one_sub he)).1 ((mulIdentity_48 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem stabInProof_15 (h : Commute e φ) : Stab φ (integrableGtNorm e) := by
  rw [Stab, ← mulIdentity_48, ← h.eq]
  exact mulBoundInProof_24 e φ

theorem stabCell (C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine genMeasurableSpace (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cellEqBot]
    exact (SubmoduleSystem.Sub.subEqBot_5 φ).le
  · rw [C.hCellEqTop]
    exact le_top
  · rw [C.cellIdentity_2 hE, Stab, FiniteMassSubmoduleSystem.subIdentity_11]
    exact iSup_mono h
  · rw [C.cellIdentity hE]
    exact le_iInf fun n => (SubmoduleSystem.Sub.monotoneLLe φ (iInf_le _ n)).trans (h n)

end ArithmeticProofFramework.PrimePowerModules.IUnionIicEqIioOfLtOfTendstoSumTheory
