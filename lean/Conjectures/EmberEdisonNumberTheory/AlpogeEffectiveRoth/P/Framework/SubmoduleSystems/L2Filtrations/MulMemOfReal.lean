module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem realIdentity_5 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CompleteRankLattice.tendstoGtAtTop_7 hu)

theorem realIdentity_12 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CompleteRankLattice.tendstoGtAtTop_6 hu)
end Limits

def distBound_4 (x y : L2Filtration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : L2Filtration L)

theorem antitoneDistBound : Antitone (distBound_4 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem realEqDistBound (p : ℝ × ℝ) : (jointRankMeasure x y).real (Ici p) = val (distBound_4 x y p) := by
  rw [distBound_4, ← jointRankMeasure_Ici_prod_Ici, Ici_prod_Ici]

theorem distBoundEqSup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    distBound_4 x y p ⊓ s.sup (fun i => distBound_4 x y (f i)) = s.sup fun i => distBound_4 x y (p ⊔ f i) := by
  classical
  have h := supIdentity_5 x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem realEqSup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => distBound_4 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s _ ih =>
    have measurableGtENNReal := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have cNePow := RealValuedLattice.val_sup_add_val_inf (distBound_4 x y (f j)) (s.sup fun i => distBound_4 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at measurableGtENNReal
    rw [distBoundEqSup] at cNePow
    rw [ih, ih, realEqDistBound] at measurableGtENNReal
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem realEqDistBound_2 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, distBound_4 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine realIdentity_5 (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [realEqSup, Finset.sup_eq_iSup]

theorem realEqDistBound_3 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (jointRankMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, distBound_4 x y (f i)) ⊓ ⨆ k, distBound_4 x y (g k)) := by
  have measurableGtENNReal := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have cNePow := RealValuedLattice.val_sup_add_val_inf (⨆ i, distBound_4 x y (f i)) (⨆ k, distBound_4 x y (g k))
  have both := realEqDistBound_2 x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, realEqDistBound_2, realEqDistBound_2] at measurableGtENNReal
  linarith

theorem distBoundEqStep (a : ℝ) : ⨆ n : ℕ, distBound_4 x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [distBound_4]
  rw [← CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le, top, inf_top_eq]

theorem iciIdentity_7 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def HermiteCondition (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (HermiteCondition c) := Subtype.countable

def HermiteCondition.mvPolynomialEqAeval {c : ℝ} (q : HermiteCondition c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem valuationLtOne_12 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : HermiteCondition c, q.mvPolynomialEqAeval ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem iciEqAdd (c : ℝ) : ⋃ q : HermiteCondition c, Ici q.mvPolynomialEqAeval = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), valuationLtOne_12⟩

def mulMemOfReal (c : ℝ) : L := ⨆ q : HermiteCondition c, distBound_4 x y q.mvPolynomialEqAeval

theorem distBoundBound_4 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : distBound_4 x y p ≤ mulMemOfReal x y c :=
  (valuationLtOne_12 h).elim fun q hq => le_iSup_of_le q (antitoneDistBound x y hq)

theorem antitoneInProof_15 : Antitone (mulMemOfReal x y) := fun _ _ h => iSup_le fun q => distBoundBound_4 x y (h.trans_lt q.2)

theorem realEqStep_5 (a c : ℝ) :
    (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ mulMemOfReal x y c) := by
  rw [← iciIdentity_7, ← iciEqAdd, realEqDistBound_3, distBoundEqStep, mulMemOfReal]

theorem stepEqIio_4 (c : ℝ) : (convolution x y).step c = ⨅ c' : Iio c, mulMemOfReal x y c' := by
  rw [stepEqIio_2, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => distBoundBound_4 x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.mvPolynomialEqAeval.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem evalIffEqMeasure : jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) :=
  measureIdentity _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), stepEqIio_4, inf_iInf,
      ← realIdentity_12 (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (antitoneInProof_15 x y (Subtype.coe_le_coe.2 l))) fun c' => realEqStep_5 x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem addIdentity_60 : (convolution x y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointRankMeasure x (convolution x y), evalIffEqMeasure, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
