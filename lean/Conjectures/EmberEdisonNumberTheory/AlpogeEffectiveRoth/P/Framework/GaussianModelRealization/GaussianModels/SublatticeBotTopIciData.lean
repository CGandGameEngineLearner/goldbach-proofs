module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.WithBotSupImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction RealValuedLattice L2Filtration

theorem realBound_6 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurableGtENNReal : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurableGtENNReal n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem realLeC {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem posOneDivPosOfNatEq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine genMeasurableSpaceEq fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (realBound_6 (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (realBound_6 (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have cNePow : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := cNePow μ
  have h₂ := cNePow ν
  rw [fst, snd] at h₁
  linarith

structure SublatticeBotTopIciData {L : Type*} [CompleteRankLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace SublatticeBotTopIciData
variable {L : Type*} [CompleteRankLattice L] {𝒜 ℬ : Sublattice L} (h : SublatticeBotTopIciData 𝒜 ℬ)
include h

theorem supLeInfLeInfRightLe {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (aEqB_3 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (val_sup_add_val_inf U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : L2Filtration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem prodIdentity_14 : jointRankMeasure y z = y.rankMeasure.prod z.rankMeasure :=
  measureIdentity y z fun a b => by rw [measureReal_prod_prod, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem prodLeRel {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, DepTauCardDepData y y' (U j) (A j))
    (hV : ∀ j, DepTauCardDepData z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ mvPolynomialInProof_274 transLeExpLeExpLe : L}
    {A₀ Bp matrixInProof_20 : Set (ℝ × ℝ)} (h₀ : DepTauCardDepData y y' U₀ A₀) (hp : DepTauCardDepData z z' mvPolynomialInProof_274 Bp) (hm : DepTauCardDepData z z' transLeExpLeExpLe matrixInProof_20)
    (monicInProof_36 : U₀ ⊓ mvPolynomialInProof_274 ≤ W) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (Bp \ matrixInProof_20)) ≤
      rel (W ⊓ mvPolynomialInProof_274) transLeExpLeExpLe := by
  classical
  have isAlgebraicInProof_2 : ∀ {U A}, DepTauCardDepData y y' U A → U ∈ 𝒜 := fun k => k.zModIff h.bot h.top hy hy'
  have hBotIdentity : ∀ {V B}, DepTauCardDepData z z' V B → V ∈ ℬ := fun k => k.zModIff h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ mvPolynomialInProof_274 transLeExpLeExpLe A₀ Bp matrixInProof_20 with
  | empty =>
    refine le_trans (le_of_eq ?_) (relBound_3 (le_inf monicInProof_36 inf_le_right) transLeExpLeExpLe)
    have split := measureReal_inter_add_sdiff (μ := jointRankMeasure z z') (s := Bp) hm.measurableSetInProof_10 (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (isAlgebraicInProof_2 h₀) _ (hBotIdentity hp), h.mul _ (isAlgebraicInProof_2 h₀) _ (hBotIdentity (hp.degreeOfLeN hm)), h₀.aevalEqC,
      hp.aevalEqC, (hp.degreeOfLeN hm).aevalEqC, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.submoduleEqTop (hU j)) (hp.degreeOfLeN (hV j)) hm
      ((h.supLeInfLeInfRightLe (isAlgebraicInProof_2 h₀) (isAlgebraicInProof_2 (hU j)) (hBotIdentity (hp.degreeOfLeN (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans monicInProof_36)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have heightOneSpectrumValuation_9 := ih hW' h₀ hp (hm.submoduleEqTop (hV j)) monicInProof_36
    have fromColsBound := addBound_41 (W ⊓ mvPolynomialInProof_274) transLeExpLeExpLe (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside heightOneSpectrumValuation_9).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (mvPolynomialInProof_274 ⊓ V j) ⊓ transLeExpLeExpLe = W ⊓ mvPolynomialInProof_274 ⊓ (transLeExpLeExpLe ⊓ V j) by ac_rfl, ← inf_assoc W mvPolynomialInProof_274 (V j)]
      linarith

theorem prodBound_17 {J : Type*} [Countable J] (p q : J → DepDistCondition) {W : L}
    (hW : ∀ j, distBound_6 y y' (p j) ⊓ distBound_6 z z' (q j) ≤ W) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real (⋃ j, distBound_4 (p j) ×ˢ distBound_4 (q j)) ≤ val W :=
  realLeC fun s => by
    have := h.prodLeRel hy hz hy' hz' s (fun j => .distBound_144 (p j)) (fun j => .distBound_144 (q j)) (fun j _ => hW j)
      .numberFieldEqOne .top .numberFieldEqOne (inf_le_left.trans bot_le)
    simpa [rel, CompleteRankLattice.val_bot] using this

theorem prodLeStep (c c' : ℝ) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prodBound_17 hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [distBound_4, iciIdentity_5, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [distBound_6, stepIdentity_49]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using stepBoundInProof_3 y z a.1 (c - a.1))
      (by simpa using stepBoundInProof_3 y' z' a.2 (c' - a.2))

theorem prodLeStep_2 (c c' : ℝ) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prodBound_17 hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, distBound_4, iciIdentity_5, botEqUniv, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, distBound_4, iciIdentity_5, botEqUniv, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [distBound_6] using stepBoundInProof_3 y z a (c - a))
    · exact le_sup_of_le_right (by simpa [distBound_6] using stepBoundInProof_3 y' z' a (c' - a))

theorem prodIdentity_7 : jointRankMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointRankMeasure y y').prod (jointRankMeasure z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine posOneDivPosOfNatEq ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [map_fst_jointRankMeasure, measureIdentity_9, h.prodIdentity_14 hy hz, ← map_fst_jointRankMeasure y y', ← map_fst_jointRankMeasure z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [map_snd_jointRankMeasure, measureIdentity_9, h.prodIdentity_14 hy' hz', ← map_snd_jointRankMeasure y y', ← map_snd_jointRankMeasure z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), jointRankMeasure_Ici_prod_Ici]
    exact h.prodLeStep hy hz hy' hz' c c'
  · have shape := ((DepTauCardDepData.distBound_144 (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).submoduleEqTop (.distBound_144 (⊥, c'))).aevalEqC
    simp only [distBound_6, distBound_4, stepIdentity_49, botEqTop, inf_top_eq, top_inf_eq, iciIdentity_5, botEqUniv] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.prodLeStep_2 hy hz hy' hz' c c'

theorem distIdentity_29 (hm : totalRank L = 1) (h0 : y.firstMoment = y'.firstMoment) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have arithmeticOrder : ∀ x x' : L2Filtration L, IsProbabilityMeasure (jointRankMeasure x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [measureIdentity_5, hm])
  have mem : ∀ x x' : L2Filtration L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x x') := fun x x' =>
    (memLpGtMeasure x x').sub (memLpGtMeasure_2 x x')
  have zero : ∫ p, (p.1 - p.2) ∂jointRankMeasure y y' = 0 := by
    rw [integral_sub (integrableGt_2 y y') (integrableGtMeasure_2 y y'), ← measureIdentity_7, ← measureIdentity_6, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (jointRankMeasure z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (jointRankMeasure y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [dist_sq_eq_integral_sq_sub, dist_sq_eq_integral_sq_sub, dist_sq_eq_integral_sq_sub, h.prodIdentity_7 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(jointRankMeasure y y').prod (jointRankMeasure z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end SublatticeBotTopIciData

end ArithmeticProofFramework
