module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem relBound_10 (a b : L) : rel a b ≤ rankDistance a b := sub_le_sub_right (strictMonotoneLe_2 le_sup_left) _

theorem relBound_42 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relEqZero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (relBound_13 _ _ _).trans (add_le_add le_rfl ih)
end RealValuedLattice

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

structure LowStepFtopData (x : L2Filtration L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem lowIteEqLeft (x : L2Filtration L) (R : ℝ≥0) : LowStepFtopData (x.truncate R) R where
  low a ha := by rw [stepIdentity, ite_eq_left ha]
  high a ha := by
    rw [stepIdentity, ite_eq_right ha.not_ge, ite_eq_right]
    exact fun h => by linarith [R.coe_nonneg]

theorem stepIdentity_19 {x : L2Filtration L} (hx : (range x.step).Finite) (a : ℝ) : ∃ b < a, x.step b = x.step a := by
  obtain ⟨b, hb, hminImpl⟩ := Set.Finite.exists_minimalFor' x.step (Iio a) (hx.subset (image_subset_range _ _))
    ⟨a - 1, by simp⟩
  refine ⟨b, hb, le_antisymm ?_ (x.anti (le_of_lt hb))⟩
  rw [x.left a]
  refine le_iInf₂ fun c hc => ?_
  rcases le_total b c with h | h
  · exact hminImpl hc (x.anti h)
  · exact x.anti h

theorem integrableOnGtIoi {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have hvImpl : Antitone fun a => val (s a) := fun a b h => strictMonotoneLe_2 (anti h)
  have hI : IntegrableOn (fun a => val (s a)) (Icc (-|R|) |R|) := (hvImpl.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hR := le_abs_self R
  constructor
  · refine (hI.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
    have : |R| < a := by
      by_contra h
      exact ha.2 ⟨by linarith [abs_nonneg R, mem_Ioi.1 ha.1], not_lt.1 h⟩
    rw [high a (hR.trans_lt this), CompleteRankLattice.val_bot, mul_zero]
  · have hI' : IntegrableOn (fun a => totalRank L - val (s a)) (Icc (-|R|) |R|) :=
      (integrableOn_const measure_Icc_lt_top.ne).sub hI
    refine (hI'.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
    have : a < -|R| := by
      by_contra h
      exact ha.2 ⟨not_lt.1 h, by linarith [abs_nonneg R, mem_Iio.1 ha.1]⟩
    rw [low a (by linarith), totalRank, sub_self, mul_zero]

theorem stepGt_20 {x : L2Filtration L} (hx : (range x.step).Finite) {R : ℝ} (hR : LowStepFtopData x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : IsL2Filtration fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrableOnGtIoi anti low high).1, (integrableOnGtIoi anti low high).2⟩
  obtain ⟨b, hb, e⟩ := stepIdentity_19 hx a
  exact iInf₂_le_of_le b hb (congrArg f e).le

theorem iocBound_4 {x y : L2Filtration L} {R ε : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    integratedRelativeRank x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  have hε : 0 ≤ ε := (relNonneg _ _).trans (h 0)
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    calc integratedRelativeRank x y r ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a := by
          refine integral_mono_of_nonneg (.of_forall fun a => relNonneg _ _)
            ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
            (.of_forall fun a => ?_)
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact (relBound _ (y.anti (by linarith))).trans (h a)
          · rw [indicator_of_notMem ha]
            refine (relEqZero ?_).le
            rcases le_or_gt a (-R) with h₁ | h₁
            · rw [hy.low (a - r) (by linarith)]; exact le_top
            · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]; exact bot_le
      _ = 2 * R * ε := by
          rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
  · have hNot : r ∉ Ioc (0 : ℝ) (2 * R) := fun h => (mem_Ioc.mp h).2.not_gt hr'
    rw [indicator_of_notMem hNot]
    refine (integral_eq_zero_of_ae (.of_forall fun a => relEqZero ?_)).le
    rcases le_or_gt a R with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]; exact le_top
    · rw [hx.high a h₁]; exact bot_le

theorem valueNonneg_34 (x y : L2Filtration L) (r : ℝ) : 0 ≤ integratedRelativeRank x y r := integral_nonneg fun _ => relNonneg _ _

theorem distBound_35 {x y : L2Filtration L} {R ε : ℝ} (hR : 0 ≤ R) (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * ε) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hε : 0 ≤ ε := (relNonneg _ _).trans (h 0)
  rw [distEqIoi]
  refine Real.sqrt_le_sqrt ?_
  calc 2 * ∫ r in Ioi (0:ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r)
      ≤ 2 * ∫ r in Ioi (0:ℝ), 2 * (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun r => add_nonneg (valueNonneg_34 _ _ _) (valueNonneg_34 _ _ _)) (hi.const_mul 2).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)) zero_le_two
        have h₁ := iocBound_4 hx hy h hr
        have h₂ := iocBound_4 hy hx h' hr
        dsimp only
        linarith
    _ = 16 * R ^ 2 * ε := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

theorem tendstoGtDist_2 (x : L2Filtration L) : Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLpInProof x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← distEqMax, Real.sqrt_sq dist_nonneg]

theorem rangeInlBound (x : L2Filtration L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.discretize δ θ hδ).truncate R).step).Finite := by
  refine (((finite_Icc ⌈(-R - θ) / δ⌉ ⌈(R - θ) / δ⌉).image fun k : ℤ => x.step (θ + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [stepIdentity]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem rangeStrictBound (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : L2Filtration L) (R : ℝ≥0), (range y.step).Finite ∧ LowStepFtopData y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendstoGtDist_2 x).eventually_lt_const (half_pos hε)).exists
  have hm : 0 < √(totalRank L) + 1 := by positivity
  have hδ : 0 < ε / 2 / (√(totalRank L) + 1) := by positivity
  refine ⟨(x.discretize _ 0 hδ).truncate n, n, rangeInlBound x 0 hδ n, lowIteEqLeft _ _, ?_⟩
  have h₁ := dist_triangle x (x.truncate n) ((x.discretize _ 0 hδ).truncate n)
  have h₂ := (lipschitzWithGtLam (L := L) n).dist_le_mul x (x.discretize _ 0 hδ)
  have h₃ := distLeMul (θ := 0) hδ x
  have h₄ : ε / 2 / (√(totalRank L) + 1) * √(totalRank L) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

theorem monotoneEqRel {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rankDistance a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  have hcard : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hs⟩)
  have hε' : 0 < ε / s.card := by positivity
  have isOpenMemTarget : ∀ a, ∃ b ∈ 𝒟, rankDistance a b ≤ ε / s.card ∧ (a = ⊤ → b = ⊤) ∧ (a = ⊥ → b = ⊥) := fun a => by
    by_cases h : a = ⊤ ∨ a = ⊥
    · exact ⟨a, by rcases h with rfl | rfl <;> assumption, by rw [valueEqZero_30]; exact hε'.le, id, id⟩
    · obtain ⟨b, hb, hab⟩ := dense a _ hε'
      exact ⟨b, hb, hab.le, fun e => absurd (.inl e) h, fun e => absurd (.inr e) h⟩
  choose w hw mulIdentity_9 submoduleInProof_169 mulIdentitySubmodule using isOpenMemTarget
  refine ⟨fun a => (s.filter (· ≤ a)).sup w, fun a b h => Finset.sup_mono fun c hc => ?_, ?_, ?_, fun a => ?_,
    fun a ha => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans h⟩
  · exact top_le_iff.1 ((submoduleInProof_169 ⊤ rfl).ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_rfl⟩)))
  · exact le_bot_iff.1 (Finset.sup_le fun c hc => (mulIdentitySubmodule c (le_bot_iff.1 (Finset.mem_filter.1 hc).2)).le)
  · exact Finset.sup_induction bot (fun a ha b hb => sup a ha b hb) fun c _ => hw c
  · calc rel a ((s.filter (· ≤ a)).sup w) ≤ rel a (w a) :=
          relBound a (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ ε / s.card := (relBound_10 _ _).trans (mulIdentity_9 a)
      _ ≤ ε := div_le_self hε.le hcard
  · calc rel ((s.filter (· ≤ a)).sup w) a ≤ ∑ c ∈ s.filter (· ≤ a), rel (w c) a := relBound_42 _ _ _
      _ ≤ ∑ c ∈ s.filter (· ≤ a), ε / s.card := Finset.sum_le_sum fun c hc =>
          (relBound _ (Finset.mem_filter.1 hc).2).trans ((relBound_10 _ _).trans (supCommInfCommEq c _ ▸ mulIdentity_9 c))
      _ ≤ ∑ _c ∈ s, ε / s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε'.le
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem denseMembership {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rankDistance a b < ε) :
    Dense {y : L2Filtration L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, R, hy, hR, hxy⟩ := rangeStrictBound x (half_pos hε)
  have hpos : 0 < 16 * (R : ℝ) ^ 2 + 1 := by positivity
  have hη : 0 < (ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2 + 1) := by positivity
  obtain ⟨f, mono, ftop, isForm_5, hf, isOpenMemTarget⟩ := monotoneEqRel top bot sup dense hy.toFinset
    (hy.mem_toFinset.2 ⟨-R, hR.low _ le_rfl⟩) hη
  let z : L2Filtration L := ofIsL2Filtration _ (stepGt_20 hy hR mono ftop isForm_5)
  have hz : LowStepFtopData z R := ⟨fun a ha => (congrArg f (hR.low a ha)).trans ftop,
    fun a ha => (congrArg f (hR.high a ha)).trans isForm_5⟩
  have hyz : dist y z ≤ ε / 2 := by
    refine (distBound_35 R.coe_nonneg hR hz (fun a => (isOpenMemTarget _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).1)
      fun a => (isOpenMemTarget _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).2).trans (Real.sqrt_le_iff.2 ⟨(half_pos hε).le, ?_⟩)
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (ε / 2)]
  refine ⟨z, ?_, (hy.image f).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => hf _⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [dist_triangle x y z]

theorem stepMemSInf (x y : L2Filtration L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, by rw [stepEqIcc, sInf_image]⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)

theorem rangeStep_4 {x y : L2Filtration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  ((((hx.image2 _ hy).powerset.image _).powerset).image _).subset (range_subset_iff.2 (stepMemSInf x y))

theorem stepMembership {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : L2Filtration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have fin := hx.image2 (· ⊓ ·) hy
  have relBound_6 : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := inf {x.step a, y.step b} (toFinite _) (insert_subset (hx' a) (singleton_subset_iff.2 (hy' b)))
    rwa [sInf_pair] at this
  obtain ⟨s, hs, e⟩ := stepMemSInf x y c
  rw [← e]
  refine inf s ((fin.powerset.image _).subset hs) fun b hb => ?_
  obtain ⟨t, ht, rfl⟩ := hs hb
  exact sup t (fin.subset ht) (Subset.trans ht relBound_6)

end L2Filtration

end ArithmeticProofFramework
