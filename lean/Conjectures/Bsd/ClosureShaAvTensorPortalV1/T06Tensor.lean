import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T04Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T05Tensor
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Tiles

variable {X : Type*} [Flags X] [CutTheory X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c) {x y : X}
include h

lemma total : μ.real univ = c * rate X := by
  rw [← measureReal_congr h.seen_top, h.mass h.top_mem, ← total_obj (X := X)]
  rfl

omit [CutTheory X] in
lemma ae_eq (hx : x ∈ supported D) {f : (X → ℝ) → ℝ}
    (k : ∀ t : ℝ, seen (cut x t) =ᵐ[μ] {ω | t ≤ f ω}) :
    ∀ᵐ ω ∂μ, ω x = f ω := by
  have p : ∀ᵐ ω ∂μ, ∀ t : ℚ, (t : ℝ) ≤ ω x ↔ t ≤ f ω :=
    ae_all_iff.mpr fun t => (h.seen_cut hx t).symm.trans (k t)
  filter_upwards [p] with ω hw
  apply le_antisymm
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mp hq'.le)
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mpr hq'.le)

lemma ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0 := by
  apply h.ae_eq h.zero_supported
  intro t
  rw [cut_zero]
  split_ifs with ht
  · simpa [ht] using h.seen_top
  · simpa [ht] using h.seen_bot

lemma ae_shift (hx : x ∈ supported D) (s : ℝ) :
    ∀ᵐ ω ∂μ, ω (shift x s) = ω x + s := by
  apply h.ae_eq (h.shift_supported hx s)
  intro t
  rw [cut_shift]
  simpa only [sub_le_iff_le_add] using h.seen_cut hx (t - s)

lemma ae_anchor (s : ℝ) : ∀ᵐ ω ∂μ, ω (anchor s) = s := by
  filter_upwards [h.ae_shift h.zero_supported s, h.ae_zero] with ω hw h0
  simpa [anchor, h0] using hw

lemma ae_dil (hx : x ∈ supported D) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω (dil s x) = s * ω x := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [dil_zero_left] using h.ae_zero
  apply h.ae_eq (h.dil_supported hx s)
  intro t
  rw [cut_dil hs]
  simpa only [div_le_iff₀' hs] using h.seen_cut hx (t / s)

lemma ae_inf (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y) := by
  apply h.ae_eq (h.inf_supported hx hy)
  intro t
  rw [cut_inf]
  refine (h.seen_inf (hx t) (hy t)).trans ?_
  simp only [le_min_iff]
  exact (h.seen_cut hx t).inter (h.seen_cut hy t)

lemma ae_sup (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y) := by
  apply h.ae_eq (h.sup_supported hx hy)
  intro t
  rw [cut_sup]
  refine (h.seen_sup (hx t) (hy t)).trans ?_
  simp only [le_max_iff]
  exact (h.seen_cut hx t).union (h.seen_cut hy t)

lemma ae_ind {U} (hu : U ∈ D) :
    ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1 := by
  classical
  have k : ∀ᵐ ω ∂μ, ω (ind U) = if ω ∈ seen U then 1 else 0 := by
    apply h.ae_eq (h.ind_supported hu)
    intro t
    filter_upwards [h.seen_bot, h.seen_top] with ω hb ht
    rw [cut_ind]

    have : ω ∉ seen (⊥ : Obj X) := hb.not.mpr id
    have : ω ∈ seen (⊤ : Obj X) := ht.mpr trivial
    split_ifs <;> grind
  filter_upwards [k] with ω hw
  split_ifs at hw <;> simp [hw]

variable [LawTheory X]

lemma map_eval (hx : x ∈ supported D) :
    μ.map (fun ω => ω x) = c.toNNReal • displ 0 x := by
  have := h.finite
  apply Measure.ext_of_Ici
  intro a
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := _ • _),
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.nonneg, tail_displ,
    map_measureReal_apply (measurable_pi_apply _) measurableSet_Ici]
  change ENNReal.ofReal (μ.real {ω | a ≤ ω x}) = _
  rw [← measureReal_congr (h.seen_cut hx a), h.mass (hx a)]

lemma lp (hx : x ∈ supported D) : MemLp (fun ω => ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable]
  have k : Integrable (fun t => t ^ 2) (μ.map (fun ω => ω x)) := by
    rw [h.map_eval hx]
    exact (displ_sq ..).smul_measure_nnreal
  exact k.comp_measurable (measurable_pi_apply _)

lemma integrable (hx : x ∈ supported D) : Integrable (fun ω => ω x) μ := by
  have := h.finite
  exact (h.lp hx).integrable (by norm_num)

lemma mean (hx : x ∈ supported D) : (∫ ω, ω x ∂μ) = c * len x := by
  have k := integral_map (μ := μ) (measurable_pi_apply x).aemeasurable
    (measurable_id'.aestronglyMeasurable)
  rw [h.map_eval hx, integral_smul_nnreal_measure, displ_mean] at k
  simpa [NNReal.smul_def, h.nonneg, len_zero] using k.symm

variable [StrikeAPI]

lemma map_diff (hx : x ∈ supported D) (hy : y ∈ supported D) :
    μ.map (fun ω => ω y - ω x) = c.toNNReal • displ x y := by
  have := h.finite
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine strike_ext ((integrable_map_measure measurable_id'.aestronglyMeasurable
    k.aemeasurable).mpr ((h.integrable hy).sub (h.integrable hx)))
    (displ_int x y).smul_measure_nnreal fun s => ?_
  rw [strike, strike, integral_map k.aemeasurable (by fun_prop), integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ h.nonneg, smul_eq_mul, ← strike, displ_call]
  have hw := h.shift_supported hx s
  have hz := h.inf_supported hy hw
  rw [call, gap_eq, mul_sub, ← h.mean hy, ← h.mean hz,
    ← integral_sub (h.integrable hy) (h.integrable hz)]
  apply integral_congr_ae
  filter_upwards [h.ae_inf hy hw, h.ae_shift hx s] with ω hi hs
  rw [hi, hs]
  grind

lemma second (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, (ω y - ω x) ^ 2 ∂μ) = c * dist x y ^ 2 := by
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) := by fun_prop
  have g := integral_map (μ := μ) k.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [h.map_diff hx hy, integral_smul_nnreal_measure, displ_area, area_bt] at g
  simpa [NNReal.smul_def, h.nonneg] using g.symm

lemma sq (hx : x ∈ supported D) :
    (∫ ω, ω x ^ 2 ∂μ) = c * size x ^ 2 := by
  rw [← dist_origin_left, ← h.second h.zero_supported hx]
  apply integral_congr_ae
  filter_upwards [h.ae_zero] with ω hw
  simp [hw]

omit [StrikeAPI] in
lemma integrable_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    Integrable (fun ω => ω x * ω y) μ := (h.lp hx).integrable_mul (h.lp hy)

lemma integral_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, ω x * ω y ∂μ) = c * pair x y := by
  have e := h.second hx hy
  have ix := (h.lp hx).integrable_sq
  have iy := (h.lp hy).integrable_sq
  have ixy := (h.integrable_mul hx hy).const_mul 2
  erw [show (fun ω : X → ℝ => (ω y - ω x) ^ 2) =
      fun ω => (ω x ^ 2 + ω y ^ 2) - 2 * (ω x * ω y) from funext fun ω => by ring,
    integral_sub (ix.add iy) ixy, integral_add ix iy, integral_const_mul,
    h.sq hx, h.sq hy] at e
  rw [pair]
  linarith

lemma ae_cadd (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y := by
  let f (ω : X → ℝ) := ω (cadd x y) - (ω x + ω y)
  have hz := h.cadd_supported hx hy
  have k {w : X} (hw : w ∈ supported D) :
      (∫ ω, f ω * ω w ∂μ) = c * (pair (cadd x y) w - (pair x w + pair y w)) := by
    have hfun : (fun ω => f ω * ω w) = fun ω => ω (cadd x y) * ω w - (ω x * ω w + ω y * ω w) :=
      funext fun ω => by dsimp [f]; ring
    calc ∫ ω, f ω * ω w ∂μ
        = ∫ ω, ω (cadd x y) * ω w - (ω x * ω w + ω y * ω w) ∂μ := by rw [hfun]
      _ = (∫ ω, ω (cadd x y) * ω w ∂μ) - ∫ ω, ω x * ω w + ω y * ω w ∂μ :=
          integral_sub (h.integrable_mul hz hw) ((h.integrable_mul hx hw).add (h.integrable_mul hy hw))
      _ = (∫ ω, ω (cadd x y) * ω w ∂μ) - ((∫ ω, ω x * ω w ∂μ) + ∫ ω, ω y * ω w ∂μ) := by
          rw [integral_add (h.integrable_mul hx hw) (h.integrable_mul hy hw)]
      _ = c * (pair (cadd x y) w - (pair x w + pair y w)) := by
          rw [h.integral_mul hz hw, h.integral_mul hx hw, h.integral_mul hy hw]; ring
  have pf : MemLp f 2 μ := (h.lp hz).sub ((h.lp hx).add (h.lp hy))
  have i {w : X} (hw : w ∈ supported D) : Integrable (fun ω => f ω * ω w) μ :=
    pf.integrable_mul (h.lp hw)
  have nz : (∫ ω, (f ω) ^ 2 ∂μ) = 0 := by
    have hfun : (fun ω => (f ω) ^ 2) = fun ω => f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y) :=
      funext fun ω => by dsimp [f]; ring
    calc ∫ ω, (f ω) ^ 2 ∂μ
        = ∫ ω, f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y) ∂μ := by rw [hfun]
      _ = (∫ ω, f ω * ω (cadd x y) ∂μ) - ∫ ω, f ω * ω x + f ω * ω y ∂μ :=
          integral_sub (i hz) ((i hx).add (i hy))
      _ = (∫ ω, f ω * ω (cadd x y) ∂μ) - ((∫ ω, f ω * ω x ∂μ) + ∫ ω, f ω * ω y ∂μ) := by
          rw [integral_add (i hx) (i hy)]
      _ = 0 := by
          rw [k hx, k hy, k hz, pair_comm x (cadd x y), pair_comm y (cadd x y),
            pair_cadd_left, pair_cadd_right, pair_comm y x]
          simp only [pair_self, size_sq_cadd]
          ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) pf.integrable_sq).mp nz] with ω hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

open scoped unitInterval

lemma ae_chord (hx : x ∈ supported D) (hy : y ∈ supported D) (s : I) :
    ∀ᵐ ω ∂μ, ω (chord x y s) = (1 - (s : ℝ)) * ω x + s * ω y := by
  rw [chord_eq_cadd]
  filter_upwards [h.ae_cadd (h.dil_supported hx (1 - s)) (h.dil_supported hy s),
    h.ae_dil hx (sub_nonneg.mpr s.2.2), h.ae_dil hy s.2.1] with ω a b c
  rw [a, b, c]

end Tiles

variable {X : Type*} [Flags X] [CutTheory X] [StrikeAPI] [LawTheory X]

lemma Panel.flat {D : Set (Obj X)} (d : Panel D) : ConeFlat (supported D) where
  zero_mem := d.zero_supported
  dil_mem := d.dil_supported
  cadd_mem := d.cadd_supported
  linear {x y z} hx hy hz := by
    obtain ⟨μ, h⟩ := d.tiles zero_le_one
    rw [← one_mul (pair (cadd x y) z), ← one_mul (pair x z), ← one_mul (pair y z),
      ← h.integral_mul (d.cadd_supported hx hy) hz, ← h.integral_mul hx hz,
      ← h.integral_mul hy hz, ← integral_add (h.integrable_mul hx hz) (h.integrable_mul hy hz)]
    apply integral_congr_ae
    filter_upwards [h.ae_cadd hx hy] with ω hw
    rw [hw, add_mul]

lemma MaxFlat.eq_supported {S : Set X} (h : MaxFlat S) : S = supported {U | ind U ∈ S} :=
  have k : S ⊆ supported {U | ind U ∈ S} := fun _ hx t => h.cut_mem hx t
  k.antisymm (h.2 h.panel.flat k)

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped symmDiff

namespace Tiles

variable {X : Type*} [Flags X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c)

def Represents (_ : Tiles D μ c) (A : Set (X → ℝ)) : Prop :=
  ∃ U ∈ D, seen U =ᵐ[μ] A

include h

lemma empty : h.Represents ∅ := ⟨_, h.bot_mem, h.seen_bot⟩

lemma whole : h.Represents univ := ⟨_, h.top_mem, h.seen_top⟩

lemma union {A B} : h.Represents A → h.Represents B → h.Represents (A ∪ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.sup_mem hu hv, (h.seen_sup hu hv).trans (eu.union ev)⟩

lemma inter {A B} : h.Represents A → h.Represents B → h.Represents (A ∩ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.inf_mem hu hv, (h.seen_inf hu hv).trans (eu.inter ev)⟩

lemma delta {U V} (hu : U ∈ D) (hv : V ∈ D) :
    μ.real (seen U ∆ seen V) = c * dist U V := by
  have := h.finite
  have sub : seen U ∩ seen V ⊆ seen U ∪ seen V :=
    inter_subset_left.trans subset_union_left
  erw [symmDiff_eq_sup_sdiff_inf, measureReal_sdiff sub
    ((measurableSet_seen _).inter (measurableSet_seen _)),
    ← measureReal_congr (h.seen_sup hu hv), ← measureReal_congr (h.seen_inf hu hv),
    h.mass (h.sup_mem hu hv), h.mass (h.inf_mem hu hv), dist_eq_d1, d1_eq_sub, mul_sub]

lemma limit {A : Set (X → ℝ)} (ma : MeasurableSet A)
    (B : ℕ → Set (X → ℝ)) (r : ∀ n, h.Represents (B n))
    (lim : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A) : h.Represents A := by
  have := h.finite
  choose U hu e using r
  let S n := seen (U n) ∆ A
  have ms n : MeasurableSet (S n) := (measurableSet_seen _).symmDiff ma
  have p : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
    simp_rw [← integral_indicator_one (ms _)]
    rw [← integral_zero (α := X → ℝ) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_const (a := (1 : ℝ))).indicator (ms n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by by_cases g : ω ∈ S n <;> simp [g])
    filter_upwards [lim, ae_all_iff.mpr e] with ω k j
    refine tendsto_const_nhds.congr' (k.mono fun n hn => (indicator_of_notMem ?_ _).symm)
    have z : ω ∈ seen (U n) ↔ ω ∈ A := (j n).trans hn
    simp [S, mem_symmDiff, z]
  obtain ⟨V, hv, t⟩ : ∃ V ∈ D, Tendsto (fun n => c * dist V (U n)) atTop (𝓝 0) := by
    rcases h.nonneg.eq_or_lt with k | k
    · exact ⟨_, h.top_mem, by simp [← k]⟩
    have ca : CauchySeq U := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => dist_nonneg) ?_
        (show Tendsto (fun n : ℕ × ℕ => (μ.real (S n.1) + μ.real (S n.2)) / c) _ _ from ?_)
      · intro n
        rw [le_div_iff₀' k, ← h.delta (hu _) (hu _)]
        dsimp only [S]
        rw [symmDiff_comm (seen (U n.2))]
        exact measureReal_symmDiff_le _
      · simpa using ((p.comp tendsto_fst).add (p.comp tendsto_snd)).div_const c
    obtain ⟨V, t⟩ := cauchySeq_tendsto_of_complete ca
    exact ⟨V, h.closed.mem_of_tendsto t (.of_forall hu),
      by simpa using ((tendsto_const_nhds (x := V)).dist t).const_mul c⟩
  have z : μ.real (seen V ∆ A) ≤ 0 + 0 :=
    ge_of_tendsto' (t.add p) fun n => by
      rw [← h.delta hv (hu n)]
      exact measureReal_symmDiff_le _
  have zz : μ (seen V ∆ A) = 0 := by
    rw [← ofReal_measureReal, ENNReal.ofReal_eq_zero]
    simpa using z
  exact ⟨V, hv, by simpa using zz⟩

omit h in

abbrev σ (h : Tiles D μ c) : MeasurableSpace (X → ℝ) where
  MeasurableSet' A := MeasurableSet A ∧ h.Represents A ∧ h.Represents Aᶜ
  measurableSet_empty := ⟨.empty, h.empty, by rw [compl_empty]; exact h.whole⟩
  measurableSet_compl A ha := ⟨ha.1.compl, ha.2.2, by rw [compl_compl]; exact ha.2.1⟩
  measurableSet_iUnion A ha := by
    have ma := MeasurableSet.iUnion fun i => (ha i).1
    let B (n : ℕ) := ⋃ i < n, A i
    have r n : h.Represents (B n) ∧ h.Represents (B n)ᶜ := by
      induction n with
      | zero => simpa [B] using And.intro h.empty h.whole
      | succ n ih =>
        rw [show B (n + 1) = B n ∪ A n by ext; simp [B, le_iff_lt_or_eq, or_and_right, exists_or],
          compl_union]
        exact ⟨h.union ih.1 (ha n).2.1, h.inter ih.2 (ha n).2.2⟩
    have l : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ ⋃ i, A i := by
      refine .of_forall fun ω => ?_
      simp only [B, mem_iUnion, exists_prop]
      by_cases p : ∃ i, ω ∈ A i
      · obtain ⟨i, hi⟩ := p
        filter_upwards [eventually_gt_atTop i] with n hn
        exact iff_of_true ⟨i, hn, hi⟩ ⟨i, hi⟩
      · push Not at p
        simp [p]
    exact ⟨ma, h.limit ma B (fun n => (r n).1) l,
      h.limit ma.compl _ (fun n => (r n).2)
        (l.mono fun _ he => he.mono fun _ hn => hn.not)⟩

variable [LawTheory X] [StrikeAPI] [CutTheory X]

lemma boolean_le : booleanEvents (supported D) ≤ h.σ := by
  refine measurable_iff_comap_le.mp (@Measurable.of_eval _ _ _ h.σ _ _ fun x => ?_)
  rcases x with ⟨x, hx, y, hy, e⟩
  apply measurable_of_Ici
  intro t
  have ma := measurableSet_le (measurable_const (a := t)) (measurable_pi_apply (X := fun _ => ℝ) x)
  obtain ⟨s, _, ls, ts⟩ := exists_seq_strictAnti_tendsto (-t)
  refine ⟨ma, ⟨_, hx t, h.seen_cut hx t⟩, h.limit ma.compl (fun n => {ω | s n ≤ ω y})
    (fun n => ⟨_, hy (s n), h.seen_cut hy (s n)⟩) ?_⟩
  filter_upwards [h.ae_cadd hx hy, h.ae_zero] with ω k z
  rw [e, z] at k
  change ∀ᶠ n in atTop, s n ≤ ω y ↔ ¬ t ≤ ω x
  rcases le_or_gt (ω y) (-t) with p | p
  · exact .of_forall fun n => iff_of_false (by linarith [ls n]) (not_not.mpr (by linarith))
  · exact (ts.eventually (ge_mem_nhds p)).mono fun n hn => iff_of_true hn (by linarith)

lemma law : ScoreLaw (supported D) μ c where
  finite := h.finite
  mass := h.total
  lp := h.lp
  integral := h.mean
  integral_mul := h.integral_mul
  map_eval := h.map_eval
  map_diff := h.map_diff
  ae_zero := h.ae_zero
  ae_anchor := h.ae_anchor
  ae_inf := h.ae_inf
  ae_sup := h.ae_sup
  ae_shift := h.ae_shift
  ae_dil := h.ae_dil
  ae_cadd := h.ae_cadd
  ae_chord := h.ae_chord
  seen_cut := h.seen_cut
  seen_bot := h.seen_bot
  seen_top := h.seen_top
  ae_ind hu := h.ae_ind (h.ind_mem_iff.mp hu)
  measure_seen hu := h.mass (h.ind_mem_iff.mp hu)
  seen_inf hu hv := h.seen_inf (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  seen_sup hu hv := h.seen_sup (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  boolean ha := by
    obtain ⟨U, hu, e⟩ := (h.boolean_le _ ha).2.1
    exact ⟨U, h.ind_supported hu, e⟩

end Tiles

lemma MaxFlat.law {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]
    {S : Set X} (h : MaxFlat S) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c := by
  obtain ⟨μ, k⟩ := h.panel.tiles hc
  rw [h.eq_supported]
  exact ⟨μ, k.law⟩

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

section
variable {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]

lemma layer_pair_eq (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x) ∧
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y := by
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := d.law zero_le_one
  have := h.finite
  let K (ω : X → ℝ) := Layers.ker (fun _ => ω y) (ω x)
  have k (ω : X → ℝ) := Layers.ker_integral (continuous_const (y := ω y)) (ω x)
  have i ω : (∫ t, K ω t) = ω x * ω y := by simpa using (k ω).2
  have n ω : (∫ t, ‖K ω t‖) = |ω x * ω y| := by
    have e t : ‖K ω t‖ = ((Ioc 0 (ω x)).indicator (fun _ => |ω y|) t +
        (Ioc (ω x) 0).indicator (fun _ => |ω y|) t) := by
      simp only [K, Layers.ker, indicator_apply, mem_Ioc, Real.norm_eq_abs]
      grind
    simp only [e]
    have f (a b : ℝ) := (Continuous.integrableOn_Ioc (a := a) (b := b)
      (μ := volume) (continuous_const (y := |ω y|))).integrable_indicator measurableSet_Ioc
    rw [integral_add (f ..) (f ..)]
    simp [integral_indicator_const _ measurableSet_Ioc, abs_mul, ← add_mul]
  
  have im {w} (hw : w ∈ S) : Integrable (fun ω => ω w * ω y) μ :=
    (h.lp hw).integrable_mul (h.lp hy)
  have j : Integrable (Function.uncurry K) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun ω => (k ω).1, ?_⟩
      simpa only [Function.uncurry, n] using (im hx).abs
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry K Layers.ker
      apply Measurable.sub <;> apply Measurable.ite
      all_goals first | (apply measurableSet_le <;> fun_prop) | fun_prop
  have u t : layer (fun U => pair (ind U) y) x t = ∫ ω, K ω t ∂μ := by
    have a := d.cut_mem hx t
    have b := d.anchor_mem 1
    have s : ∀ᵐ ω ∂μ, (ω (ind (cut x t)) = 1) = (t ≤ ω x) :=
      (h.seen_cut hx t).mono fun _ => propext
    rw [layer, ind_top, ← one_mul (pair (ind _) y), ← one_mul (pair (anchor 1) y),
      ← h.integral_mul a hy, ← h.integral_mul b hy]
    split
    · rw [← integral_sub (im a) (im b)]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a, h.ae_anchor 1] with ω
      unfold K Layers.ker; grind
    · rw [sub_zero]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a] with ω
      unfold K Layers.ker; grind
  rw [funext u]
  exact ⟨j.integral_prod_right,
    by simp_rw [← integral_integral_swap j, i, h.integral_mul hx hy, one_mul]⟩

lemma scoreTheory : ScoreTheory X where
  patch_flat d := d.panel_closure.flat
  scores_scale d := d.law
  chains_flat h k := by
    obtain ⟨x, p⟩ := encode_chain h
    obtain ⟨y, q⟩ := encode_chain k
    obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
    exact ⟨S, d, fun U h => p U h ▸ d.cut_mem hx _, fun U h => q U h ▸ d.cut_mem hy _⟩
  integrable_layer_pair x y := (layer_pair_eq x y).1
  integral_layer_pair x y := (layer_pair_eq x y).2

end

local instance : StrikeAPI := strikeAPI
local instance : CutAPI := cutAPI
local instance : DisplAPI := displAPI

lemma scoreAPI : ScoreAPI := ⟨fun _ _ => scoreTheory⟩

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR
universe u

structure HasFlags (L : Type u) [RankLat L] where
  X : Type u
  [cone : BTCone X]
  cut : X → ℝ → L
  ind : L → X
  reads : ReadsCuts cut ind

class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

variable (L : Type u) [RankLat L] [FTh L]

theorem hasFlags_nonempty : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

def F : Type u := (hasFlags_nonempty L).some.X

instance : Flags (F L) := by
  letI := (hasFlags_nonempty L).some.cone
  exact (hasFlags_nonempty L).some.reads.toFlags

lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

variable {L}

abbrev indic (U : L) : F L := ind U

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section

open Conjectures.Bsd.ShaAvTensorV1.AR

namespace Conjectures.Bsd.ShaAvTensorV1.SF

instance : CutAPI := cutAPI
instance : StrikeAPI := strikeAPI
instance : DisplAPI := displAPI
instance : ScoreAPI := scoreAPI

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

abbrev TapeBits := ℕ → Bool

def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i

structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w) {i} : i ∉ I → f w i = w i
  agree ⦃x y⦄ : Agree I x y → Agree I (f x) (f y)

variable {I J : Set ℕ}

lemma Based.mono {f : TapeBits → TapeBits} (h : Based f I) (hij : I ⊆ J) : Based f J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]; exact e i hi

lemma Based.id (I : Set ℕ) : Based id I where
  out _ _ _ := rfl
  agree _ _ h := h

lemma Based.comp {f g : TapeBits → TapeBits} (h : Based f I) (k : Based g I) :
    Based (f ∘ g) I where
  out w _ hi := (h.out _ hi).trans (k.out w hi)
  agree _ _ e := h.agree (k.agree e)

lemma Based.symm {f : Equiv.Perm TapeBits} (h : Based f I) : Based f.symm I where
  out w i hi := by simpa using (h.out (f.symm w) hi).symm
  agree x y e := by
    classical
    let z : TapeBits := fun i => if i ∈ I then f.symm x i else y i
    have zx : Agree I z (f.symm x) := fun _ hi => ite_eq_left hi
    have fy : f z = y := by
      funext i
      by_cases hi : i ∈ I
      · rw [h.agree zx i hi, f.apply_symm_apply, e i hi]
      · rw [h.out z hi]
        exact ite_eq_right hi
    rw [← fy, f.symm_apply_apply]
    exact fun _ hi => (zx _ hi).symm

structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

namespace Gate

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

abbrev On (g : Gate) (I : Set ℕ) : Prop := Based g I

variable {g h : Gate}

theorem ext (e : ∀ w, g w = h w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : One Gate := ⟨⟨1, ∅, Based.id _⟩⟩

instance : Mul Gate where
  mul g h := ⟨g.perm * h.perm, by
    obtain ⟨A,ha⟩ := g.finite
    obtain ⟨B,hb⟩ := h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    exact (ha.mono Set.subset_union_left).comp (hb.mono Set.subset_union_right)⟩

instance : Inv Gate where
  inv g := ⟨g.perm⁻¹, by obtain ⟨I,h⟩ := g.finite; exact ⟨I,h.symm⟩⟩

instance : Group Gate where
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel g := ext fun w => g.perm.symm_apply_apply w

theorem one_apply (w : TapeBits) : (1 : Gate) w = w := rfl

theorem mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

theorem inv_apply_apply (g : Gate) (w : TapeBits) : g⁻¹ (g w) = w :=
  g.perm.symm_apply_apply w

theorem apply_inv_apply (g : Gate) (w : TapeBits) : g (g⁻¹ w) = w :=
  g.perm.apply_symm_apply w

lemma on_one (I : Set ℕ) : (1 : Gate).On I := Based.id I

lemma On.mul (hg : g.On I) (hh : h.On I) : (g * h).On I := hg.comp hh

lemma On.inv (hg : g.On I) : g⁻¹.On I := hg.symm

end Gate
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

variable {α : Type*}

structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

def Reg.apply (r : Reg α) (w : TapeBits) : α := r.code (fun i => w i)

instance : CoeFun (Reg α) (fun _ => TapeBits → α) :=
  ⟨Reg.apply⟩

lemma Reg.dep (r : Reg α) : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

def truncBits {I : Finset ℕ} (x : I → Bool) : TapeBits :=
  fun i => if h : i ∈ I then x ⟨i,h⟩ else false

def frac (P : α → Prop) : ℝ := (Nat.card {a // P a} : ℝ) / Nat.card α

open Filter

def prob (P : TapeBits → Prop) : ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun I : Finset ℕ =>
    frac (fun x : I → Bool => P (truncBits x))

def Local (f : TapeBits → α) : Prop := ∃ I : Finset ℕ, DependsOn f I

structure Balanced (r : TapeBits → α) : Prop where
  isLocal : Local r
  finite : Finite α
  prob_eq (a : α) : prob (fun w => r w = a) = (Nat.card α : ℝ)⁻¹

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR

variable {L M : Type*} [RankLat L] [RankLat M]

structure Push (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  gap_le (U V : L) : gap (f U) (f V) ≤ c * gap U V

structure Grade (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  top : f ⊤ = ⊤
  mono : Monotone f
  len_eq (U : L) : len (f U) = c * len U

structure Embed (c : ℝ) (f : L → M) : Prop extends Grade c f where
  inf (U V : L) : f (U ⊓ V) = f U ⊓ f V

def push {X Y : Type*} [Flags X] [Flags Y] (f : Obj X → Obj Y) (x : X) : Y :=
  assemble Y (fun t => f (cut x t))

universe u v

abbrev pushF [FTh L] [FTh M] (f : L → M) : F L → F M := push f

structure RIso (L M : Type*) [RankLat L] [RankLat M] where
  toOrderIso : L ≃o M
  len_eq : ∀ U, len (toOrderIso U) = len U

namespace RIso

instance : CoeFun (RIso L M) (fun _ => L → M) := ⟨fun e => e.toOrderIso⟩

lemma ext {f g : RIso L M} (h : ∀ U, f U = g U) : f = g := by
  cases f
  cases g
  congr
  exact DFunLike.ext _ _ h

def refl (L : Type*) [RankLat L] : RIso L L :=
  ⟨OrderIso.refl L, fun _ => rfl⟩

def symm (e : RIso L M) : RIso M L :=
  ⟨e.toOrderIso.symm, fun V => (e.len_eq _).symm.trans
    (congrArg len (e.toOrderIso.apply_symm_apply V))⟩

def trans {N : Type*} [RankLat N] (e : RIso L M) (f : RIso M N) : RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso, fun U => (f.len_eq _).trans (e.len_eq U)⟩

instance : Group (RIso L L) where
  one := refl L
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.toOrderIso.symm_apply_apply

end RIso
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR ProbabilityTheory
open scoped ENNReal

abbrev Vec := ℕ →₀ ℝ

def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2

def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

structure Chamber where
  gate : Gate
  vec : Vec

structure Chamber.On (z : Chamber) (I : Set ℕ) : Prop where
  gate : z.gate.On I
  support : ↑z.vec.support ⊆ I

abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L

def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X :=
  push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) →
      gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S)) = dial (-ones T)

variable {α : Type*}

def Presents (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop :=
  ∀ x y, Agree S x y ↔ r (g x) = r (g y)

def reading (r : TapeBits → α) : Chamber := by
  classical
  exact if h : ∃ g S, Presents r g S ∧
      ∀ I, DependsOn r I → Chamber.On ⟨g,ones S⟩ I then
    ⟨h.choose, ones h.choose_spec.choose⟩
  else ⟨1,0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)

abbrev act : Gate → X → X := gateAct m.action

def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)

def read (r : TapeBits → α) : X := m.eval (reading r)

def Tensor : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
  ∀ ⦃x x' y y' : Chamber⦄, x.On I → x'.On I → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2

end Meter
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR

def Meter.Ch {X : Type*} [Flags X] (m : Meter X) (I : Set ℕ) (x : X) : Prop :=
  ∃ c : Chamber, c.On I ∧ m.eval c = x

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR MeasureTheory
open scoped unitInterval ENNReal

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {X Y Z : Type*} [Flags X] [Flags Y] [Flags Z]
variable {c d : ℝ}

namespace Push

section
variable {f : L → M} {g : M → N}

theorem id : Push 1 (id : L → L) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_le _ _ := (one_mul _).symm.le

lemma comp (q : Push d g) (p : Push c f) : Push (d * c) (g ∘ f) where
  nonneg := mul_nonneg q.nonneg p.nonneg
  bot := by rw [Function.comp_apply, p.bot, q.bot]
  top := by rw [Function.comp_apply, p.top, q.top]
  gap_le _ _ := by
    rw [mul_assoc]
    exact (q.gap_le ..).trans (mul_le_mul_of_nonneg_left (p.gap_le ..) q.nonneg)

lemma weaken (p : Push c f) (h : c ≤ d) : Push d f where
  nonneg := p.nonneg.trans h
  bot := p.bot
  top := p.top
  gap_le _ _ := (p.gap_le ..).trans (mul_le_mul_of_nonneg_right h (gap_nonneg ..))

variable (p : Push c f)
include p

lemma mono : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma dist_le (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma len_le (U : L) : len (f U) ≤ c * len U := by
  simpa [p.bot, dist_eq_d1, d1_of_ge bot_le, len_bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa [p.top, total] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top, dist_eq_d1, d1_of_le le_top, total] using p.dist_le (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using p.len_le (u t)

lemma isFil {u : ℝ → L} (h : IsFil u) : IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := p.mono.comp_antitone h.anti
  refine ⟨a, fun t => p.continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (p.abs_tail_le ..) (abs_nonneg _)

end

variable {f : Obj X → Obj Y} (p : Push c f)
include p

lemma cut_push (x : X) (t : ℝ) : cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble (p.isFil (isFil_cut x))) t

lemma push_mono : Monotone (push f : X → Y) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push, p.cut_push]
  exact p.mono (cut_mono h t)

lemma push_zero : push f (0 : X) = (0 : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift (x : X) (s : ℝ) : push f (shift x s) = shift (push f x : Y) s := by
  refine cut_ext fun t => ?_
  rw [cut_shift, p.cut_push, p.cut_push, cut_shift]

lemma push_anchor (s : ℝ) : push f (anchor s : X) = (anchor s : Y) := by
  rw [anchor, anchor, p.push_shift, p.push_zero]

lemma push_ind (U : Obj X) : push f (ind U : X) = (ind (f U) : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil (s : ℝ) (x : X) : push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h, p.push_zero]
  · refine cut_ext fun t => ?_
    rw [cut_dil h, p.cut_push, p.cut_push, cut_dil h]

lemma push_clip (x : X) (a b : ℝ) : push f (clip x a b) = clip (push f x : Y) a b := by
  refine cut_ext fun t => ?_
  rw [cut_clip, p.cut_push, p.cut_push, cut_clip, apply_ite f, apply_ite f, p.top, p.bot]

lemma gap_push_le (x y : X) : gap (push f x : Y) (push f y) ≤ c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut ..) ((integrable_gap_cut ..).const_mul _) fun t => ?_
  rw [p.cut_push, p.cut_push]
  exact p.gap_le ..

lemma d1_push_le (x y : X) : d1 (push f x : Y) (push f y) ≤ c * d1 x y := by
  rw [d1, d1, mul_add]
  exact add_le_add (p.gap_push_le ..) (p.gap_push_le ..)

lemma call_push_le (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s ≤ c * call x y s := by
  rw [call, ← p.push_shift]
  exact p.gap_push_le ..

lemma dist_push_sq_le (x y : X) : dist (push f x : Y) (push f y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (p.call_push_le ..) (p.call_push_le ..)

lemma size_push_sq_le (x : X) : size (push f x : Y) ^ 2 ≤ c * size x ^ 2 := by
  simpa only [size, p.push_zero] using p.dist_push_sq_le x 0

lemma lipschitz_push : LipschitzWith (Real.sqrt c).toNNReal (push f : X → Y) := by
  refine .of_dist_le_mul fun x y => (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt p.nonneg]
  exact p.dist_push_sq_le ..

lemma continuous_push : Continuous (push f : X → Y) :=
  p.lipschitz_push.continuous

lemma push_comp {g : Obj Y → Obj Z} (q : Push d g) (x : X) :
    push (g ∘ f) x = (push g (push f x : Y) : Z) := by
  refine cut_ext fun t => ?_
  rw [(q.comp p).cut_push, q.cut_push, p.cut_push]
  rfl

end Push

lemma push_id (x : X) : push id x = x :=
  cut_ext fun _ => Push.id.cut_push ..

lemma chord_defect {A B : Type*} [Cat A] [Cat B] {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2) (x y : A) (t : I) :
    dist (f (chord x y t)) (chord (f x) (f y) t) ^ 2 ≤
      (1 - t) * t * (c * dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left, dist_chord_right]
  ring

lemma Push.push_chord {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t := by
  have k := chord_defect p.dist_push_sq_le x y t
  rw [h, sub_self, mul_zero] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

lemma Push.push_cadd {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) := by
  rw [cadd_eq, cadd_eq, p.push_dil, p.push_chord h]

namespace Grade

section
variable {f : L → M} (p : Grade c f)
include p

lemma bot : f ⊥ = ⊥ := len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma total_eq : total M = c * total L := by simpa [p.top, total] using p.len_eq ⊤

lemma toPush : Push c f where
  nonneg := p.nonneg
  bot := p.bot
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma comp {g : N → L} (q : Grade d g) : Grade (c * d) (f ∘ g) where
  nonneg := mul_nonneg p.nonneg q.nonneg
  top := by rw [Function.comp_apply, q.top, p.top]
  mono := p.mono.comp q.mono
  len_eq _ := by rw [Function.comp_apply, p.len_eq, q.len_eq, mul_assoc]

end

end Grade

section Law
variable {x y : X} {z w : Y}

lemma tail_displ' (x : X) (t : ℝ) :
    displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← tail_displ, ofReal_measureReal]

lemma marginal_scale (hc : 0 ≤ c)
    (h : ∀ t, len (cut z t) = c * len (cut x t)) :
    displ 0 z = ENNReal.ofReal c • displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ', Measure.smul_apply, tail_displ', h, ENNReal.ofReal_mul hc, smul_eq_mul]

instance finite_smul_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

lemma displ_scale_of_call (hc : 0 ≤ c)
    (h : ∀ t, call z w t = c * call x y t) :
    displ z w = ENNReal.ofReal c • displ x y := by
  refine displ_unique ((displ_int ..).smul_measure ENNReal.ofReal_ne_top) ?_
  intro t
  rw [h, ← displ_call, strike, strike, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hc]

lemma dist_sq_of_displ (hc : 0 ≤ c)
    (h : displ z w = ENNReal.ofReal c • displ x y) :
    dist z w ^ 2 = c * dist x y ^ 2 := by
  rw [← displ_second (bt_tight _) (bt_tight _), h, integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _), smul_eq_mul, ENNReal.toReal_ofReal hc]

end Law

namespace Grade

variable {f : Obj X → Obj Y} (p : Grade c f)
include p

lemma rate_eq : rate Y = c * rate X := by rw [← total_obj, ← total_obj]; exact p.total_eq

lemma marginal_push (x : X) :
    displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x :=
  marginal_scale p.nonneg fun t => by rw [p.toPush.cut_push, p.len_eq]

lemma len_push (x : X) : len (push f x : Y) = c * len x := by
  have h := @LawTheory.displ_mean Y inferInstance inferInstance 0 (push f x : Y)
  rw [p.marginal_push, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg, displ_mean,
    len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma size_push_sq (x : X) : size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  rw [size, size, dist_comm, dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)

lemma le_pair_push (x y : X) :
    c * pair x y ≤ pair (push f x : Y) (push f y) := by
  rw [pair, pair, p.size_push_sq, p.size_push_sq, ← mul_div_assoc, mul_sub, mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)

lemma displ_push_of_dist {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y := by
  refine (strike_dominance (displ_sq ..) ((displ_sq ..).smul_measure ENNReal.ofReal_ne_top)
    ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal p.nonneg, ← measureReal_def,
      displ_mass, p.rate_eq]
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_mean, displ_mean, p.len_push, p.len_push, mul_sub]
  · intro t
    rw [displ_call, strike, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal p.nonneg, ← strike, displ_call]
    exact p.toPush.call_push_le ..
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_area, displ_area, area_bt, area_bt, h]
    exact lt_irrefl _

end Grade

namespace Embed

lemma id : Embed 1 (id : L → L) where
  nonneg := zero_le_one
  top := rfl
  mono := monotone_id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

section
variable {f : L → M} (p : Embed c f)
include p

lemma toPush : Push c f := p.toGrade.toPush

lemma comp {g : N → L} (q : Embed d g) : Embed (c * d) (f ∘ g) where
  toGrade := p.toGrade.comp q.toGrade
  inf _ _ := by simp [q.inf, p.inf]

lemma gap_eq (U V : L) : gap (f U) (f V) = c * gap U V := by
  rw [gap, gap, ← p.inf, p.len_eq, p.len_eq, mul_sub]

lemma dist_eq (U V : L) : dist (f U) (f V) = c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, p.gap_eq, p.gap_eq, mul_add]

lemma sup (U V : L) : f (U ⊔ V) = f U ⊔ f V := by
  symm
  refine eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right)) ?_
  have h := p.gap_eq U V
  rw [gap_eq_sup, gap_eq_sup, mul_sub, ← p.len_eq, ← p.len_eq] at h
  exact sub_left_inj.mp h

lemma injective (h : 0 < c) : Function.Injective f := by
  intro x y e
  have k := p.dist_eq x y
  rw [e, dist_self] at k
  exact dist_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left h.ne')

end

variable {f : Obj X → Obj Y} (p : Embed c f)
include p

lemma gap_push (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push, p.gap_eq]

lemma call_push (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← p.toPush.push_shift, p.gap_push, call]

lemma displ_push (x y : X) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y :=
  displ_scale_of_call p.nonneg (p.call_push x y)

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 :=
  dist_sq_of_displ p.nonneg (p.displ_push x y)

lemma pair_push (x y : X) :
    pair (push f x : Y) (push f y) = c * pair x y := by
  rw [pair, pair, p.dist_push_sq, p.toGrade.size_push_sq, p.toGrade.size_push_sq,
    ← mul_div_assoc, mul_sub, mul_add]

lemma push_chord (x y : X) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t :=
  p.toPush.push_chord (p.dist_push_sq ..) t

lemma push_cadd (x y : X) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) :=
  p.toPush.push_cadd (p.dist_push_sq ..)

lemma push_inf (x y : X) :
    push f (x ⊓ y) = (push f x : Y) ⊓ push f y := by
  apply cut_ext; intro t
  rw [cut_inf, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_inf, p.inf]

lemma push_sup (x y : X) :
    push f (x ⊔ y) = (push f x : Y) ⊔ push f y := by
  apply cut_ext; intro t
  rw [cut_sup, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_sup, p.sup]

end Embed

namespace RIso

lemma embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma toPush (e : RIso L M) : Push 1 e := e.embed.toPush

lemma trans_apply (e : RIso L M) (f : RIso M N) (x : L) :
    e.trans f x = f (e x) := rfl

lemma one_apply (x : L) : (1 : RIso L L) x = x := rfl

lemma mul_apply (e f : RIso L L) (x : L) : (e * f) x = e (f x) := rfl

lemma symm_apply_apply (e : RIso L M) (x : L) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply _

lemma apply_symm_apply (e : RIso L M) (x : M) : e (e.symm x) = x :=
  e.toOrderIso.apply_symm_apply _

lemma inv_apply_apply (e : RIso L L) (x : L) : e⁻¹ (e x) = x :=
  e.toOrderIso.symm_apply_apply _

lemma apply_inv_apply (e : RIso L L) (x : L) : e (e⁻¹ x) = x :=
  e.toOrderIso.apply_symm_apply _

variable (e : RIso (Obj X) (Obj Y))

lemma isometry_push : Isometry (push e : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [e.embed.dist_push_sq, one_mul]

lemma symm_push_push (x : X) : push e.symm (push e x : Y) = x := by
  apply cut_ext; intro t
  rw [e.symm.toPush.cut_push, e.toPush.cut_push, e.symm_apply_apply]

lemma push_symm_push (y : Y) : push e (push e.symm y : X) = y :=
  e.symm.symm_push_push y

end RIso
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR
open scoped unitInterval

variable {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)

lemma cut_gateAct (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

lemma gateAct_one (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext; intro t
  rw [cut_gateAct, map_one]; rfl

lemma gateAct_mul (h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext; intro t
  simp only [cut_gateAct, map_mul, RIso.mul_apply]

lemma gateAct_inv_cancel (x : X) :
    gateAct ρ g (gateAct ρ g⁻¹ x) = x := by
  rw [← gateAct_mul, mul_inv_cancel, gateAct_one]

lemma inv_gateAct_cancel (x : X) :
    gateAct ρ g⁻¹ (gateAct ρ g x) = x := by
  rw [← gateAct_mul, inv_mul_cancel, gateAct_one]

lemma isometry_gateAct : Isometry (gateAct ρ g) :=
  (ρ g).isometry_push

lemma dist_gateAct (x y : X) : dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
  (isometry_gateAct ρ g).dist_eq ..

lemma gateAct_zero : gateAct ρ g 0 = 0 := (ρ g).toPush.push_zero

lemma size_gateAct (x : X) : size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero ρ g, dist_gateAct, size]

lemma pair_gateAct (x y : X) : pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  simp [pair, size_gateAct, dist_gateAct]

lemma len_gateAct (x : X) : len (gateAct ρ g x) = len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)

lemma gap_gateAct (x y : X) : gap (gateAct ρ g x) (gateAct ρ g y) = gap x y :=
  ((ρ g).embed.gap_push x y).trans (one_mul _)

lemma displ_gateAct (x y : X) :
    displ (gateAct ρ g x) (gateAct ρ g y) = displ x y :=
  ((ρ g).embed.displ_push x y).trans (by simp)

lemma marginal_gateAct (x : X) :
    displ 0 (gateAct ρ g x) = displ 0 x := by
  simpa [gateAct_zero] using displ_gateAct ρ g 0 x

lemma gateAct_dil (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil ..

lemma gateAct_cadd (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd ..

lemma gateAct_chord (x y : X) (t : I) :
    gateAct ρ g (chord x y t) = chord (gateAct ρ g x) (gateAct ρ g y) t :=
  (ρ g).embed.push_chord ..

lemma gateAct_shift (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s :=
  (ρ g).toPush.push_shift ..

lemma gateAct_clip (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b :=
  (ρ g).toPush.push_clip ..

lemma gateAct_inf (x y : X) :
    gateAct ρ g (x ⊓ y) = gateAct ρ g x ⊓ gateAct ρ g y :=
  (ρ g).embed.push_inf ..

lemma gateAct_sup (x y : X) :
    gateAct ρ g (x ⊔ y) = gateAct ρ g x ⊔ gateAct ρ g y :=
  (ρ g).embed.push_sup ..

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y]

def Layered (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

namespace Layered

variable {f g : X → ℝ}

theorem le (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) :
    f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

theorem zero : Layered (fun _ : X => 0) := by
  intro x
  rw [show layer (fun _ => 0) x = 0 from funext fun _ => by simp [layer]]
  simp

theorem add (hf : Layered f) (hg : Layered g) : Layered (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      (fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

theorem const_mul (hf : Layered f) (c : ℝ) : Layered (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      (fun t => c * layer (fun U => f (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

theorem sub (hf : Layered f) (hg : Layered g) : Layered (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {g : ι → X → ℝ}
    (h : ∀ i ∈ s, Layered (g i)) : Layered (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pair_left (y : X) : Layered (fun x => pair x y) :=
  fun x => ⟨integrable_layer_pair x y, integral_layer_pair x y⟩

theorem pair_right (y : X) : Layered (fun x => pair y x) := by
  simpa only [pair_comm _ y] using (pair_left y)

theorem len : Layered (fun x : X => len x) := by
  simpa only [pair_anchor, one_mul] using (pair_left (anchor 1 : X))

theorem comp_push {c : ℝ} {p : Obj Y → Obj X} (hf : Layered f) (hp : Push c p) :
    Layered (fun y => f (push p y)) := by
  intro y
  have e : layer (fun U => f (push p (ind U))) y =
      layer (fun U => f (ind U)) (push p y) := by
    funext t
    rw [layer, layer, hp.cut_push, hp.push_ind, hp.push_ind, hp.top]
  rw [e]
  exact hf _

end Layered
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end
