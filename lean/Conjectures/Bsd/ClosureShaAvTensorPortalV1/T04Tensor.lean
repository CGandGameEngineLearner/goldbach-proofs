import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T03Tensor
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Prokhorov

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal

structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

variable {X : Type*} [Flags X]

def supported (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

section
variable [CutTheory X] {S : Set X} {x : X}

lemma MaxFlat.patch (h : MaxFlat S) : Patch {U | ind U ∈ S} where
  bot_mem := show ind (⊥ : Obj X) ∈ S from ind_bot (X := X) ▸ h.flat.zero_mem
  top_mem := show ind (⊤ : Obj X) ∈ S from ind_top (X := X) ▸ h.anchor_mem 1
  inf_mem hu hv := by
    simp only [mem_ofPred_eq, ind_inf]
    exact h.inf_mem hu hv
  sup_mem hu hv := by
    simp only [mem_ofPred_eq, ind_sup]
    exact h.sup_mem hu hv
  distrib hu hv hw := by
    apply ind_inj.mp
    simp only [ind_inf, ind_sup]
    exact h.distrib hu hv hw

lemma MaxFlat.cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  h.closed.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    h.sup_mem (h.inf_mem (h.shift_mem (h.flat.dil_mem hx _) _) (h.anchor_mem _))
      (h.anchor_mem _))

end

def seen (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  (show Measurable (fun ω : X → ℝ => ω (ind U)) by fun_prop)
    (measurableSet_singleton (1 : ℝ))

def opposables (S : Set X) : Set X := {x ∈ S | ∃ y ∈ S, cadd x y = 0}

abbrev booleanEvents (S : Set X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun ω (x : opposables S) => ω x) inferInstance

structure ScoreLaw (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  
  lp {x} : x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral {x} : x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul {x y} : x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  map_eval {x} : x ∈ S → μ.map (fun ω => ω x) = ENNReal.ofReal c • displ 0 x
  map_diff {x y} : x ∈ S → y ∈ S →
    μ.map (fun ω => ω y - ω x) = ENNReal.ofReal c • displ x y
  
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor (t) : ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift {x} : x ∈ S → ∀ t, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil {x} : x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  ae_chord {x y} : x ∈ S → y ∈ S → ∀ t : I,
    ∀ᵐ ω ∂μ, ω (chord x y t) = (1 - (t : ℝ)) * ω x + t * ω y
  ae_ind {U} : ind U ∈ S → ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1
  
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)
  boolean {A} : MeasurableSet[booleanEvents S] A → ∃ U, ind U ∈ S ∧ seen U =ᵐ[μ] A

def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

class ScoreTheory (X : Type*) [Flags X] : Prop where
  
  patch_flat {D : Set (Obj X)} : Patch D → ConeFlat (supported (closure D))
  
  scores_scale {S : Set X} : MaxFlat S → ∀ {c}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  
  chains_flat {C D : Set (Obj X)} : IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  
  integrable_layer_pair (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair (x y : X) :
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

export ScoreTheory (patch_flat scores_scale chains_flat integrable_layer_pair integral_layer_pair)

universe u
class ScoreAPI : Prop where
  scores (X : Type u) [Flags X] : ScoreTheory X
instance {X : Type u} [Flags X] [h : ScoreAPI.{u}] : ScoreTheory X := h.scores X

variable [ScoreTheory X] {S : Set X}

lemma MaxFlat.scores (h : MaxFlat S) : ∃ μ, ScoreLaw S μ :=
  scores_scale h zero_le_one

lemma MaxFlat.scores_prob (h : MaxFlat S) (hp : 0 < rate X) :
    ∃ μ, ScoreLaw S μ (rate X)⁻¹ ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, k⟩ := scores_scale h (inv_nonneg.mpr hp.le)
  have := k.finite
  have u : μ.real univ = 1 := k.mass.trans (inv_mul_cancel₀ hp.ne')
  exact ⟨μ, k, ⟨by simpa using congrArg ENNReal.ofReal u⟩⟩

lemma MaxFlat.of_cuts [CutTheory X] (h : MaxFlat S) {x : X}
    (hx : ∀ t, ind (cut x t) ∈ S) : x ∈ S := by
  exact h.2 (patch_flat h.patch) (fun _ hy t => subset_closure (h.cut_mem hy t))
    (show x ∈ supported _ from fun t => subset_closure (hx t))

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

variable {X : Type*} [Flags X] [CutTheory X]

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  have ag : Antitone g :=
    fun s _ h => iSup_le fun U => le_iSup (fun V : S s => V.val) ⟨U, U.2.1, h.trans U.2.2⟩
  let f (t : ℝ) := ⨅ s : Iio t, g s.val
  have bound {s t} (h : s < t) : f t ≤ g s := iInf_le (fun a : Iio t => g a.val) ⟨s, h⟩
  have af : Antitone f := fun _ _ h => le_iInf fun s => bound (lt_of_lt_of_le s.2 h)
  have lower {t U} (hu : U ∈ D) (ht : t ≤ -len U) : U ≤ f t :=
    le_iInf fun s => le_iSup (fun V : S s.val => V.val) ⟨U, hu, le_trans (le_of_lt s.2) ht⟩
  have left t : ContinuousWithinAt f (Iic t) t := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have k : Tendsto (fun s : Iio t => g s.val) atTop (𝓝 (f t)) :=
      tendsto_atTop_iInf (fun _ _ h => ag h)
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp k ε he).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (af hu.2)]
    rw [dist_comm, dist_rank_of_le (bound s.2)] at hs
    exact (sub_le_sub (len_mono (bound hu.1)) le_rfl).trans_lt hs
  have k : IsFil f := isFil_bounded f af left (-len (⊤ : Obj X)) 0
    (fun _ h => top_unique (lower (mem_insert _ _) h))
    (by
      intro t ht
      obtain ⟨s, h0, h⟩ := exists_between ht
      apply bot_unique
      refine (bound h).trans (iSup_le fun U => ?_)
      exact False.elim (h0.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _)))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  refine (eq_of_len (lower (mem_insert_of_mem _ hu) le_rfl) ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' (tendsto_len tg).neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (bound h₂))))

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

namespace Stone

def World (L : Type*) [RankLat L] :=
  {f : L → Bool // f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}

variable {L : Type*} [RankLat L]

instance : TopologicalSpace (World L) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (World L) := by
  let s : Set (L → Bool) := {f | f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}
  have hs : IsClosed s := by
    change IsClosed ({f : L → Bool | f ⊤ = true} ∩ {f : L → Bool | ∀ x y, f (x ⊓ y) = (f x && f y)})
    apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) ?_
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      (((continuous_apply x) : Continuous (fun f : L → Bool => f x)).prodMk (continuous_apply y))
  exact isCompact_iff_compactSpace.mp hs.isCompact

instance : T2Space (World L) := inferInstanceAs (T2Space (Subtype _))

instance : MeasurableSpace (World L) := borel _
instance : BorelSpace (World L) := ⟨rfl⟩

def holds (x : L) : Set (World L) := {f | f.1 x = true}

lemma clopen (x : L) : IsClopen (holds x) :=
  (isClopen_discrete (s := {true})).preimage
    ((continuous_apply x).comp continuous_subtype_val)

lemma meas (x : L) : MeasurableSet (holds x) := (clopen x).1.measurableSet

lemma holds_top : holds (⊤ : L) = univ :=
  eq_univ_of_forall fun f => f.2.1

lemma holds_inf (x y : L) : holds (x ⊓ y) = holds x ∩ holds y := by
  ext f
  simp [holds, f.2.2]

lemma mono_holds : Monotone (holds (L := L)) := fun x y h =>
  calc
    holds x = holds x ∩ holds y := by rw [← holds_inf, inf_eq_left.mpr h]
    _ ⊆ holds y := inter_subset_right

variable {D : Set L}

lemma split (d : Patch D) {a b x : L} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    gap (a ⊓ x) b + gap a (b ⊔ x) = gap a b := by
  rw [gap_eq, gap_eq, gap_eq, d.distrib ha hb hx]
  have e := len_val (a ⊓ b) (a ⊓ x)
  rw [inf_comm (a ⊓ b), ← inf_assoc, inf_eq_left.mpr inf_le_left] at e
  linarith

lemma finite_law (d : Patch D) (s : Finset D) {a b : L} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ μ : FiniteMeasure (World L), ∀ u : D, (u ∈ s ∨ a ≤ u.val ∨ u.val ≤ b) →
      μ.toMeasure.real (holds u.val) = gap (u.val ⊓ a) b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    let f : World L := ⟨fun x => decide (a ≤ x), by simp, by simp⟩
    refine ⟨⟨ENNReal.ofReal (gap a b) • Measure.dirac f, ⟨by simp⟩⟩, fun u hu => ?_⟩
    change (ENNReal.ofReal (gap a b) • Measure.dirac f).real _ = _
    by_cases h : a ≤ u.val
    · have k : f ∈ holds u.val := decide_eq_true h
      simp [Measure.real, k, gap_nonneg, inf_eq_right.mpr h]
    · have k : f ∉ holds u.val := fun q => h (of_decide_eq_true q)
      have g : u.val ≤ b := by simpa [h] using hu
      simp [Measure.real, k, gap_of_le (inf_le_left.trans g)]
  | @insert x s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (d.inf_mem ha x.property) hb
    obtain ⟨ν, hν⟩ := ih ha (d.sup_mem hb x.property)
    refine ⟨μ + ν, fun u hu => ?_⟩
    rw [Finset.mem_insert] at hu
    change (μ.toMeasure + ν.toMeasure).real _ = _
    rw [measureReal_add_apply, hμ, hν, ← inf_assoc,
      split d (d.inf_mem u.property ha) hb x.property]
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inr le_sup_right)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.trans le_sup_left))
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inl inf_le_right)
      · exact .inl h
      · exact .inr (.inl (inf_le_left.trans h))
      · exact .inr (.inr h)

lemma continuous_mass (x : L) :
    Continuous (fun μ : FiniteMeasure (World L) => μ.toMeasure.real (holds x)) := by
  let f : C(World L, ℝ) := ⟨(holds x).indicator (fun _ => 1),
    (clopen x).continuous_indicator continuous_const⟩
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).congr
  intro μ
  change (∫ w, (holds x).indicator (fun _ => (1 : ℝ)) w ∂μ.toMeasure) = _
  simp [integral_indicator (meas x)]

lemma law (d : Patch D) :
    ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  have kc := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (World L)
    ⟨total L, total_nonneg L⟩
  refine (kc.inter_iInter_nonempty
    (fun x : D => {μ | μ.toMeasure.real (holds x.1) = len x.1})
    (fun x => isClosed_eq (continuous_mass x.val) continuous_const) ?_).elim
    fun μ hm => ⟨μ, fun x hx => mem_iInter.mp hm.2 ⟨x, hx⟩⟩
  intro s
  obtain ⟨μ, h⟩ := finite_law d s d.top_mem d.bot_mem
  simp only [inf_top_eq, gap_eq, inf_bot_eq, len_bot, sub_zero] at h
  refine ⟨μ, ?_, mem_iInter₂.mpr fun x hx => h x (.inl hx)⟩
  apply Subtype.ext
  change μ.toMeasure.real univ = total L
  rw [← holds_top]
  exact h ⟨_, d.top_mem⟩ (.inr (.inl le_rfl))

structure Model (D : Set L) (μ : Measure (World L)) (c : ℝ) : Prop extends Patch D where
  nonneg : 0 ≤ c
  finite : IsFiniteMeasure μ
  seen {x} : x ∈ D → μ.real (holds x) = c * len x

lemma model (d : Patch D) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, Model D μ c := by
  obtain ⟨μ, h⟩ := law d
  exact ⟨c.toNNReal • μ.toMeasure, d, hc, by infer_instance,
    fun hx => by simp [measureReal_nnreal_smul_apply, h _ hx, hc]⟩

variable {μ : Measure (World L)} {c : ℝ} (h : Model D μ c)
include h

lemma Model.ae_bot : ∀ᵐ w ∂μ, w ∉ holds ⊥ := by
  have := h.finite
  have g := h.seen h.bot_mem
  simp [ae_iff] at g ⊢
  simpa [len_bot] using congrArg ENNReal.ofReal g

lemma Model.ae_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    holds (x ⊔ y) =ᵐ[μ] (holds x ∪ holds y : Set _) := by
  have := h.finite
  exact (ae_eq_of_subset_of_measure_ge
    (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    (by
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ) (s := _ ∪ _)]
      apply ENNReal.ofReal_le_ofReal
      have k := measureReal_union_add_inter (μ := μ) (s := holds x) (meas y)
      rw [← holds_inf, h.seen (h.inf_mem hx hy), h.seen hx, h.seen hy] at k
      rw [← mul_add, ← len_val] at k
      rw [h.seen (h.sup_mem hx hy)]
      linarith)
    ((meas x).union (meas y)).nullMeasurableSet (measure_ne_top μ _)).symm

end Conjectures.Bsd.ShaAvTensorV1.AR.Stone
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strike

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t u : ℝ}

lemma payoff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ :=
  (hμ.sub (integrable_const s)).sup (integrable_const 0)

lemma nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ strike μ s :=
  integral_nonneg fun _ => le_max_right ..

lemma ae_le_iff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s = 0 ↔ ∀ᵐ x ∂μ, x ≤ s := by
  rw [strike, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - s) 0)
    (fun _ => le_max_right ..) (payoff hμ _)]
  exact eventually_congr (.of_forall fun _ => max_eq_right_iff.trans sub_nonpos)

def spread (s t x : ℝ) := max (x - s) 0 - max (x - t) 0

lemma abs_spread (s t x : ℝ) : |spread s t x| ≤ |t - s| :=
  (abs_max_sub_max_le_abs ..).trans_eq (congrArg abs (by abel))

lemma spread_nonneg (h : s ≤ t) (x : ℝ) : 0 ≤ spread s t x :=
  sub_nonneg.mpr (max_le_max (sub_le_sub_left h x) le_rfl)

lemma spread_eq_zero (h : s ≤ t) {x : ℝ} (hx : x ≤ s) : spread s t x = 0 := by
  rw [spread, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr (hx.trans h)), sub_self]

lemma spread_eq_sub (h : s ≤ t) {x : ℝ} (hx : t ≤ x) : spread s t x = t - s := by
  rw [spread, max_eq_left (sub_nonneg.mpr (h.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
  abel

lemma spread_int (s t : ℝ) : Integrable (spread s t) μ :=
  .of_bound (by unfold spread; fun_prop) _ (.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact abs_spread s t x)

lemma strike_sub (hμ : Integrable (fun x => x) μ) (s t : ℝ) :
    strike μ s - strike μ t = ∫ x, spread s t x ∂μ :=
  (integral_sub (payoff hμ _) (payoff hμ _)).symm

lemma spread_bounds (h : s ≤ t) :
    (∫ x, spread s t x ∂μ) ∈ Icc (μ.real (Ici t) * (t - s)) (μ.real (Ioi s) * (t - s)) := by
  constructor
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ici) (spread_int ..)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (spread_eq_sub h hx).ge
    · exact spread_nonneg h x
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
    apply integral_mono (spread_int ..) ((integrable_const _).indicator measurableSet_Ioi)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (le_abs_self _).trans ((abs_spread ..).trans_eq (abs_of_nonneg (sub_nonneg.mpr h)))
    · exact (spread_eq_zero h (not_lt.mp hx)).le

lemma secant (hμ : Integrable (fun t => t) μ) (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s)) := by
  rw [strike_sub hμ, mem_Icc, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  exact spread_bounds h.le

lemma slope_left (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    Tendsto (fun s => (strike μ s - strike μ t) / (t - s)) (𝓝[<] t)
      (𝓝 (μ.real (Ici t))) := by
  rw [show μ.real (Ici t) = ∫ x, (Ici t).indicator (fun _ => (1 : ℝ)) x ∂μ from
    by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]]
  simp only [strike_sub hμ, ← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((spread_int ..).div_const _).1) _ (integrable_const _)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge x t with h | h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs hs'
      rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge), spread_eq_zero
        (le_of_lt hs) (le_of_lt hs'), zero_div]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (mem_Ici.mpr h), spread_eq_sub (le_of_lt hs) h,
        div_self (sub_pos.mpr hs).ne']
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_pos.mpr hs).ne')]
    exact abs_spread ..

lemma ext (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
    (h : ∀ s, strike μ s = strike ν s) :
    μ = ν := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  congr 1
  apply tendsto_nhds_unique (slope_left hμ _)
  simpa only [h] using slope_left hν t

lemma continuous (hμ : Integrable (fun t => t) μ) : Continuous (strike μ) := by
  apply LipschitzWith.continuous (K := ⟨μ.real univ, measureReal_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, strike_sub hμ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖spread s t x‖ ∂μ := norm_integral_le_integral_norm ..
    _ ≤ ∫ _x, |t - s| ∂μ := integral_mono (spread_int ..).norm (integrable_const _)
      (fun x => (Real.norm_eq_abs _).trans_le (abs_spread ..))
    _ = _ := by rw [integral_const, abs_sub_comm]; rfl

omit [IsFiniteMeasure μ] in
lemma strike_map {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    strike (μ.map f) s = ∫ x, max (f x - s) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

omit [IsFiniteMeasure μ] in
lemma int_map {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => x) (μ.map f) :=
  (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hf

abbrev rev (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => -x)

omit [IsFiniteMeasure μ] in
lemma rev_int (hμ : Integrable (fun x => x) μ) : Integrable (fun x => x) (rev μ) :=
  int_map hμ.neg

lemma put (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (-x - s) 0) μ :=
  (hμ.neg.sub (integrable_const s)).sup (integrable_const 0)

lemma put_call (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s - strike (rev μ) (-s) = (∫ x, x ∂μ) - μ.real univ * s := by
  rw [strike_map measurable_neg, strike, ← integral_sub (payoff hμ _) (put hμ _),
    ← smul_eq_mul, ← integral_const, ← integral_sub hμ (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

lemma abs_moment (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x| ∂μ) = strike μ 0 + strike (rev μ) 0 := by
  rw [strike_map measurable_neg, strike, ← integral_add (payoff hμ _) (put hμ _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

def both (μ : Measure ℝ) (s : ℝ) := 2 * (strike μ s + strike (rev μ) s)

lemma both_cont (hμ : Integrable (fun x => x) μ) : Continuous (both μ) :=
  continuous_const.mul ((continuous hμ).add (continuous (rev_int hμ)))

lemma both_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ both μ s :=
  mul_nonneg (by norm_num) (add_nonneg (nonneg ..) (nonneg ..))

lemma triangle_int (x : ℝ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (2 * (|x| - s))) = ENNReal.ofReal (x ^ 2) := by
  calc
    _ = ∫⁻ s in Ioi 0,
        (Ioc 0 |x|).indicator (fun y => ENNReal.ofReal (2 * (|x| - y))) s := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [indicator_apply]
          split_ifs with h
          · rfl
          · have : |x| < s := lt_of_not_ge fun he => h ⟨hs, he⟩
            exact ENNReal.ofReal_of_nonpos (by linarith)
    _ = ENNReal.ofReal (∫ s in Ioc 0 |x|, 2 * (|x| - s)) := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (abs_nonneg x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      · congr 1
        linarith [sq_abs x]
      · exact continuous_const.intervalIntegrable ..
      · exact continuous_id.intervalIntegrable ..

lemma both_ennreal (hμ : Integrable (fun x => x) μ) (hs : 0 ≤ s) :
    ENNReal.ofReal (both μ s) = ∫⁻ x, ENNReal.ofReal (2 * (|x| - s)) ∂μ := by
  rw [both, strike_map measurable_neg, strike,
    ← integral_add (payoff hμ _) (put hμ _), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro x
    rcases le_total s |x| with h | h
    · congr 1
      grind
    · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos] <;> grind
  · exact ((payoff hμ _).add (put hμ _)).const_mul _
  · exact .of_forall fun _ => mul_nonneg (by norm_num) (add_nonneg
      (le_max_right ..) (le_max_right ..))

lemma sq_ennreal (hμ : Integrable (fun x => x) μ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (both μ s)) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
  simp only [← triangle_int]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact both_ennreal hμ (le_of_lt hs)

lemma sq_integrable_iff (hμ : Integrable (fun x => x) μ) :
    Integrable (fun x => x ^ 2) μ ↔ IntegrableOn (both μ) (Ioi 0) := by
  have e : HasFiniteIntegral (fun x => x ^ 2) μ ↔
      HasFiniteIntegral (both μ) (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _),
      hasFiniteIntegral_iff_ofReal (.of_forall (both_nonneg μ)), sq_ennreal hμ]
  exact ⟨fun h => ⟨(both_cont hμ).aestronglyMeasurable, e.mp h.2⟩,
    fun h => ⟨by fun_prop, e.mpr h.2⟩⟩

lemma of_sq (hμ : Integrable (fun x => x ^ 2) μ) : Integrable (fun x => x) μ := by
  apply (hμ.add (integrable_const 1)).mono' (by fun_prop)
  filter_upwards with x
  change ‖x‖ ≤ x ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma both_integrable (hμ : Integrable (fun x => x ^ 2) μ) :
    IntegrableOn (both μ) (Ioi 0) := (sq_integrable_iff (of_sq hμ)).mp hμ

lemma sq_integral (hμ : Integrable (fun x => x ^ 2) μ) :
    (∫ x, x ^ 2 ∂μ) = ∫ s in Ioi 0, both μ s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg x) hμ.1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (both_nonneg μ)) (both_integrable hμ).1,
    sq_ennreal (of_sq hμ)]

lemma dominance (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
    (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
    (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν := by
  have hm := of_sq hμ
  have hn := of_sq hν
  have id (s : ℝ) : both ν s - both μ s =
      2 * ((strike ν s - strike μ s) + (strike ν (-s) - strike μ (-s))) := by
    have e := put_call hm (-s)
    have f := put_call hn (-s)
    rw [h₀, h₁] at e
    rw [neg_neg] at e f
    unfold both
    linarith
  have hg : both μ ≤ both ν := fun s => by linarith [id s, h s, h (-s)]
  rw [sq_integral hμ, sq_integral hν]
  have p := both_integrable hμ
  have q := both_integrable hν
  refine (integral_mono p q hg).eq_or_lt.imp_left fun e => ?_
  have e' := Measure.eqOn_open_of_ae_eq
    ((integral_eq_iff_of_ae_le p q (.of_forall hg)).mp e) isOpen_Ioi
    (both_cont hm).continuousOn (both_cont hn).continuousOn
  have E := e'.closure (both_cont hm) (both_cont hn)
  rw [closure_Ioi] at E
  refine ext hm hn fun s => ?_
  rcases le_total 0 s with r | r
  · linarith [id s, E (mem_Ici.mpr r), h s, h (-s)]
  · have g := id (-s)
    rw [neg_neg] at g
    linarith [E (mem_Ici.mpr (neg_nonneg.mpr r)), h s, h (-s)]

end Strike

lemma strikeAPI : StrikeAPI where
  strike_ext := Strike.ext
  strike_secant h _ _ := Strike.secant h
  strike_dominance := Strike.dominance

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

open Strike

def Tracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → C s - C t = ∫ x, spread s t x ∂μ

namespace Tracks

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m s t : ℝ}

lemma reverse (h : Tracks μ C)
    (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    Tracks (rev μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (spread_int ..).1]
  have e : (fun x => spread s t (-x)) = fun x => (t - s) - spread (-t) (-s) x := by
    ext x
    unfold spread
    grind
  rw [e, integral_sub (integrable_const _) (spread_int ..), integral_const,
    ← h _ _ (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s)
  have ht := he (-t)
  rw [neg_neg] at hs ht
  linarith

lemma payoff (h : Tracks μ C) (hc : 0 ≤ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ strike μ s = C s := by
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (spread s n x))
        (fun n => (spread_int ..).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [spread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h _ _ hn, ofReal_integral_eq_lintegral_ofReal (spread_int ..)
        (.of_forall (spread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right ..
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [strike, integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal (hc s)]

lemma unique {G V : ℝ → ℝ}
    (h : ∀ s t, s < t → |G s - G t| ≤ (V s - V t) * (t - s))
    (hst : s < t) :
    G s = G t := by
  have k (n : ℕ) (a b : ℝ) (hab : a < b) :
      |G a - G b| ≤ (1 / 2 : ℝ) ^ n * ((V a - V b) * (b - a)) := by
    induction n generalizing a b with
    | zero => simpa using h a b hab
    | succ n ih =>
      calc
        _ ≤ |G a - G ((a + b) / 2)| + |G ((a + b) / 2) - G b| := abs_sub_le ..
        _ ≤ _ := (add_le_add (ih a _ (by linarith)) (ih _ b (by linarith))).trans_eq
          (by rw [pow_succ]; ring)
  have hm := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const _)
    (fun n => k n s t hst)
  simpa [sub_eq_zero] using hm

lemma of_bounds (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈
    Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    Tracks μ C := by
  let G (s : ℝ) := C s - ∫ x, spread s 0 x ∂μ
  have sub (s t : ℝ) : G s - G t = (C s - C t) - ∫ x, spread s t x ∂μ := by
    rw [show spread s t = fun x => spread s 0 x - spread t 0 x from by
      ext; unfold spread; ring, integral_sub (spread_int ..) (spread_int ..)]
    unfold G
    ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := spread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

end Tracks

structure PricePair (C D : ℝ → ℝ) (R m : ℝ) : Prop where
  rate : 0 ≤ R
  call_nonneg : 0 ≤ C
  put_nonneg : 0 ≤ D
  anti_call : Antitone C
  anti_put : Antitone D
  parity (s : ℝ) : C s - D (-s) = m - R * s
  cont : Continuous C
  convex : ConvexOn ℝ univ C
  call_tail : Tendsto C atTop (𝓝 0)
  put_tail : Tendsto D atTop (𝓝 0)

namespace PricePair

def quant (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  Classical.epsilon fun x => ∀ y, C x + r * x ≤ C y + r * y

def secant (C : ℝ → ℝ) (s t : ℝ) := (C s - C t) / (t - s)

def law (C : ℝ → ℝ) (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).map (quant C)

variable {C D : ℝ → ℝ} {R m r s t : ℝ}

instance : IsFiniteMeasure (law C R) := by unfold law; infer_instance

variable (h : PricePair C D R m)
include h

lemma quant_min (hr : r ∈ Ioo 0 R) :
    ∀ y, C (quant C r) + r * quant C r ≤ C y + r * y := by
  refine Classical.epsilon_spec (p := fun x => ∀ y, C x + r * x ≤ C y + r * y) ?_
  apply (h.cont.add (continuous_const.mul continuous_id')).exists_forall_le' 0
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot ((m - C 0) / (R - r))] with x hx
    have hp : 0 ≤ D (-x) := h.put_nonneg _
    linarith [(le_div_iff₀ (sub_pos.mpr hr.2)).mp hx, h.parity x]
  · filter_upwards [eventually_ge_atTop (C 0 / r)] with x hx
    have hp : 0 ≤ C x := h.call_nonneg _
    linarith [(div_le_iff₀ hr.1).mp hx]

lemma quant_anti : AntitoneOn (quant C) (Ioo 0 R) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [h.quant_min ha (quant C b), h.quant_min hb (quant C a)]

lemma quant_meas : AEMeasurable (quant C) (volume.restrict (Ioo 0 R)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
  apply Antitone.measurable
  exact fun a b hab => h.quant_anti a.2 b.2 hab

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    law C R s = volume (quant C ⁻¹' s ∩ Ioo 0 R) := by
  rw [law, Measure.map_apply_of_aemeasurable h.quant_meas hs,
    Measure.restrict_apply' measurableSet_Ioo]

lemma mass : (law C R).real univ = R := by
  rw [Measure.real, h.law_apply MeasurableSet.univ, preimage_univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h.rate]

lemma secant_mem (hst : s < t) : secant C s t ∈ Icc 0 R := by
  rw [secant, mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
  constructor
  · linarith [h.anti_call hst.le]
  · linarith [h.parity s, h.parity t, h.anti_put (neg_le_neg hst.le)]

lemma secant_adj {u : ℝ} (hst : s < t) (htu : t < u) : secant C t u ≤ secant C s t := by
  unfold secant
  rw [← neg_sub (C u), ← neg_sub (C t) (C s), neg_div, neg_div, neg_le_neg_iff]
  exact h.convex.slope_mono_adjacent trivial trivial hst htu

lemma secant_hi (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : quant C r ≤ s) :
    secant C s t ≤ r := by
  rcases hq.eq_or_lt with rfl | hlt
  · rw [secant, div_le_iff₀ (sub_pos.mpr hst)]
    linarith [h.quant_min hr t]
  · refine (h.secant_adj hlt hst).trans ?_
    rw [secant, div_le_iff₀ (sub_pos.mpr hlt)]
    linarith [h.quant_min hr s]

lemma secant_lo (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : t < quant C r) :
    r ≤ secant C s t := by
  refine le_trans ?_ (h.secant_adj hst hq)
  rw [secant, le_div_iff₀ (sub_pos.mpr hq)]
  linarith [h.quant_min hr t]

lemma tracks : Tracks (law C R) C := by
  apply Tracks.of_bounds
  intro s t hst
  let p := secant C s t
  have hp : p ∈ Icc 0 R := h.secant_mem hst
  constructor
  · have g : law C R (Ioi t) ≤ ENNReal.ofReal p := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioc 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioc, sub_zero]]
      exact measure_mono fun r hr => ⟨hr.2.1, h.secant_lo hst hr.2 hr.1⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (ENNReal.toReal_ofReal hp.1)
  · have g : ENNReal.ofReal p ≤ law C R (Ioi s) := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioo 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioo, sub_zero]]
      apply measure_mono
      intro r hr
      have he : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le hp.2⟩
      exact ⟨lt_of_not_ge fun hn => hr.2.not_ge (h.secant_hi hst he hn), he⟩
    exact (ENNReal.toReal_ofReal hp.1).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) g)

lemma tracks_rev : Tracks (rev (law C R)) D :=
  h.tracks.reverse (by rw [h.mass]; exact h.parity)

lemma call (s : ℝ) : strike (law C R) s = C s :=
  (h.tracks.payoff h.call_nonneg h.call_tail s).2

lemma put (s : ℝ) : strike (rev (law C R)) s = D s :=
  (h.tracks_rev.payoff h.put_nonneg h.put_tail s).2

lemma int : Integrable (fun x => x) (law C R) := by
  have hp := (h.tracks.payoff h.call_nonneg h.call_tail 0).1
  have hn := (h.tracks_rev.payoff h.put_nonneg h.put_tail 0).1.comp_measurable measurable_neg
  apply (hp.sub hn).congr
  filter_upwards with x
  change max (x - 0) 0 - max (-x - 0) 0 = x
  grind

lemma mean : (∫ x, x ∂law C R) = m := by
  have e := Strike.put_call h.int 0
  rw [h.call, h.put, h.parity, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact e.symm

end Conjectures.Bsd.ShaAvTensorV1.AR.PricePair
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped unitInterval

variable {X : Type*} [WBT X]

lemma call_convex (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb he
  have h := call_chord_le x x y y ⟨b, hb, by linarith⟩ s t
  rw [chord_same, chord_same] at h
  rw [show a = 1 - b by linarith]
  exact h

lemma pricePair (x y : X) :
    PricePair (call x y) (call y x) (rate X) (len y - len x) where
  rate := rate_nonneg
  call_nonneg := call_nonneg x y
  put_nonneg := call_nonneg y x
  anti_call := antitone_call ..
  anti_put := antitone_call ..
  parity := call_sub_rev x y
  cont := call_cont ..
  convex := call_convex ..
  call_tail := tendsto_call_tail ..
  put_tail := tendsto_call_tail ..

lemma displ_eq_law (x y : X) : displ x y = PricePair.law (call x y) (rate X) := by
  have h := pricePair x y
  obtain ⟨_, hi, hs⟩ : IsFiniteMeasure (displ x y) ∧
      Integrable (fun t => t) (displ x y) ∧ ∀ s, call x y s = strike (displ x y) s :=
    Classical.epsilon_spec (p := fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s)
      ⟨_, inferInstance, h.int, fun s => (h.call s).symm⟩
  exact Strike.ext hi h.int fun s => by rw [h.call, hs]

namespace Displ

variable (x y : X)

lemma finite : IsFiniteMeasure (displ x y) := by rw [displ_eq_law]; infer_instance

local instance : IsFiniteMeasure (displ x y) := finite x y

lemma mass : (displ x y).real univ = rate X := by
  rw [displ_eq_law]; exact (pricePair x y).mass

lemma int : Integrable (fun t => t) (displ x y) := by
  rw [displ_eq_law]; exact (pricePair x y).int

lemma strike_call (s : ℝ) : strike (displ x y) s = call x y s := by
  rw [displ_eq_law]; exact (pricePair x y).call s

lemma put (s : ℝ) : strike (Strike.rev (displ x y)) s = call y x s := by
  rw [displ_eq_law]; exact (pricePair x y).put s

lemma both : Strike.both (displ x y) = fun s => 2 * (call x y s + call y x s) := by
  ext
  rw [Strike.both, strike_call, put]

lemma sq : Integrable (fun t => t ^ 2) (displ x y) := by
  rw [Strike.sq_integrable_iff (int x y), both]
  exact ((integrableCall x y 0).integrable.add (integrableCall y x 0)).const_mul _

lemma unique {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable (fun t => t) ν)
    (hc : ∀ s, call x y s = strike ν s) :
    displ x y = ν := Strike.ext (int x y) hi fun s => by rw [strike_call, hc]

lemma of_map {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ)
    (hc : ∀ s, call x y s = ∫ t, max (f t - s) 0 ∂μ) :
    displ x y = μ.map f :=
  unique x y (Strike.int_map hi) fun s => by
    rw [hc, strike, integral_map hi.aemeasurable (by fun_prop)]

lemma self : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (rate X) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply unique
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro s
    rw [call_self, strike, integral_smul_measure, integral_dirac, zero_sub,
      ENNReal.toReal_ofReal rate_nonneg, smul_eq_mul]

lemma shift_right (r : ℝ) : displ x (shift y r) = (displ x y).map (· + r) := by
  apply of_map
  · exact (int x y).add (integrable_const _)
  · intro s
    rw [call_shift_right, ← strike_call, strike]
    congr 1
    ext t
    rw [show t - (s - r) = t + r - s by ring]

lemma scale {x' y' : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, call x' y' (r * s) = r * call x y s)
    (h₀ : r = 0 → y' = x') :
    displ x' y' = (displ x y).map (r * ·) := by
  apply of_map
  · exact (int x y).const_mul _
  · intro t
    rcases hr.eq_or_lt with rfl | hp
    · rw [h₀ rfl, call_self]
      simp only [zero_mul, zero_sub, integral_const, mass, smul_eq_mul]
    rw [← mul_div_cancel₀ t hp.ne', h, ← strike_call, strike, ← integral_const_mul]
    congr 1
    ext s
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

lemma max_map (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s) := by
  apply of_map
  · exact (integrable_const s).sup (int x y)
  · intro t
    have e : call x (y ⊔ shift x s) t =
        call x y (max s t) + rate X * (max s t - t) := by
      have he : shift x s ⊔ shift x t = shift x (max s t) :=
        ((monotone_shift x).map_sup s t).symm
      rw [call, gap_eq_sup, sup_assoc, he, call, gap_eq_sup, len_shift x t, len_shift x (max s t)]
      ring
    rw [e, ← strike_call, strike, ← mass x y, ← smul_eq_mul, ← integral_const,
      ← integral_add (Strike.payoff (int ..) _) (integrable_const _)]
    congr 1
    ext
    grind

lemma min_map (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s) := by
  apply of_map
  · exact (integrable_const s).inf (int x y)
  · intro t
    have e : call x (y ⊓ shift x s) t = call x y (min s t) - call x y s := by
      have he : shift x s ⊓ shift x t = shift x (min s t) :=
        ((monotone_shift x).map_inf s t).symm
      rw [call, gap_eq, inf_assoc, he, call, gap_eq, call, gap_eq]
      ring
    rw [e, ← strike_call, ← strike_call, Strike.strike_sub (int ..)]
    congr 1
    ext
    unfold Strike.spread
    grind

lemma theory : LawTheory X where
  displ_finite := finite
  displ_mass := mass
  displ_int := int
  displ_sq := sq
  displ_call := strike_call
  displ_mean x y := by rw [displ_eq_law]; exact (pricePair x y).mean
  displ_abs x y := by
    rw [Strike.abs_moment (int ..), put, strike_call, call_zero, call_zero, d1, add_comm]
  displ_area x y := by
    rw [Strike.sq_integral (sq ..), both, integral_const_mul, area]
  integrableOn_call := integrableCall
  area_le := area_bound
  area_eq_iff := area_exact_iff
  displ_self := self
  displ_rev x y := (unique y x (Strike.rev_int (int ..)) (fun s => (put ..).symm)).symm
  displ_shift_right := shift_right
  displ_chord x y t := scale x y t.2.1 (call_chord x y t) fun h => by
    rw [show t = 0 from Subtype.ext h]; simp [chord_zero]
  displ_le h := (Strike.ae_le_iff (int ..) _).mp ((strike_call ..).trans (gap_of_le h))
  displ_inf := min_map
  displ_sup := max_map

end Displ

lemma displAPI : DisplAPI where
  laws _ _ := Displ.theory

lemma displ_scale_dil {C : Type*} [WBTCone C] (x y : C) {s : ℝ} (hs : 0 ≤ s) :
    displ (dil s x) (dil s y) = (displ x y).map (s * ·) :=
  Displ.scale x y hs (call_dil x y hs) fun h => by simp [h, dil_zero_left]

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

local instance : DisplAPI := displAPI
local instance {X : Type*} [Flags X] : RankLat (IndicatorObj X) := IndicatorObj.intrinsic

variable {X : Type*} [BTCone X] {x y : X} {t r : ℝ}

def ramp (x : X) (t r : ℝ) := clip (shift (dil r x) (1 - r * t)) 0 1

lemma ramp_cap (x : X) (t r : ℝ) : InCap 0 1 (ramp x t r) :=
  inCap_clip _ zero_le_one

lemma ramp_repr (x : X) (t : ℝ) (hr : 0 ≤ r) :
    ramp x t r = shift (dil r (shift x (-t) ⊓ 0)) 1 ⊔ 0 := by
  rw [ramp, clip, dil_inf, dil_shift hr, dil_zero, shift_inf, shift_origin,
    shift_shift, anchor_zero, show r * -t + 1 = 1 - r * t by ring]

lemma dil_anti_of_nonpos (hx : x ≤ 0) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    dil s x ≤ dil r x := by
  have e : dil (s - r) x ≤ 0 := by simpa [dil_zero] using dil_mono (s - r) hx
  simpa [← dil_add (sub_nonneg.mpr hrs) hr, zero_cadd] using cadd_mono e (le_refl (dil r x))

lemma ramp_anti (x : X) (t : ℝ) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ramp x t s ≤ ramp x t r := by
  rw [ramp_repr _ _ (hr.trans hrs), ramp_repr _ _ hr]
  exact sup_le_sup (shift_mono _ (dil_anti_of_nonpos inf_le_right hr hrs)) le_rfl

lemma clip_sup_cone (x y : X) (a b : ℝ) :
    clip (x ⊔ y) a b = clip x a b ⊔ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, inf_comm, h.distrib (h.anchor_mem b) hx hy,
    inf_comm _ x, inf_comm _ y, clip, clip, sup_sup_sup_comm _ (anchor a), sup_idem]

lemma MaxFlat.codistrib {Z : Type*} [WBTCone Z] {S : Set Z} (h : MaxFlat S)
    {x y z : Z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
  symm
  rw [h.distrib (h.sup_mem hx hy) hx hz, inf_eq_right.mpr le_sup_left,
    inf_comm, h.distrib hz hx hy, ← sup_assoc,
    sup_eq_left.mpr (show z ⊓ x ≤ x from inf_le_right), inf_comm]

lemma clip_inf_cone (x y : X) (a b : ℝ) :
    clip (x ⊓ y) a b = clip x a b ⊓ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, clip, clip, sup_comm, sup_comm (x ⊓ _), sup_comm (y ⊓ _),
    ← h.codistrib (h.anchor_mem _) (h.inf_mem hx (h.anchor_mem _)) (h.inf_mem hy (h.anchor_mem _)),
    inf_inf_inf_comm x (anchor b), inf_idem]

def breakPoint (x : X) (t : ℝ) : X :=
  letI := WBT.cond X
  ⨅ r, ramp x t (max r 0)

lemma tendsto_ramp (x : X) (t : ℝ) :
    Tendsto (ramp x t) atTop (𝓝 (breakPoint x t)) := by
  let := WBT.cond X
  have h : Antitone (fun r => ramp x t (max r 0)) :=
    fun _ _ hrs => ramp_anti x t (le_max_right ..) (max_le_max hrs le_rfl)
  refine (tendsto_atTop_ciInf h ⟨_, forall_mem_range.mpr fun _ => (ramp_cap ..).1⟩).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [max_eq_left hr]

lemma break_cap (x : X) (t : ℝ) : InCap 0 1 (breakPoint x t) :=
  isClosed_Icc.mem_of_tendsto (tendsto_ramp ..) (.of_forall (ramp_cap x t))

namespace Ramp

def real (t r x : ℝ) : ℝ := max 0 (min 1 (r * x + (1 - r * t)))

lemma continuous (t r : ℝ) : Continuous (real t r) := by unfold real; fun_prop

lemma map (x : X) (t : ℝ) (hr : 0 ≤ r) :
    displ 0 (ramp x t r) = (displ 0 x).map (real t r) := by
  have h := displ_scale_dil 0 x hr
  rw [dil_zero] at h
  rw [ramp, clip, anchor, anchor, displ_sup, displ_inf, displ_shift_right, h,
    Measure.map_map, Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

lemma real_mem (t r x : ℝ) : real t r x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma real_eventually (t x : ℝ) :
    ∀ᶠ r in atTop, real t r x = if t ≤ x then 1 else 0 := by
  rcases le_or_gt t x with h | h
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [real, ite_eq_left h, min_eq_left (by linarith [mul_le_mul_of_nonneg_left h hr]),
      max_eq_right zero_le_one]
  · filter_upwards [eventually_ge_atTop (1 / (t - x))] with r hr
    rw [real, ite_eq_right h.not_ge]
    exact max_eq_left (min_le_of_right_le (by linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hr]))

lemma moment (x : X) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => ∫ s, s ^ n ∂displ 0 (ramp x t r)) atTop
      (𝓝 ((displ 0 x).real (Ici t))) := by
  have h : Tendsto (fun r => ∫ s, real t r s ^ n ∂displ 0 x) atTop
      (𝓝 (∫ s, (Ici t).indicator (fun _ => (1 : ℝ)) s ∂displ 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => ((continuous t r).pow n).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun s => ?_)
    · filter_upwards with r
      filter_upwards with s
      obtain ⟨hp, hq⟩ := real_mem t r s
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
      exact pow_le_one₀ hp hq
    · apply tendsto_const_nhds.congr'
      filter_upwards [real_eventually t s] with r hr
      rw [hr, indicator_apply]
      simp only [mem_Ici]
      split_ifs
      · rw [one_pow]
      · rw [zero_pow hn]
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map x t hr, integral_map (continuous ..).measurable.aemeasurable (by fun_prop)]

end Ramp

lemma break_len (x : X) (t : ℝ) :
    len (breakPoint x t) = (displ 0 x).real (Ici t) := by
  apply tendsto_nhds_unique (tendsto_len (tendsto_ramp x t))
  simpa only [pow_one, displ_mean, len_zero, sub_zero] using Ramp.moment x t 1 (by decide)

lemma break_ind (x : X) (t : ℝ) : IsInd (breakPoint x t) := by
  refine ⟨anchor_zero.symm.trans_le (break_cap ..).1, (break_cap ..).2, ?_⟩
  rw [break_len]
  apply tendsto_nhds_unique ((tendsto_size (tendsto_ramp x t)).pow 2)
  simpa only [displ_area, area_bt, dist_origin_left] using Ramp.moment x t 2 (by decide)

lemma break_sup (x y : X) (t : ℝ) :
    breakPoint (x ⊔ y) t = breakPoint x t ⊔ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).sup_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_sup, shift_sup, clip_sup_cone])

lemma break_inf (x y : X) (t : ℝ) :
    breakPoint (x ⊓ y) t = breakPoint x t ⊓ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).inf_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_inf, shift_inf, clip_inf_cone])

lemma break_anti (x : X) : Antitone (breakPoint x) := by
  intro s t h
  apply le_of_tendsto_of_tendsto (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact clip_mono _ _ (monotone_shift _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h hr) _))

lemma break_shift (x : X) (s t : ℝ) :
    breakPoint (shift x s) t = breakPoint x (t - s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [ramp, ramp, dil_shift hr, shift_shift, show r * s + (1 - r * t) = 1 - r * (t - s) by ring]

lemma break_dil (x : X) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    breakPoint (dil s x) t = breakPoint x (t / s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).comp (tendsto_id.atTop_mul_const hs))
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Function.comp_apply, id_eq, ramp, ramp, dil_dil hr hs.le, mul_assoc, mul_div_cancel₀ t hs.ne']

lemma displ_nonneg (h : 0 ≤ x) : ∀ᵐ t ∂displ 0 x, 0 ≤ t := by
  have e := displ_le (show 0 ≤ shift x 0 by simpa [shift_zero])
  rw [← displ_rev] at e
  simpa using ae_of_ae_map measurable_neg.aemeasurable e

lemma IsInd.bernoulli (h : IsInd x) : ∀ᵐ t ∂displ 0 x, t = 0 ∨ t = 1 := by
  have e : (fun t : ℝ => t ^ 2) =ᵐ[displ 0 x] (fun t => t) := by
    apply (integral_eq_iff_of_ae_le (displ_sq ..) (displ_int ..) _).mp
    · rw [displ_area, area_bt, dist_origin_left, h.2.2, displ_mean, len_zero, sub_zero]
    · filter_upwards [displ_nonneg h.1, displ_le h.2.1] with t hp hq
      nlinarith
  filter_upwards [e] with t ht
  rw [show t = 1 ↔ t - 1 = 0 from sub_eq_zero.symm, ← mul_eq_zero]
  linarith

lemma IsInd.len_break_of_mem (h : IsInd x) (ht : 0 < t) (ht' : t ≤ 1) :
    len (breakPoint x t) = len x := by
  rw [break_len]
  have e : (∫ z, (Ici t).indicator (fun _ => (1 : ℝ)) z ∂displ 0 x) =
      ∫ z, z ∂displ 0 x := by
    apply integral_congr_ae
    filter_upwards [h.bernoulli] with z hz
    rcases hz with rfl | rfl
    · rw [indicator_of_notMem (mt mem_Ici.mp ht.not_ge)]
    · rw [indicator_of_mem (mem_Ici.mpr ht')]
  rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one, displ_mean,
    len_zero, sub_zero] at e

lemma IsInd.break_one (h : IsInd x) : breakPoint x 1 = x := by
  apply eq_of_len_eq _ (h.len_break_of_mem zero_lt_one le_rfl)
  apply le_of_tendsto (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (ramp_anti _ _ zero_le_one hr).trans_eq ?_
  rw [ramp, mul_one, sub_self, dil_one, shift_zero, h.cap.clip_eq]

lemma IsInd.break_eq (h : IsInd x) (t : ℝ) :
    breakPoint x t = if t ≤ 0 then anchor 1 else if t ≤ 1 then x else 0 := by
  split_ifs with htt ht
  · apply eq_of_len_eq (break_ind x t).2.1
    rw [break_len, len_anchor, mul_one, ← displ_mass 0 x]
    unfold Measure.real
    rw [measure_congr (show Ici t =ᵐ[displ 0 x] univ from by
      filter_upwards [displ_nonneg h.1] with z hz
      exact iff_of_true (htt.trans hz) trivial)]
  · exact (eq_of_len_eq (h.break_one.symm.trans_le (break_anti x ht))
      (h.len_break_of_mem (not_le.mp htt) ht).symm).symm
  · symm
    apply eq_of_len_eq (break_ind x t).1
    rw [len_zero, break_len,
      Measure.real, measure_congr (show Ici t =ᵐ[displ 0 x] (∅ : Set ℝ) from by
        filter_upwards [displ_le h.2.1] with z hz
        exact iff_of_false (hz.trans_lt (not_le.mp ht)).not_ge (fun h => h)),
      measure_empty, ENNReal.toReal_zero]

end Conjectures.Bsd.ShaAvTensorV1.AR
end
end
end
