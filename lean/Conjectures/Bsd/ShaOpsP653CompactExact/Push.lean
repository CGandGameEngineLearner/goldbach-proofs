import Mathlib
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2

/-!
# Push maps on flags and completion of bounded sublattices

Adapted from OpenAI, openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
The source files in that directory are
  ShaFiniteness/Flags/Push.lean
  ShaFiniteness/Flags/Basis.lean
  ShaFiniteness/Flags/Sub.lean
  ShaFiniteness/Flags/Restrict.lean
  HeckeWeil/AR/Cut.lean
  HeckeWeil/AR/CallLaw.lean
SPDX-License-Identifier: Apache-2.0
https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE

Changes for p653. Use the imported rank lattices, flags and map structures.
State the cut and displacement laws as typeclass hypotheses only where needed.
Keep the assembly and finite approximation helpers private. Construct the
complete sublattice directly using convergence of finite suprema and infima.
Define bounded sublattices using just the lattice and endpoint classes so
restriction needs no tape instance. Integrate cut lengths and calls directly
to prove scaling without any additional strike-law assumptions.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open AR MeasureTheory Filter Set Topology
open scoped unitInterval ENNReal

section

variable {X : Type*} [Flags X] {x y : X}

private lemma ext_of_cuts (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma AR.cut_mono (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t := le_iff_cut.mp h t

private lemma cut_of_assembly {f : ℝ → Obj X} (hf : IsFil f) : cut (assemble X f) = f := by
  rw [assemble, dite_eq_left hf]
  exact (exists_cut f hf).choose_spec

lemma AR.area_bt {B : Type*} [BT B] [LawTheory B] (a b : B) : area a b = dist a b ^ 2 :=
  (LawTheory.area_eq_iff (bt_tight a)).mpr (bt_tight b)

lemma AR.displ_second {A : Type*} [WBT A] [LawTheory A] {a b : A}
    (ha : Tight a) (hb : Tight b) :
    (∫ t, t ^ 2 ∂displ a b) = dist a b ^ 2 :=
  (LawTheory.displ_area ..).trans ((LawTheory.area_eq_iff ha).mpr hb)

end

section

open AR.CutTheory AR.LawTheory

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

lemma len_le (U : L) : len (f U) ≤ c * len U := by simpa only [p.bot, dist_bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa only [p.top, len_top] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa only [p.top, dist_top] using p.dist_le (u t) ⊤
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
  congrFun (cut_of_assembly (p.isFil (isFil_cut x))) t

lemma push_mono : Monotone (push f : X → Y) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push, p.cut_push]
  exact p.mono (cut_mono h t)

lemma push_zero : push f (0 : X) = (0 : Y) := by
  refine ext_of_cuts fun t => ?_
  rw [p.cut_push, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift (x : X) (s : ℝ) : push f (shift x s) = shift (push f x : Y) s := by
  refine ext_of_cuts fun t => ?_
  rw [cut_shift, p.cut_push, p.cut_push, cut_shift]

lemma push_anchor (s : ℝ) : push f (anchor s : X) = (anchor s : Y) := by
  rw [anchor, anchor, p.push_shift, p.push_zero]

lemma push_ind (U : Obj X) : push f (ind U : X) = (ind (f U) : Y) := by
  refine ext_of_cuts fun t => ?_
  rw [p.cut_push, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil (s : ℝ) (x : X) : push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h, p.push_zero]
  · refine ext_of_cuts fun t => ?_
    rw [cut_dil h, p.cut_push, p.cut_push, cut_dil h]

section
variable [CutTheory X] [CutTheory Y]

lemma push_clip (x : X) (a b : ℝ) : push f (clip x a b) = clip (push f x : Y) a b := by
  refine ext_of_cuts fun t => ?_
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

variable [LawTheory X] [LawTheory Y]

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

end

lemma push_comp {g : Obj Y → Obj Z} (q : Push d g) (x : X) :
    push (g ∘ f) x = (push g (push f x : Y) : Z) := by
  refine ext_of_cuts fun t => ?_
  rw [(q.comp p).cut_push, q.cut_push, p.cut_push]
  rfl

end Push

lemma push_id (x : X) : push id x = x :=
  ext_of_cuts fun _ => Push.id.cut_push ..

open CAT

lemma chord_defect {A B : Type*} [Cat A] [Cat B] {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2) (x y : A) (t : I) :
    dist (f (chord x y t)) (chord (f x) (f y) t) ^ 2 ≤
      (1 - t) * t * (c * dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left, dist_chord_right]
  ring

section
variable [CutTheory X] [CutTheory Y] [LawTheory X] [LawTheory Y]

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

end

namespace Grade

section
variable {f : L → M} (p : Grade c f)
include p

lemma bot : f ⊥ = ⊥ := AR.len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma total_eq : total M = c * total L := by simpa only [p.top, len_top] using p.len_eq ⊤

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

lemma dist_sq_of_displ [LawTheory X] [LawTheory Y] {x y : X} {z w : Y}
    (hc : 0 ≤ c) (h : displ z w = ENNReal.ofReal c • displ x y) :
    dist z w ^ 2 = c * dist x y ^ 2 := by
  rw [← displ_second (bt_tight _) (bt_tight _), h, integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _), smul_eq_mul, ENNReal.toReal_ofReal hc]

section
variable [CutTheory X] [CutTheory Y] [LawTheory X] [LawTheory Y]

lemma tail_displ' (x : X) (t : ℝ) :
    displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← tail_displ, ofReal_measureReal]

lemma marginal_scale {x : X} {z : Y} (hc : 0 ≤ c)
    (h : ∀ t, len (cut z t) = c * len (cut x t)) :
    displ 0 z = ENNReal.ofReal c • displ 0 x := by
  have : IsFiniteMeasure (ENNReal.ofReal c • displ 0 x) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ', smul_apply, tail_displ', h, ENNReal.ofReal_mul hc, smul_eq_mul]

end

namespace Grade

variable {f : Obj X → Obj Y} (p : Grade c f)
include p

lemma len_push (x : X) : len (push f x : Y) = c * len x := by
  rw [len_eq_cut, len_eq_cut x, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change tailLen (cut (push f x : Y)) t = c * tailLen (cut x) t
  unfold tailLen
  rw [p.toPush.cut_push, p.len_eq, p.total_eq]
  split <;> simp only [mul_sub, mul_zero]

variable [CutTheory X] [CutTheory Y]

lemma rate_eq : rate Y = c * rate X := by
  rw [← total_obj, ← total_obj]
  exact p.total_eq

variable [LawTheory X] [LawTheory Y]

lemma marginal_push (x : X) :
    displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x :=
  marginal_scale p.nonneg fun t => by rw [p.toPush.cut_push, p.len_eq]

lemma size_push_sq (x : X) : size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  rw [size, size, dist_comm, dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)

lemma le_pair_push (x y : X) :
    c * pair x y ≤ pair (push f x : Y) (push f y) := by
  rw [pair, pair, p.size_push_sq, p.size_push_sq, ← mul_div_assoc, mul_sub, mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)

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
variable [CutTheory X] [CutTheory Y]

lemma gap_push (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push, p.gap_eq]

lemma call_push (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← p.toPush.push_shift, p.gap_push, call]

variable [LawTheory X] [LawTheory Y]

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  simp_rw [p.call_push, mul_add]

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

end Embed

lemma Embed.isometry_push [CutTheory X] [CutTheory Y] [LawTheory X] [LawTheory Y]
    {f : Obj X → Obj Y} (hf : Embed 1 f) :
    Isometry (push f : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [hf.dist_push_sq, one_mul]

namespace RIso

lemma embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma toPush (e : RIso L M) : Push 1 e := e.embed.toPush

end RIso

end

section

private lemma tendsto_finset_sup {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

private lemma tendsto_finset_inf {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

variable {L : Type*} [RankLat L]

/-- Sublattice including top and bottom, to be used as a dense set of cuts. -/
structure IsBasisLattice {L : Type*} [Lattice L] [BoundedOrder L] (D : Set L) : Prop
    extends IsSublattice D where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D

theorem isBasisLattice_univ : IsBasisLattice (univ : Set L) :=
  ⟨isSublattice_univ, trivial, trivial⟩

theorem completeSublattice_isBasisLattice (S : CompleteSublattice L) :
    IsBasisLattice (S : Set L) :=
  ⟨S.toSublattice.isSublattice, S.bot_mem, S.top_mem⟩

namespace IsBasisLattice

variable {D E : Set L} (h : IsBasisLattice D)
include h

theorem inter (k : IsBasisLattice E) : IsBasisLattice (D ∩ E) :=
  ⟨h.1.inter k.1, ⟨h.bot_mem, k.bot_mem⟩, ⟨h.top_mem, k.top_mem⟩⟩

theorem sup_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊔ b ∈ D :=
  h.supClosed ha hb

theorem inf_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊓ b ∈ D :=
  h.infClosed ha hb

theorem ofClosure : IsBasisLattice (closure D) where
  supClosed _ ha _ hb := map_mem_closure₂ continuous_sup ha hb (fun _ a _ b => h.sup_mem a b)
  infClosed _ ha _ hb := map_mem_closure₂ continuous_inf ha hb (fun _ a _ b => h.inf_mem a b)
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem

/-- Metric closure as a complete sublattice. -/
def complete (h : IsBasisLattice D) : CompleteSublattice L :=
  { carrier := closure D
    supClosed' := h.ofClosure.supClosed
    infClosed' := h.ofClosure.infClosed
    sSupClosed' := by
      intro t ht
      rw [sSup_eq_iSup']
      exact isClosed_closure.mem_of_tendsto (tendsto_finset_sup _)
        (.of_forall fun s => Finset.sup_mem _ h.ofClosure.bot_mem h.ofClosure.supClosed
          s _ fun i _ => ht i.property)
    sInfClosed' := by
      intro t ht
      rw [sInf_eq_iInf']
      exact isClosed_closure.mem_of_tendsto (tendsto_finset_inf _)
        (.of_forall fun s => Finset.inf_mem _ h.ofClosure.top_mem h.ofClosure.infClosed
          s _ fun i _ => ht i.property) }

theorem mem_complete {x : L} : x ∈ h.complete ↔ x ∈ closure D := Iff.rfl

theorem subset_complete : D ⊆ h.complete := subset_closure

theorem restrict (S : CompleteSublattice L) : IsBasisLattice {x : S | (x : L) ∈ D} where
  supClosed _ ha _ hb := h.sup_mem ha hb
  infClosed _ ha _ hb := h.inf_mem ha hb
  bot_mem := h.bot_mem
  top_mem := h.top_mem

theorem dense : Dense {x : h.complete | (x : L) ∈ D} :=
  Subtype.dense_iff.mpr (closure_mono fun x hx => ⟨⟨x, h.subset_complete hx⟩, hx, rfl⟩)

end IsBasisLattice

end

/-- A finite sum formula for calls in both directions gives the same formula
for squared distance by integrating over positive thresholds. -/
lemma dist_sq_of_weighted_call {ι : Type*} [Fintype ι]
    {A : Type*} [BT A] [LawTheory A] {B : ι → Type*} [∀ i, BT (B i)] [∀ i, LawTheory (B i)]
    (w : ι → ℝ) {x y : A} (u v : ∀ i, B i)
    (h : ∀ s, call x y s = ∑ i, w i * call (u i) (v i) s)
    (k : ∀ s, call y x s = ∑ i, w i * call (v i) (u i) s) :
    dist x y ^ 2 = ∑ i, w i * dist (u i) (v i) ^ 2 := by
  have hs : (fun s => call x y s + call y x s) =
      fun s => ∑ i, w i * (call (u i) (v i) s + call (v i) (u i) s) := by
    funext s
    simp only [h, k, mul_add, Finset.sum_add_distrib]
  rw [← area_bt, area, hs, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ← area_bt, area, mul_left_comm]
  · exact fun i _ => (Integrable.add (LawTheory.integrableOn_call ..)
      (LawTheory.integrableOn_call ..)).const_mul _

end Conjectures.Bsd.ShaAvImpossibleV1

end
