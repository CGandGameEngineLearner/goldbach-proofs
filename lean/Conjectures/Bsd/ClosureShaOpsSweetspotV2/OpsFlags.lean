import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge

/-!
ArenaTopClean.OpsFlags — 13 missing Flags/* modules packed over M20Edge.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd ===


/-!
# Cut of a cone sum when one input is simple
-/

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Topology Filter

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X] {g : Levels} {x : X}

omit [ScoreTheory X] in
lemma Levels.Supports.exists_eq (p : g.Supports x) (t : ℝ) :
    cut x t = ⊥ ∨ ∃ i, t ≤ g i ∧ cut x t = cut x (g i) := by
  cases t using g.cases with
  | lo h => exact .inr ⟨0,h,(p.lo h).trans (p.lo le_rfl).symm⟩
  | gap i l r => exact .inr ⟨_,r,p.gap i l r⟩
  | hi h => exact .inl (p.hi h)

lemma Levels.Supports.cut_cadd (p : g.Supports x) (y : X) (t : ℝ) :
    cut (cadd x y) t = ⨆ i, cut x (g i) ⊓ cut y (t - g i) := by
  refine le_antisymm ?_ (iSup_le fun i => by simpa using inf_le_cut_cadd x y (g i) (t - g i))
  let f s i := cut x (g i) ⊓ cut y (s - g i)
  have h : Tendsto (fun s => ⨆ i, f s i) (𝓝[<] t) (𝓝 (⨆ i, f t i)) := by
    simp_rw [← Finset.sup_univ_eq_iSup]
    refine Tendsto.finset_sup_nhds_apply fun i _ => tendsto_const_nhds.inf_nhds ?_
    have e : Tendsto (fun s => s - g i) (𝓝[<] t) (𝓝[≤] (t - g i)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _),
         eventually_mem_nhdsWithin.mono fun s h => sub_le_sub_right (show s < t from h).le (g i)⟩
    exact Tendsto.comp ((isFil_cut y).left _) e
  apply ge_of_tendsto h
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  refine (cut_cadd_le x y hs).trans (iSup_le fun a => ?_)
  rcases p.exists_eq a with e | ⟨i,h,e⟩
  · simp [e]
  · exact le_iSup_of_le i (inf_le_inf e.le (antitone_cut y (sub_le_sub_left h _)))

lemma Simple.rec_cut_cadd (p : Simple x) (y : X) (t : ℝ) (P : Obj X → Prop)
    (term : ∀ a, P (cut x a ⊓ cut y (t - a))) (sup : ∀ a b, P a → P b → P (a ⊔ b)) :
    P (cut (cadd x y) t) := by
  obtain ⟨g,p⟩ := p.levels
  rw [p.cut_cadd, ← Finset.sup_univ_eq_iSup, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.sup'_induction _ _ (fun _ h _ => sup _ _ h) (fun _ _ => term _)

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush ===


/-!
# The mesh under maps on cuts
-/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y] {g : Levels} {x y : X}
variable {c : ℝ} {f : Obj X → Obj Y}

namespace Levels.Supports

theorem d1_eq (hx : g.Supports x) (hy : g.Supports y) :
    d1 x y = ∑ i, g.jump i * dist (cut x (g i.succ)) (cut y (g i.succ)) := by
  rw [← integral_dist_cut, ← g.integral_eq (f := fun t => dist (cut x t) (cut y t))]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases not_and_or.mp ht with l|h
    · rw [hx.lo (not_lt.mp l), hy.lo (not_lt.mp l), dist_self]
    · rw [hx.hi (not_le.mp h), hy.hi (not_le.mp h), dist_self]
  · intro i t ht
    rw [hx.gap i ht.1 ht.2, hy.gap i ht.1 ht.2]

theorem push (h : g.Supports x) (p : Push c f) : g.Supports (push f x : Y) := by
  intro s t hst
  rw [p.cut_push, p.cut_push, h hst]

end Levels.Supports

theorem Push.push_round (p : Push c f) (g : Levels) (x : X) :
    push f (g.round x) = g.round (push f x : Y) := by
  apply ((g.supports_round x).push p).ext (g.supports_round _)
  intro i
  rw [g.cut_round, p.cut_push, p.cut_push, g.cut_round]

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology ===


/-!
# Flags on a finite grid: topology and push
-/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

variable {X Y : Type*} [Flags X] [Flags Y]
variable {g : Levels} {x y : X} {f : Obj X → Obj Y} {c : ℝ}

namespace Levels

namespace Supports

lemma inf (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊓ y) := by
  intro _ _ h
  rw [cut_inf, cut_inf, hx h, hy h]

lemma sup (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊔ y) := by
  intro _ _ h
  rw [cut_sup, cut_sup, hx h, hy h]

end Supports

lemma tendsto_of_samples {ι : Type*} {l : Filter ι} {u : ι → X}
    (hx : g.Supports x) (hu : ∀ᶠ i in l, g.Supports (u i))
    (h : ∀ j : Fin g.n,
      Tendsto (fun i => cut (u i) (g j.succ)) l (𝓝 (cut x (g j.succ)))) :
    Tendsto u l (𝓝 x) := by
  have hd : Tendsto (fun i => d1 (u i) x) l (𝓝 0) := by
    have k := tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (g.jump j)
    simp only [mul_zero, Finset.sum_const_zero] at k
    exact k.congr' (hu.mono fun _ hi => (hi.d1_eq hx).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  have k := (hd.const_mul (g.hi - g.lo)).sqrt
  rw [mul_zero, Real.sqrt_zero] at k
  exact squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (hu.mono fun _ hi => Real.le_sqrt_of_sq_le (dist_sq_cap hi.cap hx.cap)) k

variable (g)

lemma continuous_extend {L : Type*} [RankLat L] (t : ℝ) :
    Continuous fun a : Fin g.n → L => g.extend a t := by
  simp_rw [extend, ← Finset.sup_univ_eq_iSup]
  apply Continuous.finset_sup_apply
  intro i _
  by_cases h : t ≤ g i
  · simp only [h, iSup_pos]
    cases i using Fin.cases <;> simp [continuous_apply, continuous_const]
  · simp [h, continuous_const]

lemma continuous_cut_flag (t : ℝ) : Continuous fun a => cut (g.flag a : X) t := by
  simp_rw [cut_flag_eq]
  exact g.continuous_extend t

lemma continuous_flag : Continuous (g.flag : _ → X) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_of_samples (g.supports_flag _) (.of_forall g.supports_flag)
    (fun _ => (g.continuous_cut_flag _).tendsto a)

end Levels

lemma Simple.push (hx : Simple x) (hf : Push c f) : Simple (push f x : Y) := by
  obtain ⟨_, h⟩ := hx.levels
  exact (h.push hf).simple

lemma Push.push_flag (hf : Push c f) {a : Fin g.n → Obj X} (ha : Antitone a) :
    push f (g.flag a : X) = (g.flag (fun i => f (a i)) : Y) := by
  refine ((g.supports_flag _).push hf).ext (g.supports_flag _) (fun i => ?_)
  rw [hf.cut_push, g.cut_flag ha]
  exact (g.cut_flag (hf.mono.comp_antitone ha) i).symm

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.DialIndep ===


/-!
# Rank independence of disjoint chamber levels

For a normalized meter, two dial flags on disjoint bits have jointly
Gaussian apartment scores and covariance zero. Hence their levels have
multiplicative intersection ranks. Transporting by a common gate gives
this also for chamber flags on disjoint bits.
-/

namespace OAI.NumberTheory.ShaFiniteness.Meter
open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory MeasureTheory Filter Set

variable {X : Type*} [Flags X] (m : Meter X)

section
variable {S : Set X} {μ : Measure (X → ℝ)}
  (law : ScoreLaw S μ) (hs : ∀ a, m.dial a ∈ S)
include law hs

private lemma ae_dial_smul (r : ℝ) (a) :
    ∀ᵐ w ∂μ, w (m.dial (r • a)) = r * w (m.dial a) := by
  rcases le_total 0 r with h|h
  · rw [m.dial_smul h]; exact law.ae_dil (hs _) h
  · have e := law.ae_cadd (hs (r • a)) (hs ((-r) • a))
    have hn : 0 ≤ -r := by simpa using h
    rw [← m.dial_add, ← add_smul, add_neg_cancel, zero_smul, m.dial_zero, m.dial_smul hn] at e
    filter_upwards [e, law.ae_dil (hs a) hn, law.ae_zero] with w h k z
    linarith

private lemma dial_gauss (hr : rate X = 1) (a b) :
    HasGaussianLaw (fun w => (w (m.dial a), w (m.dial b))) μ := by
  refine ⟨by fun_prop, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  let r := L (1,0)
  let s := L (0,1)
  have e (x y : ℝ) : L (x,y) = r * x + s * y := by
    rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) from by ext <;> simp,
      map_add, map_smul, map_smul, mul_comm r, mul_comm s]
    rfl
  have eq : (L ∘ (fun w => (w (m.dial a), w (m.dial b)))) =ᵐ[μ]
      (fun w => w (m.dial (r • a + s • b))) := by
    filter_upwards [law.ae_cadd (hs (r • a)) (hs (s • b)), m.ae_dial_smul law hs r a,
      m.ae_dial_smul law hs s b] with w h ha hb
    rw [Function.comp_apply, m.dial_add, h, ha, hb, e]
  rw [Measure.map_congr eq, law.map_eval (hs _), m.dial_law, hr, ENNReal.ofReal_one,
    one_smul, one_smul]
  exact ⟨_, _, rfl⟩

private lemma dial_indep (hr : rate X = 1) {a b : Vec} (h : Disjoint a.support b.support) :
    IndepFun (fun w => w (m.dial a)) (fun w => w (m.dial b)) μ := by
  apply (m.dial_gauss law hs hr a b).indepFun_of_covariance_eq_zero
  simp only [covariance, law.integral (hs _), len_dial, mul_zero, sub_zero,
    law.integral_mul (hs a) (hs b), m.pair_dial_of_disjoint h]

end

lemma len_inf_dial (hr : rate X = 1) {a b : Vec} (h : Disjoint a.support b.support)
    (s t : ℝ) : len (cut (m.dial a) s ⊓ cut (m.dial b) t)
      = len (cut (m.dial a) s) * len (cut (m.dial b) t) := by
  obtain ⟨S, inc, hs⟩ := m.flat_dial.exists_max
  obtain ⟨μ, law⟩ := hs.scores
  have mem (c) := inc (mem_range_self c)
  have ha := hs.cut_mem (mem a) s
  have hb := hs.cut_mem (mem b) t
  have rank {u} (hu : ind u ∈ S) : len u = μ.real (seen u) := by rw [law.measure_seen hu, one_mul]
  rw [rank (hs.patch.inf_mem ha hb), rank ha, rank hb,
    measureReal_congr (law.seen_inf ha hb)]
  let ea := law.seen_cut (mem a) s
  let eb := law.seen_cut (mem b) t
  rw [measureReal_congr (ea.inter eb), measureReal_congr ea, measureReal_congr eb]
  have hi := (m.dial_indep law mem hr h).measure_inter_preimage_eq_mul
    (Ici s) (Ici t) measurableSet_Ici measurableSet_Ici
  exact (congrArg ENNReal.toReal hi).trans ENNReal.toReal_mul

variable {I J : Set ℕ}

lemma len_inf_eval (hr : rate X = 1) {a b : Chamber} (ha : a.On I) (hb : b.On J)
    (d : Disjoint I J) (s t : ℝ) :
    len (cut (m.eval a) s ⊓ cut (m.eval b) t) =
      len (cut (m.eval a) s) * len (cut (m.eval b) t) := by
  rw [← m.eval_combine_left ha hb d, ← m.eval_combine_right ha hb d,
    cut_gateAct, cut_gateAct, ← OrderIso.map_inf, RIso.len_eq, RIso.len_eq, RIso.len_eq]
  exact m.len_inf_dial hr (Finset.disjoint_coe.mp (d.mono ha.support hb.support)) s t

lemma Ch.len_inf {m : Meter X} {x y : X} (hx : m.Ch I x) (hy : m.Ch J y)
    (hr : rate X = 1) (d : Disjoint I J) (s t : ℝ) :
    len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t) := by
  obtain ⟨_,ha,rfl⟩ := hx
  obtain ⟨_,hb,rfl⟩ := hy
  exact m.len_inf_eval hr ha hb d s t

end OAI.NumberTheory.ShaFiniteness.Meter
-- === END OAI.NumberTheory.ShaFiniteness.Flags.DialIndep ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsMirror ===


/-!
# Mirror grid

Two step flags with reversed complementary levels are opposite.
-/

namespace OAI.NumberTheory.ShaFiniteness.Levels
open OAI.NumberTheory.HeckeWeil.AR

variable (g : Levels)

def mirror : Levels where
  n := g.n
  val i := -g i.rev
  strictMono := fun _ _ h => neg_lt_neg (g.strictMono (Fin.rev_lt_rev.mpr h))

lemma mirror_val (i) : g.mirror i = -g i.rev := rfl

lemma mirror_lo : g.mirror.lo = -g.hi := by rw [lo, mirror_val, Fin.rev_zero]; rfl

lemma mirror_hi : g.mirror.hi = -g.lo := by rw [hi, mirror_val, Fin.rev_last]; rfl

lemma mirror_jump (i) : g.mirror.jump i = g.jump i.rev := by
  simp only [jump, mirror_val, Fin.rev_succ, Fin.rev_castSucc, neg_sub_neg]
  rfl

lemma sum_mirror (f : Fin g.mirror.n → ℝ) :
    ∑ i, g.mirror.jump i * f i = ∑ i : Fin g.n, g.jump i * f i.rev := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change g.mirror.jump i.rev * f i.rev = g.jump i * f i.rev
  rw [mirror_jump, Fin.rev_rev]

variable {X : Type*} [Flags X] {x y : X}

structure Mirror (x y : X) : Prop where
  supports : g.Supports x
  supports' : g.mirror.Supports y
  compl (i : Fin g.n) : IsCompl (cut x (g i.succ)) (cut y (g.mirror i.rev.succ))

variable [CutTheory X] {g}

lemma Mirror.trace_sum (h : g.Mirror x y) : len x + len y = 0 := by
  rw [h.supports.len_eq, h.supports'.len_eq, sum_mirror, mirror_lo,
    show ∀ a b c d : ℝ, a + b + (c + d) = a + c + (b + d) by intro _ _ _ _; ring,
    ← Finset.sum_add_distrib]
  have e (i : Fin g.n) : len (cut x (g i.succ)) + len (cut y (g.mirror i.rev.succ)) = rate X := by
    rw [← len_val, (h.compl i).sup_eq_top, (h.compl i).inf_eq_bot, len_bot, len_top,
      total_obj, zero_add]
  have hsum : (∑ i : Fin g.n, (g.jump i * len (cut x (g.val i.succ)) +
      g.jump i * len (cut y (g.mirror.val i.rev.succ)))) =
      ∑ i : Fin g.n, g.jump i * rate X :=
    Finset.sum_congr rfl fun i _ => by rw [← mul_add, e i]
  change g.lo * rate X + -g.hi * rate X +
      ∑ i : Fin g.n, (g.jump i * len (cut x (g.val i.succ)) +
        g.jump i * len (cut y (g.mirror.val i.rev.succ))) = 0
  rw [hsum, ← Finset.sum_mul, g.sum_jump]
  ring

lemma Mirror.cadd_eq [ScoreTheory X] (h : g.Mirror x y) : cadd x y = 0 := by
  refine eq_of_len_eq ?_ (by rw [len_cadd, h.trace_sum, len_zero])
  rw [← anchor_zero, le_anchor_iff]
  intro t ht
  rw [h.supports.cut_cadd]
  refine bot_unique (iSup_le fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    rw [val_zero, h.supports'.hi (by rw [mirror_hi]; linarith)]
    exact inf_le_right
  | succ i =>
    let s := min (t - g i.succ) (g.mirror i.rev.succ)
    have l : g.mirror i.rev.castSucc < s :=
      lt_min (by
        change -(g (i.rev.castSucc.rev)) < t - g i.succ
        rw [Fin.rev_castSucc, Fin.rev_rev]; linarith)
        (g.mirror.lt_succ i.rev)
    refine le_trans (inf_le_inf le_rfl (antitone_cut y (min_le_left _ (g.mirror i.rev.succ)))) ?_
    rw [h.supports'.gap i.rev l (min_le_right ..)]
    exact (h.compl i).inf_eq_bot.le

end OAI.NumberTheory.ShaFiniteness.Levels
-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsMirror ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Convex ===


/-!
# Convexity of layer extension on simple flags
-/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {D : Set (Obj X)} {f : Obj X → ℝ}

/-- A simple flag with cuts in D. -/
structure SimpleOn (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

theorem Simple.on_univ (hx : Simple x) : SimpleOn univ x :=
  ⟨hx, fun _ => trivial⟩

theorem SimpleOn.shift (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (shift x a) :=
  ⟨hx.simple.shift a, fun t => by rw [cut_shift]; exact hx.mem _⟩

variable [CutTheory X]

theorem SimpleOn.top_mem (hx : SimpleOn D x) : ⊤ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.top_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.bot_mem (hx : SimpleOn D x) : ⊥ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.bot_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.dil (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (dil a x) := by
  refine ⟨hx.simple.dil a, fun t => ?_⟩
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha, cut_zero]
    split
    · exact hx.top_mem
    · exact hx.bot_mem
  · rw [cut_dil ha]; exact hx.mem _

theorem SimpleOn.inf (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by
    rw [cut_inf]; exact hD.infClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.sup (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by
    rw [cut_sup]; exact hD.supClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (l : List ℝ) :
    SimpleOn D (Fold.run l (x,y)).1 ∧ SimpleOn D (Fold.run l (x,y)).2 := by
  induction l with
  | nil => exact ⟨hx,hy⟩
  | cons r l ih =>
    exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD, (ih.1.shift r).sup (ih.2.shift (-r)) hD⟩

theorem SimpleOn.spread_run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (l : List ℝ) :
    spread f (Fold.run l (x,y)).1 + spread f (Fold.run l (x,y)).2 ≤ spread f x + spread f y := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    obtain ⟨a,b⟩ := hx.run hy hD l
    have h₁ := a.shift r
    have h₂ := b.shift (-r)
    apply (h₁.simple.spread_inf_sup h₂.simple hf
      (fun t => hs _ (h₁.mem t) _ (h₂.mem t))).trans
    rw [a.simple.spread_shift hf, b.simple.spread_shift hf]
    exact (le_of_eq (by ring)).trans ih

variable [ScoreTheory X]

theorem SimpleOn.cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) : SimpleOn D (cadd x y) := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := (hx.run hy hD l).1
  rw [e] at h
  exact h.dil 2

theorem Simple.cadd (hx : Simple x) (hy : Simple y) : Simple (cadd x y) :=
  (hx.on_univ.cadd hy.on_univ isSublattice_univ).simple

theorem SimpleOn.chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (t : I) : SimpleOn D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _) hD

theorem Simple.chord (hx : Simple x) (hy : Simple y) (t : I) : Simple (chord x y t) :=
  (hx.on_univ.chord hy.on_univ isSublattice_univ t).simple

theorem SimpleOn.spread_cadd_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.cadd x y) ≤ spread f x + spread f y := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := hx.spread_run hy hD hf hs l
  rw [e] at h
  rw [cadd_eq, spread_dil hf (by norm_num), two_mul]
  exact h

/-- The layer extension of a submodular function is convex on simple flags.
Only requires submodularity on a sublattice covering the inputs. -/
theorem SimpleOn.spread_chord_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (t : I) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.chord x y t) ≤ (1 - (t : ℝ)) * spread f x + t * spread f y := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).spread_cadd_le (hy.dil _) hD hf hs

theorem SimpleOn.le_spread_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) :
    spread f x + spread f y ≤ spread f (OAI.NumberTheory.HeckeWeil.AR.cadd x y) := by
  have h := hx.spread_cadd_le hy hD (f := fun a => - f a)
    (by simp [hf]) (fun a ha b hb => by linarith [hs a ha b hb])
  rw [spread_neg, spread_neg, spread_neg] at h
  linarith

theorem SimpleOn.le_spread_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) (t : I) :
    (1 - (t : ℝ)) * spread f x + t * spread f y ≤ spread f (OAI.NumberTheory.HeckeWeil.AR.chord x y t) := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).le_spread_cadd (hy.dil _) hD hf hs

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.Convex ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel ===


/-!
# Chamber levels

They have complements among chamber levels on the same block. Also a
rounded chamber has an opposite using these levels.
-/

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Filter

variable {X : Type*} [Flags X] {x y : X}

lemma isCompl_cut (h : cadd x y = 0) {t : ℝ} (ht : displ 0 x {t} = 0) :
    IsCompl (cut x t) (cut y (-t)) := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have ne : ∀ᵐ w ∂μ, w x ≠ t := by
    rw [ae_iff]; simp_rw [not_ne_iff]
    change μ ((fun w => w x) ⁻¹' {t}) = 0
    rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t), m.map_eval hx]
    simpa
  have a := hs.cut_mem hx t
  have b := hs.cut_mem hy (-t)
  have e : ∀ᵐ w ∂μ, w x + w y = 0 := by
    filter_upwards [m.ae_cadd hx hy, m.ae_zero] with w e z
    rwa [h, z, eq_comm] at e
  have r : ∀ᵐ w ∂μ, (w ∈ seen (cut x t) ↔ w ∉ seen (cut y (-t))) := by
    filter_upwards [m.seen_cut hx t, m.seen_cut hy (-t), e, ne] with w s u e ne
    rw [s, u]
    rw [not_le]; constructor <;> intro <;> rcases ne.lt_or_gt with h|h <;> linarith
  refine IsCompl.of_eq (bot_unique ?_) (top_unique ?_)
  · apply (m.seen_le_iff hs (hs.patch.inf_mem a b) hs.patch.bot_mem).mp
    filter_upwards [m.seen_inf a b, r] with w hi rw hw
    exact (rw.mp (hi.mp hw).1 (hi.mp hw).2).elim
  · apply (m.seen_le_iff hs hs.patch.top_mem (hs.patch.sup_mem a b)).mp
    filter_upwards [m.seen_sup a b, r] with w hsup rw _
    exact hsup.mpr (or_iff_not_imp_right.mpr rw.mpr)

variable {I J : Set ℕ}

def Chamber.back (c : Chamber) : Chamber := ⟨c.gate, -c.vec⟩

lemma Chamber.On.back {c : Chamber} (hc : c.On I) : c.back.On I :=
  ⟨hc.gate, by simpa [Chamber.back] using hc.support⟩

namespace Meter

variable (m : Meter X)

lemma cadd_back (c : Chamber) : cadd (m.eval c) (m.eval c.back) = 0 := by
  simp only [eval, Chamber.back, act, ← gateAct_cadd, ← dial_add, add_neg_cancel, m.dial_zero,
    gateAct_zero]

def Level (I : Set ℕ) (u : Obj X) : Prop := ∃ x, m.Ch I x ∧ ∃ t, cut x t = u

lemma level_bot : m.Level I ⊥ := ⟨_,m.ch_zero I,1,by simp [cut_zero]⟩

lemma level_top : m.Level I ⊤ := ⟨_,m.ch_zero I,0,by simp [cut_zero]⟩

variable {m} {u v : Obj X}

lemma Ch.level (hx : m.Ch I x) (t) : m.Level I (cut x t) := ⟨_,hx,t,rfl⟩

lemma Level.mono (hu : m.Level I u) (h : I ⊆ J) : m.Level J u :=
  let ⟨_, hx, t, e⟩ := hu; ⟨_, hx.mono h, t, e⟩

lemma Level.len_inf (hu : m.Level I u) (hv : m.Level J v)
    (hr : rate X = 1) (d : Disjoint I J) : len (u ⊓ v) = len u * len v := by
  obtain ⟨_,hx,s,rfl⟩ := hu
  obtain ⟨_,hy,t,rfl⟩ := hv
  exact hx.len_inf hy hr d s t

lemma Ch.exists_opp (hx : m.Ch I x) : ∃ y, m.Ch I y ∧ OAI.NumberTheory.HeckeWeil.AR.cadd x y = 0 := by
  obtain ⟨c,hc,rfl⟩ := hx
  exact ⟨_, m.ch_eval hc.back, m.cadd_back c⟩

lemma Ch.displ_singleton (hx : m.Ch I x) (hne : x ≠ 0) (t : ℝ) :
    displ 0 x {t} = 0 := by
  obtain ⟨c,_,rfl⟩ := hx
  have h : (varianceBits c.vec).toNNReal ≠ 0 := by
    intro h
    have e : varianceBits c.vec = 0 := by
      rw [← Real.coe_toNNReal _ (varianceBits_nonneg _), h]; norm_cast
    exact hne (size_eq_zero.mp (sq_eq_zero_iff.mp (by rw [size_eval_sq, e, mul_zero])))
  have := nullSingletonClass_gaussianReal (μ := 0) h
  rw [law_eval]
  simp

lemma Ch.complements (hx : m.Ch I x) :
    ∃ f : ℝ → Obj X, Monotone f ∧ (∀ t, m.Level I (f t)) ∧ ∀ t, IsCompl (cut x t) (f t) := by
  by_cases hn : x = 0
  · subst x
    refine ⟨fun t => if t ≤ 0 then ⊥ else ⊤, ?_, fun t => ?_, fun t => ?_⟩
    · intro s t h; dsimp only; split_ifs <;> simp; linarith
    · dsimp only; split
      · exact m.level_bot
      · exact m.level_top
    · rw [cut_zero]; dsimp only; split <;> exact IsCompl.of_eq (by simp) (by simp)
  obtain ⟨y,hy,e⟩ := hx.exists_opp
  exact ⟨_, fun _ _ h => antitone_cut y (neg_le_neg h), fun _ => hy.level _,
    fun _ => isCompl_cut e (hx.displ_singleton hn _)⟩

lemma Level.exists_compl (hu : m.Level I u) : ∃ v, m.Level I v ∧ IsCompl u v := by
  obtain ⟨_,hx,t,rfl⟩ := hu
  obtain ⟨_,_,l,c⟩ := hx.complements
  exact ⟨_,l t,c t⟩

lemma Ch.level_round (hx : m.Ch I x) (g : Levels) :
    SimpleOn {u | m.Level I u} (g.round x) := by
  have p := g.supports_round x
  exact ⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _ => by rw [g.cut_round]; exact hx.level _)⟩

lemma Ch.opp_round (hx : m.Ch I x) (g : Levels) :
    ∃ y, SimpleOn {u | m.Level I u} y ∧ OAI.NumberTheory.HeckeWeil.AR.cadd (g.round x) y = 0 := by
  obtain ⟨f,hf,l,c⟩ := hx.complements
  let d (i : Fin g.mirror.n) := f (g i.rev.succ)
  have a : Antitone d := fun _ _ h =>
    hf (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr h)))
  have p := g.mirror.supports_flag d
  refine ⟨_,⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _ => by rw [g.mirror.cut_flag a]; exact l _)⟩,?_⟩
  apply Levels.Mirror.cadd_eq (g := g)
  exact ⟨g.supports_round x, p, fun i => by
    have hm : cut (g.mirror.flag d) (g.mirror.val i.rev.succ) = d i.rev :=
      g.mirror.cut_flag a i.rev
    rw [g.cut_round, hm]
    have hdd : d i.rev = f (g i.succ) := by
      change f (g i.rev.rev.succ) = f (g i.succ)
      rw [Fin.rev_rev]
    rw [hdd]
    exact c (g i.succ)⟩

end Meter
end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Empirical ===


/-!
# Empirical bound

Take many copies of a centered chamber-level indicator in disjoint
addresses. Their successive cone-sum has norm at most O(√n), using the
*opposites* of new copies to bound the cross terms above. Pairing against
any fixed flag invariant under permutations on these addresses shows
nonpositive pairing.
-/

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR
open Set hiding pair_comm

variable {X : Type*} [Flags X]

lemma empirical (x y : ℕ → X) (h : ∀ n, cadd (x n) (y n) = 0)
    (hy : ∀ i j, i < j → 0 ≤ pair (x i) (y j))
    (z : X) (R c : ℝ) (hR : ∀ n, size (x n) = R) (hc : ∀ n, c ≤ pair (x n) z) :
    c ≤ 0 := by
  have aux (n : ℕ) : ∃ u, n*c ≤ pair u z ∧ size u ^ 2 ≤ n*R^2 ∧
      ∀ j ≥ n, 0 ≤ pair u (y j) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨u,h₁,h₂,h₃⟩ := ih
      refine ⟨cadd (x n) u, ?_, ?_, fun j hj =>
        (add_nonneg (hy n j hj) (h₃ j (le_of_lt hj))).trans (pair_cadd ..)⟩
      · push_cast
        exact le_trans (by linarith [hc n]) (pair_cadd ..)
      · rw [size_sq_cadd, hR, Nat.cast_succ]
        have p := pair_cadd (x n) (y n) u
        rw [h, pair_zero_left, pair_comm (y n) u] at p
        linarith [h₃ n le_rfl]
  by_contra! ch
  obtain ⟨n,hn⟩ := exists_nat_gt (R^2 * size z ^ 2 / c^2)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨u,h₁,h₂,-⟩ := aux n
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (lt_irrefl (((n : ℝ)*c)^2)) (calc
    ((n : ℝ)*c)^2 ≤ (size u * size z)^2 :=
      pow_le_pow_left₀ (by positivity) (h₁.trans (pair_le ..)) 2
    _ ≤ n * (R^2 * size z ^ 2) := by rw [mul_pow, ← mul_assoc]; gcongr
    _ < n * (n * c^2) := mul_lt_mul_of_pos_left hn hp
    _ = _ := by ring)

private def centerInd (u : Obj X) : X := shift (ind u) (-len u)

private lemma pair_centerInd (hr : rate X = 1) (u v : Obj X) :
    pair (centerInd u) (centerInd v) = len (u ⊓ v) - len u * len v := by
  simp only [centerInd, pair_shift_left, pair_shift_right, len_shift, hr, len_ind, pair_ind]
  ring

lemma len_add_of_isCompl {L : Type*} [RankLat L] {u v : L} (h : IsCompl u v) :
    len u + len v = total L := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add, len_top]

lemma cadd_ind_of_isCompl {u v : Obj X} (h : IsCompl u v) :
    cadd (ind u) (ind v) = anchor 1 := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, size_sq_cadd, size_sq_ind, size_sq_ind, pair_ind, h.inf_eq_bot, len_bot,
    pair_anchor, len_cadd, len_ind, len_ind, ← ind_top, size_sq_ind, len_top,
    len_add_of_isCompl h]
  ring

lemma pair_add_ind_le {u v : Obj X} (h : IsCompl u v) (z : X) :
    pair (ind u) z + pair (ind v) z ≤ len z := by
  exact (pair_cadd ..).trans (by rw [cadd_ind_of_isCompl h, pair_comm, pair_anchor, one_mul])

private lemma center_opp (hr : rate X = 1) {u v : Obj X} (h : IsCompl u v) :
    cadd (centerInd u) (centerInd v) = 0 := by
  rw [centerInd, centerInd, cadd_shift, ← neg_add, len_add_of_isCompl h, total_obj, hr,
    cadd_ind_of_isCompl h, shift_anchor, add_neg_cancel, anchor_zero]

lemma exists_disjoint_embeddings {I : Set ℕ} (hI : I.Infinite) :
    ∃ f : ℕ → ℕ ↪ ℕ, (∀ n, range (f n) ⊆ I) ∧
      ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)) := by
  let F := (Encodable.encode' (ℕ × ℕ)).trans (hI.natEmbedding I)
  let g := F.trans (Function.Embedding.subtype _)
  refine ⟨fun n => ⟨fun k => g (n,k), ?_⟩, ?_, ?_⟩
  · exact fun _ _ e => congrArg Prod.snd (g.injective e)
  · rintro n _ ⟨k,rfl⟩
    exact (F (n,k)).property
  · refine fun i j h => disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨l,e⟩
    exact h (congrArg Prod.fst (g.injective e.symm))

lemma gateAct_ind (ρ : GateAction (Obj X)) (g : Gate) (u : Obj X) :
    gateAct ρ g (ind u) = ind (ρ g u) :=
  (ρ g).toPush.push_ind _

namespace Meter.Level

variable {m : Meter X} {I : Set ℕ} {u : Obj X}

lemma exists_action (hu : m.Level I u) (e : ℕ ↪ ℕ) (he : range e ⊆ I) :
    ∃ g : Gate, g.On I ∧ m.Level (range e) (m.action g u) := by
  obtain ⟨_,⟨c,hc,rfl⟩,t,rfl⟩ := hu
  obtain ⟨g,o,h⟩ := m.realize_rename_id e c.bits
  refine ⟨g,o.mono (Set.union_subset ((c.on_iff).mp hc)
    ((Set.image_subset_range ..).trans he)),?_⟩
  refine ⟨_,m.ch_eval (c.rename_range e),t,?_⟩
  rw [← h c c.on_bits]
  exact cut_gateAct ..

lemma pair_le_prod (hu : m.Level I u) (hr : rate X = 1) (hI : I.Infinite)
    {z : X} (hz : ∀ g : Gate, g.On I → m.act g z = z) :
    pair (ind u) z ≤ len u * len z := by
  obtain ⟨e,he,d⟩ := exists_disjoint_embeddings hI
  choose g hg hp using fun n => hu.exists_action _ (he n)
  let p (n) := m.action (g n) u
  choose q hq h using fun n => (hp n).exists_compl
  have a (n) : centerInd (p n) = m.act (g n) (centerInd u) := by
    unfold p centerInd Meter.act
    rw [gateAct_shift, gateAct_ind, (m.action _).len_eq]
  suffices pair (centerInd u) z ≤ 0 by rw [centerInd, pair_shift_left] at this; linarith
  refine empirical (fun n => centerInd (p n)) (fun n => centerInd (q n))
    (fun n => center_opp hr (h n)) ?_ z (size (centerInd u)) _ ?_ ?_
  · intro i j lt
    rw [pair_centerInd hr, (hp i).len_inf (hq j) hr (d i j lt.ne), sub_self]
  · intro n; rw [a]; exact size_gateAct ..
  · intro n
    rw [← pair_gateAct m.action (g n) (centerInd u), a]
    rw [show gateAct m.action (g n) z = z from hz _ (hg n)]

lemma len_inf_le (hu : m.Level I u) (hr : rate X = 1) (hI : I.Infinite)
    {a : Obj X} (ha : ∀ g : Gate, g.On I → m.action g a = a) :
    len (u ⊓ a) ≤ len u * len a := by
  simpa only [pair_ind, len_ind] using hu.pair_le_prod hr hI (z := ind a)
    (fun g h => by rw [act, gateAct_ind, ha g h])

end Meter.Level
end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.Empirical ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Restrict ===


/-!
# Restricting flags and symmetries to a complete sublattice
-/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]
variable {X Y : Type*} [Flags X] [Flags Y]

lemma Embed.isometry_push {f : Obj X → Obj Y} (hf : Embed 1 f) :
    Isometry (push f : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [hf.dist_push_sq, one_mul]

lemma completeSublattice_embed (S : CompleteSublattice L) :
    Embed 1 ((↑) : S → L) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ := id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

variable {S : CompleteSublattice (Obj X)} [FTh S]

/-- Restrict a flag to the sublattice where it lives. -/
def Lives.restrict {x : X} (hx : Lives S x) : F S :=
  assemble _ (fun t => (⟨cut x t, hx t⟩ : S))

lemma Lives.cut_restrict {x : X} (hx : Lives S x) (t : ℝ) :
    cut hx.restrict t = (⟨cut x t, hx t⟩ : S) := by
  unfold Lives.restrict
  rw [cut_assemble]
  exact ⟨(isFil_cut x).anti, fun t => tendsto_subtype_rng.mpr ((isFil_cut x).left t),
    (isFil_cut x).tail⟩

/-- Include flags on a complete sublattice. -/
abbrev pushSub (y : F S) : X := push ((↑) : S → Obj X) y

lemma cut_pushSub (y : F S) (t : ℝ) : cut (pushSub y) t = Subtype.val (cut y t : S) :=
  (completeSublattice_embed S).toPush.cut_push (X := F S) y t

lemma isometry_pushSub : Isometry (pushSub : F S → X) :=
  (completeSublattice_embed S).isometry_push

lemma Lives.pushSub_restrict {x : X} (hx : Lives S x) : pushSub hx.restrict = x :=
  cut_ext fun t => by rw [cut_pushSub, hx.cut_restrict]

lemma lives_pushSub (y : F S) : Lives S (pushSub y) := by
  intro t
  rw [cut_pushSub]
  exact Subtype.property _

lemma restrict_pushSub (y : F S) : (lives_pushSub y).restrict = y :=
  isometry_pushSub.injective (lives_pushSub y).pushSub_restrict

/-- Restrict an isomorphism to complete sublattices in correspondence. -/
def RIso.restrict (e : RIso L M) (S : CompleteSublattice L) (T : CompleteSublattice M)
    (h : ∀ U, U ∈ S ↔ e U ∈ T) : RIso S T where
  toOrderIso := {
    toEquiv := e.toOrderIso.toEquiv.subtypeEquiv h
    map_rel_iff' := e.toOrderIso.map_rel_iff
  }
  len_eq U := e.len_eq U

lemma RIso.coe_restrict (e : RIso L M) (S : CompleteSublattice L) (T : CompleteSublattice M)
    (h) (U : S) : ↑(e.restrict S T h U) = e U :=
  rfl

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.Restrict ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.MeterMap ===


/-!
# Meter embeddings and restriction

A gate-equivariant embedding of rank lattices (up to constant scale factor)
transfers meters and their tensor property by flag push.

A gate-stable complete sublattice inherits a gate action.
-/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X Y : Type*} [Flags X] [Flags Y]
variable {c : ℝ} {f : Obj X → Obj Y}

lemma Push.push_gateAct (hf : Push c f)
    {ρ : GateAction (Obj X)} {σ : GateAction (Obj Y)} {g k : Gate}
    (h : ∀ U, f (ρ g U) = σ k (f U)) (x : X) :
    push f (gateAct ρ g x) = gateAct σ k (push f x : Y) := by
  refine cut_ext fun t => ?_
  rw [gateAct, gateAct, hf.cut_push, (ρ g).toPush.cut_push, (σ k).toPush.cut_push,
    hf.cut_push, h]

namespace Meter

variable (m : Meter X) (ρ : GateAction (Obj Y)) (hf : Embed c f)
variable (h : ∀ g U, f (m.action g U) = ρ g (f U))

/-- Transfer a meter along an equivariant embedding (up to scaling). -/
def map (hf : Embed c f) (h : ∀ g U, f (m.action g U) = ρ g (f U)) : Meter Y where
  action := ρ
  dial a := push f (m.dial a)
  dial_zero := by rw [m.dial_zero, hf.toPush.push_zero]
  dial_dist_sq a b := by rw [hf.dist_push_sq, m.dial_dist_sq, hf.toGrade.rate_eq, mul_assoc]
  dial_law a := by
    rw [hf.toGrade.marginal_push, m.dial_law, hf.toGrade.rate_eq,
      ENNReal.ofReal_mul hf.nonneg, mul_smul]
  pos _ _ g hp := by rw [← hf.toPush.push_gateAct (h g), m.pos _ _ _ hp]
  neg _ _ g hn := by rw [← hf.toPush.push_gateAct (h g), m.neg _ _ _ hn]

lemma action_map : (m.map ρ hf h).action = ρ := rfl

lemma dial_map (a) : (m.map ρ hf h).dial a = push f (m.dial a) := rfl

lemma eval_map (z) : (m.map ρ hf h).eval z = push f (m.eval z) :=
  (hf.toPush.push_gateAct (h z.gate) (m.dial z.vec)).symm

lemma read_map {α : Type*} (r : TapeBits → α) :
    (m.map ρ hf h).read r = push f (m.read r) :=
  m.eval_map ..

lemma tensor_map (ht : m.Tensor) : (m.map ρ hf h).Tensor := by
  intro I J hd x x' y y' hx hx' hy hy'
  rw [eval_map, eval_map, eval_map, eval_map, ← hf.push_cadd, ← hf.push_cadd,
    hf.dist_push_sq, hf.dist_push_sq, hf.dist_push_sq, ht hd hx hx' hy hy', mul_add]

end Meter

namespace GateAction

variable {L : Type*} [RankLat L]

lemma mem_iff_of_stable {ρ : GateAction L} {S : CompleteSublattice L}
    (h : ∀ g ⦃U⦄, U ∈ S → ρ g U ∈ S) (g U) : U ∈ S ↔ ρ g U ∈ S := by
  refine ⟨fun hu => h g hu, fun hu => ?_⟩
  simpa only [map_inv, RIso.inv_apply_apply] using h g⁻¹ hu

/-- Restrict a gate action to a stable sublattice. -/
def restrict (ρ : GateAction L) (S : CompleteSublattice L)
    (h : ∀ g ⦃U⦄, U ∈ S → ρ g U ∈ S) : GateAction S where
  toFun g := (ρ g).restrict S S (mem_iff_of_stable h g)
  map_one' := RIso.ext fun U => Subtype.ext (show ρ 1 U = _ from by rw [map_one]; rfl)
  map_mul' g k := RIso.ext fun U => Subtype.ext (show ρ (g * k) U = _ from by rw [map_mul]; rfl)

lemma coe_restrict (ρ : GateAction L) (S : CompleteSublattice L)
    (h) (g) (U : S) : ↑(ρ.restrict S h g U) = ρ g U :=
  rfl

end GateAction

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.MeterMap ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.MeterRename ===


/-!
# Reserving an infinite supply of addresses
-/


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set

variable (e : ℕ ↪ ℕ)

lemma agree_image (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I) x y ↔ Agree I (x ∘ e) (y ∘ e) :=
  ⟨fun h _ hi => h _ ⟨_,hi,rfl⟩, fun h => by rintro _ ⟨i,hi,rfl⟩; exact h i hi⟩

lemma agree_compl_image (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I)ᶜ x y ↔
      Agree Iᶜ (x ∘ e) (y ∘ e) ∧ Agree (range e)ᶜ x y := by
  constructor
  · exact fun h =>
      ⟨fun _ hi => h _ (by simpa using hi),
        fun _ hi => h _ (fun hm => hi (image_subset_range _ _ hm))⟩
  · rintro ⟨a,b⟩ i hi
    by_cases him : i ∈ range e
    · obtain ⟨j,rfl⟩ := him
      exact a j (fun hj => hi ⟨j,hj,rfl⟩)
    · exact b i him

lemma Gate.comp_rename (g : Gate) (x) : rename e g x ∘ e = g (x ∘ e) :=
  funext fun _ => rename_eval ..

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

def rename : Meter X where
  action := m.action.comp (Gate.rename e)
  dial a := m.dial (a.embDomain e)
  dial_zero := by rw [Finsupp.embDomain_zero, m.dial_zero]
  dial_dist_sq a b := by
    have sub : (a-b).embDomain e = a.embDomain e - b.embDomain e :=
      map_sub (Finsupp.embDomain.addMonoidHom e) a b
    rw [m.dial_dist_sq, ← sub, varianceBits_rename]
  dial_law a := by rw [m.dial_law, varianceBits_rename]
  pos S T g h := by
    rw [embDomain_ones, embDomain_ones]
    refine m.pos _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_image, agree_image,
      Gate.comp_rename, Gate.comp_rename, h]
  neg S T g h := by
    have neg (a : Vec) : (-a).embDomain e = -a.embDomain e :=
      map_neg (Finsupp.embDomain.addMonoidHom e) a
    rw [neg, neg, embDomain_ones, embDomain_ones]
    refine m.neg _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_compl_image, agree_compl_image,
      Gate.comp_rename, Gate.comp_rename, h]
    apply and_congr_right
    intro _
    exact forall₂_congr fun i hi => by rw [Gate.rename_out _ _ _ hi, Gate.rename_out _ _ _ hi]

lemma eval_rename (c : Chamber) :
    (m.rename e).eval c = m.eval (c.rename e) := rfl

end Meter

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.MeterRename ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Basis ===


/-!
# Bounded sublattices of rank lattices

Taking metric closure produces a complete sublattice.
-/


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [RankLat L]

/-- Sublattice including top and bottom, to be used as a dense set of cuts. -/
structure IsBasisLattice (D : Set L) : Prop extends IsSublattice D where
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
  Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.SubLat.ofClosed
    (closure D) h.ofClosure.bot_mem h.ofClosure.top_mem
    h.ofClosure.sup_mem h.ofClosure.inf_mem isClosed_closure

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
end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.Basis ===

end

section
-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity ===


/-!
# Density of simple flags on a sublattice

For a bounded sublattice D, the closure of the simple flags on D comprises
all flags living on the closure of D. In particular when D is dense these
simple flags are dense in the full flag space.
-/


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter

variable {X Y : Type*} [Flags X] [Flags Y]
variable {D : Set (Obj X)} {x : X}

theorem SimpleOn.mono {E : Set (Obj X)} (hx : SimpleOn D x) (h : D ⊆ E) :
    SimpleOn E x :=
  ⟨hx.simple, fun t => h (hx.mem t)⟩

theorem SimpleOn.push {f : Obj X → Obj Y} {c : ℝ} {E : Set (Obj Y)}
    (hx : SimpleOn D x) (hf : Push c f) (h : MapsTo f D E) :
    SimpleOn E (push f x : Y) :=
  ⟨hx.simple.push hf, fun t => by rw [hf.cut_push]; exact h (hx.mem t)⟩

namespace IsBasisLattice

variable (b : IsBasisLattice D)
include b

theorem simpleOn_ind {a : Obj X} (ha : a ∈ D) : SimpleOn D (ind a : X) := by
  refine ⟨simple_ind _, fun t => ?_⟩
  rw [cut_ind]
  split_ifs
  · exact b.top_mem
  · exact ha
  · exact b.bot_mem

theorem simpleOn_zero : SimpleOn D (0 : X) := by
  simpa using b.simpleOn_ind b.bot_mem

theorem simpleOn_anchor (s) : SimpleOn D (anchor s : X) :=
  b.simpleOn_zero.shift s

theorem simpleOn_flag (g : Levels) {a : Fin g.n → Obj X} (ha : ∀ i, a i ∈ D) :
    SimpleOn D (g.flag a : X) := by
  refine ⟨(g.supports_flag _).simple, fun t => ?_⟩
  rw [g.cut_flag_eq]
  refine b.supClosed.iSup_mem b.bot_mem fun i => b.supClosed.iSup_mem b.bot_mem fun _ => ?_
  cases i using Fin.cases
  · simpa using b.top_mem
  · simpa using ha _

theorem simpleOn_round (hx : ∀ t, cut x t ∈ D) (g : Levels) :
    SimpleOn D (g.round x) :=
  b.simpleOn_flag g fun _ => hx _

theorem mem_closure_simpleOn_iff :
    x ∈ closure {y | SimpleOn D y} ↔ Lives b.complete x := by
  constructor
  · exact fun hx => closure_minimal
      (fun (y : X) (hy : y ∈ {y | SimpleOn D y}) =>
        show y ∈ {z | Lives b.complete z} from fun t => b.subset_complete (hy.mem t))
      (lives_closed _) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (Levels.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    apply map_mem_closure (Levels.continuous_flag _) (s := univ.pi fun _ => D)
    · rw [closure_pi_set]
      exact fun _ _ => hx _
    · exact fun _ h => b.simpleOn_flag _ (fun i => h i trivial)

theorem dense_simpleOn (h : Dense D) : Dense {x : X | SimpleOn D x} :=
  fun _ => b.mem_closure_simpleOn_iff.mpr (fun _ => h _)

end IsBasisLattice

theorem dense_simple : Dense {x : X | Simple x} :=
  (isBasisLattice_univ.dense_simpleOn dense_univ).mono (fun _ h => SimpleOn.simple h)

theorem Lives.round {S : CompleteSublattice (Obj X)} (hx : Lives S x) (g : Levels) :
    Lives S (g.round x) :=
  ((completeSublattice_isBasisLattice S).simpleOn_round hx g).mem

theorem SimpleOn.lives {S : CompleteSublattice (Obj X)} (hx : SimpleOn S x) :
    Lives S x :=
  hx.mem

end OAI.NumberTheory.ShaFiniteness
-- === END OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity ===

end

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
