import Mathlib
import Conjectures.Bsd.ClosureExportShaPackA
import Conjectures.Bsd.ClosureShaTensorization

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream files under lean/OAI/NumberTheory/ShaFiniteness.
SPDX-License-Identifier: Apache-2.0. See repository LICENSE.
This port uses the approved Pack A data and the verified block algebra.
The geometric level model replaces the fixed numerical powers.
The scale estimates are proved directly. Each source module is marked below.
-/

noncomputable section

open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open Conjectures.Bsd.ShaPackA

namespace Conjectures.Bsd.ShaPackA.Param

variable (p : Param)

theorem X_large : (1e100 : ℝ) < p.X := by
  have h : p.t < p.r := by rw [p.r_eq]; exact Nat.lt_two_pow_self
  have hh : (1e100 : ℝ) ≤ p.t := le_trans (le_add_of_nonneg_right zero_le_one)
    ((Real.add_one_le_exp 1e100).trans p.t_big)
  exact hh.trans_lt (by exact_mod_cast h : (p.t : ℝ) < p.r)

theorem P_large : (1e100 : ℝ) < p.P := by
  have aux (n : ℕ) (hn : n ≠ 0) : (1e100 : ℝ) < p.X ^ n := by
    have hx : 1 ≤ p.X := le_trans (by norm_num) p.X_large.le
    exact p.X_large.trans_le (le_self_pow₀ hx hn)
  unfold P
  with_reducible exact aux 100 (by decide)

end Conjectures.Bsd.ShaPackA.Param

/- Flags/LivesProj -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT (project project_self)

variable {X : Type*} [Flags X] (D : CompleteSublattice (Obj X)) {x y : X}

def livesProj : X → X := project {x | Lives D x}

lemma lives_geoconvex : Geoconvex {x : X | Lives D x} :=
  fun _ hx _ hy t => Lives.chord hx hy t

lemma livesProj_projects (x : X) : Projects {x | Lives D x} x (livesProj D x) :=
  (lives_geoconvex D).projects (lives_closed D).isComplete ⟨0, lives_zero D⟩ x

lemma livesProj_lives (x : X) : Lives D (livesProj D x) :=
  (livesProj_projects D x).mem

lemma livesProj_lip (x y : X) : dist (livesProj D x) (livesProj D y) ≤ dist x y :=
  (livesProj_projects D x).contract (livesProj_projects D y)

lemma livesProj_fixed (hx : Lives D x) : livesProj D x = x :=
  project_self hx

lemma livesProj_mono : Monotone (livesProj D : X → X) := by
  intro x y h
  have hx := livesProj_lives D x
  have hy := livesProj_lives D y
  have hs := dist_sq_sort x y (livesProj D x) (livesProj D y)
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h] at hs
  refine inf_eq_left.mp ((livesProj_projects D x).unique (hx.inf hy) (le_of_sq_le_sq ?_ dist_nonneg))
  linarith [pow_le_pow_left₀ dist_nonneg ((livesProj_projects D y).dist_le (hx.sup hy)) 2]

lemma livesProj_pair (x : X) (hy : Lives D y) : pair x y ≤ pair (livesProj D x) y := by
  have hp := livesProj_projects D x
  have h := hp.sq_le ((livesProj_lives D x).dil 2)
  have g := hp.sq_le hy
  simp only [dist_sq_eq, pair_dil_right (by norm_num : (0:ℝ) ≤ 2), pair_self] at h g
  linarith

end Conjectures.Bsd.SeedC03.ShaFiniteness

/- Flags/Rescore -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set Filter Topology

variable {X : Type*} [Flags X] {x : X} {f : ℝ → ℝ}

def rescore (f : ℝ → ℝ) (x : X) : X :=
  assemble X fun t => ⨅ s, ⨅ (_ : f s < t), cut x s

theorem cut_rescore (hf : Monotone f) (hx : Capped x) (t : ℝ) :
    cut (rescore f x) t = ⨅ s, ⨅ (_ : f s < t), cut x s := by
  obtain ⟨a, b, hx⟩ := hx
  let g (t : ℝ) := ⨅ s, ⨅ (_ : f s < t), cut x s
  have hle {s t : ℝ} (h : f s < t) : g t ≤ cut x s := by
    exact iInf₂_le (κ := fun u => f u < t) _ h
  have hg : Antitone g := fun _ _ h =>
    le_iInf₂ (fun _ hs => hle (lt_of_lt_of_le hs h))
  refine congrFun (cut_assemble (isFil_bounded g hg ?_ (f a) (f (b+1)) ?_ ?_)) t
  · intro u
    have e : (⨅ s : Iio u, g s) = g u := by
      refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf (fun s => hg s.property.le))
      obtain ⟨v, hv, hv'⟩ := exists_between hr
      exact iInf_le_of_le ⟨v, hv'⟩ (hle hv)
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← e]
    exact (tendsto_comp_coe_Iio_atTop (.of_dense _)).mp (tendsto_atTop_iInf (fun _ _ h => hg h))
  · intro t ht
    refine top_unique (le_iInf₂ (fun r hr => ?_))
    exact (InCap.cut_top hx (hf.reflect_lt (hr.trans_le ht)).le).ge
  · intro t ht
    exact bot_unique ((hle ht).trans (InCap.cut_bot hx (lt_add_one b)).le)

lemma Lives.rescore {D} (hl : Lives D x) (hf : Monotone f) (hx : Capped x) :
    Lives D (rescore f x) := by
  intro t
  rw [cut_rescore hf hx]
  exact D.iInf_mem (fun _ => D.iInf_mem (fun _ => hl _))

lemma rescore_mono (hf : Monotone f) {y : X} (hx : Capped x) (hy : Capped y) (h : x ≤ y) :
    rescore f x ≤ rescore f y := by
  refine le_iff_cut.mpr (fun t => ?_)
  rw [cut_rescore hf hx, cut_rescore hf hy]
  exact iInf_mono (fun _ => iInf_mono (fun _ => cut_mono h _))

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter Conjectures.Bsd.SeedC03.ShaFiniteness

variable {X : Type*} [Flags X] {x y : X} {f : ℝ → ℝ}
  {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}

lemma MaxFlat.rescore_mem (hs : MaxFlat S) (hf : Monotone f) (h : x ∈ S) (hx : Capped x) :
    rescore f x ∈ S :=
  hs.of_cuts ((show Lives hs.lattice x from hs.cut_mem h).rescore hf hx)

lemma ScoreLaw.ae_mono_cut (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (h : cut x a ≤ cut y b) :
    ∀ᵐ ω ∂μ, a ≤ ω x → b ≤ ω y :=
  by
    filter_upwards [m.seen_cut hx a, m.seen_cut hy b,
      m.seen_mono (hs.cut_mem hx _) (hs.cut_mem hy _) h] with ω ex ey e
    exact fun hx' => ey.mp (e (ex.mpr hx'))

open Topology in
lemma ScoreLaw.ae_rescore (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hf : Monotone f) (hc : Continuous f) (h : x ∈ S) (hx : Capped x) :
    ∀ᵐ ω ∂μ, ω (rescore f x) = f (ω x) := by
  let y := rescore f x
  have hy : y ∈ S := hs.rescore_mem hf h hx
  have lo : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ≤ ω x → f q ≤ ω y := by
    refine ae_all_iff.mpr (fun q => m.ae_mono_cut hs h hy ?_)
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact le_iInf₂ (fun _ hq => antitone_cut x (hf.reflect_lt hq).le)
  have hi : ∀ᵐ ω ∂μ, ∀ q r : ℚ, f q < r → (r : ℝ) ≤ ω y → (q : ℝ) ≤ ω x := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun r => ae_all_iff.mpr
      (fun hr => m.ae_mono_cut hs hy h ?_)))
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact iInf₂_le (κ := fun u => f u < r) _ hr
  filter_upwards [lo, hi] with ω h₁ h₂
  apply le_antisymm
  · refine ge_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (mem_Ioi.mp ht)
    change ω y ≤ f t
    by_contra! hh
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hh
    exact hq.not_ge (h₂ q r ((hf hqt.le).trans_lt hr) hr'.le)
  · refine le_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Iio (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (mem_Iio.mp ht)
    exact (hf htq.le).trans (h₁ q hq.le)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

/- Flags/ScoreOrder -/
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR.ScoreLaw
open MeasureTheory Filter Set

variable {X : Type*} [Flags X] {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) {x y : X}
include m

lemma ae_le (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) : ∀ᵐ ω ∂μ, ω x ≤ ω y := by
  filter_upwards [m.ae_inf hx hy] with ω hω
  rw [inf_eq_left.mpr h] at hω
  exact hω.le.trans (min_le_right ..)

lemma le_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x ≤ ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x ≤ y := by
  refine le_iff_cut.mpr (fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) hc).mp ?_)
  filter_upwards [m.seen_cut hx t, m.seen_cut hy t, h] with ω ex ey e
  exact fun ht => ey.mpr (le_trans (ex.mp ht) e)

lemma eq_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x = ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x = y :=
  le_antisymm (m.le_of_ae hs hx hy (h.mono fun _ => Eq.le) hc)
    (m.le_of_ae hs hy hx (h.mono fun _ => Eq.ge) hc)

lemma ae_cap (hs : MaxFlat S) (hx : x ∈ S) {a b : ℝ} (h : InCap a b x) :
    ∀ᵐ ω ∂μ, ω x ∈ Icc a b := by
  filter_upwards [m.ae_le (hs.anchor_mem a) hx h.1, m.ae_le hx (hs.anchor_mem b) h.2,
    m.ae_anchor a, m.ae_anchor b] with ω ha hb ea eb
  exact ⟨ea.ge.trans ha, hb.trans eb.le⟩

lemma ae_ind_cut (hs : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ∀ᵐ ω ∂μ, ω (ind (cut x t)) = if t ≤ ω x then 1 else 0 := by
  filter_upwards [m.ae_ind (hs.cut_mem hx t), m.seen_cut hx t] with ω h hω
  have hi : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := hω
  split
  · exact hi.mpr ‹_›
  · exact h.resolve_right (mt hi.mp ‹_›)

lemma int_two (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) (cx : Capped x) (cy : Capped y)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    Integrable (fun ω => f (ω x) (ω y)) μ := by
  obtain ⟨a,b,h⟩ := cx
  obtain ⟨a',b',h'⟩ := cy
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := a') (b := b'))).exists_bound_of_continuousOn hf.continuousOn
  have := m.finite
  refine (integrable_const C).mono' ?_ ?_
  · have hm : Measurable (fun ω : X → ℝ => (ω x, ω y)) := by fun_prop
    exact (hf.measurable.comp hm).aestronglyMeasurable
  · filter_upwards [m.ae_cap hs hx h, m.ae_cap hs hy h'] with ω hx hy
    exact hC (ω x, ω y) ⟨hx,hy⟩

lemma int_one (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (ω x)) μ :=
  m.int_two hs hx hx cx cx (f := fun s _ => f s) (hf.comp continuous_fst)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ScoreLaw

/- Tensor/BlockIndep -/
namespace Conjectures.Bsd.ShaPackA.BlockSystem

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory MeasurableSpace ProbabilityTheory

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma probability {X : Set (F L)} {μ} (law : ScoreLaw X μ) :
    IsProbabilityMeasure μ := by
  have := law.finite
  have : μ.real Set.univ = 1 := by rw [law.mass, S.normalized, mul_one]
  exact ⟨by simpa using congrArg ENNReal.ofReal this⟩

abbrev info (X : Set (F L)) (A : Set ℕ) : MeasurableSpace (F L → ℝ) :=
  ⨆ x ∈ X, ⨆ (_ : S.On A x), MeasurableSpace.comap (fun ω => ω x) inferInstance

variable {X : Set (F L)} {A B : Set ℕ}

lemma measurable_score {x : F L} (xf : x ∈ X) (xa : S.On A x) :
    Measurable[S.info X A] (fun ω => ω x) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le x (le_iSup_of_le xf (le_iSup_of_le xa le_rfl))

lemma info_le : S.info X A ≤ (inferInstance : MeasurableSpace (F L → ℝ)) := by
  refine iSup_le fun x => iSup_le fun _ => iSup_le fun _ => ?_
  exact (measurable_pi_apply x).comap_le

lemma indep_info {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B) :
    Indep (S.info X A) (S.info X B) μ := by
  let := S.probability law
  let E (C : Set ℕ) : Set (Set (F L → ℝ)) :=
    {R | MeasurableSet R ∧ ∃ U : Obj (F L),
      ind U ∈ X ∧ U ∈ S.lattice C ∧ seen U =ᵐ[μ] R}
  have piSys (C) : IsPiSystem (E C) := by
    rintro R ⟨mR, U, fu, cu, e⟩ R' ⟨mR', U', fu', cu', e'⟩ _
    exact ⟨mR.inter mR', U ⊓ U', hX.patch.inf_mem fu fu', (S.lattice C).inf_mem cu cu',
      (law.seen_inf fu fu').trans (e.inter e')⟩
  have le (C) : S.info X C ≤ generateFrom (E C) := by
    refine iSup_le fun x => iSup_le fun xf => iSup_le fun xc => ?_
    rw [← measurable_iff_comap_le]
    apply measurable_of_Ici
    intro t
    refine GenerateMeasurable.basic _ ?_
    exact ⟨(measurable_pi_apply x) measurableSet_Ici, cut x t,
      hX.cut_mem xf t, xc t, law.seen_cut xf t⟩
  refine indep_of_indep_of_le ?_ (le A) (le B)
  apply IndepSets.indep' (p1 := E A) (p2 := E B) (fun _ e => e.1) (fun _ e => e.1) (piSys A) (piSys B)
  rw [IndepSets_iff]
  rintro R T ⟨-, U, fu, au, e⟩ ⟨-, V, fv, bv, e'⟩
  rw [← measure_congr e, ← measure_congr e',
    ← measure_congr ((law.seen_inf fu fv).trans (e.inter e'))]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp
  rw [ENNReal.toReal_mul]
  change μ.real _ = μ.real _ * μ.real _
  rw [law.measure_seen (hX.patch.inf_mem fu fv), law.measure_seen fu,
    law.measure_seen fv, S.indep h au bv, one_mul, one_mul, one_mul]

lemma indepFun {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : (F L → ℝ) → α} {g : (F L → ℝ) → β}
    (hf : Measurable[S.info X A] f) (hg : Measurable[S.info X B] g) :
    IndepFun f g μ :=
  indep_of_indep_of_le (S.indep_info hX law h) hf.comap_le hg.comap_le

lemma indepFun_pair {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B)
    {x x' y y' : F L}
    (xf : x ∈ X) (xf' : x' ∈ X) (yf : y ∈ X) (yf' : y' ∈ X)
    (xa : S.On A x) (xa' : S.On A x') (yb : S.On B y) (yb' : S.On B y') :
    IndepFun (fun ω => (ω x, ω x')) (fun ω => (ω y, ω y')) μ :=
  S.indepFun hX law h
    ((S.measurable_score xf xa).prodMk (S.measurable_score xf' xa'))
    ((S.measurable_score yf yb).prodMk (S.measurable_score yf' yb'))

lemma displ_add (h : Disjoint A B) {x x' y y' : F L}
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    displ (cadd x y) (cadd x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨Z, z, xf, yf, xf', yf'⟩ := S.flat_rect h hx hy hx' hy'
  obtain ⟨μ, law⟩ := z.scores
  have := law.finite
  have mp {a b} (af : a ∈ Z) (bf : b ∈ Z) :
      μ.map (fun ω => ω b - ω a) = displ a b := by simpa using law.map_diff af bf
  have k : IndepFun (fun ω => ω x' - ω x) (fun ω => ω y' - ω y) μ :=
    S.indepFun z law h
      ((S.measurable_score xf' hx').sub (S.measurable_score xf hx))
      ((S.measurable_score yf' hy').sub (S.measurable_score yf hy))
  rw [← mp (z.flat.cadd_mem xf yf) (z.flat.cadd_mem xf' yf'),
    ← mp xf xf', ← mp yf yf', ← k.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [law.ae_cadd xf yf, law.ae_cadd xf' yf'] with ω e e'
  rw [Pi.add_apply, e, e']
  ring

end Conjectures.Bsd.ShaPackA.BlockSystem

namespace Conjectures.Bsd.ShaPackA.Thermal

/- It suffices to have a multiplicative sequence of real scales. -/
structure Level where
  val : ℕ → ℝ
  unit : val 0 = 1
  add (i j : ℕ) : val (i+j) = val i * val j
  large : (1e100 : ℝ) < val 1

namespace Level

variable (p : Level)

theorem one_lt : 1 < p.val 1 := lt_trans (by norm_num) p.large

theorem pos (i : ℕ) : 0 < p.val i := by
  induction i with
  | zero => rw [p.unit]; norm_num
  | succ i ih =>
    rw [p.add i 1]
    exact mul_pos ih (zero_lt_one.trans p.one_lt)

theorem increasing : StrictMono p.val := by
  refine strictMono_nat_of_lt_succ (fun i => ?_)
  rw [p.add i 1]
  exact lt_mul_of_one_lt_right (p.pos i) p.one_lt

theorem big {n : ℕ} (hn : 1 ≤ n) : (1e100 : ℝ) < p.val n :=
  p.large.trans_le (p.increasing.monotone hn)

theorem mul (i j : ℕ) : p.val i * p.val j = p.val (i+j) := (p.add _ _).symm

theorem gap {i j : ℕ} (h : i < j) {a : ℝ} (ha : a ≤ 1e100) :
    a * p.val i < p.val j := by
  have he := p.mul 1 i
  rw [add_comm] at he
  exact (mul_lt_mul_of_pos_right (ha.trans_lt p.large) (p.pos i)).trans_le
    (he.le.trans (p.increasing.monotone h))

end Level

end Conjectures.Bsd.ShaPackA.Thermal

/- Interface -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open MeasureTheory Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u

structure Model (p : Level) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  S : BlockSystem L
  probe : Option ι → F L
  centered (l) : len (probe l) = 0
  bounded (l) : InCap (-((p.val 2))) ((p.val 2)) (probe l)
  step (l) : (Set.range (cut (probe l))).Finite
  radius (i) : 1 - 1 / (p.val 1000) ≤ dist (probe none) (probe (some i)) ^ 2
  copy : ℕ → RIso L L
  copy_on (j l) : S.On {j} (pushF (copy j) (probe l))
  adm : ℝ → ℕ → (Option ι → F L) → Prop
  eta : ℝ
  eta_pos : 0 < eta
  empty : adm 0 0 (fun _ => 0)
  extend {B k X} {j : ℕ} {w : ℝ} :
    adm B k X → k ≤ j → 0 < w → w ≤ eta → B + w^2 ≤ (p.val 2000) →
      adm (B + w^2) (j+1) (fun l => cadd (X l) (dil w (pushF (copy j) (probe l))))
  data {B k X} :
    adm B k X →
    0 ≤ B ∧
    (∀ l, S.On (Set.Iio k) (X l)) ∧
    (∀ l, Capped (X l)) ∧
    ∃ J : F L, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, Real.exp t ∂(displ (X none) J)) ≤ Real.exp (B/2 + (p.val 2))

end Conjectures.Bsd.ShaPackA.Thermal

/- Core -/
namespace Conjectures.Bsd.ShaPackA.Thermal

section Lattice

def Submod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

def Supermod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

abbrev Seg (L : Type*) [LE L] := NonemptyInterval L

namespace Seg

variable {L : Type*} [Lattice L] (I : Seg L) {x y : L}

def mk (h : x ≤ y) : Seg L := ⟨(x, y), h⟩

@[simp] lemma mk_fst (h : x ≤ y) : (mk h).fst = x := rfl
@[simp] lemma mk_snd (h : x ≤ y) : (mk h).snd = y := rfl

lemma fst_mem : I.fst ∈ I := ⟨le_rfl, I.fst_le_snd⟩
lemma snd_mem : I.snd ∈ I := ⟨I.fst_le_snd, le_rfl⟩
lemma mem_mono {J : Seg L} (h : J ≤ I) (hx : x ∈ J) : x ∈ I :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

lemma inf_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I :=
  ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
lemma sup_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩

def left (h : x ∈ I) : Seg L := mk h.1

def right (h : x ∈ I) : Seg L := mk h.2

@[simp] lemma left_fst (h : x ∈ I) : (I.left h).fst = I.fst := rfl
@[simp] lemma left_snd (h : x ∈ I) : (I.left h).snd = x := rfl
@[simp] lemma right_fst (h : x ∈ I) : (I.right h).fst = x := rfl
@[simp] lemma right_snd (h : x ∈ I) : (I.right h).snd = I.snd := rfl

lemma left_le (h : x ∈ I) : I.left h ≤ I := ⟨le_rfl, h.2⟩
lemma right_le (h : x ∈ I) : I.right h ≤ I := ⟨h.1, le_rfl⟩

def res (x : L) : L := I.fst ⊔ (x ⊓ I.snd)

lemma res_mem (x : L) : I.res x ∈ I := ⟨le_sup_left, sup_le I.fst_le_snd inf_le_right⟩

lemma res_eq (h : x ∈ I) : I.res x = x := by simp [res, h.1, h.2]

lemma res_mono : Monotone I.res := fun _ _ h => sup_le_sup_left (inf_le_inf_right _ h) _

section
variable [BoundedOrder L]

lemma top_fst : (⊤ : Seg L).fst = ⊥ := rfl
lemma top_snd : (⊤ : Seg L).snd = ⊤ := rfl
lemma mem_top (x : L) : x ∈ (⊤ : Seg L) := ⟨bot_le, le_top⟩

@[simp] lemma res_bot : I.res ⊥ = I.fst := by simp [res]
@[simp] lemma res_top : I.res ⊤ = I.snd := by simp [res, I.fst_le_snd]

end

def d (f : L → ℝ) : ℝ := f I.snd - f I.fst

lemma d_nonneg {f : L → ℝ} (h : Monotone f) : 0 ≤ I.d f :=
  sub_nonneg.mpr (h I.fst_le_snd)

lemma d_split (h : x ∈ I) (f : L → ℝ) :
    (I.left h).d f + (I.right h).d f = I.d f := by simp [d]

end Seg

structure Budget {L : Type*} [Lattice L] (cost : Seg L → ℝ) : Prop where
  nn (I) : 0 ≤ cost I
  split (I : Seg L) {x : L} (h : x ∈ I) : cost (I.left h) + cost (I.right h) ≤ cost I

lemma Budget.mono {L : Type*} [Lattice L] {cost : Seg L → ℝ}
    (b : Budget cost) : Monotone cost := by
  intro I J h
  have h₁ := J.mem_mono h I.snd_mem
  have h₂ : I.fst ∈ J.left h₁ := ⟨h.1, I.fst_le_snd⟩
  have left := le_of_add_le_of_nonneg_left (b.split J h₁) (b.nn _)
  exact (le_of_add_le_of_nonneg_right (b.split _ h₂) (b.nn _)).trans left

end Lattice

open scoped BigOperators

def N (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem N_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < N ι := by
  exact Nat.cast_pos.mpr Fintype.card_pos

section
variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a : ℝ}

lemma avg_le (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i
lemma avg_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i
lemma avg_congr (h : ∀ i, f i = g i) : (𝔼 i, f i) = 𝔼 i, g i := by rw [funext h]
lemma N_mul_avg (f : ι → ℝ) : N ι * (𝔼 i, f i) = ∑ i, f i := by
  simp [N]
lemma single_le_avg (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ N ι * (𝔼 i, f i) := by
  rw [N_mul_avg]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)

variable [Nonempty ι]

lemma avg_le_const (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  Finset.expect_le Finset.univ_nonempty (fun i _ => h i)
lemma le_avg (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect Finset.univ_nonempty (fun i _ => h i)
end

section

variable (p : Level)

def θ : ℝ := 1 / p.val 80

def ρ : ℝ := 1 - θ p

def K : ℝ := 1 / ρ p + 1 / θ p

def M : ℝ := p.val 2

def δ : ℝ := 1 / p.val 1000

lemma ρ_add_θ : ρ p + θ p = 1 := sub_add_cancel _ _
lemma θ_pos : 0 < θ p := one_div_pos.mpr (p.pos _)

lemma ρ_half : 1/2 < ρ p := by
  unfold ρ θ
  have h : 2 < p.val 80 := lt_trans (by norm_num) (p.big (by decide))
  have h' := one_div_lt_one_div_of_lt (by norm_num) h
  linarith

lemma ρ_lt_one : ρ p < 1 := sub_lt_self _ (θ_pos p)

lemma ρ_pos : 0 < ρ p := lt_trans (by norm_num) (ρ_half p)

lemma K_eq : K p = 1 / (ρ p * θ p) := by
  unfold K
  have := θ_pos p
  have := ρ_pos p
  field_simp
  linear_combination ρ_add_θ p

lemma K_pos : 0 < K p := K_eq p ▸ one_div_pos.mpr (mul_pos (ρ_pos p) (θ_pos p))

lemma K_ρ : K p * ρ p = 1 / θ p := by
  rw [K_eq]
  field_simp [(ρ_pos p).ne']
lemma K_θ : K p * θ p = 1 / ρ p := by
  rw [K_eq]
  field_simp [(θ_pos p).ne']

lemma M_pos : 0 < M p := p.pos _
lemma δ_pos : 0 < δ p := one_div_pos.mpr (p.pos _)

end

end Conjectures.Bsd.ShaPackA.Thermal

/- Grid/Read -/
namespace Conjectures.Bsd.ShaPackA.Thermal

structure Read (Ω : Type*) where
  weight : Ω → ℝ
  pos : ∀ x, 0 ≤ weight x

namespace Read
open MeasureTheory Filter
open scoped BigOperators Topology

variable {Ω : Type*} [Fintype Ω] (r : Read Ω)

def run (f : Ω → ℝ) := ∑ x, r.weight x * f x

instance : CoeFun (Read Ω) (fun _ => (Ω → ℝ) → ℝ) := ⟨run⟩

lemma mono {f g} (h : ∀ x, f x ≤ g x) : r f ≤ r g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (r.pos x)

lemma congr {f g} (h : ∀ x, f x = g x) : r f = r g := congrArg r.run (funext h)

lemma zero : r (fun _ => 0) = 0 := by simp [run]

lemma nn {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ r f := r.zero ▸ r.mono h

lemma add (f g) : r (fun x => f x + g x) = r f + r g := by
  simp [run, mul_add, Finset.sum_add_distrib]

lemma sub (f g) : r (fun x => f x - g x) = r f - r g := by
  simp [run, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f) : r (fun x => c * f x) = c * r f := by
  simp only [run, mul_left_comm _ c, Finset.mul_sum]

lemma div (f) (c : ℝ) : r (fun x => f x / c) = r f / c := by
  simp only [run, ← mul_div_assoc, Finset.sum_div]

lemma sum {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    r (fun x => ∑ i, f i x) = ∑ i, r (f i) := by
  simp only [run, Finset.mul_sum]; rw [Finset.sum_comm]

lemma limit {B : Type*} {u : Filter B} {f : B → Ω → ℝ} {a : Ω → ℝ}
    (h : ∀ x, Tendsto (fun b => f b x) u (𝓝 (a x))) :
    Tendsto (fun b => r (f b)) u (𝓝 (r a)) :=
  tendsto_finsetSum _ fun x _ => (h x).const_mul _

lemma continuous {B : Type*} [TopologicalSpace B] {f : B → Ω → ℝ}
    (h : ∀ x, Continuous fun b => f b x) :
    Continuous fun b => r (f b) :=
  continuous_iff_continuousAt.mpr fun _ => r.limit fun x => (h x).continuousAt

lemma integrable {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    Integrable fun z => r (f z) :=
  integrable_finsetSum _ fun x _ => (h x).const_mul _

lemma integral {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    (∫ z, r (f z)) = r (fun x => ∫ z, f z x) := by
  unfold run
  rw [integral_finsetSum _ (fun x _ => (h x).const_mul _)]
  simp_rw [integral_const_mul]

section
variable {ι : Type*} [Fintype ι] (F : ι → Read Ω) {w : ι → ℝ} (h : ∀ i, 0 ≤ w i)

def mixture : (∀ i, 0 ≤ w i) → Read Ω := fun p =>
  ⟨fun x => 𝔼 i, w i * (F i).weight x, fun x => avg_nn fun i => mul_nonneg (p i) ((F i).pos x)⟩

lemma mixture_run (f) : mixture F h f = 𝔼 i, w i * F i f := by
  simp only [run, mixture, Finset.mul_sum, Finset.expect_sum_comm, Finset.expect_mul, mul_assoc]

end

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {A : Type*} [MeasurableSpace A] (μ : Measure A)

def ofMap (f : A → Ω) : Read Ω :=
  ⟨fun x => (μ.map f).real {x}, fun _ => measureReal_nonneg⟩

lemma ofMap_run [IsFiniteMeasure μ] {f : A → Ω} (h : Measurable f) (g) :
    ofMap μ f g = ∫ x, g (f x) ∂μ := by
  rw [← integral_map h.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

end Read
end Conjectures.Bsd.ShaPackA.Thermal

/- Game/Tent -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Real MeasureTheory Set

variable (p : Level)

def tent (x y z : ℝ) := min (exp ((z-x) / ρ p)) (exp ((y-z) / θ p))

lemma tent_nn (x y z : ℝ) : 0 ≤ tent p x y z :=
  le_min (exp_pos _).le (exp_pos _).le

lemma exponents_sub (x y z : ℝ) :
    (y-z) / θ p - (z-x) / ρ p = K p * (ρ p * y + θ p * x - z) := by
  have h : K p = 1 / ρ p + 1 / θ p := rfl
  linear_combination -y * (K_ρ p) - x * (K_θ p) + z * h

lemma tent_left {x y z : ℝ} (h : z ≤ ρ p * y + θ p * x) :
    tent p x y z = exp ((z-x) / ρ p) := by
  apply min_eq_left (exp_le_exp.mpr (sub_nonneg.mp ?_))
  rw [exponents_sub]
  exact mul_nonneg (K_pos p).le (sub_nonneg.mpr h)

lemma tent_right {x y z : ℝ} (h : ρ p * y + θ p * x ≤ z) :
    tent p x y z = exp ((y-z) / θ p) := by
  apply min_eq_right (exp_le_exp.mpr (sub_nonpos.mp ?_))
  rw [exponents_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (K_pos p).le (sub_nonpos.mpr h)

lemma integral_tent_zero : ∫ z, tent p 0 0 z = 1 := by
  have hl : EqOn (tent p 0 0) (fun z => exp ((ρ p)⁻¹ * z)) (Iic 0) := by
    intro z hz
    rw [tent_left p (by simpa using hz)]; ring_nf
  have hr : EqOn (tent p 0 0) (fun z => exp (-(θ p)⁻¹ * z)) (Ioi 0) := by
    intro z hz
    rw [tent_right p (by simpa using (mem_Ioi.mp hz).le)]; ring_nf
  have hρ := inv_pos.mpr (ρ_pos p)
  have hθ := neg_neg_of_pos (inv_pos.mpr (θ_pos p))
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic hρ, integral_exp_mul_Ioi hθ]
  · simpa using ρ_add_θ p
  · exact (integrableOn_exp_mul_Iic hρ _).congr_fun hl.symm measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi hθ _).congr_fun hr.symm measurableSet_Ioi

lemma tent_shift (x y z : ℝ) :
    tent p x y (z + (ρ p * y + θ p * x)) = exp (y-x) * tent p 0 0 z := by
  rw [tent, tent, mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
  have := ρ_pos p
  have := θ_pos p
  congr 2
  · field_simp
    linear_combination x * (ρ_add_θ p)
  · field_simp
    linear_combination -y * (ρ_add_θ p)

lemma integral_tent (x y : ℝ) : ∫ z, tent p x y z = exp (y-x) := by
  rw [← integral_add_right_eq_self _ (ρ p * y + θ p * x)]
  simp_rw [tent_shift]
  rw [integral_const_mul, integral_tent_zero, mul_one]

lemma integrable_tent (x y : ℝ) : Integrable (tent p x y) := by
  by_contra h
  exact (exp_pos _).ne' ((integral_tent p x y).symm.trans (integral_undef h))

end Conjectures.Bsd.ShaPackA.Thermal

/- Game/Basic -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Real MeasureTheory

structure Game (p : Level) (L : Type*) [Lattice L] where
  a : L → ℝ
  b : L → ℝ
  mono_a : Monotone a
  mono_b : Monotone b
  sub_a : Submod a
  sup_b : Supermod b

namespace Game
variable {p : Level} {L : Type*} [Lattice L] (g : Game p L) (I : Seg L)

def obj (z : ℝ) (x : L) := exp (K p * z) * g.a x - g.b x

def cost (z : ℝ) (x : L) :=
  exp (z / ρ p) * (g.a x - g.a I.fst) + exp (-z / θ p) * (g.b I.snd - g.b x)

def risk (z : ℝ) := sInf (g.cost I z '' (I : Set L))

def value := ∫ z, g.risk I z

lemma obj_sub (z : ℝ) : Submod (g.obj z) := by
  intro x y
  unfold obj
  linear_combination exp (K p * z) * g.sub_a x y + g.sup_b x y

lemma d_obj (z : ℝ) : I.d (g.obj z) = exp (K p * z) * I.d g.a - I.d g.b := by
  unfold Seg.d obj; ring

lemma mono_d_obj : Monotone (fun z => I.d (g.obj z)) := by
  intro z w h
  simp only [d_obj]
  have := I.d_nonneg g.mono_a
  have := K_pos p
  gcongr

lemma cost_nn (z : ℝ) {x : L} (h : x ∈ I) : 0 ≤ g.cost I z x := by
  exact add_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_a h.1)))
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_b h.2)))

lemma cost_eq (z : ℝ) {x : L} (h : x ∈ I) :
    g.cost I z x = exp (z / ρ p) * (I.left h).d g.a + exp (-z / θ p) * (I.right h).d g.b := rfl

lemma cost_fst (z : ℝ) : g.cost I z I.fst = exp (-z / θ p) * I.d g.b := by
  simp [cost, Seg.d]

lemma cost_snd (z : ℝ) : g.cost I z I.snd = exp (z / ρ p) * I.d g.a := by
  simp [cost, Seg.d]

lemma cost_obj (z : ℝ) (x : L) :
    g.cost I z x = exp (-z / θ p) * (g.obj z x - g.obj z I.fst + I.d g.b) := by
  unfold cost obj Seg.d
  rw [show z / ρ p = -z / θ p + K p * z by unfold K; ring, exp_add]
  ring

lemma cost_cmp {z : ℝ} {x y : L} :
    g.cost I z x ≤ g.cost I z y ↔ g.obj z x ≤ g.obj z y := by
  simp [cost_obj, exp_pos]

lemma risk_le_cost (z : ℝ) {x : L} (h : x ∈ I) : g.risk I z ≤ g.cost I z x := by
  unfold risk
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ h)
  rintro _ ⟨_, hy, rfl⟩
  exact g.cost_nn I z hy

lemma le_risk {z t : ℝ} (h : ∀ x ∈ I, t ≤ g.cost I z x) : t ≤ g.risk I z :=
  le_csInf (I.coe_nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

lemma risk_nn (z : ℝ) : 0 ≤ g.risk I z := g.le_risk I fun _ => g.cost_nn I z

lemma value_nn : 0 ≤ g.value I := integral_nonneg (g.risk_nn I)

structure Opt (z : ℝ) (x : L) : Prop where
  mem : x ∈ I
  le {y} : y ∈ I → g.obj z x ≤ g.obj z y

lemma Opt.risk {g : Game p L} {I : Seg L} {z : ℝ} {x : L} (h : g.Opt I z x) :
    g.risk I z = g.cost I z x :=
  le_antisymm (g.risk_le_cost I z h.mem)
    (g.le_risk I fun _ hy => (g.cost_cmp I).mpr (h.le hy))

lemma risk_meas : Measurable (g.risk I) := by
  have hm : Monotone (fun z => g.risk I z / exp (-z / θ p)) := by
    intro z w h
    apply (le_div_iff₀ (exp_pos _)).mpr
    refine g.le_risk I fun x hx => ?_
    apply (le_div_iff₀ (exp_pos _)).mp
    refine (div_le_div_of_nonneg_right (g.risk_le_cost I z hx) (exp_pos _).le).trans ?_
    rw [cost_obj, cost_obj, mul_div_cancel_left₀ _ (exp_pos _).ne',
      mul_div_cancel_left₀ _ (exp_pos _).ne']
    exact add_le_add_left (g.mono_d_obj (I.left hx) h) _
  have he : Measurable (fun z => exp (-z / θ p)) := by fun_prop
  have h : Measurable (fun z => g.risk I z / exp (-z / θ p) * exp (-z / θ p)) :=
    hm.measurable.mul he
  simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using h

lemma risk_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) (z : ℝ) :
    g.risk I z ≤ tent p 0 0 z * r := by
  have hr := (I.d_nonneg g.mono_a).trans ha
  simp only [tent, sub_zero, zero_sub, min_mul_of_nonneg _ _ hr, le_min_iff]
  constructor
  · refine (g.risk_le_cost I z I.snd_mem).trans ?_
    rw [cost_snd]; gcongr
  · refine (g.risk_le_cost I z I.fst_mem).trans ?_
    rw [cost_fst]; gcongr

lemma risk_int : Integrable (g.risk I) := by
  refine ((integrable_tent p 0 0).mul_const (max (I.d g.a) (I.d g.b))).mono'
    (g.risk_meas I).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (g.risk_nn I z)]
  exact g.risk_le I (le_max_left ..) (le_max_right ..) z

lemma value_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) :
    g.value I ≤ r := by
  refine (integral_mono (g.risk_int I) ((integrable_tent p 0 0).mul_const r)
    (g.risk_le I ha hb)).trans ?_
  rw [integral_mul_const, integral_tent_zero, one_mul]

lemma value_mono (g' : Game p L) (ha : ∀ J : Seg L, J.d g.a ≤ J.d g'.a)
    (hb : ∀ J : Seg L, J.d g.b ≤ J.d g'.b) : g.value I ≤ g'.value I := by
  refine integral_mono (g.risk_int I) (g'.risk_int I) fun z =>
    g'.le_risk I fun x hx => (g.risk_le_cost I z hx).trans ?_
  rw [g.cost_eq I z hx, g'.cost_eq I z hx]
  gcongr
  · exact ha _
  · exact hb _

lemma opt_fst {z : ℝ} :
    g.Opt I z I.fst ↔ ∀ x (h : x ∈ I), 0 ≤ (I.left h).d (g.obj z) := by
  exact ⟨fun H _ h => sub_nonneg.mpr (H.le h),
    fun H => ⟨I.fst_mem, fun h => sub_nonneg.mp (H _ h)⟩⟩

lemma opt_snd {z : ℝ} :
    g.Opt I z I.snd ↔ ∀ x (h : x ∈ I), (I.right h).d (g.obj z) ≤ 0 := by
  exact ⟨fun H _ h => sub_nonpos.mpr (H.le h),
    fun H => ⟨I.snd_mem, fun h => sub_nonpos.mp (H _ h)⟩⟩

variable {g I} {w z : ℝ} {x y : L}

lemma Opt.higher (h : g.Opt I z I.fst) (hz : z ≤ w) : g.Opt I w I.fst := by
  rw [opt_fst] at *
  exact fun x hx => (h x hx).trans (g.mono_d_obj _ hz)

lemma Opt.lower (h : g.Opt I z I.snd) (hz : w ≤ z) : g.Opt I w I.snd := by
  rw [opt_snd] at *
  exact fun x hx => (g.mono_d_obj _ hz).trans (h x hx)

lemma Opt.restrict (h : g.Opt I z x) {J} (hJ : J ≤ I) (hx : x ∈ J) :
    g.Opt J z x :=
  ⟨hx, fun hy => h.le (I.mem_mono hJ hy)⟩

lemma Opt.left (h : g.Opt I z x) : g.Opt (I.left h.mem) z (I.left h.mem).snd :=
  h.restrict (I.left_le _) (I.left _).snd_mem

lemma Opt.right (h : g.Opt I z x) : g.Opt (I.right h.mem) z (I.right h.mem).fst :=
  h.restrict (I.right_le _) (I.right _).fst_mem

lemma Opt.antitone (hx : g.Opt I z x) (hy : g.Opt I w y) (ha : StrictMono g.a)
    (hz : z < w) : y ≤ x := by
  by_contra h
  have hm := ha (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))
  have he : exp (K p * z) < exp (K p * w) := by have := K_pos p; gcongr
  have hs := g.obj_sub z x y
  have h₁ := hx.le (I.sup_mem hx.mem hy.mem)
  have h₂ := hy.le (I.inf_mem hx.mem hy.mem)
  unfold obj at hs h₁ h₂
  linarith only [hs, h₁, h₂, mul_pos (sub_pos.mpr he) (sub_pos.mpr hm)]

variable (g I)

lemma risk_superadd (hx : x ∈ I) (z : ℝ) :
    g.risk (I.left hx) z + g.risk (I.right hx) z ≤ g.risk I z := by
  refine g.le_risk I fun y hy => ?_
  have hi : x ⊓ y ∈ I.left hx := ⟨(I.inf_mem hx hy).1, inf_le_left⟩
  have hs : x ⊔ y ∈ I.right hx := ⟨le_sup_left, (I.sup_mem hx hy).2⟩
  refine (add_le_add (g.risk_le_cost _ z hi) (g.risk_le_cost _ z hs)).trans ?_
  simp only [cost_obj, Seg.d, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
  linear_combination exp (-z / θ p) * g.obj_sub z x y

lemma budget : Budget g.value := by
  refine ⟨g.value_nn, fun I x hx => ?_⟩
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  exact integral_mono ((g.risk_int _).add (g.risk_int _)) (g.risk_int _) (g.risk_superadd I hx)

variable {g I}

lemma Opt.risk_split (h : g.Opt I z x) (w : ℝ) :
    g.risk (I.left h.mem) w + g.risk (I.right h.mem) w = g.risk I w := by
  apply le_antisymm (g.risk_superadd I h.mem w)
  rcases le_total z w with hw | hw
  · rw [(h.right.higher hw).risk, ← sub_le_iff_le_add]
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add]
    refine (g.risk_le_cost I w (I.mem_mono (I.left_le _) hy)).trans ?_
    simp only [cost, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
    exact le_of_eq (by ring)
  · rw [(h.left.lower hw).risk, ← sub_le_iff_le_add']
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add']
    refine (g.risk_le_cost I w (I.mem_mono (I.right_le _) hy)).trans ?_
    simp only [cost, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
    exact le_of_eq (by ring)

lemma Opt.value_split (h : g.Opt I z x) :
    g.value (I.left h.mem) + g.value (I.right h.mem) = g.value I := by
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  simp_rw [h.risk_split]

end Game
end Conjectures.Bsd.ShaPackA.Thermal

/- Game/Support -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter Set Topology

section
variable {p : Level} {L : Type*} [RankLat L]

lemma Submod.exists_min {f : L → ℝ} (hf : Submod f) (hc : Continuous f)
    (I : Seg L) (hb : BddBelow (f '' (I : Set L))) :
    ∃ x ∈ I, ∀ y ∈ I, f x ≤ f y := by
  let a := sInf (f '' (I : Set L))
  have lower (x) (h : x ∈ I) : a ≤ f x := csInf_le hb ⟨x, h, rfl⟩
  have ex (n : ℕ) : ∃ x ∈ I, f x ≤ a + (1/2)^(n+1) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (I.coe_nonempty.image f)
      (show a < a + (1/2)^(n+1) by simp)
    exact ⟨x, hx, h.le⟩
  choose x hx hx' using ex
  let z : ℕ → ℕ → L := Nat.rec x (fun _ u n => x n ⊔ u (n+1))
  have hz (k n) : z k n ∈ I ∧ f (z k n) ≤ a + (1/2)^n := by
    induction k generalizing n with
    | zero =>
      refine ⟨hx n, (hx' n).trans ?_⟩
      exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
    | succ k ih =>
      obtain ⟨hm, ht⟩ := ih (n+1)
      refine ⟨I.sup_mem (hx n) hm, ?_⟩
      change f (x n ⊔ z k (n+1)) ≤ _
      linarith [hx' n, lower _ (I.inf_mem (hx n) hm), hf (x n) (z k (n+1)),
        pow_succ (1/2 : ℝ) n]
  have mono (n) : Monotone (fun k => z k n) := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    induction k generalizing n with
    | zero => exact le_sup_left
    | succ k ih => exact sup_le_sup_left (ih _) _
  let y (n : ℕ) := ⨆ k, z k n
  have hy (n) : y n ∈ I :=
    ⟨le_iSup_of_le 0 (hz 0 n).1.1, iSup_le (fun k => (hz k n).1.2)⟩
  have anti : Antitone y :=
    antitone_nat_of_succ_le (fun n => iSup_le (fun k => le_iSup_of_le (k+1) le_sup_right))

  refine ⟨⨅ n, y n, ⟨le_iInf (fun n => (hy n).1), iInf_le_of_le 0 (hy 0).2⟩,
    fun u hu => le_trans ?_ (lower u hu)⟩
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1/2:ℝ) < 1)).const_add a
  rw [add_zero] at hp
  refine le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iInf anti)) hp (fun n => ?_)
  exact le_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iSup (mono n))) (fun k => (hz k n).2)

lemma Game.exists_opt (g : Game p L) (I : Seg L) (z : ℝ) (hc : Continuous (g.obj z)) :
    ∃ x, g.Opt I z x := by
  have hb : BddBelow (g.obj z '' (I : Set L)) := by
    refine ⟨Real.exp (K p * z) * g.a I.fst - g.b I.snd, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    unfold Game.obj
    gcongr
    · exact g.mono_a hx.1
    · exact g.mono_b hx.2
  obtain ⟨x,hx,h⟩ := Submod.exists_min (g.obj_sub z) hc I hb
  exact ⟨x, hx, fun hy => h _ hy⟩

end

section

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (D : CompleteSublattice L)

def projCut (x : L) (t : ℝ) : L :=
  cut (livesProj D (indic x)) t

lemma projCut_mem {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D)
    {x : L} (hx : x ∈ I) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projCut D x t ∈ I := by
  have l := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.1)) t
  have r := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.2)) t
  rw [livesProj_fixed _ (lives_indic.mpr ha), cut_ind_of_mem _ ht.1 ht.2] at l
  rw [livesProj_fixed _ (lives_indic.mpr hb), cut_ind_of_mem _ ht.1 ht.2] at r
  exact ⟨l,r⟩

structure ProjectsCost (f : L → ℝ) : Prop where
  cont : Continuous f
  int (x : L) : IntegrableOn (fun t => f (projCut D x t)) (Ioc 0 1)
  le (x : L) : (∫ t in Ioc (0 : ℝ) 1, f (projCut D x t)) ≤ f x

lemma projectsCost_pair {y : F L} (hy : Lives D y) :
    ProjectsCost D (fun x => -pair (indic x) y) := by
  let p (x : L) := livesProj D (indic x)
  have e (x : L) :
      layer (fun U => pair (ind U) y) (p x) =
        (Ioc 0 1).indicator (fun t => pair (indic (projCut D x t)) y) := by
    have hl := livesProj_mono (X := F L) D (inCap_ind x).1
    have hr := livesProj_mono (X := F L) D (inCap_ind x).2
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 0)] at hl
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 1)] at hr
    have cap : InCap 0 1 (p x) := ⟨hl, hr⟩
    ext t
    unfold layer
    split
    · rename_i ht
      rw [cap.cut_top ht, sub_self, indicator_of_notMem (show t ∉ Ioc 0 1 from fun h => ht.not_gt h.1)]
    · rename_i ht
      rw [sub_zero]
      rcases le_or_gt t 1 with h|h
      · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨not_le.mp ht, h⟩)]
        rfl
      · rw [cap.cut_bot h, indicator_of_notMem (show t ∉ Ioc 0 1 from fun hh => h.not_ge hh.2)]
        simp
  constructor
  · exact ((continuous_ind (X := F L)).pair continuous_const).neg
  · intro x
    have h := @integrable_layer_pair _ inferInstance _ (p x) y
    rw [e, integrable_indicator_iff measurableSet_Ioc] at h
    exact h.neg
  · intro x
    rw [integral_neg, ← integral_indicator measurableSet_Ioc, ← e, integral_layer_pair]
    exact neg_le_neg (livesProj_pair (X := F L) D (indic x) hy)

variable {D} {f g : L → ℝ}

lemma ProjectsCost.add (hf : ProjectsCost D f) (hg : ProjectsCost D g) :
    ProjectsCost D (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun x => (hf.int x).add (hg.int x), fun x => ?_⟩
  rw [integral_add (hf.int x) (hg.int x)]
  exact add_le_add (hf.le x) (hg.le x)

lemma ProjectsCost.mul (hf : ProjectsCost D f) {c : ℝ} (hc : 0 ≤ c) :
    ProjectsCost D (fun x => c * f x) := by
  refine ⟨continuous_const.mul hf.cont, fun x => (hf.int x).const_mul c, fun x => ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.le x) hc

open scoped BigOperators

lemma projectsCost_avg {ι : Type*} [Fintype ι] {f : ι → L → ℝ}
    (h : ∀ i, ProjectsCost D (f i)) : ProjectsCost D (fun x => 𝔼 i, f i x) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine ProjectsCost.mul ?_ (by positivity)
  constructor
  · exact continuous_finsetSum _ (fun i _ => (h i).cont)
  · exact fun x => integrable_finsetSum _ (fun i _ => (h i).int x)
  · intro x
    rw [integral_finsetSum _ (fun i _ => (h i).int x)]
    exact Finset.sum_le_sum (fun i _ => (h i).le x)

lemma Game.exists_opt_mem {p : Level} (g : Game p L) (I : Seg L) (z : ℝ)
    (hp : ProjectsCost D (g.obj z)) (ha : I.fst ∈ D) (hb : I.snd ∈ D) :
    ∃ x ∈ D, g.Opt I z x := by
  obtain ⟨x, hx⟩ := g.exists_opt I z hp.cont
  obtain ⟨t, ht, h⟩ := exists_le_setAverage (by simp) (by simp) (hp.int x)
  simp [setAverage_eq] at h
  exact ⟨projCut D x t, livesProj_lives D (indic x) t, projCut_mem D ha hb hx.mem ht,
    fun hy => h.trans ((hp.le x).trans (hx.le hy))⟩

end

end Conjectures.Bsd.ShaPackA.Thermal

/- Flag/Mass -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

def heat (a : ℝ) (x : F L) : F L := rescore (fun t => exp (a*t) / a) x

omit [FlagTheory.{u}] in
lemma heatFn_mono (a : ℝ) : Monotone (fun t => exp (a*t) / a) := by
  intro t s h
  rcases le_total 0 a with h'|h'
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h h')) h'
  · exact div_le_div_of_nonpos_of_le h' (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h h'))

def pot (a : ℝ) (x : F L) (U : L) : ℝ := pair (indic U) (heat a x)
def mass (a : ℝ) (x : F L) (U : L) : ℝ := a * pot a x U

variable (a : ℝ) {x y : F L}

lemma heat_mem {S} (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x) :
    heat a x ∈ S := hs.rescore_mem (heatFn_mono a) hx cx

lemma heat_lives {D} (hx : Lives D x) (cx : Capped x) : Lives D (heat a x) :=
  hx.rescore (heatFn_mono a) cx

lemma ae_heat {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x) :
    ∀ᵐ ω ∂μ, ω (heat a x) = exp (a * ω x) / a :=
  m.ae_rescore hs (heatFn_mono a) (by fun_prop) hx cx

lemma pot_supermod (x : F L) : Supermod (pot a x) := by
  intro U V
  unfold pot indic
  rw [ind_inf, ind_sup]
  exact pair_supermod ..

lemma pot_mono (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (pot a x) ≤ I.d (pot a y) := by
  have hp := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd)
    (show heat a x ≤ heat a y from rescore_mono (heatFn_mono a) cx cy h)
  exact hp

lemma pot_shift (cx : Capped x) (s : ℝ) (U : L) :
    pot a (shift x s) U = exp (a*s) * pot a x U := by
  obtain ⟨S,hs,hx,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,m⟩ := hs.scores
  have he : heat a (shift x s) = dil (exp (a*s)) (heat a x) := by
    have hs' := hs.shift_mem hx s
    refine m.eq_of_ae hs (heat_mem a hs hs' (cx.shift _))
      (hs.flat.dil_mem (heat_mem a hs hx cx) _) ?_
    filter_upwards [ae_heat a hs m hs' (cx.shift _), m.ae_shift hx s,
      m.ae_dil (heat_mem a hs hx cx) (exp_pos (a*s)).le, ae_heat a hs m hx cx]
      with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,mul_add,exp_add]
    ring
  unfold pot
  rw [he, pair_dil_right (exp_pos _).le]

lemma d_pot_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (pot a (shift x s)) = exp (a*s) * I.d (pot a x) := by
  simp [Seg.d, pot_shift a cx, mul_sub]

lemma d_mass (x : F L) (I : Seg L) :
    I.d (mass a x) = a * I.d (pot a x) := by simp [Seg.d, mass, mul_sub]

lemma d_mass_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (mass a (shift x s)) = exp (a*s) * I.d (mass a x) := by
  rw [d_mass, d_mass, d_pot_shift a cx, mul_left_comm]

variable {a : ℝ}

lemma mass_eq {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (ha : a ≠ 0) :
    mass a x U = ∫ ω, ω (indic U) * exp (a * ω x) ∂μ := by
  have h := m.integral_mul hu (heat_mem a hs hx cx)
  rw [one_mul] at h
  unfold mass pot
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_heat a hs m hx cx] with ω e
  rw [e]
  field_simp

lemma int_mass {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (a : ℝ) :
    Integrable (fun ω => ω (indic U) * exp (a * ω x)) μ := by
  exact m.int_two hs hu hx (inCap_ind _).capped cx (f := fun u v => u * exp (a*v))
    (by fun_prop)

lemma d_mass_mono (ha : 0 ≤ a) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a x) ≤ I.d (mass a y) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonneg_left (pot_mono a cx cy h I) ha

lemma d_mass_anti (ha : a ≤ 0) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a y) ≤ I.d (mass a x) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonpos_left (pot_mono a cx cy h I) ha

lemma mass_zero (ha : a ≠ 0) : mass a (0 : F L) = len := by
  ext U
  obtain ⟨S,hs,hx,hu⟩ := exists_maxFlat_pair (0 : F L) (indic U)
  obtain ⟨μ,m⟩ := hs.scores
  rw [mass_eq hs m hx capped_zero hu ha]
  calc
    _ = ∫ ω, ω (indic U) ∂μ := by
      apply integral_congr_ae
      filter_upwards [m.ae_zero] with ω e
      simp [e]
    _ = _ := by rw [m.integral hu, one_mul, len_ind]

lemma d_mass_anchor (ha : a ≠ 0) (t : ℝ) (I : Seg L) :
    I.d (mass a (anchor t)) = exp (a*t) * I.d len := by
  rw [anchor, d_mass_shift _ capped_zero, mass_zero ha]

lemma mass_strict (ha : a ≠ 0) (cx : Capped x) : StrictMono (mass a x) := by
  intro U V huv
  let I : Seg L := Seg.mk huv.le
  have hp (t) : 0 < I.d (mass a (anchor t)) := by
    rw [d_mass_anchor ha]
    exact mul_pos (exp_pos _) (sub_pos.mpr (strictMono_len huv))
  rw [← sub_pos]
  change 0 < I.d (mass a x)
  obtain ⟨l,u,h₁,h₂⟩ := (show Capped x from cx)
  rcases le_total 0 a with h|h
  · exact (hp l).trans_le (d_mass_mono h (capped_anchor _) cx h₁ _)
  · exact (hp u).trans_le (d_mass_anti h cx (capped_anchor _) h₂ _)

lemma mass_bot (a : ℝ) (x : F L) : mass a x ⊥ = 0 := by
  rw [mass, pot, show indic (⊥ : L) = 0 from ind_bot, pair_zero_left, mul_zero]

end Conjectures.Bsd.ShaPackA.Thermal

/- Game/Band -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Game
open Real MeasureTheory

variable {p : Level} {L : Type*} [Lattice L]
variable {g g' : Game p L} {I : Seg L} {s t z : ℝ}

structure Band (g : Game p L) (I : Seg L) (s t : ℝ) : Prop where
  low : g.Opt I s I.snd
  high : g.Opt I t I.fst

lemma Band.widen (b : g.Band I s t) {s' t' : ℝ} (hs : s' ≤ s) (ht : t ≤ t') :
    g.Band I s' t' := ⟨b.low.lower hs, b.high.higher ht⟩

lemma Band.left (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.left h.mem) z t :=
  ⟨h.left, b.high.restrict (I.left_le h.mem) (I.left h.mem).fst_mem⟩

lemma Band.right (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.right h.mem) s z :=
  ⟨b.low.restrict (I.right_le h.mem) (I.right h.mem).snd_mem, h.right⟩

lemma Band.lower (b : g.Band I s t) : exp (K p * s) * I.d g.a ≤ I.d g.b := by
  rw [← sub_nonpos, ← d_obj]
  exact sub_nonpos.mpr (b.low.le I.fst_mem)

lemma Band.upper (b : g.Band I s t) : I.d g.b ≤ exp (K p * t) * I.d g.a := by
  rw [← sub_nonneg, ← d_obj]
  exact sub_nonneg.mpr (b.high.le I.snd_mem)

lemma Band.upper_zero (b : g.Band I s 0) : I.d g.b ≤ I.d g.a := by simpa using b.upper

structure Near (g g' : Game p L) (e : ℝ) : Prop where
  a_lo (J : Seg L) : exp (-e / ρ p) * J.d g.a ≤ J.d g'.a
  a_hi (J : Seg L) : J.d g'.a ≤ exp (e / ρ p) * J.d g.a
  b_lo (J : Seg L) : exp (-e / θ p) * J.d g.b ≤ J.d g'.b
  b_hi (J : Seg L) : J.d g'.b ≤ exp (e / θ p) * J.d g.b

lemma Band.perturb (b : g.Band I s t) {e} (h : Near g g' e) :
    g'.Band I (s-e) (t+e) := by
  constructor
  · refine (opt_snd _ _).mpr fun x hx => ?_
    have hn := (opt_snd _ _).mp b.low x hx
    rw [d_obj, sub_nonpos] at hn ⊢
    refine (mul_le_mul_of_nonneg_left (h.a_hi _) (exp_pos _).le).trans (le_trans ?_ (h.b_lo _))
    rw [← mul_assoc, ← exp_add, show K p * (s-e) + e / ρ p = -e / θ p + K p * s by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le
  · refine (opt_fst _ _).mpr fun x hx => ?_
    have hn := (opt_fst _ _).mp b.high x hx
    rw [d_obj, sub_nonneg] at hn ⊢
    refine (h.b_hi _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.a_lo _) (exp_pos _).le))
    rw [← mul_assoc, ← exp_add, show K p * (t+e) + -e / ρ p = e / θ p + K p * t by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le

lemma band_zero (h : g.a = g.b) : g.Band I 0 0 := by
  constructor <;> [rw [opt_snd]; rw [opt_fst]] <;> simp [d_obj, h]

structure Rebase (g g' : Game p L) (r c : ℝ) : Prop where
  pos : 0 < c
  a (J : Seg L) : J.d g'.a = c * exp (r / ρ p) * J.d g.a
  b (J : Seg L) : J.d g'.b = c * exp (-r / θ p) * J.d g.b

variable {r c : ℝ}

lemma Rebase.cost (h : Rebase g g' r c) {x} (hx : x ∈ I) (z : ℝ) :
    g'.cost I z x = c * g.cost I (z+r) x := by
  rw [g'.cost_eq _ _ hx, g.cost_eq _ _ hx, h.a, h.b]
  rw [add_div, exp_add, neg_add, add_div, exp_add]
  ring

lemma Rebase.risk (h : Rebase g g' r c) (I) (z : ℝ) :
    g'.risk I z = c * g.risk I (z+r) := by
  apply le_antisymm
  · refine (div_le_iff₀' h.pos).mp (g.le_risk _ fun x hx => (div_le_iff₀' h.pos).mpr ?_)
    rw [← h.cost hx]
    exact g'.risk_le_cost _ _ hx
  · refine g'.le_risk _ fun x hx => ?_
    rw [h.cost hx]
    exact mul_le_mul_of_nonneg_left (g.risk_le_cost _ _ hx) h.pos.le

lemma Rebase.value (h : Rebase g g' r c) (I) : g'.value I = c * g.value I := by
  unfold Game.value
  simp_rw [h.risk, integral_const_mul, integral_add_right_eq_self]

lemma Rebase.opt (h : Rebase g g' r c) {x} (ho : g.Opt I z x) :
    g'.Opt I (z-r) x := by
  refine ⟨ho.mem, fun hy => (g'.cost_cmp I).mp ?_⟩
  rw [h.cost ho.mem, h.cost hy, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ((g.cost_cmp I).mpr (ho.le hy)) h.pos.le

lemma Band.rebase (b : g.Band I s t) (h : Rebase g g' r c) :
    g'.Band I (s-r) (t-r) := ⟨h.opt b.low, h.opt b.high⟩

lemma lower_test {n v : ℝ} (hn : 0 < n)
    (h : ∀ x (hx : x ∈ I), v ≤ (I.left hx).d g.a + (I.right hx).d g.b / n) :
    v ≤ g.value I / n ^ (θ p) := by
  rw [rpow_def_of_pos hn, le_div_iff₀ (exp_pos _), mul_comm v]
  have htent := integrable_tent p 0 (log n * θ p)
  rw [show exp (log n * θ p) = _ from
      (by simpa using (integral_tent p 0 (log n * θ p)).symm :
        _ = ∫ z, tent p 0 (log n * θ p) z), ← integral_mul_const]
  refine integral_mono (htent.mul_const v) (g.risk_int I) fun z =>
    g.le_risk _ fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (h x hx) (tent_nn ..)).trans ?_
  rw [g.cost_eq _ _ hx, mul_add, tent, sub_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..)
    ((I.left hx).d_nonneg g.mono_a)) ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (div_nonneg
    ((I.right hx).d_nonneg g.mono_b) hn.le)).trans ?_
  rw [show (log n * θ p - z) / θ p = log n + -z / θ p by
        have := θ_pos p; field_simp; ring,
    exp_add, exp_log hn]
  exact le_of_eq (by field_simp)

lemma value_diag (h : g.a = g.b) : g.value I = I.d g.a := by
  refine le_antisymm (g.value_le I le_rfl (by rw [h])) ?_
  have hi : I.d g.a ≤ g.value I / (1 : ℝ) ^ θ p := by
    apply lower_test one_pos
    simp [h, Seg.d_split]
  simpa using hi

lemma Band.guess (b : g.Band I s 0) {n : ℝ} (hn : 0 < n) (f : L → ℝ)
    (hf : ∀ U : Seg L, U.d f / n ≤ U.d g.b) (ha : g'.a = g.a)
    (hb : ∀ U : Seg L, U.d f ≤ U.d g'.b)
    {J : Seg L} (hJ : J ≤ I) :
    J.d f / n ≤ g'.value J / n ^ (θ p) + (g.obj 0 J.fst - g.obj 0 I.fst) := by
  rw [← sub_le_iff_le_add]
  refine lower_test hn fun x hx => ?_
  rw [← J.d_split hx f, add_div, add_sub_right_comm, ha]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (hb _) hn.le)
  rw [sub_le_iff_le_add]
  refine (hf _).trans ?_
  have hs := b.high.le (I.mem_mono hJ hx)
  simp only [Seg.d, Seg.left_fst, Seg.left_snd, obj, mul_zero, exp_zero, one_mul] at hs ⊢
  linarith

end Conjectures.Bsd.ShaPackA.Thermal.Game

/- Flag/Lab -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real
open scoped BigOperators

@[simp] def α (p : Level) {ι : Type} : Option ι → ℝ
  | none => -(1 / ρ p)
  | some _ => 1 / θ p

section
variable (p : Level) {ι : Type}

lemma α_neg : α p (none : Option ι) < 0 :=
  neg_neg_of_pos (one_div_pos.mpr (ρ_pos p))

lemma α_pos (i : ι) : 0 < α p (some i) :=
  one_div_pos.mpr (θ_pos p)

lemma α_ne (l : Option ι) : α p l ≠ 0 := by
  cases l with
  | none => exact (α_neg p).ne
  | some i => exact (α_pos p i).ne'

end

universe u

structure Lab (p : Level) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  x : Option ι → F L
  cap (l) : Capped (x l)

namespace Lab

variable {p : Level} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

def μ (l : Option ι) := mass (α p l) (X.x l)

lemma strict (l) : StrictMono (X.μ l) := mass_strict (α_ne p l) (X.cap l)

lemma nn (l) (I : Seg L) : 0 ≤ I.d (X.μ l) :=
  I.d_nonneg (X.strict l).monotone

lemma μ_bot (l) : X.μ l ⊥ = 0 := mass_bot ..

lemma sub : Submod (X.μ none) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonpos_left (pot_supermod _ _ U V) (α_neg p).le

lemma supermod (i) : Supermod (X.μ (some i)) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pot_supermod _ _ U V) (α_pos p i).le

def Supported (D : CompleteSublattice L) := ∀ l, Lives D (X.x l)

instance : Zero (Lab p ι L) := ⟨⟨fun _ => 0, fun _ => capped_zero⟩⟩

@[simp] lemma zero_x (l) : (0 : Lab p ι L).x l = 0 := rfl

lemma μ_zero (l) : (0 : Lab p ι L).μ l = len := mass_zero (α_ne p l)

variable [Fintype ι]

def game : Game p L where
  a := X.μ none
  b U := 𝔼 i, X.μ (some i) U
  mono_a := (X.strict _).monotone
  mono_b := fun _ _ h => avg_le fun _ => (X.strict _).monotone h
  sub_a := X.sub
  sup_b U V := by
    simp only [← Finset.expect_add_distrib]
    exact avg_le fun i => X.supermod i U V

lemma game_a : X.game.a = X.μ none := rfl
lemma game_b (U) : X.game.b U = 𝔼 i, X.μ (some i) U := rfl

lemma d_b (I : Seg L) : I.d X.game.b = 𝔼 i, I.d (X.μ (some i)) :=
  (Finset.expect_sub_distrib ..).symm

lemma d_le_b (i : ι) (I : Seg L) : I.d (X.μ (some i)) ≤ N ι * I.d X.game.b := by
  rw [d_b]
  exact single_le_avg (f := fun j => I.d (X.μ (some j))) (fun _ => X.nn _ _) i

lemma projectsCost {D} (h : X.Supported D) (z : ℝ) : ProjectsCost D (X.game.obj z) := by
  have hpot (l) : ProjectsCost D (fun U => -pot (α p l) (X.x l) U) :=
    projectsCost_pair _ (heat_lives _ (h l) (X.cap l))
  have hroot : ProjectsCost D (X.μ none) := by
    have h := (hpot none).mul (neg_nonneg.mpr (α_neg (ι := ι) p).le)
    simpa only [neg_mul_neg] using! h
  have hend (i : ι) : ProjectsCost D (fun U => -X.μ (some i) U) := by
    have h := (hpot (some i)).mul (α_pos p i).le
    simpa only [mul_neg] using! h
  have h := (hroot.mul (exp_pos (K p * z)).le).add (projectsCost_avg hend)
  simpa only [Finset.expect_neg_distrib, ← sub_eq_add_neg] using! h

lemma optimal {D} (h : X.Supported D) {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D) (z : ℝ) :
    ∃ U ∈ D, X.game.Opt I z U :=
  X.game.exists_opt_mem I z (X.projectsCost h z) ha hb

lemma zero_a : (0 : Lab p ι L).game.a = len := μ_zero _

variable [Nonempty ι]

lemma zero_b : (0 : Lab p ι L).game.b = len := by
  ext; simp [game_b, μ_zero]

lemma zero_band (I : Seg L) : (0 : Lab p ι L).game.Band I 0 0 :=
  Game.band_zero (zero_a.trans zero_b.symm)

lemma zero_value : (0 : Lab p ι L).game.value ⊤ = total L := by
  rw [Game.value_diag (zero_a.trans zero_b.symm), zero_a]
  simp [Seg.d, Seg.top_fst, Seg.top_snd]

omit [Nonempty ι] in
lemma near (Y : Lab p ι L) (e : ℝ)
    (lo : ∀ l, shift (X.x l) (-e) ≤ Y.x l)
    (hi : ∀ l, Y.x l ≤ shift (X.x l) e) :
    X.game.Near Y.game e := by
  have move (l) (s : ℝ) (I : Seg L) :
      I.d (mass (α p l) (shift (X.x l) s)) = exp (α p l * s) * I.d (X.μ l) :=
    d_mass_shift _ (X.cap l) s I
  constructor
  · intro I
    rw [game_a, game_a, show -e / ρ p = α p (none : Option ι) * e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le (Y.cap _) ((X.cap _).shift _) (hi _) _
  · intro I
    rw [game_a, game_a, show e / ρ p = α p (none : Option ι) * -e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show -e / θ p = α p (some i) * -e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show e / θ p = α p (some i) * e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le (Y.cap _) ((X.cap _).shift _) (hi _) _

lemma exists_band (I : Seg L) : ∃ e : ℝ, X.game.Band I (-e) e := by
  choose l u h using X.cap
  obtain ⟨e, he⟩ := (Set.finite_range (fun i => max (-l i) (u i))).bddAbove
  have hm (i) := max_le_iff.mp (he (Set.mem_range_self i))
  have hn : (0 : Lab p ι L).game.Near X.game e :=
    near 0 _ _ (fun i => (anchor_mono (neg_le.mp (hm i).1)).trans (h i).1)
      (fun i => (h i).2.trans (anchor_mono (hm i).2))
  exact ⟨e, by simpa using (zero_band I).perturb hn⟩

end Lab
end Conjectures.Bsd.ShaPackA.Thermal

/- Flag/Cover -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real MeasureTheory

lemma tent_fubini (p : Level) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y)
    (h : Integrable (fun ω => exp (y ω - x ω)) μ) :
    Integrable (fun z => ∫ ω, tent p (x ω) (y ω) z ∂μ) ∧
    (∫ z, ∫ ω, tent p (x ω) (y ω) z ∂μ) = ∫ ω, exp (y ω - x ω) ∂μ := by
  have ht : Integrable (fun z : ℝ × Ω => tent p (x z.2) (y z.2) z.1) (volume.prod μ) := by
    refine (integrable_prod_iff' ?_).mpr ⟨.of_forall (fun ω => integrable_tent p (x ω) (y ω)), ?_⟩
    · unfold tent
      fun_prop
    · simp only [Real.norm_of_nonneg (tent_nn ..), integral_tent]
      exact h
  refine ⟨ht.integral_prod_left, (integral_integral_swap (f := fun z ω => tent p (x ω) (y ω) z) ht).trans ?_⟩
  simp_rw [integral_tent]

def mix (p : Level) {X : Type*} [Flags X] (x y : X) : X :=
  cadd (dil (ρ p) y) (dil (θ p) x)

section
variable (p : Level) {X : Type*} [Flags X] {S : Set X} {x y : X}

lemma mix_mem (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : mix p x y ∈ S :=
  hs.flat.cadd_mem (hs.flat.dil_mem hy _) (hs.flat.dil_mem hx _)

lemma mix_ae (hs : MaxFlat S) {μ} (m : ScoreLaw S μ) (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (mix p x y) = ρ p * ω y + θ p * ω x := by
  filter_upwards [m.ae_cadd (hs.flat.dil_mem hy (ρ p)) (hs.flat.dil_mem hx (θ p)),
    m.ae_dil hy (ρ_pos p).le, m.ae_dil hx (θ_pos p).le] with ω h₁ h₂ h₃
  rw [mix, h₁, h₂, h₃]

end

namespace Lab

universe u
variable {p : Level} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]

structure Covers (Y X : Lab p ι L) : Prop where
  root : Y.x none = X.x none
  dom (i j : ι) : X.x (some i) ≤ Y.x (some j)

variable [Fintype ι] {X Y : Lab p ι L}

lemma Covers.a (h : Y.Covers X) : Y.game.a = X.game.a := by
  rw [game_a, game_a, μ, μ, h.root]

variable [Nonempty ι]

lemma Covers.b (h : Y.Covers X) (i : ι) (I : Seg L) :
    I.d (X.μ (some i)) ≤ I.d Y.game.b := by
  rw [d_b]
  exact le_avg (fun j => d_mass_mono (α_pos p i).le (X.cap _) (Y.cap _) (h.dom i j) I)

lemma Covers.value (h : Y.Covers X) (I : Seg L) : X.game.value I ≤ Y.game.value I := by
  refine X.game.value_mono I Y.game (fun J => by rw [h.a]) (fun J => ?_)
  rw [d_b]
  exact avg_le_const fun i => h.b i J

lemma Covers.guess (h : Y.Covers X) {I J : Seg L} {s : ℝ}
    (b : X.game.Band I s 0) (hJ : J ≤ I) (i : ι) :
    J.d (X.μ (some i)) / N ι ≤ Y.game.value J / N ι ^ θ p +
      (X.game.obj 0 J.fst - X.game.obj 0 I.fst) :=
  b.guess (N_pos ι) _ (fun K => (div_le_iff₀' (N_pos ι)).mpr (X.d_le_b i K))
    h.a (h.b i) hJ

omit [Fintype ι] [Nonempty ι] in
lemma value_le_moment (g : Game p L) (x y : F L) (cx : Capped x) (cy : Capped y)
    (ha : g.a = mass (-(1 / ρ p)) x) (hb : g.b = mass (1 / θ p) y) :
    g.value ⊤ ≤ ∫ t, exp t ∂displ x y := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have := m.finite
  have hd : displ x y = μ.map (fun ω => ω y - ω x) := by simp [m.map_diff hx hy]
  rw [hd, integral_map (by fun_prop) (by fun_prop)]
  have ex : Measurable (fun ω : F L → ℝ => ω x) := by fun_prop
  have ey : Measurable (fun ω : F L → ℝ => ω y) := by fun_prop
  obtain ⟨hi,he⟩ := tent_fubini p μ ex ey
    (m.int_two hs hx hy cx cy (f := fun s t => exp (t-s)) (by fun_prop))
  rw [← he]
  refine integral_mono (g.risk_int _) hi (fun z => ?_)
  let U : L := cut (mix p x y) z
  have hm := mix_mem p hs hx hy
  have hu : indic U ∈ S := hs.cut_mem hm z
  have ht : indic (⊤ : L) ∈ S := hs.patch.top_mem
  have na : -(1 / ρ p) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (ρ_pos p).ne')
  have nb : 1 / θ p ≠ 0 := one_div_ne_zero (θ_pos p).ne'
  refine (g.risk_le_cost ⊤ z (Seg.mem_top U)).trans (le_of_eq ?_)
  rw [Game.cost, Seg.top_fst, Seg.top_snd, ha, hb, mass_bot, sub_zero,
      mass_eq hs m hx cx hu na, mass_eq hs m hy cy ht nb, mass_eq hs m hy cy hu nb,
      ← integral_sub (int_mass hs m hy cy ht _) (int_mass hs m hy cy hu _),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int_mass hs m hx cx hu _).const_mul _)]
  swap
  · exact ((int_mass hs m hy cy ht (1 / θ p)).sub
      (int_mass hs m hy cy hu (1 / θ p))).const_mul _
  refine integral_congr_ae ?_
  filter_upwards [mix_ae p hs m hx hy, m.ae_ind_cut hs hm z, m.ae_anchor 1] with ω e h t
  rw [e] at h
  change ω (indic U) = _ at h
  rw [show indic (⊤ : L) = anchor 1 from ind_top, t, h]
  split
  · rename_i hz
    rw [tent_left p hz, one_mul, one_mul, sub_self, mul_zero, add_zero, ← exp_add]
    congr 1
    ring
  · rename_i hz
    rw [tent_right p (not_le.mp hz).le, zero_mul, zero_mul, mul_zero, zero_add,
        sub_zero, one_mul, ← exp_add]
    congr 1
    ring

lemma exists_cover (X : Lab p ι L) (y : F L) (hy : ∀ i, X.x (some i) ≤ y) (cy : Capped y) :
    ∃ Y : Lab p ι L, Y.Covers X ∧ Y.game.value ⊤ ≤ ∫ t, exp t ∂displ (X.x none) y := by
  let Y : Lab p ι L := {
    x := fun
      | none => X.x none
      | some _ => y
    cap := fun
      | none => X.cap none
      | some _ => cy }
  refine ⟨Y, ⟨rfl, fun i _ => hy i⟩, value_le_moment _ _ _ (X.cap _) cy rfl ?_⟩
  ext U
  rw [game_b]
  simp [μ, Y]

end Lab
end Conjectures.Bsd.ShaPackA.Thermal

/- Flag/Change -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Lab
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real

universe u
variable {p : Level} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

def kick (t : ℝ) (P : Lab p ι L) : Lab p ι L where
  x l := cadd (X.x l) (dil t (P.x l))
  cap l := (X.cap l).cadd ((P.cap l).dil _)

def move (r c : ℝ) : Lab p ι L where
  x l := shift (X.x l) (log c / α p l - r)
  cap l := (X.cap l).shift _

lemma move_kick (t : ℝ) (P : Lab p ι L) (r c : ℝ) :
    (X.move r c).kick t P = (X.kick t P).move r c := by
  have h : ∀ {X Y : Lab p ι L}, X.x = Y.x → X = Y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    cases (show x = y from h)
    rfl
  apply h
  funext l
  exact cadd_shift_left ..

variable {X} {P Y : Lab p ι L} {D D' : CompleteSublattice L}

lemma Supported.mono (h : X.Supported D) (hD : D ≤ D') : X.Supported D' :=
  fun l => (h l).mono hD

lemma Supported.kick (h : X.Supported D) (hP : P.Supported D) (t : ℝ) :
    (X.kick t P).Supported D :=
  fun l => (h l).cadd ((hP l).dil _)

lemma Supported.move (h : X.Supported D) (r c : ℝ) : (X.move r c).Supported D :=
  fun l => (h l).shift _

lemma Covers.move (h : Y.Covers X) (r c : ℝ) : (Y.move r c).Covers (X.move r c) where
  root := congrArg (fun z => shift z _) h.root
  dom i j := shift_mono _ (h.dom i j)

variable (X) [Fintype ι]

lemma rebase (r : ℝ) {c : ℝ} (hc : 0 < c) :
    X.game.Rebase (X.move r c).game r c := by
  have e (l) (I : Seg L) :
      I.d ((X.move r c).μ l) = c * exp (-r * α p l) * I.d (X.μ l) := by
    unfold μ move
    rw [d_mass_shift _ (X.cap l),
      show α p l * (log c / α p l - r) = log c + -r * α p l by
        rw [mul_sub, mul_div_cancel₀ _ (α_ne p l)]; ring,
      exp_add, exp_log hc]
  refine ⟨hc, fun I => ?_, fun I => ?_⟩
  · rw [game_a, game_a, e]
    simp [div_eq_mul_inv]
  · rw [d_b, d_b, Finset.mul_expect]
    simp [e, div_eq_mul_inv]

lemma near_kick {t M : ℝ} (ht : 0 ≤ t) (h : ∀ l, InCap (-M) M (P.x l)) :
    X.game.Near (X.kick t P).game (t * M) := by
  refine near _ _ _ (fun l => ?_) (fun l => ?_)
  · rw [← cadd_anchor, ← mul_neg]
    exact cadd_mono le_rfl ((h l).dil ht).1
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl ((h l).dil ht).2

end Conjectures.Bsd.ShaPackA.Thermal.Lab

/- Tensor/Block -/
namespace Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
namespace BlockSystem

variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)


lemma On.mono {S : BlockSystem L} {A B : Set ℕ} (h : A ⊆ B) {x : F L} (hx : S.On A x) :
    S.On B x := fun t => S.mono h (hx t)

lemma on_indic {A : Set ℕ} {x : L} : S.On A (indic x) ↔ x ∈ S.lattice A := lives_indic



lemma on_anchor (A : Set ℕ) (s : ℝ) : S.On A (anchor s) := lives_anchor _ _

namespace On
variable {S} {A : Set ℕ} {x y : F L}

lemma shift (hx : S.On A x) (s : ℝ) : S.On A (shift x s) := Lives.shift hx s

lemma dil (hx : S.On A x) (s : ℝ) : S.On A (dil s x) := Lives.dil hx s

lemma inf (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊓ y) := Lives.inf hx hy

lemma sup (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊔ y) := Lives.sup hx hy

lemma cadd (hx : S.On A x) (hy : S.On A y) : S.On A (cadd x y) := Lives.cadd hx hy

lemma chord (hx : S.On A x) (hy : S.On A y) (t) : S.On A (chord x y t) := Lives.chord hx hy t

end On
end BlockSystem

end Conjectures.Bsd.ShaPackA

/- Flag/Factor -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real MeasureTheory

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]
  (S : BlockSystem L) {A B : Set ℕ} {U V : L} {x y : F L} {a : ℝ}

lemma mass_inf (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    (hu : U ∈ S.lattice A) (hv : V ∈ S.lattice B)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (U ⊓ V) = mass a x U * mass a y V := by
  obtain ⟨F,hs,fx,fy,fu,fv⟩ := S.flat_rect h hx hy
    (S.on_indic.mpr hu) (S.on_indic.mpr hv)
  have fuv : indic (U ⊓ V) ∈ F := hs.patch.inf_mem fu fv
  obtain ⟨μ,m⟩ := hs.scores
  have hi := S.indepFun hs m h
    ((S.measurable_score fu (S.on_indic.mpr hu)).mul ((S.measurable_score fx hx).const_mul a).exp)
    ((S.measurable_score fv (S.on_indic.mpr hv)).mul ((S.measurable_score fy hy).const_mul a).exp)
  rw [mass_eq hs m (hs.flat.cadd_mem fx fy) (cx.cadd cy) fuv ha,
    mass_eq hs m fx cx fu ha, mass_eq hs m fy cy fv ha]
  refine (integral_congr_ae ?_).trans
    (hi.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop))
  filter_upwards [m.ae_cadd fx fy, m.ae_ind fu, m.ae_ind fv, m.ae_inf fu fv]
    with ω hxy h₁ h₂ h₃
  have e : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf _ _
  simp only [Pi.mul_apply, e, h₃, hxy, mul_add, exp_add]
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] <;> simp

lemma mass_sort {F} (hs : MaxFlat F) (hx : x ∈ F) (cx : Capped x)
    (hu : indic U ∈ F) (hv : indic V ∈ F) (a : ℝ) :
    mass a x (U ⊓ V) + mass a x (U ⊔ V) = mass a x U + mass a x V := by
  unfold mass pot indic
  rw [ind_inf, ind_sup, ← mul_add, ← mul_add, hs.flat.pair_sort hu hv (heat_mem a hs hx cx)]

lemma flat_seg (x : F L) (I : Seg L) :
    ∃ F, MaxFlat F ∧ x ∈ F ∧ indic I.fst ∈ F ∧ indic I.snd ∈ F := by
  obtain ⟨F,hs,f,g⟩ := chains_flat (antitone_cut x).isChain_range
    (IsChain.pair I.fst_le_snd)
  exact ⟨F,hs, hs.of_cuts fun t => f _ ⟨t,rfl⟩, g _ (by simp), g _ (by simp)⟩

lemma mass_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (I.res V) - mass a (cadd x y) I.fst =
      I.d (mass a x) * mass a y V := by
  obtain ⟨_,hs,fx,fl,fu⟩ := flat_seg x I
  obtain ⟨_,ht,fy,fv⟩ := exists_maxFlat_pair y (indic V)
  obtain ⟨F,hr,f,g⟩ := S.flat h hs.flat ht.flat
  have hi : indic (I.snd ⊓ V) ∈ F :=
    hr.patch.inf_mem (f _ fu (S.on_indic.mpr hu)) (g _ fv (S.on_indic.mpr hv))
  have e := mass_sort hr (hr.flat.cadd_mem (f _ fx hx) (g _ fy hy)) (cx.cadd cy)
    (f _ fl (S.on_indic.mpr hl)) hi a
  rw [← inf_assoc, inf_eq_left.mpr I.fst_le_snd,
    mass_inf S h hx hy hl hv cx cy ha,
    mass_inf S h hx hy hu hv cx cy ha] at e
  rw [Seg.res, inf_comm V]
  unfold Seg.d
  linarith

lemma mass_total_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    I.d (mass a (cadd x y)) = I.d (mass a x) * mass a y ⊤ := by
  simpa [Seg.d] using mass_factor S h hx hy hl hu (S.lattice B).top_mem cx cy ha

lemma mass_res (h : Disjoint A B) (hx : S.On A x)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (ha : a ≠ 0) :
    mass a x (I.res V) - mass a x I.fst = I.d (mass a x) * len V := by
  simpa [mass_zero ha] using
    mass_factor S h hx (S.on_zero B) hl hu hv cx capped_zero ha

lemma res_probe_sup (h : Disjoint A B)
    {I : Seg L} (he : I.snd ∈ S.lattice A)
    (hu : U ∈ S.lattice B) (hv : V ∈ S.lattice B) :
    I.res (U ⊔ V) = I.res U ⊔ I.res V := by
  have e := S.on_indic.mpr he
  obtain ⟨_,hs,fe,fu,-,fv⟩ := S.flat_rect h e (S.on_indic.mpr hu) e (S.on_indic.mpr hv)
  have d : I.snd ⊓ (U ⊔ V) = I.snd ⊓ U ⊔ I.snd ⊓ V := hs.patch.distrib fe fu fv
  unfold Seg.res
  rw [inf_comm, d, inf_comm U, inf_comm V]
  rw [sup_sup_sup_comm I.fst, sup_idem]

omit [FlagTheory.{u}] in
lemma Seg.res_res {T : Type*} [Lattice T] [IsModularLattice T]
    {J I : Seg T} (h : J ≤ I) (x : T) :
    J.res (I.res x) = J.res x := by
  unfold res
  rw [sup_inf_assoc_of_le _ (h.1.trans J.fst_le_snd), inf_assoc, inf_eq_right.mpr h.2,
      ← sup_assoc, sup_eq_left.mpr h.1]

end Conjectures.Bsd.ShaPackA.Thermal

/- Flag/Probe -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u
variable {p : Level} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L] (D : Model p ι L)

def base : CompleteSublattice L :=
  ⨅ j, (D.S.lattice {j}).comap (D.copy j).toOrderIso

lemma base_iff {U} : U ∈ D.base ↔ ∀ j, D.copy j U ∈ D.S.lattice {j} :=
  CompleteSublattice.Family.mem_iInf

lemma copy_on_base {U} (h : U ∈ D.base) (j) : D.copy j U ∈ D.S.lattice {j} :=
  D.base_iff.mp h j

def send (j : ℕ) : F L → F L := pushF (D.copy j)

section
variable (j : ℕ)

lemma cut_send (x t) : cut (D.send j x) t = D.copy j (cut x t) :=
  Push.cut_push (Y := F L) (X := F L) (D.copy j).toPush x t

lemma send_zero : D.send j 0 = 0 :=
  Push.push_zero (X := F L) (Y := F L) (D.copy j).toPush

lemma send_anchor (r) : D.send j (anchor r) = anchor r :=
  Push.push_anchor (X := F L) (Y := F L) (D.copy j).toPush r

lemma send_dil (r x) : D.send j (dil r x) = dil r (D.send j x) :=
  Push.push_dil (X := F L) (Y := F L) (D.copy j).toPush r x

lemma send_shift (x r) : D.send j (shift x r) = shift (D.send j x) r :=
  Push.push_shift (X := F L) (Y := F L) (D.copy j).toPush x r

lemma send_ind (U) : D.send j (indic U) = indic (D.copy j U) :=
  Push.push_ind (X := F L) (Y := F L) (D.copy j).toPush U

lemma send_mono : Monotone (D.send j) :=
  Push.push_mono (X := F L) (Y := F L) (D.copy j).toPush

lemma pair_send (x y) : pair (D.send j x) (D.send j y) = pair x y :=
  (Embed.pair_push (X := F L) (Y := F L) (D.copy j).embed x y).trans (one_mul _)

lemma send_on {x : F L} (h : Lives D.base x) : D.S.On {j} (D.send j x) := by
  intro t
  rw [cut_send]
  exact D.copy_on_base (h t) j

variable {x : F L}

lemma send_bound {a b} (h : InCap a b x) : InCap a b (D.send j x) := by
  have hl := D.send_mono j h.1
  have hu := D.send_mono j h.2
  rw [send_anchor] at hl hu
  exact ⟨hl,hu⟩

lemma send_cap (h : Capped x) : Capped (D.send j x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,D.send_bound j h⟩

lemma send_heat (a : ℝ) (h : Capped x) : D.send j (heat a x) = heat a (D.send j x) := by
  refine cut_ext (fun t => ?_)
  unfold heat
  rw [cut_send, cut_rescore (heatFn_mono a) h,
      cut_rescore (heatFn_mono a) (D.send_cap j h)]
  simp_rw [cut_send, map_iInf]

lemma mass_send (a : ℝ) (h : Capped x) (U) :
    mass a (D.send j x) (D.copy j U) = mass a x U := by
  unfold mass pot
  rw [← send_ind, ← D.send_heat j a h, pair_send]

end

lemma probe_lives (l) : Lives D.base (D.probe l) := by
  intro t
  refine D.base_iff.mpr (fun j => ?_)
  rw [← cut_send]
  exact D.copy_on j l t

lemma probe_bound (l) : InCap (-M p) (M p) (D.probe l) := D.bounded l

lemma probe_cap (l) : Capped (D.probe l) := (D.bounded l).capped

def reg (j : ℕ) : Lab p ι L where
  x l := D.send j (D.probe l)
  cap l := D.send_cap j (D.probe_cap l)

lemma reg_bound (j l) : InCap (-M p) (M p) ((D.reg j).x l) :=
  D.send_bound j (D.probe_bound l)

def box (k : ℕ) : CompleteSublattice L := D.S.lattice (Set.Iio k)

lemma box_mono : Monotone D.box := fun _ _ h => D.S.mono (Set.Iio_subset_Iio h)

lemma single_box {j k : ℕ} (h : j < k) : D.S.lattice {j} ≤ D.box k :=
  D.S.mono (Set.singleton_subset_iff.mpr h)

lemma reg_supported {j k : ℕ} (h : j < k) : (D.reg j).Supported (D.box k) :=
  fun l => Lives.mono (D.single_box h) (D.copy_on j l)

end Conjectures.Bsd.ShaPackA.Thermal.Model

/- Grid/Slot -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Model
open MeasureTheory Set
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

variable (D)

lemma exists_grid :
    ∃ g : Levels, range g ⊆ Icc (-M p) (M p) ∧ ∀ l, g.Supports (D.probe l) := by
  obtain ⟨g,s⟩ := exists_common_levels (show ∀ l, Simple (D.probe l) from D.step)
  obtain ⟨b,hb⟩ := Levels.exists_range
    (((finite_range g).inter_of_left (Icc (-M p) (M p))).insert 0)
    (insert_nonempty ..)
  refine ⟨b, hb.symm ▸ insert_subset (by simp [(M_pos p).le]) inter_subset_right, fun l => ?_⟩
  obtain ⟨_,hs,hx,-⟩ := exists_maxFlat_pair (D.probe l) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  apply Levels.supports_of_ae
  have e := m.map_eval hx
  rw [ENNReal.ofReal_one, one_smul] at e
  have mea : Measurable (fun ω : F L → ℝ => ω (D.probe l)) := measurable_pi_apply _
  rw [← e, ae_map_iff (p := fun x => x ∈ range b) mea.aemeasurable
      (finite_range b).measurableSet, hb]
  filter_upwards [(s l).score_mem m hx, m.ae_cap hs hx (D.probe_bound l)]
    with ω h h' using Or.inr ⟨h,h'⟩

def grid := D.exists_grid.choose

lemma grid_supports (l) : D.grid.Supports (D.probe l) :=
  D.exists_grid.choose_spec.2 l

abbrev count := D.grid.n + 1
abbrev Slot := Fin D.count

def score (j : D.Slot) := D.grid j.rev

lemma bound (j) : D.score j ∈ Icc (-M p) (M p) :=
  D.exists_grid.choose_spec.1 (mem_range_self _)

lemma score_anti : StrictAnti D.score :=
  D.grid.strictMono.comp_strictAnti Fin.rev_strictAnti

def slot (t : ℝ) : D.Slot := (D.grid.index t).rev

lemma slot_measurable : Measurable D.slot := by
  refine Antitone.measurable fun x y h => Fin.rev_strictAnti.antitone ?_
  rw [Levels.le_index]
  exact (D.grid.le_index.mp le_rfl).trans (max_le_max_left _ h)

lemma score_slot {t} (ht : t ∈ range D.grid) : D.score (D.slot t) = t := by
  obtain ⟨i,rfl⟩ := ht
  rw [score, slot, Fin.rev_rev]
  apply le_antisymm
  · simpa [max_eq_right (D.grid.lo_le i)] using (D.grid.le_index (t := D.grid i)).mp le_rfl
  · exact D.grid.strictMono.monotone (D.grid.le_index.mpr (le_max_right ..))

lemma ae_score {l S μ} (m : ScoreLaw S μ) (h : D.probe l ∈ S) :
    ∀ᵐ ω ∂μ, ω (D.probe l) = D.score (D.slot (ω (D.probe l))) :=
  ((D.grid_supports l).score_mem m h).mono (fun _ hx => (D.score_slot hx).symm)

abbrev Edge := Fin (D.count + 1)

def wall : D.Edge → L :=
  Fin.cases ⊥ (fun j => cut (D.probe none) (D.score j))

@[simp] lemma wall_zero : D.wall 0 = ⊥ := rfl

lemma wall_succ (j : D.Slot) :
    D.wall j.succ = cut (D.probe none) (D.score j) := Fin.cases_succ ..

@[simp] lemma wall_last : D.wall (Fin.last _) = ⊤ := by
  change D.wall (Fin.last _).succ = _
  rw [wall_succ, score, Fin.rev_last]
  exact (D.grid_supports _).lo le_rfl

lemma wall_mono : Monotone D.wall := by
  intro j
  induction j using Fin.cases with
  | zero => exact fun _ _ => bot_le
  | succ j =>
    intro k h
    induction k using Fin.cases with
    | zero => simp at h
    | succ k =>
      rw [wall_succ, wall_succ]
      exact antitone_cut _ (D.score_anti.antitone (Fin.succ_le_succ_iff.mp h))

lemma wall_mem (j) : D.wall j ∈ D.base := by
  induction j using Fin.cases with
  | zero => exact D.base.bot_mem
  | succ j => rw [wall_succ]; exact D.probe_lives _ _

end Conjectures.Bsd.ShaPackA.Thermal.Model

/- Grid/Law -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Model
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

variable (D)

abbrev Ω := D.Slot × D.Slot

def R (x : D.Ω) := D.score x.1
def X (x : D.Ω) := D.score x.2

lemma R_bound (x) : D.R x ∈ Set.Icc (-M p) (M p) := D.bound _
lemma X_bound (x) : D.X x ∈ Set.Icc (-M p) (M p) := D.bound _

variable (l : Option ι)

structure Witness where
  S : Set (F L)
  hs : MaxFlat S
  root : D.probe none ∈ S
  leg : D.probe l ∈ S
  μ : Measure (F L → ℝ)
  m : ScoreLaw S μ

def wit : D.Witness l := Classical.choice (by
  obtain ⟨S,hs,r,x⟩ := exists_maxFlat_pair (D.probe none) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  exact ⟨⟨S,hs,r,x,μ,m⟩⟩)

def readSlot (ω : F L → ℝ) : D.Ω := (D.slot (ω (D.probe none)), D.slot (ω (D.probe l)))

def law := Read.ofMap (D.wit l).μ (D.readSlot l)

lemma law_run (f) : D.law l f = ∫ ω, f (D.readSlot l ω) ∂(D.wit l).μ := by
  have := (D.wit l).m.finite
  refine Read.ofMap_run _ ?_ _
  exact (D.slot_measurable.comp (measurable_pi_apply _)).prodMk
    (D.slot_measurable.comp (measurable_pi_apply _))

lemma law_const (c) : D.law l (fun _ => c) = c := by
  rw [law_run, integral_const, (D.wit l).m.mass, rate_F, D.S.total_eq, one_mul, one_smul]

lemma law_diag {f g} (h : ∀ j, f (j,j) = g (j,j)) : D.law none f = D.law none g := by
  rw [law_run, law_run]
  exact integral_congr_ae (.of_forall fun _ => h _)

structure Reads (T : F L) (f : D.Ω → ℝ) : Prop where
  mem : T ∈ (D.wit l).S
  ae : ∀ᵐ ω ∂(D.wit l).μ, ω T = f (D.readSlot l ω)

lemma reads_R : D.Reads l (D.probe none) D.R :=
  ⟨(D.wit l).root, D.ae_score (D.wit l).m (D.wit l).root⟩

lemma reads_X : D.Reads l (D.probe l) D.X :=
  ⟨(D.wit l).leg, D.ae_score (D.wit l).m (D.wit l).leg⟩

lemma reads_anchor (z) : D.Reads l (anchor z) (fun _ => z) :=
  ⟨(D.wit l).hs.anchor_mem _, (D.wit l).m.ae_anchor z⟩

lemma reads_top : D.Reads l (indic (⊤ : L)) (fun _ => 1) := by
  rw [show indic (⊤ : L) = anchor 1 from ind_top]
  exact D.reads_anchor ..

namespace Reads
variable {D l} {T Y : F L} {f g : D.Ω → ℝ} (h : D.Reads l T f)

include h

lemma shift (z) : D.Reads l (shift T z) (fun x => f x + z) := by
  refine ⟨(D.wit l).hs.shift_mem h.mem _, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_shift h.mem z] with ω h₁ h₂
  rw [h₂,h₁]

lemma sup (h' : D.Reads l Y g) : D.Reads l (T ⊔ Y) (fun x => max (f x) (g x)) := by
  refine ⟨(D.wit l).hs.sup_mem h.mem h'.mem, ?_⟩
  filter_upwards [h.ae, h'.ae, (D.wit l).m.ae_sup h.mem h'.mem] with ω hx hy e
  rw [e,hx,hy]

lemma ind_cut (z) :
    D.Reads l (indic (cut T z)) (fun x => if z ≤ f x then 1 else 0) := by
  refine ⟨(D.wit l).hs.cut_mem h.mem z, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_ind_cut (D.wit l).hs h.mem z] with ω hx e
  rw [hx] at e
  exact e

lemma law : D.law l f = len T := by
  have e := (D.wit l).m.integral h.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae h.ae).symm

lemma pair (h' : D.Reads l Y g) : D.law l (fun x => f x * g x) = pair T Y := by
  have e := (D.wit l).m.integral_mul h.mem h'.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae (h.ae.and h'.ae |>.mono fun _ he => congrArg₂ _ he.1 he.2)).symm

lemma mass {U} (hu : D.Reads l (indic U) g) {a s : ℝ} (ha : a ≠ 0) (hs : 0 ≤ s) (c : Capped T) :
    mass a (dil s T) U = D.law l (fun x => g x * exp (a * (s * f x))) := by
  rw [law_run, mass_eq (D.wit l).hs (D.wit l).m ((D.wit l).hs.flat.dil_mem h.mem s)
    (c.dil s) hu.mem ha]
  apply integral_congr_ae
  filter_upwards [h.ae, hu.ae, (D.wit l).m.ae_dil h.mem hs] with ω hx hu e
  rw [e,hx,hu]

end Reads

lemma X_mean : D.law l D.X = 0 := (D.reads_X l).law.trans (D.centered _)
lemma R_mean : D.law l D.R = 0 := (D.reads_R l).law.trans (D.centered _)

lemma variance (i : ι) : 1 - δ p ≤ D.law (some i) (fun x => (D.X x - D.R x)^2) := by
  have r := D.reads_R (some i)
  have x := D.reads_X (some i)
  refine (D.radius i).trans_eq ?_
  rw [dist_sq_eq, ← pair_self, ← pair_self, ← r.pair r, ← x.pair x, ← r.pair x,
    ← Read.add, ← Read.mul, ← Read.sub]
  exact Read.congr _ (fun _ => by ring)

def stripe (j : D.Edge) (x : D.Ω) : ℝ := if x.1.castSucc < j then 1 else 0

lemma stripe_succ (j : D.Slot) (x) :
    D.stripe j.succ x = if x.1 ≤ j then 1 else 0 := by
  simp [stripe, Fin.castSucc_lt_succ_iff]

lemma stripe_diff (j : D.Slot) (x) :
    D.stripe j.succ x - D.stripe j.castSucc x = if x.1 = j then 1 else 0 := by
  rw [stripe_succ, stripe]
  rcases lt_trichotomy x.1 j with h|h|h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

lemma reads_wall (j) : D.Reads l (indic (D.wall j)) (D.stripe j) := by
  induction j using Fin.cases with
  | zero =>
    rw [wall_zero, show indic (⊥ : L) = 0 from ind_bot,
      show D.stripe 0 = fun _ => 0 from funext fun x => by simp [stripe]]
    exact ⟨(D.wit l).hs.flat.zero_mem, (D.wit l).m.ae_zero⟩
  | succ j =>
    rw [wall_succ, show D.stripe j.succ = (fun x => if D.score j ≤ D.R x then 1 else 0) from
      funext fun x => by simp only [stripe_succ, R, D.score_anti.le_iff_ge]]
    exact (D.reads_R l).ind_cut _

end Conjectures.Bsd.ShaPackA.Thermal.Model

/- Bin/Budget -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped BigOperators

def steps (p : Level) : ℕ := ⌈(p.val 110)⌉₊

abbrev Scales (p : Level) := Fin (steps p + 1)

def scale (n : ℕ) : ℝ := (1/2)^n

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (by norm_num) _

lemma scale_anti : Antitone scale :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma scale_zero : scale 0 = 1 := pow_zero _

lemma scale_succ (n : ℕ) : 2 * scale (n+1) = scale n := by
  rw [scale, pow_succ, scale]; ring

lemma scale_le (n : ℕ) : scale n ≤ 1 := (scale_anti n.zero_le).trans_eq scale_zero

namespace Lab
universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X Y P : Lab p ι L)

def Pays (t : ℝ) (I : Seg L) : Prop :=
  (𝔼 n : Scales p,
    ((X.kick (t * scale n) P).game.value I - X.game.value I) / (t * scale n)^2)
    + Y.game.value I / N ι ^ θ p <
  (1/2 + 3*δ p) * X.game.value I

variable {X Y P} {t : ℝ} {I : Seg L}

lemma Pays.move (h : X.Pays Y P t I) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (X.move r c).Pays (Y.move r c) P t I := by
  unfold Pays at *
  have hv (Z : Lab p ι L) := (Z.rebase r hc).value I
  simp_rw [move_kick, hv, ← mul_sub, mul_div_assoc, ← Finset.mul_expect, ← mul_add]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)

variable [Nonempty ι]

lemma Pays.pos (h : X.Pays Y P t I) : 0 < X.game.value I := by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _), sub_zero, mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _ => div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _)))

lemma Pays.split (h : X.Pays Y P t I) {z x} (ho : X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem) ∨ X.Pays Y P t (I.right ho.mem) := by
  unfold Pays at *
  by_contra! hn
  have b := add_le_add hn.1 hn.2
  rw [← mul_add, ho.value_split, add_add_add_comm, ← Finset.expect_add_distrib, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div, sub_add_sub_comm, ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)

end Lab

lemma small_delta (p : Level) : δ p < 1/4 := by
  exact one_div_lt_one_div_of_lt (by norm_num)
    (lt_trans (by norm_num) (p.big (by decide)))

lemma sq_delta {p : Level} {s : ℝ} (hs : 0 < s) (h : s ≤ δ p) : s^2 ≤ δ p := by
  rw [sq]
  exact (mul_le_of_le_one_right hs.le
    (h.trans ((small_delta p).le.trans (by norm_num)))).trans h

lemma Level.log_eq (p : Level) (n : ℕ) : log (p.val n) = n * log (p.val 1) := by
  induction n with
  | zero => simp [p.unit]
  | succ n ih =>
    rw [p.add n 1, log_mul (p.pos n).ne' (p.pos 1).ne', ih, Nat.cast_succ]
    ring

lemma Level.thermal_gain {p : Level} {x : ℝ} (hx : 0 < x) (h : p.val 95 ≤ log x) :
    exp (p.val 2) < δ p * x ^ θ p := by
  have hr := rpow_pos_of_pos hx (θ p)
  rw [← log_lt_log_iff (exp_pos _) (mul_pos (δ_pos p) hr),
    log_exp, log_mul (δ_pos p).ne' hr.ne', log_rpow hx]
  have hb : p.val 15 ≤ θ p * log x := by
    calc
      _ = θ p * p.val 95 := by
        rw [show p.val 95 = p.val 80 * p.val 15 from p.add 80 15]
        unfold θ
        field_simp [(p.pos 80).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (θ_pos p).le
  have hd : log (p.val 1000) ≤ p.val 2 := by
    rw [p.log_eq 1000, Nat.cast_ofNat]
    have hl : log (p.val 1) ≤ p.val 1 := (log_le_sub_one_of_pos (p.pos _)).trans
      (sub_le_self _ zero_le_one)
    exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans
      (p.gap (by decide) (by norm_num)).le
  rw [δ, one_div, log_inv]
  linarith only [p.gap (i := 2) (j := 15) (a := 2) (by decide) (by norm_num), hd, hb]

lemma small_exp {p : Level} {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ p) :
    exp ((1/2 + δ p) * s^2) ≤ 1 + (1/2 + 2*δ p) * s^2 := by
  have := δ_pos p
  have h : (1/2 + δ p) * s^2 < 1 := by
    have he : 1/2 + δ p ≤ 1 := by linarith only [small_delta p]
    exact (mul_le_of_le_one_left (sq_nonneg s) he).trans_lt
      ((sq_delta hs hs').trans_lt ((small_delta p).trans (by norm_num)))
  refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have b : (1/2 + 2*δ p) * (1/2 + δ p) * s^2 ≤ δ p := by
    have he : 1/2 + 2 * δ p ≤ 1 := by linarith only [small_delta p]
    have hf : 1/2 + δ p ≤ 1 := by linarith only [small_delta p]
    exact (mul_le_of_le_one_left (sq_nonneg s)
      ((mul_le_of_le_one_left (by positivity) he).trans hf)).trans (sq_delta hs hs')
  linear_combination s ^ 2 * b

end Conjectures.Bsd.ShaPackA.Thermal

/- Bin/Select -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Model p ι L)

private def high : Set ℝ :=
  {B | ∃ k, ∃ X : Lab p ι L, D.adm B k X.x ∧
        exp ((1/2 + δ p) * B) ≤ X.game.value ⊤}

variable [Nonempty ι] {B : ℝ} {k : ℕ} {X : Lab p ι L}

private lemma high_nonempty : (high D).Nonempty :=
  ⟨0, 0, 0, D.empty, by rw [Lab.zero_value, D.S.total_eq, mul_zero, exp_zero]⟩

private lemma cover (h : D.adm B k X.x) :
    ∃ Y, Lab.Covers Y X ∧ Y.game.value ⊤ ≤ exp (B/2 + (p.val 2)) := by
  obtain ⟨J,hJ,hc,hb⟩ := (D.data h).2.2.2
  obtain ⟨Y,hy,hv⟩ := X.exists_cover J hJ hc
  exact ⟨Y,hy,hv.trans hb⟩

private lemma high_bound (h : B ∈ high D) : B ≤ (p.val 2000) - 1 := by
  obtain ⟨k,X,ha,hv⟩ := h
  obtain ⟨Y,hy,hb⟩ := cover D ha
  have e := exp_le_exp.mp ((hv.trans (hy.value ⊤)).trans hb)
  have : δ p * B ≤ (p.val 2) := by linear_combination e
  have hb' : B ≤ p.val 1002 := by
    change 1 / p.val 1000 * B ≤ p.val 2 at this
    rw [one_div, inv_mul_le_iff₀ (p.pos _), p.mul] at this
    exact this
  have ha' := p.big (n := 1002) (by decide)
  linarith only [hb', ha', p.gap (i := 1002) (j := 2000) (a := 2) (by decide) (by norm_num)]

lemma select (hN : (p.val 95) ≤ log (N ι)) (t : ℝ) (ht : 0 < t) (ht' : t ≤ min D.eta (δ p)) :
    ∃ k, ∃ X Y : Lab p ι L, X.Supported (D.box k) ∧ Y.Covers X ∧
      ∀ j, k ≤ j → X.Pays Y (D.reg j) t ⊤ := by
  have hbdd : BddAbove (high D) := ⟨_, fun _ => high_bound D⟩
  obtain ⟨B,hB,near⟩ := exists_lt_of_lt_csSup (high_nonempty D)
    (sub_lt_self _ (pow_pos (mul_pos ht (scale_pos (steps p))) 2))
  have bound := high_bound D hB
  obtain ⟨k,X,ha,hv⟩ := hB
  obtain ⟨Y,hy,hb⟩ := cover D ha
  refine ⟨k,X,Y,(D.data ha).2.1,hy, fun j hj => ?_⟩
  have pw : Y.game.value ⊤ / N ι ^ θ p < δ p * X.game.value ⊤ := by
    have hm : exp ((p.val 2)) < δ p * N ι ^ θ p := Level.thermal_gain (N_pos ι) hN
    have gx : exp (B/2) ≤ X.game.value ⊤ := by
      refine (exp_le_exp.mpr ?_).trans hv
      linear_combination mul_nonneg (δ_pos p).le (D.data ha).1
    rw [div_lt_iff₀ (rpow_pos_of_pos (N_pos ι) _), mul_right_comm]
    rw [exp_add, mul_comm] at hb
    exact hb.trans_lt (mul_lt_mul hm gx (exp_pos _) ((exp_pos _).trans hm).le)
  unfold Lab.Pays
  rw [show (1/2 + 3*δ p) * X.game.value ⊤ =
      (1/2 + 2*δ p) * X.game.value ⊤ + δ p * X.game.value ⊤ by ring]
  refine add_lt_add_of_le_of_lt (avg_le_const fun n => ?_) pw
  let s := t * scale n
  have hs : 0 < s := mul_pos ht (scale_pos _)
  have hs' : s ≤ t := mul_le_of_le_one_right ht.le (scale_le _)
  have hsd := hs'.trans (le_min_iff.mp ht').2
  have hw : D.adm (B + s^2) (j+1) (X.kick s (D.reg j)).x := by
    refine D.extend ha hj hs (hs'.trans (le_min_iff.mp ht').1) ?_
    have : s^2 ≤ 1 := (sq_delta hs hsd).trans ((small_delta p).le.trans (by norm_num))
    exact (add_le_add_right this B).trans (le_sub_iff_add_le.mp bound)
  have low : (X.kick s (D.reg j)).game.value ⊤ < exp ((1/2 + δ p) * (B + s^2)) := by
    by_contra! hh
    have e : B + s^2 ≤ sSup (high D) :=
      le_csSup hbdd ⟨_, X.kick s (D.reg j), hw, hh⟩
    refine (sub_lt_iff_lt_add.mp near).not_ge ((add_le_add_right ?_ B).trans e)
    exact pow_le_pow_left₀ (mul_pos ht (scale_pos _)).le
      (mul_le_mul_of_nonneg_left (scale_anti (Nat.lt_succ_iff.mp n.isLt)) ht.le) _
  rw [div_le_iff₀ (pow_pos hs _), sub_le_iff_le_add]
  refine low.le.trans ?_
  rw [mul_add, exp_add]
  refine (mul_le_mul hv (small_exp hs hsd) (exp_pos _).le (X.game.value_nn _)).trans ?_
  exact le_of_eq (by ring)

end Conjectures.Bsd.ShaPackA.Thermal.Model

/- Bin/Localize -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter

private lemma bisect {s : Set ℝ} (hs : s.Nonempty) (step : ∀ x ∈ s, x/2 ∈ s)
    (e : ℝ) (he : 0 < e) : ∃ x ∈ s, x ≤ e := by
  by_contra! h
  have lb : e ∈ lowerBounds s := fun x hx => (h x hx).le
  have pos := he.trans_le (le_csInf hs (fun _ hx => lb hx))
  obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt hs (show sInf s < sInf s * 2 by linarith)
  linarith [csInf_le (show BddBelow s from ⟨_,lb⟩) (step x hx)]

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Model p ι L)

structure Bin where
  t : ℝ
  pos : 0 < t
  X : Lab p ι L
  Y : Lab p ι L
  covers : Y.Covers X
  I : Seg L
  j : ℕ → ℕ
  inc : StrictMono j
  supp (n) : X.Supported (D.box (j n))
  left (n) : I.fst ∈ D.box (j n)
  right (n) : I.snd ∈ D.box (j n)
  band : X.game.Band I (-(t^4)) 0
  norm : I.d X.game.a = 1
  pays (n) : X.Pays Y (D.reg (j n)) t I

variable [Nonempty ι]

lemma Model.exists_bin (hN : (p.val 95) ≤ log (N ι)) (t : ℝ) (ht : 0 < t)
    (ht' : t ≤ min D.eta (δ p)) :
    ∃ b : Bin D, b.t = t := by
  obtain ⟨k,X,Y,hx,hy,hp⟩ := D.select hN t ht ht'
  let good (I : Seg L) := ∃ᶠ j in atTop, X.Pays Y (D.reg j) t I
  let widths : Set ℝ := {w | ∃ (I : Seg L) (z : ℝ), I.fst ∈ D.box k ∧ I.snd ∈ D.box k ∧
                              good I ∧ X.game.Band I (z-w) z}
  have init : widths.Nonempty := by
    obtain ⟨z,hz⟩ := X.exists_band ⊤
    exact ⟨z - -z, ⊤, z, (D.box k).bot_mem, (D.box k).top_mem,
      ((eventually_ge_atTop k).mono (fun _ => hp _)).frequently, by rwa [sub_sub_cancel]⟩
  have step (w) : w ∈ widths → w/2 ∈ widths := by
    rintro ⟨I,z,l,r,g,b⟩
    obtain ⟨x,xm,o⟩ := X.optimal hx l r (z-w/2)
    have hsplit : good (I.left o.mem) ∨ good (I.right o.mem) :=
      frequently_or_distrib.mp (g.mono (fun _ h => h.split o))
    rcases hsplit with h|h
    · exact ⟨I.left o.mem, z, l,xm,h,b.left o⟩
    · refine ⟨I.right o.mem, z-w/2,xm,r,h,?_⟩
      rw [show z-w/2-w/2 = z-w by ring]
      exact b.right o
  obtain ⟨w,⟨I,z,l,r,g,b⟩,hw⟩ := bisect init step (t^4) (pow_pos ht _)
  obtain ⟨j,hj,ok⟩ := extraction_of_frequently_atTop (g.and_eventually (eventually_ge_atTop k))
  have apos : 0 < I.d X.game.a := by
    by_contra! h
    exact (ok 0).1.pos.not_ge (X.game.value_le _ h (b.upper.trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)))
  let c := (exp (z / ρ p) * I.d X.game.a)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have re := X.rebase z cp
  refine ⟨⟨t,ht, X.move z c, Y.move z c, hy.move .., I, j, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun n => (hx.move z c).mono (D.box_mono (ok n).2)
  · exact fun n => D.box_mono (ok n).2 l
  · exact fun n => D.box_mono (ok n).2 r
  · exact (b.rebase re).widen (by linarith) (by linarith)
  · rw [re.a, mul_assoc, inv_mul_cancel₀ (by positivity : exp (z / ρ p) * I.d X.game.a ≠ 0)]
  · exact fun n => (ok n).1.move z cp

open Topology

structure Frame where
  logN : log (N ι) ≤ (p.val 105)
  ultra : Ultrafilter (Bin D)
  lim : Tendsto Bin.t (ultra : Filter (Bin D)) (𝓝 0)

lemma Model.frame (hN : log (N ι) ∈ Set.Icc ((p.val 95)) ((p.val 105))) :
    Nonempty (Frame D) := by
  let f := comap (Bin.t : Bin D → ℝ) (𝓝 0)
  have : f.NeBot := by
    refine comap_neBot_iff.mpr (fun s hs => ?_)
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s ∧ 0 < t ∧ t ≤ min D.eta (δ p) :=
      Eventually.and (mem_nhdsWithin_of_mem_nhds hs)
        (Ioc_mem_nhdsGT (lt_min D.eta_pos (δ_pos p)))
    obtain ⟨t,ht,h₁,h₂⟩ := near.exists
    obtain ⟨b,e⟩ := D.exists_bin hN.1 t h₁ h₂
    exact ⟨b,e.symm ▸ ht⟩
  exact ⟨⟨hN.2, Ultrafilter.of f, tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩⟩

end Conjectures.Bsd.ShaPackA.Thermal

/- Tangent/Basic -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

section Limits

omit [FlagTheory.{u}] in
lemma tendsto_avg {J : Type*} [Fintype J] {B : Type*} {u : Filter B} {f : J → B → ℝ} {a : J → ℝ}
    (h : ∀ i, Tendsto (f i) u (𝓝 (a i))) :
    Tendsto (fun b => 𝔼 i, f i b) u (𝓝 (𝔼 i, a i)) := by
  simp only [Finset.expect]
  exact (tendsto_finsetSum _ (fun i _ => h i)).const_mul _

variable {B : Type*} {u : Ultrafilter B} {f g k : B → ℝ} {a b : ℝ}
omit [FlagTheory.{u}]

lemma converges_bounded (h : ∀ᶠ x in (u : Filter B), a ≤ f x ∧ f x ≤ b) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨z,-,hz⟩ := isCompact_Icc (a := a) (b := b) |>.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr h)
  exact ⟨_,hz⟩

lemma converges_between (hl : Tendsto g u (𝓝 a)) (hr : Tendsto k u (𝓝 b))
    (h : ∀ x, g x ≤ f x ∧ f x ≤ k x) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨a',ha⟩ := exists_lt a
  obtain ⟨b',hb⟩ := exists_gt b
  refine converges_bounded (a := a') (b := b') ?_
  filter_upwards [hl.eventually (le_mem_nhds ha), hr.eventually (ge_mem_nhds hb)]
    with x l r using ⟨l.trans (h x).1, (h x).2.trans r⟩

lemma ultr_eq {l : Filter B} [l.NeBot]
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (h : ∀ x, f x = g x) :
    a = b := tendsto_nhds_unique (hf.congr h) hg

end Limits

namespace Bin
variable (b : Bin D)

def m (l : Option ι) (x : L) : ℝ := b.X.μ l x - b.X.μ l b.I.fst

@[simp] lemma m_fst (l) : b.m l b.I.fst = 0 := sub_self _

lemma m_mono (l) : Monotone (b.m l) :=
  fun _ _ h => sub_le_sub_right ((b.X.strict _).monotone h) _

lemma m_nn (l) {x} (hx : x ∈ b.I) : 0 ≤ b.m l x :=
  sub_nonneg.mpr ((b.X.strict _).monotone hx.1)

lemma m_root : b.m none b.I.snd = 1 := b.norm

lemma btotal_le : b.I.d b.X.game.b ≤ 1 :=
  b.band.upper_zero.trans_eq b.norm

lemma btotal_ge : 1 - K p * b.t ^ 4 ≤ b.I.d b.X.game.b := by
  refine le_trans ?_ b.band.lower
  rw [b.norm, mul_one, mul_neg, sub_eq_neg_add]
  exact add_one_le_exp _

lemma value_le : b.X.game.value b.I ≤ 1 :=
  b.X.game.value_le b.I b.norm.le b.btotal_le

def g (x : L) := b.X.game.obj 0 x - b.X.game.obj 0 b.I.fst

lemma g_eq (x) : b.g x = b.m none x - 𝔼 i, b.m (some i) x := by
  simp [g, m, Game.obj, Lab.game_a, Lab.game_b, Finset.expect_sub_distrib]
  ring

def charge (x : L) := b.g x / (K p * b.t)

lemma charge_sub : Submod b.charge := by
  intro x y
  unfold charge g
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm (b.X.game.obj _ x)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (b.X.game.obj_sub 0 x y) _)
    (mul_pos (K_pos p) b.pos).le

lemma charge_nn {x} (hx : x ∈ b.I) : 0 ≤ b.charge x :=
  div_nonneg (sub_nonneg.mpr (b.band.high.le hx)) (mul_pos (K_pos p) b.pos).le

@[simp] lemma charge_fst : b.charge b.I.fst = 0 := by simp [charge, g]

lemma charge_snd : b.charge b.I.snd ≤ b.t ^ 3 := by
  rw [charge, div_le_iff₀ (mul_pos (K_pos p) b.pos)]
  change b.I.d (b.X.game.obj 0) ≤ _
  rw [Game.d_obj, mul_zero, exp_zero, one_mul, b.norm]
  linarith [b.btotal_ge]

end Bin

namespace Frame
variable (r : Frame D)

abbrev u : Filter (Bin D) := r.ultra

lemma lim_left : Tendsto (fun b => b.charge b.I.fst) r.u (𝓝 0) :=
  tendsto_const_nhds.congr (fun b => b.charge_fst.symm)

lemma lim_right : Tendsto (fun b => b.charge b.I.snd) r.u (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun b => b.charge_nn b.I.snd_mem) (fun b => b.charge_snd)
  simpa using r.lim.pow 3

structure Tan where
  val : Bin D → L
  mem (b) : val b ∈ b.I
  depth : ∀ᶠ n in atTop, ∀ b, val b ∈ D.box (b.j n)
  finite : ∃ z, Tendsto (fun b => b.charge (val b)) r.u (𝓝 z)

def h (x : r.Tan) := limUnder r.u (fun b => b.charge (x.val b))

lemma lim_h (x : r.Tan) : Tendsto (fun b => b.charge (x.val b)) r.u (𝓝 (r.h x)) :=
  tendsto_nhds_limUnder x.finite

namespace Tan
variable {r}

lemma ext {x y : r.Tan} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

lemma inj : Function.Injective (@Tan.val _ _ _ _ _ _ _ r) := fun _ _ h => Tan.ext h

instance : PartialOrder r.Tan := PartialOrder.lift val inj

lemma le_iff {x y : r.Tan} : x ≤ y ↔ ∀ b, x.val b ≤ y.val b := Iff.rfl

instance : Min r.Tan where
  min x y := {
    val := x.val ⊓ y.val
    mem b := b.I.inf_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).inf_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_left (b.charge_sub ..)
        (b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)))
  }

instance : Max r.Tan where
  max x y := {
    val := x.val ⊔ y.val
    mem b := b.I.sup_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).sup_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_right (b.charge_sub ..)
        (b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)))
  }

instance : Lattice r.Tan :=
  Function.Injective.lattice val inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice r.Tan :=
  ⟨fun {_} y {_} h b => (sup_inf_assoc_of_le (y.val b) (h b)).le⟩

instance : BoundedOrder r.Tan where
  bot := ⟨fun b => b.I.fst, fun b => b.I.fst_mem,
    .of_forall (fun n b => b.left n), _, r.lim_left⟩
  top := ⟨fun b => b.I.snd, fun b => b.I.snd_mem,
    .of_forall (fun n b => b.right n), _, r.lim_right⟩
  bot_le x b := (x.mem b).1
  le_top x b := (x.mem b).2

@[simp] lemma val_inf (x y : r.Tan) (b) : (x ⊓ y).val b = x.val b ⊓ y.val b := rfl
@[simp] lemma val_sup (x y : r.Tan) (b) : (x ⊔ y).val b = x.val b ⊔ y.val b := rfl
@[simp] lemma val_bot (b) : (⊥ : r.Tan).val b = b.I.fst := rfl
@[simp] lemma val_top (b) : (⊤ : r.Tan).val b = b.I.snd := rfl

end Tan

lemma h_nn (x) : 0 ≤ r.h x :=
  ge_of_tendsto' (r.lim_h x) (fun b => b.charge_nn (x.mem b))

@[simp] lemma h_bot : r.h ⊥ = 0 := r.lim_left.limUnder_eq
@[simp] lemma h_top : r.h ⊤ = 0 := r.lim_right.limUnder_eq

lemma h_sub : Submod r.h := fun x y =>
  le_of_tendsto_of_tendsto' ((r.lim_h _).add (r.lim_h _)) ((r.lim_h _).add (r.lim_h _))
    fun b => b.charge_sub (x.val b) (y.val b)

lemma lim_g (x : r.Tan) : Tendsto (fun b => b.g (x.val b)) r.u (𝓝 0) := by
  have h := (r.lim_h x).mul (r.lim.const_mul (K p))
  rw [mul_zero, mul_zero] at h
  exact h.congr fun b => div_mul_cancel₀ _ (mul_pos (K_pos p) b.pos).ne'

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Tangent/Rank -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

lemma Bin.m_bound (b : Bin D) (l : Option ι) {x} (hx : x ∈ b.I) :
    b.m l x ≤ 1 + N ι := by
  refine (b.m_mono l hx.2).trans ?_
  cases l with
  | none => rw [b.m_root]; simp [N]
  | some i =>
    refine (b.X.d_le_b i b.I).trans ?_
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b.btotal_le).trans
      (le_add_of_nonneg_left zero_le_one)

namespace Frame
variable (r : Frame D)

def weight (l : Option ι) (x : Bin D → L) :=
  limUnder r.u (fun b => b.m l (x b))

lemma lim_weight (l) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.m l (x b)) r.u (𝓝 (r.weight l x)) :=
  tendsto_nhds_limUnder (converges_bounded
    (.of_forall fun b => ⟨b.m_nn l (hx b), b.m_bound l (hx b)⟩))

def w (l : Option ι) (x : r.Tan) := r.weight l x.val

lemma lw (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.w l x)) :=
  r.lim_weight l x.mem

lemma balance (x) : (𝔼 i, r.w (some i) x) = r.w none x :=
  (sub_eq_zero.mp (ultr_eq ((r.lw none x).sub (tendsto_avg fun i => r.lw (some i) x))
    (r.lim_g x) (fun b => (b.g_eq _).symm))).symm

lemma mod_w (x y) (l) :
    r.w l (x ⊓ y) + r.w l (x ⊔ y) = r.w l x + r.w l y := by
  have hr : r.w none (x ⊓ y) + r.w none (x ⊔ y) ≤ r.w none x + r.w none y := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.sub ..) _
  have he i : r.w (some i) x + r.w (some i) y ≤
      r.w (some i) (x ⊓ y) + r.w (some i) (x ⊔ y) := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.supermod ..) _
  cases l with
  | none =>
    apply le_antisymm hr
    simp only [← balance, ← Finset.expect_add_distrib]
    exact avg_le he
  | some i =>
    refine le_antisymm ?_ (he i)
    by_contra! h
    apply hr.not_gt
    simp only [← balance, ← Finset.expect_add_distrib]
    exact Finset.expect_lt_expect (fun j _ => he j) ⟨i, Finset.mem_univ _, h⟩

def ν (l : Option ι) : Val r.Tan where
  eval x := r.weight l x.val
  mono := fun {x y} h => le_of_tendsto_of_tendsto' (r.lw l x) (r.lw l y)
    fun b => b.m_mono l (h b)
  add x y := r.mod_w x y l

lemma lim_ν (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.ν l x)) :=
  r.lw l x

@[simp] lemma ν_bot (l) : r.ν l ⊥ = 0 :=
  ultr_eq (r.lim_ν l _) tendsto_const_nhds (fun b => b.m_fst l)

@[simp] lemma ν_total : r.ν none ⊤ = 1 :=
  ultr_eq (r.lim_ν none _) tendsto_const_nhds (fun b => b.m_root)

lemma ν_nn (l) (x) : 0 ≤ r.ν l x := (r.ν_bot l).symm.trans_le ((r.ν l).mono bot_le)

lemma ν_avg (x) : (𝔼 i, r.ν (some i) x) = r.ν none x := r.balance x

lemma d1_avg (x y) : (𝔼 i, (r.ν (some i)).d1 x y) = (r.ν none).d1 x y := by
  simp only [Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma d_avg (I : Seg r.Tan) : (𝔼 i, I.d (r.ν (some i))) = I.d (r.ν none) := by
  simp [Seg.d, Finset.expect_sub_distrib, ν_avg]

def raw (I : Seg r.Tan) (b : Bin D) : Seg L :=
  Seg.mk (Tan.le_iff.mp I.fst_le_snd b)

lemma raw_le (I) (b) : r.raw I b ≤ b.I := ⟨(I.fst.mem b).1, (I.snd.mem b).2⟩

lemma raw_mem {I : Seg r.Tan} {x : r.Tan} (hx : x ∈ I) (b) : x.val b ∈ r.raw I b :=
  ⟨Tan.le_iff.mp hx.1 b, Tan.le_iff.mp hx.2 b⟩

lemma lim_inc (I) (l) :
    Tendsto (fun b => (r.raw I b).d (b.X.μ l)) r.u (𝓝 (I.d (r.ν l))) :=
  ((r.lim_ν l I.snd).sub (r.lim_ν l I.fst)).congr fun _ => sub_sub_sub_cancel_right ..

end Frame

def Bin.aux (b : Bin D) (I : Seg L) := b.Y.game.value I / N ι ^ θ p

lemma Bin.budget (b : Bin D) : Budget b.aux where
  nn I := div_nonneg (b.Y.game.budget.nn I) (rpow_nonneg (Nat.cast_nonneg _) _)
  split I _ h := by
    unfold Bin.aux
    rw [← add_div]
    exact div_le_div_of_nonneg_right (b.Y.game.budget.split I h)
      (rpow_nonneg (Nat.cast_nonneg _) _)

namespace Frame
variable (r : Frame D)

theorem guess [Nonempty ι] {c : ℝ} (h : ∀ᶠ b in r.u, b.aux b.I ≤ c) :
    ∃ G, Budget G ∧ G ⊤ ≤ c ∧ ∀ (I : Seg r.Tan) (i : ι), I.d (r.ν (some i)) / N ι ≤ G I := by
  have lim (I : Seg r.Tan) : ∃ v, Tendsto (fun b => b.aux (r.raw I b)) r.u (𝓝 v) :=
    converges_bounded (h.mono fun b hb => ⟨b.budget.nn _, (b.budget.mono (r.raw_le I b)).trans hb⟩)
  choose G hg using lim
  refine ⟨G, ⟨fun I => ge_of_tendsto' (hg I) (fun b => b.budget.nn _), ?_⟩,
    le_of_tendsto (hg ⊤) h, ?_⟩
  · intro I x hx
    exact le_of_tendsto_of_tendsto' ((hg _).add (hg _)) (hg I) fun b =>
      b.budget.split _ (r.raw_mem hx b)
  · intro I i
    rw [← add_zero (G I)]
    exact le_of_tendsto_of_tendsto' ((r.lim_inc I _).div_const _) ((hg I).add (r.lim_g I.fst))
      fun b => b.covers.guess b.band (r.raw_le I b) i

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

end
