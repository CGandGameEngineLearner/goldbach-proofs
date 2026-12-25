import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage11
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

section ArchiveWindowResidual
section PartShellReadout

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

open Pixel TopologicalSpace
variable {n : ℕ}

def index (N n i : ℕ) : Tag := (n-N+i,false)

def windowAt (x : Domain 4) (hn : N ≤ n) : Total N :=
  Sum.inl (0,zeroSlot hn,x)

def summands (x : Domain 4) (hn : N ≤ n) : Option (Fin n) → Total N
  | none => windowAt x hn
  | some i => .inr (index N n i.val,x)

theorem index_width (hn : N ≤ n) (i : ℕ) : width N (index N n i) = rad n 0 i := by
  simp only [index,width,factor,Bool.false_eq_true,ite_false,mul_one,stepSize,rad,
    sub_zero,Int.toNat_natCast,←pow_add]
  congr 1
  omega

theorem window_sum (h : Kernel density B) (hN : 0 < N) (hn : N ≤ n) (x : Domain 4) :
    ∑ i, scaleWt n i • (testsAt h hN (summands x hn i)).mean = 0 := by
  ext z
  rw [Fintype.sum_option,Pi.add_apply,Finset.sum_apply]
  change 1 * (testsAt h hN (.inl (0,zeroSlot hn,x))).mean z +
    (∑ i : Fin n, -(n:ℝ)⁻¹ * (single h N (index N n i.val) x.val).mean z) = 0
  rw [Push.plain_eq]
  simp only [single_mean,index_width hn]
  simp only [Push.plain,Window.profile,Profile.mean,←mul_sum,Fin.sum_univ_eq_sum_range (fun i => scaled density x.val (rad n 0 i) z)]
  ring

theorem main_fixed (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (hn : N ≤ n) (x : Domain 4) (c : Bool) :
    ∀ᵐ ω ∂μ, pick Z (windowAt x hn) c ω =
      (∑ i : Fin n, point Z c x (index N n i.val) ω) / (n:ℝ) := by
  filter_upwards [linear_zero hj (tests_interior g h) _ _ (window_sum h g.start hn x) c]
    with ω hω
  simp only [linear,Fintype.sum_option,scaleWt,summands,one_mul,←mul_sum] at hω
  unfold point
  rw [div_eq_mul_inv]
  linarith only [hω]

def average (v : World N) (c : Bool) (x : Domain 4) (n : ℕ) :=
  (∑ i : Fin n, point allRead c x (index N n i.val) v) / (n:ℝ)

theorem main_all (g : Geometry 4 b N 1) (h : Kernel density B) (hj : Full b h g.start P) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ (n : ℕ) (_ : N ≤ n) (c : Bool) (x : ℂ),
      Window.select c (field (main v.1) n 0 x) = average v c (clip 4 x) n := by
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro hn
  rw [ae_all_iff]
  intro c
  have hd := ae_all_iff.mpr fun k => main_fixed g h (all_law hj) hn (denseSeq (Domain 4) k) c
  filter_upwards [hd] with v hv
  have hc : Continuous (fun x : Domain 4 => Window.select c (main v.1 (zeroSlot hn) x)) := by
    cases c
    · exact (main v.1 (zeroSlot hn)).continuous.snd
    · exact (main v.1 (zeroSlot hn)).continuous.fst
  have he : Continuous (fun x : Domain 4 => average v c x n) :=
    (continuous_finsetSum _ (fun i _ =>
      (sensor_cont c (index N n i.val)).comp (continuous_const.prodMk continuous_id))).div_const _
  intro x
  have hs : N ≤ n ∧ (0:ℤ) ∈ shifts n := (zeroSlot hn).property
  simp only [field,dite_eq_left hs]
  exact congrFun ((denseRange_denseSeq (Domain 4)).equalizer hc he (funext hv)) (clip 4 x)

end Shell

end Center
end PeresOne.Lattice
end
end PartShellReadout

section PartShellApplication

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

open Pixel TopologicalSpace
variable {n : ℕ}

structure Request (N j : ℕ) (x : Domain 4) where
  loc : Domain 4
  col : Bool
  n : ℕ
  near : Close N j x loc
  depth : N+j+2 ≤ n

def Request.probe (r : Request N j x) (i : Fin r.n) : Fine N j x :=
  ⟨r.loc,index N r.n i.val,r.col,r.near,by
    simp only [index]
    have := r.depth
    omega⟩

def aggregate (W : Fine N j x → ℝ) (r : Request N j x) :=
  (∑ i : Fin r.n, W (r.probe i)) / (r.n:ℝ)

theorem aggregate_meas (N j : ℕ) (x : Domain 4) :
    Measurable (aggregate (N := N) (j := j) (x := x)) := by
  refine measurable_pi_iff.mpr fun r => ?_
  unfold aggregate
  exact (measurable_fun_sum _ fun i _ => measurable_pi_apply (r.probe i)).div_const _

def difference (u : ℝ) (v : World N) (r : Request N j x) :=
  Window.select r.col (field (main v.1) r.n 0 r.loc.val) -
    retained allRead u r.col x r.loc j v

theorem aggregate_eq (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Full b h g.start P) (u : ℝ) (x : Domain 4) (j : ℕ) :
    (aggregate ∘ (fun v : World N => fun s : Fine N j x => fineField allRead u s v))
      =ᵐ[(P : Measure (World N))] difference u := by
  filter_upwards [main_all g h hj] with v hv
  funext r
  have hn := r.depth
  have hp : (r.n:ℝ) ≠ 0 := by exact_mod_cast (show r.n ≠ 0 by omega)
  rw [difference,hv r.n (by omega),clip_eq]
  have he (i : Fin r.n) : point allRead r.col r.loc (index N r.n i.val) v =
      fineField allRead u (r.probe i) v + retained allRead u r.col x r.loc j v :=
    congrFun (split allRead u r.col x r.loc j (index N r.n i.val)) v
  simp only [Function.comp_apply,aggregate,average,he,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem windows_independent (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Full b h g.start P) (hu : deviation N u = 0) (hx : 0 < j) (x : Domain 4) :
    IndepFun (difference (N := N) (x := x) (j := j) u)
      (fun v (t : Visible h g.start j x) => history allRead u t v)
      (P : Measure (World N)) := by
  have he := fields_independent g h (all_law hj) hu hx x
  exact (he.comp (aggregate_meas N j x) measurable_id).congr
    (aggregate_eq g h hj u x j) Filter.EventuallyEq.rfl

end Shell

end Center
end PeresOne.Lattice
end
end PartShellApplication

section PartShellNested

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

theorem away_mono {f : ℂ → ℝ} (hm : m < j)
    (hd : dist y.val x.val ≤ radius N m / 100 + radius N j / 100)
    (hf : Away N m y f) : Away N j x f := by
  intro z hz
  have ht := dist_triangle z x.val y.val
  rw [dist_comm x.val y.val] at ht
  have hr := radius_mono N hm
  rw [Nat.succ_eq_add_one,radius_add] at hr
  norm_num [stepSize] at hr
  linarith only [hf z hz,hd,ht,hr,radius_pos N j]

variable (h : Kernel density B) (hN : 0 < N) (u : ℝ)

def record (j : ℕ) (x : Domain 4) (v : World N) (t : Visible h hN j x) :=
  history allRead u t v

abbrev info (j : ℕ) (x : Domain 4) : MeasurableSpace (World N) :=
  MeasurableSpace.comap (record h hN u j x) inferInstance

theorem info_le (j : ℕ) (x : Domain 4) :
    info h hN u j x ≤ (inferInstance : MeasurableSpace (World N)) := by
  refine Measurable.comap_le (measurable_pi_iff.mpr fun t => ?_)
  cases t with
  | inl c => exact observe_meas all_meas _ _ _ _
  | inr q => exact pick_meas all_meas _ _

theorem seen (t : Visible h hN j x) :
    Measurable[info h hN u j x] (fun v => record h hN u j x v t) :=
  (measurable_pi_apply t).comp
    (measurable_iff_comap_le.mpr (le_refl (info h hN u j x)))

theorem center_seen (j : ℕ) (x : Domain 4) (c : Bool) :
    Measurable[info h hN u j x] (observe allRead u c x j) :=
  seen h hN u (.inl c)

theorem exterior_seen (q : Total N) (c : Bool) (hq : Away N j x (testsAt h hN q).mean) :
    Measurable[info h hN u j x] (pick allRead q c) :=
  seen h hN u (.inr (⟨q,hq⟩,c))

theorem info_mono (hm : m < j)
    (hd : dist y.val x.val ≤ radius N m / 100 + radius N j / 100) :
    info h hN u m y ≤ info h hN u j x := by
  let _ : MeasurableSpace (World N) := info h hN u j x
  change MeasurableSpace.comap (record h hN u m y) inferInstance ≤ _
  rw [← measurable_iff_comap_le,measurable_pi_iff]
  intro t
  cases t with
  | inr q => exact exterior_seen h hN u _ q.2 (away_mono hm hd q.1.property)
  | inl c =>
    change Measurable[info h hN u j x] (observe allRead u c y m)
    unfold observe linear
    refine Finset.measurable_fun_sum _ fun r _ => ?_
    apply measurable_const.mul
    apply exterior_seen
    change Away N j x (single h N (m,r) y.val).mean
    rw [single_mean]
    exact previous_away hm hd r

theorem info_chain (C : ℕ → Domain 4) (p : ℂ)
    (hd : ∀ i, dist (C i).val p ≤ radius N i / 100) :
    Monotone (fun j => info h hN u j (C j)) := by
  intro m j hm
  rcases hm.eq_or_lt with rfl | ht
  · exact le_rfl
  · apply info_mono h hN u ht
    refine (dist_triangle _ p _).trans ?_
    rw [dist_comm p]
    exact add_le_add (hd m) (hd j)

end Shell

end Center
end PeresOne.Lattice
end
end PartShellNested
end ArchiveWindowResidual

section ArchiveExteriorRecovery
section PartRichMass
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable {D ε : ℝ} {m : ℕ} {V : Profile B}

theorem network_mass {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (G : Network I X) {k y f : X → ℝ} {θ H s : ℝ} (hs : G.Safe θ)
    (hb : G.Barrier y H) (hn : ∀ i, 0 ≤ k i) (hp : ∀ i, 0 ≤ y i)
    (ht : 1 ≤ s) (hε : 0 ≤ ε) (hf : ∀ v, |f v| ≤ ε) :
    |pair (G.mean k univ) (fun x => y x * f x) / s| ≤ ε * (H * ∑ i, k i) := by
  have hu : pair (G.mean k univ) y ≤ H * ∑ i, k i := by
    rw [G.reciprocity hs hn hp,pair,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (G.mean_le_barrier y hs hp hb i) (hn i)
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le ht)]
  exact (div_le_self (abs_nonneg _) ht).trans ((signed_pair (G.mean_nonneg hs hn univ) hp hf).trans
    (mul_le_mul_of_nonneg_left hu hε))

theorem row_mass {h : ℝ} (hh : 0 < h) (ht : h ≤ 1) (hd : h*((m:ℝ)+1) = D)
    {f : ℂ → ℝ} (hε : 0 ≤ ε) (hf : ∀ z ∈ solid D, |f z| ≤ ε) :
    |Sine.row V m h f| ≤ ε * (4*D^2 * ∑ v : Lattice.V m, V.weights h v) :=
  network_mass (k := V.weights h) (graph m h) (safe m hh) (barrier hh ht hd)
    (V.weights_nn h) (fun _ => sq_nonneg h) (f := fun v => f (site h v))
    (by linarith only [show 0 ≤ h^4 by positivity] : 1 ≤ 4+h^4) hε
    (fun v => hf _ (site_solid hh hd v))

theorem green_mass {U : Profile B} (hv : Interior b a V) (hu : Interior b a U)
    (hε : 0 ≤ ε) (hf : ∀ z, |U.mean z| ≤ ε) :
    |Sine.green ((b:ℝ)+1) V.mean U.mean| ≤ ε * (limitBound b * ∫ z, V.mean z) := by
  obtain ⟨r,hv',hu',hr⟩ := (hv.small.and (hu.small.and self_mem_nhdsWithin)).exists
  have hp : 0 < r := hr
  have he := mesh_area b _ V.mean_cont (hv'.mean_vanish hp)
  rw [area_eq (by positivity) V.mean_cont
    (V.mean_cont.integrable_of_hasCompactSupport (mean_compact hv' hp)) ?_] at he
  · refine le_of_tendsto_of_tendsto' (probe_limit hv' hu' hp).abs
      ((he.const_mul (limitBound b)).const_mul ε) ?_
    intro n
    simpa only [Profile.weights,←mul_sum] using!
      (row_mass (V := V) (gap_pos n) (gap_le n) (outer b n) hε (fun z _ => hf z))
  · intro z hz
    have hl : ‖z‖ ≤ (b:ℝ) := le_of_not_gt fun h => hz (mean_outside hv' hp _ h)
    linarith only [hl]

end Rich
end Center
end PeresOne.Lattice
end
end PartRichMass

section PartRichMask
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable {D ε : ℝ} {m : ℕ} {V : Profile B}

structure Mask where
  f : ℂ → ℝ
  cont : Continuous f
  nn : ∀ z, 0 ≤ f z
  le : ∀ z, f z ≤ 1

namespace Mask

def other (m : Mask) : Mask where
  f z := 1 - m.f z
  cont := continuous_const.sub m.cont
  nn z := sub_nonneg.mpr (m.le z)
  le z := sub_le_self _ (m.nn z)

def keep (m : Mask) (F : Profile B) : Profile B :=
  { F with
    f := fun i z => m.f z * F.f i z
    cont := fun i hi => m.cont.mul (F.cont i hi)
    nn := fun i hi z => mul_nonneg (m.nn z) (F.nn i hi z)
    height := fun i hi z => (mul_le_of_le_one_left (F.nn i hi z) (m.le _)).trans (F.height i hi z)
    support := fun i hi z hz => F.support i hi z (right_ne_zero_of_mul hz) }

theorem mean (m : Mask) (V : Profile B) (z : ℂ) : (m.keep V).mean z = m.f z * V.mean z := by
  simp only [Profile.mean,keep,←mul_sum,mul_div_assoc]

theorem fits (m : Mask) (hv : Interior b a V) : Interior b a (m.keep V) := by
  obtain ⟨r,hr,hv⟩ := hv
  refine ⟨r,hr,hv.near,hv.offset,hv.extent,hv.margin,?_⟩
  intro i hi
  have ht := mesh_area b _ (V.cont i hi) (hv.vanish hr hi)
  have he : Vanishes ((b:ℝ)+1) ((m.keep V).f i) := by
    intro z hz
    exact mul_eq_zero_of_right _ (hv.vanish hr hi z hz)
  refine le_trans (le_of_tendsto_of_tendsto' (mesh_area b _ ((m.keep V).cont i hi) he)
    ht ?_) (hv.normal i hi)
  intro n
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
    mul_le_of_le_one_left (V.nn i hi _) (m.le _)) (sq_nonneg _)

def disk (N j : ℕ) (x : Domain 4) : Mask where
  f z := max 0 (min 1 (3 - dist z x.val / Shell.radius N j))
  cont := by fun_prop
  nn _ := le_max_left _ _
  le _ := max_le zero_le_one (min_le_left _ _)

theorem disk_support (N j : ℕ) (x : Domain 4) {z : ℂ} (hz : (disk N j x).f z ≠ 0) :
    dist z x.val ≤ 3 * Shell.radius N j := by
  by_contra! h
  have hp := (lt_div_iff₀ (Shell.radius_pos N j)).mpr h
  apply hz
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hp.le))

theorem other_away (N j : ℕ) (x : Domain 4) (F : Profile B) :
    Shell.Away N j x ((disk N j x).other.keep F).mean := by
  intro z hz
  by_contra! h
  have he : dist z x.val / Shell.radius N j ≤ 2 :=
    (div_le_iff₀ (Shell.radius_pos N j)).mpr (by linarith [Shell.radius_pos N j])
  have ht : (disk N j x).f z = 1 := by
    change max _ (min _ _) = _
    rw [min_eq_left (by linarith only [he]),max_eq_right zero_le_one]
  apply hz
  rw [mean,other]
  simp [ht]

end Mask

end Rich
end Center
end PeresOne.Lattice
end
end PartRichMask

section PartRichArea
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable {D ε : ℝ} {m : ℕ} {V : Profile B}

theorem ceiling_exists (hv : Interior b a V) : ∃ U : ℝ, 0 < U ∧ ∀ z, V.mean z ≤ U := by
  obtain ⟨r,hr,hv⟩ := hv
  obtain ⟨M,hm⟩ := (mean_compact hv hr).exists_bound_of_continuous V.mean_cont
  refine ⟨max 1 M,lt_of_lt_of_le one_pos (le_max_left _ _),fun z => ?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((hm z).trans (le_max_right _ _)))

theorem Mask.mass (N j : ℕ) (x : Domain 4) {C : ℝ} (hc : ∀ z, V.mean z ≤ C) :
    (∫ z, ((Mask.disk N j x).keep V).mean z) ≤
      (3 * Shell.radius N j)^2 * Real.pi * C := by
  let S := Metric.closedBall x.val (3 * Shell.radius N j)
  have hs : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have ht : IntegrableOn (fun _ => C) S := integrableOn_const
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine le_trans (integral_mono_of_nonneg (μ := volume)
    (Eventually.of_forall ((Mask.disk N j x).keep V).mean_nonneg)
    ((integrable_indicator_iff hs).2 ht) ?_) ?_
  · filter_upwards with z
    rw [Mask.mean]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact (mul_le_of_le_one_left (V.mean_nonneg z) ((Mask.disk N j x).le z)).trans (hc z)
    · rw [Set.indicator_of_notMem hz]
      have he : (Mask.disk N j x).f z = 0 := by
        by_contra ht
        exact hz (Metric.mem_closedBall.mpr (Mask.disk_support N j x ht))
      rw [he,zero_mul]
  · rw [integral_indicator hs,setIntegral_const,smul_eq_mul,measureReal_def]
    have hn : 0 ≤ 3 * Shell.radius N j := by have := Shell.radius_pos N j; positivity
    rw [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hn]
    exact le_rfl

end Rich
end Center
end PeresOne.Lattice
end
end PartRichArea

section PartRichSplit
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

def cropped (m : Mask) : Keys N b B :=
  .inr ⟨_,m.fits (interior g h hb p)⟩

def exterior (j : ℕ) (x : Domain 4) : Keys N b B :=
  cropped g h hb p (Mask.disk N j x).other

def deleted (j : ℕ) (x : Domain 4) : Keys N b B :=
  cropped g h hb p (Mask.disk N j x)

theorem exposed (j : ℕ) (x : Domain 4) :
    Shell.Away N j x (probeAt h g.start b (exterior g h hb p j x)).mean :=
  Mask.other_away N j x _

theorem subtraction (j : ℕ) (x : Domain 4) (c : Bool) :
    value T p c - value T (exterior g h hb p j x) c =ᵐ[Law T] value T (deleted g h hb p j x) c := by
  let e : Option Bool → Keys N b B := fun t => match t with
    | none => p
    | some true => exterior g h hb p j x
    | some false => deleted g h hb p j x
  let w : Option Bool → ℝ := fun t => if t = none then 1 else -1
  have he : ∑ t, w t • (probeAt h g.start b (e t)).mean = 0 := by
    funext z
    let V := probeAt h g.start b p
    let d := Mask.disk N j x
    rw [Fintype.sum_option,Fintype.sum_bool]
    change (1:ℝ) * V.mean z + (-1 * (d.other.keep V).mean z + -1 * (d.keep V).mean z) = 0
    rw [Mask.mean,Mask.mean]
    simp only [Mask.other]
    ring
  filter_upwards [linear_zero T.process (interior g h hb) e w he c] with v hv
  rw [linear,Fintype.sum_option,Fintype.sum_bool] at hv
  change 1 * value T p c v + (-1 * value T (exterior g h hb p j x) c v +
    -1 * value T (deleted g h hb p j x) c v) = 0 at hv
  rw [Pi.sub_apply]
  linarith only [hv]

theorem deleted_variance :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Bool) (j : ℕ) (x : Domain 4),
      Var[value T (deleted g h hb p j x) c;Law T] ≤ C * Shell.radius N j ^ 2 := by
  obtain ⟨U,hu,hU⟩ := ceiling_exists (interior g h hb p)
  have hl : 0 < limitBound b := by unfold limitBound; positivity
  refine ⟨U * (limitBound b * (9 * Real.pi * U)),by positivity,?_⟩
  intro c j x
  let q := deleted g h hb p j x
  have hq : ∀ z, |(probeAt h g.start b q).mean z| ≤ U := by
    intro z
    rw [abs_of_nonneg ((probeAt h g.start b q).mean_nonneg z)]
    change ((Mask.disk N j x).keep (probeAt h g.start b p)).mean z ≤ U
    rw [Mask.mean]
    exact (mul_le_of_le_one_left ((probeAt h g.start b p).mean_nonneg z)
      ((Mask.disk N j x).le z)).trans (hU z)
  have hi := interior g h hb q
  rw [←covariance_self (pick_meas T.process.meas _ _).aemeasurable,
    cov g h hb T,ite_eq_left rfl]
  refine (le_abs_self _).trans ((green_mass hi hi hu.le hq).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Mask.mass N j x hU) hl.le) hu.le).trans_eq (by ring)

end Rich
end Center
end PeresOne.Lattice
end
end PartRichSplit

section PartRichUniformTail
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {S : ℕ → Finset I} {C : ℝ} {center : ℕ → I → Domain 4}

def exception (c : Bool) (S : ℕ → Finset I) (center : ℕ → I → Domain 4) (ε : ℝ) (j : ℕ) :=
  ⋃ k ∈ S j, {v | ε < |value T (deleted g h hb p j (center j k)) c v|}

theorem tail (c : Bool) (center : ℕ → I → Domain 4)
    (hC : 0 ≤ C) (hS : ∀ j, ((S j).card : ℝ) ≤ C * 4^j) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, (Law T).real (exception g h hb T p c S center ε j) ≤
      B * (1/4:ℝ)^j := by
  obtain ⟨U,hu,hU⟩ := deleted_variance g h hb T p
  let K := C * (2 * (Nat.factorial 2:ℝ) * (2 * (U * stepSize N ^ 2) / ε ^ 2)^2)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro j
  let D := U * Shell.radius N j ^ 2
  have hd : 0 < D := by have := Shell.radius_pos N j; unfold D; positivity
  have he (x : Domain 4) :
      (Law T).real {v | ε < |value T (deleted g h hb p j x) c v|} ≤
        2 * (Nat.factorial 2:ℝ) * (2*D/ε^2)^2 := by
    let q := deleted g h hb p j x
    have hg : HasGaussianLaw (value T q c) (Law T) :=
      (atom_process T.process).hasGaussianLaw_eval (q,c)
    have hl := hg.map_eq_gaussianReal
    rw [show (∫ v, value T q c v ∂Law T) = 0 from pick_centered T.process _ _] at hl
    exact mapped_power (pick_meas T.process.meas q c) hl hε hd
      ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hU c j x)) 2
  refine (measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum (fun k _ => he (center j k))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hS j) (by positivity)).trans_eq ?_
  have hi : (4:ℝ)^j * ((1/2:ℝ)^j)^4 = (1/4:ℝ)^j := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,←mul_pow]
    norm_num
  unfold K D Shell.radius stepSize
  rw [←hi]
  ring

theorem all_late (c : Bool) (center : ℕ → I → Domain 4)
    (hC : 0 ≤ C) (hS : ∀ j, ((S j).card : ℝ) ≤ C * 4^j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v ∂Law T, ∀ᶠ j in atTop, ∀ k ∈ S j,
      |value T (deleted g h hb p j (center j k)) c v| ≤ ε := by
  obtain ⟨M,hm,hM⟩ := tail g h hb T p c center hC hS hε
  let E := exception g h hb T p c S center ε
  have hs : ∑' j, Law T (E j) ≠ ⊤ := by
    have hu := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)).mul_left M
    have hn (j : ℕ) : 0 ≤ M * (1/4:ℝ)^j := by positivity
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun j => ENNReal.ofReal (M*(1/4:ℝ)^j))
      (fun j => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn j)).mpr (hM j))) ?_)
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem (μ := Law T) (s := E) hs] with v hv
  filter_upwards [hv] with j hj
  exact fun k hk => le_of_not_gt fun h => hj (Set.mem_biUnion hk h)

end Rich
end Center
end PeresOne.Lattice
end
end PartRichUniformTail

section PartRichUniformChoice
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {S : ℕ → Finset I} {C : ℝ} {center : ℕ → I → Domain 4}

theorem uniform_choice [Countable I] (c : Bool) (center : ℕ → I → Domain 4)
    (hC : 0 ≤ C) (hS : ∀ j, ((S j).card : ℝ) ≤ C * 4^j) :
    ∀ᵐ v ∂Law T, ∀ k : ℕ → I, (∀ j, k j ∈ S j) →
      Tendsto (fun j => value T (exterior g h hb p j (center j (k j))) c v)
        atTop (𝓝 (value T p c v)) := by
  have he := ae_all_iff.mpr fun n => all_late g h hb T p c center hC hS (step_pos n)
  have ht := ae_all_iff.mpr fun j => ae_all_iff.mpr fun t =>
    subtraction g h hb T p j (center j t) c
  filter_upwards [he,ht] with v hv hq
  intro k hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (step_limit.eventually_lt_const hε).exists
  filter_upwards [hv n] with j hj
  rw [dist_comm,Real.dist_eq]
  have hw := hq j (k j)
  rw [Pi.sub_apply] at hw
  rw [hw]
  exact (hj _ (hk j)).trans_lt hn

end Rich
end Center
end PeresOne.Lattice
end
end PartRichUniformChoice

section PartRichScreen
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {S : ℕ → Finset I} {C : ℝ} {center : ℕ → I → Domain 4}

abbrev Visible {N b : ℕ} (g : Geometry 4 b N 1) (h : Kernel φ B) (j : ℕ) (x : Domain 4) :=
  {p : Keys N b B // Shell.Away N j x (probeAt h g.start b p).mean} × Bool

def screen (j : ℕ) (x : Domain 4) (v : Space N) (t : Visible g h j x) := value T t.1.val t.2 v

abbrev info (j : ℕ) (x : Domain 4) : MeasurableSpace (Space N) :=
  MeasurableSpace.comap (screen g h T j x) inferInstance

theorem screen_meas (j : ℕ) (x : Domain 4) : Measurable (screen g h T j x) :=
  measurable_pi_iff.mpr fun t => pick_meas T.process.meas t.1.val t.2

theorem value_seen (j : ℕ) (x : Domain 4)
    (hp : Shell.Away N j x (probeAt h g.start b p).mean) (c : Bool) :
    Measurable[info g h T j x] (value T p c) :=
  (measurable_pi_apply ((⟨p,hp⟩,c) : Visible g h j x)).comp
    (show Measurable[info g h T j x] (screen g h T j x) from Measurable.of_comap_le le_rfl)

theorem info_mono {l : ℕ} (hl : l < j)
    (hd : dist y.val x.val ≤ Shell.radius N l / 100 + Shell.radius N j / 100) :
    info g h T l y ≤ info g h T j x := by
  let _ : MeasurableSpace (Space N) := info g h T j x
  have hm : Measurable[info g h T j x] (screen g h T l y) :=
    measurable_pi_iff.mpr fun t =>
      value_seen g h T t.1.val _ _ (Shell.away_mono hl hd t.1.property) t.2
  exact hm.comap_le

theorem exterior_seen (j : ℕ) (x : Domain 4) (c : Bool) :
    Measurable[info g h T j x] (value T (exterior g h hb p j x) c) :=
  value_seen g h T _ _ _ (exposed g h hb p j x) c

abbrev Row (N : ℕ) := Points N ⊕ ℕ

def fetch (i : Row N) : Keys N b B :=
  Sum.elim (fun t => Sum.inl (positions t)) (fun n => Sum.inr (T.names n)) i

def fingerprint (v : Space N) : Sample (Row N) := Sum.elim (panel v.1) v.2

theorem fingerprint_meas : Measurable (fingerprint (N := N)) := by
  apply measurable_pi_iff.mpr
  rintro (q | n)
  · exact (measurable_pi_apply q).comp (panel_meas.comp measurable_fst)
  · exact (measurable_pi_apply n).comp measurable_snd

theorem fingerprint_inj : Function.Injective (fingerprint (N := N)) := by
  intro v w h
  exact Prod.ext (panel_inj (funext fun q => congrFun h (.inl q)))
    (funext fun n => congrFun h (.inr n))

theorem fetch_read : ∀ᵐ v ∂Law T, ∀ i : Row N,
    (value T (fetch g h T i) true v,value T (fetch g h T i) false v) = fingerprint v i := by
  filter_upwards [T.same] with v hv
  rintro (q | n)
  · rfl
  · exact hv n

end Rich
end Center
end PeresOne.Lattice
end
end PartRichScreen

section PartRichRecovery
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {S : ℕ → Finset I} {C : ℝ} {center : ℕ → I → Domain 4}

variable {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ}
    {v : Ξ → Space N} {k : Ξ → ℕ → I}

set_option synthInstance.maxSize 1024 in
theorem fingerprint_lim [Countable I] (center : ℕ → I → Domain 4)
    (hC : 0 ≤ C) (hS : ∀ j, ((S j).card : ℝ) ≤ C * 4^j)
    (hv : Measurable v) (hd : ν.map v ≤ Law T) (hk : ∀ᵐ w ∂ν, ∀ j, k w j ∈ S j) :
    ∀ᵐ w ∂ν, ∀ i : Row N, ∀ c : Bool, Tendsto (fun j =>
      value T (exterior g h hb (fetch g h T i) j (center j (k w j))) c (v w)) atTop
      (𝓝 (Window.select c (fingerprint (v w) i))) := by
  have ht := ae_all_iff.mpr fun i => ae_all_iff.mpr fun c =>
    uniform_choice g h hb T (fetch g h T i) c center hC hS
  have hr := ae_of_ae_map hv.aemeasurable (ae_mono hd (ht.and (fetch_read g h T)))
  filter_upwards [hr,hk] with w hw hw'
  intro i c
  rw [←hw.2 i]
  cases c <;> exact hw.1 i _ _ hw'

set_option synthInstance.maxSize 1024 in
theorem recover [Countable I] (center : ℕ → I → Domain 4)
    (hC : 0 ≤ C) (hS : ∀ j, ((S j).card : ℝ) ≤ C * 4^j)
    (hv : Measurable v) (hd : ν.map v ≤ Law T) (hk : ∀ᵐ w ∂ν, ∀ j, k w j ∈ S j)
    (G : MeasurableSpace Ξ)
    (hs : ∀ j p c, Measurable[G] (fun w =>
      value T (exterior g h hb p j (center j (k w j))) c (v w))) :
    AEStronglyMeasurable[G] v ν := by
  have he := (fingerprint_meas (N := N)).measurableEmbedding fingerprint_inj
  obtain ⟨R,hR,hr⟩ := he.exists_measurable_extend (g := id) measurable_id (fun _ => ⟨0⟩)
  let D (i : Row N) (c : Bool) (w : Ξ) := limsup (fun j =>
    value T (exterior g h hb (fetch g h T i) j (center j (k w j))) c (v w)) atTop
  have hm (i : Row N) (c : Bool) : Measurable[G] (D i c) :=
    Measurable.limsup fun j => hs j _ c
  let Y (w : Ξ) (i : Row N) := (D i true w,D i false w)
  have hy : Measurable[G] Y := measurable_pi_iff.mpr fun i => (hm i true).prodMk (hm i false)
  refine ⟨R ∘ Y,(hR.comp hy).stronglyMeasurable,?_⟩
  filter_upwards [fingerprint_lim g h hb T (mΞ := mΞ) (ν := ν) center hC hS hv hd hk] with w hw
  have hq : Y w = fingerprint (v w) :=
    funext fun i => Prod.ext (hw i true).limsup_eq (hw i false).limsup_eq
  rw [Function.comp_apply,hq]
  exact (congrFun hr (v w)).symm

end Rich
end Center
end PeresOne.Lattice
end
end PartRichRecovery
end ArchiveExteriorRecovery

section ArchiveExpandedOrthogonality
section PartExteriorRows
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev copied (N : ℕ) := @Prod.fst (World N) (Sample ℕ)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev originalRead (N : ℕ) := allRead ∘ copied N

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev raw (T : Universe b h g.start P) (i : Keys N b B × Bool) :=
  value T i.1 i.2

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev Signals (j : ℕ) (x : Domain 4) :=
  Shell.Visible h g.start j x ⊕ Rich.Visible g h j x

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def history (u : ℝ) (j : ℕ) (x : Domain 4) (q : Signals g h j x) : Space N → ℝ :=
  Sum.elim (Shell.history (originalRead N) u) (fun v => value T v.1.val v.2) q

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem old (hj : Full b h g.start P) :
    Realizes (Law T) b (testsAt h g.start) (originalRead N) :=
  (all_law hj).pull T.preserve.measurable T.preserve.map_eq

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem lift_combo {f : Space N → ℝ} (hf : Combo (atoms (originalRead N)) f) :
    Combo (raw g h T) f := by
  classical
  let e (v : Total N × Bool) : Keys N b B × Bool := (.inl v.1,v.2)
  obtain ⟨s,L,he⟩ := hf
  let Y : (s.image e → ℝ) →L[ℝ] (s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
      ⟨e i.val,Finset.mem_image_of_mem e i.property⟩
  exact ⟨s.image e,L.comp Y,he⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem base (hj : Full b h g.start P) (e : I → Total N) (u : ℝ) (j : ℕ) (x : Domain 4) :
    BaseLaw (Law T) (raw g h T) (history g h T u j x) (reader (originalRead N) e) where
  joint := atom_process T.process
  meas p := pick_meas T.process.meas _ _
  zero p := pick_centered T.process _ _
  ext t := by
    cases t with
    | inl t => exact lift_combo g h T ((basic g h (old g h T hj) e j u x).ext t)
    | inr t => exact Combo.atom (raw g h T) (t.1.val,t.2)
  field q := lift_combo g h T (combo_pick _ _ _)

end Rich
end Center
end PeresOne.Lattice
end
end PartExteriorRows

section PartExteriorEffects
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

variable (hj : Full b h g.start P)
include hb

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem gap_cov (c d : Bool) (x : Domain 4) (i l : Tag) (q : Keys N b B) :
    cov[point (originalRead N) c x i,value T q d;Law T] -
    cov[point (originalRead N) c x l,value T q d;Law T] =
      if c = d then Push.effect (Shell.gap N x i l) (probeAt h g.start b q) else 0 := by
  let f (t : Tag) : Keys N b B := Sum.inl (Sum.inr (t,x))
  change cov[value T (f i) c,value T q d;Law T] - cov[value T (f l) c,value T q d;Law T] = _
  rw [cov g h hb,cov g h hb]
  split
  · exact (solved g h i l x).interior_response
      (interior g h hb (f i)) (interior g h hb (f l)) (interior g h hb q)
  · exact sub_self _

include hj in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem offset_cov (u : ℝ) (c d : Bool) (x : Domain 4) (j : ℕ) (q : Keys N b B) :
    cov[anchor (originalRead N) u c x j,value T q d;Law T] =
      ∑ r, weights u r * (if c = d then Push.effect (Shell.gap N x (inside j) (j,r))
        (probeAt h g.start b q) else 0) := by
  have ht := old g h T hj
  have hp := pick_lp T.process q d
  unfold anchor
  rw [covariance_sub_left (point_lp g h ht _ _ _) (obs_lp g h ht _ _ _ _) hp,
    covariance_comm (observe _ _ _ _ _),obs_right g h ht hp]
  simp only [←gap_cov g h hb T c d x (inside j) _ q,mul_sub,sum_sub_distrib,
    ←sum_mul,weight_sum,one_mul,covariance_comm (value T q d)]

include hj in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem response_cov (u : ℝ) (c d : Bool) (x y : Domain 4) (j : ℕ) (i : Tag)
    (q : Keys N b B) :
    cov[residual (originalRead N) u c x y j i,value T q d;Law T] =
      if c = d then Push.effect (response N u x y j i) (probeAt h g.start b q) else 0 := by
  have ht := old g h T hj
  have hm : MemLp (moving (originalRead N) c y j i) 2 (Law T) :=
    (point_lp g h ht _ _ _).sub (point_lp g h ht _ _ _)
  have ha : MemLp (anchor (originalRead N) u c x j) 2 (Law T) :=
    (point_lp g h ht _ _ _).sub (obs_lp g h ht _ _ _ _)
  unfold Shell.residual
  rw [covariance_add_left hm ha (pick_lp T.process _ _),offset_cov g h hb T hj,moving,
    covariance_sub_left (point_lp g h ht _ _ _) (point_lp g h ht _ _ _) (pick_lp T.process _ _),
    gap_cov g h hb T,effect_response (interior g h hb q)]
  by_cases hc : c = d <;> simp [hc]

end Rich
end Center
end PeresOne.Lattice
end
end PartExteriorEffects

section PartExteriorDirections
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

variable (hj : Full b h g.start P)
include hb

include hj

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem response_direction (hu : deviation N u = 0) (hx : 0 < j) (hd : Close N j x y)
    (hi : j+2 ≤ i.1) (e : I → Total N) :
    Direction (Law T) (raw g h T) (history g h T u j x) (reader (originalRead N) e)
      (fun c => Shell.residual (originalRead N) u c x y j i)
      (fun q => Push.effect (response N u x y j i) (testsAt h g.start (e q))) where
  row c := lift_combo g h T (combo_res _ _ _ _ _ _ _)
  outside c v := by
    cases v with
    | inl v => exact (direction g h (old g h T hj) hu hx hd hi e).outside c v
    | inr v =>
      let q := v.1.val
      change cov[Shell.residual _ _ _ _ _ _ _,value T q v.2;Law T] = 0
      rw [response_cov g h hb T hj]
      split
      · have he (z : ℂ) : response N u x y j i z * (probeAt h g.start b q).mean z = 0 := by
          by_cases hq : (probeAt h g.start b q).mean z = 0
          · exact mul_eq_zero_of_right _ hq
          exact mul_eq_zero_of_left (response_away hd hi u (v.1.property z hq)) _
        simp only [Push.effect,he,integral_zero]
      · rfl
  value c d q := (direction g h (old g h T hj) hu hx hd hi e).value c d q

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem detail_direction (hu : deviation N u = 0) (hx : 0 < j) (hd : Close N j x y)
    (hi : j+2 ≤ i.1) (hl : j+2 ≤ l.1) (e : I → Total N) :
    Direction (Law T) (raw g h T) (history g h T u j x) (reader (originalRead N) e)
      (detail (originalRead N) y i l)
      (fun q => Push.effect (Shell.gap N y i l) (testsAt h g.start (e q))) where
  row c := lift_combo g h T ((combo_pick _ _ _).sub (combo_pick _ _ _))
  outside c v := by
    have hr := old g h T hj
    have hv := ((base g h T hj e u j x).ext v).lp (atom_process T.process)
    rw [detail_eq (originalRead N) u x y j,covariance_sub_left
      (residual_lp g h hr _ _ _ _ _ _) (residual_lp g h hr _ _ _ _ _ _) hv,
      (response_direction g h hb T hj hu hx hd hi e).outside,
      (response_direction g h hb T hj hu hx hd hl e).outside,sub_zero]
  value c d q := (Shell.detail_direction g h (old g h T hj) hu hx hd hi hl e).value c d q

end Rich
end Center
end PeresOne.Lattice
end
end PartExteriorDirections
end ArchiveExpandedOrthogonality

section ArchiveSmoothForcing
section PartRichForcing
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

open Push
variable {f v : ℂ → ℝ} {D E : ℝ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def key (hb : 40 ≤ b) (hf : Bump f) (hs : ScaleOK b B f D) (s : Bool) : Keys N b B :=
  .inr ⟨probe hf hs s,probe_inside hb hf hs s⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def forceAt (hb : 40 ≤ b) (T : Universe b h g.start P)
    (hf : Bump f) (hs : ScaleOK b B f D) (c : Bool) :=
  D • (value T (key hb hf hs true) c - value T (key hb hf hs false) c)

open scoped Classical in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def force (hb : 40 ≤ b) (T : Universe b h g.start P) (f : ℂ → ℝ) (c : Bool) : Space N → ℝ :=
  if hf : Bump f then forceAt g h hb T hf (scaling hf b h.positive).choose_spec c else 0

include hb

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem key_formula (hf : Bump f) (hs : ScaleOK b B f D) :
    D * (greenMatrix b (probeAt h g.start b) (key hb hf hs true) p -
      greenMatrix b (probeAt h g.start b) (key hb hf hs false) p) =
      effect f (probeAt h g.start b p) := by
  have hh := (probe_solves hb hf hs).interior_response
    (probe_inside hb hf hs true) (probe_inside hb hf hs false) (interior g h hb p)
  have he : D * (∫ z, (f z / D) * (probeAt h g.start b p).mean z) =
      effect f (probeAt h g.start b p) := by
    rw [←integral_const_mul,effect]
    apply integral_congr_ae
    filter_upwards with z
    rw [←mul_assoc,mul_div_cancel₀ _ hs.pos.ne']
  exact (congrArg (fun t => D * t) hh).trans he

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_combo (f : ℂ → ℝ) (c : Bool) : Combo (raw g h T) (force g h hb T f c) := by
  unfold force
  split
  · rename_i hf
    let hs := (scaling hf b h.positive).choose_spec
    exact ((Combo.atom (raw g h T) (key hb hf hs true,c)).sub
      (Combo.atom (raw g h T) (key hb hf hs false,c))).smul _
  · exact Combo.zero _

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_lp (f : ℂ → ℝ) (c : Bool) : MemLp (force g h hb T f c) 2 (Law T) :=
  (force_combo g h hb T f c).lp (atom_process T.process)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_cov (hf : Bump f) (c d : Bool) :
    cov[force g h hb T f c,value T p d;Law T] =
      if c = d then effect f (probeAt h g.start b p) else 0 := by
  let hs := (scaling hf b h.positive).choose_spec
  have hl (s : Bool) := pick_lp T.process (key hb hf hs s) c
  rw [force,dite_eq_left hf,forceAt,covariance_smul_left,
    covariance_sub_left (hl true) (hl false) (pick_lp T.process p d),cov g h hb,cov g h hb]
  split
  · exact key_formula g h hb p hf hs
  · simp

end Rich
end Center
end PeresOne.Lattice
end
end PartRichForcing

section PartRichEnergy
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

open Push
variable {f v : ℂ → ℝ} {D E : ℝ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def bilinear (f v : ℂ → ℝ) := ∫ z, f z * (-lap v z)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem bilinear_int (hf : Continuous f) (hv : Bump v) :
    Integrable (fun z => f z * (-lap v z)) :=
  (hf.mul (lap_cont hv.smooth).neg).integrable_of_hasCompactSupport
    ((lap_compact hv.compact).neg.mul_left)

include hb

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem effect_diff (hf : Continuous f) (hv : Bump v) (hs : ScaleOK b B v D) :
    D * (effect f (probeAt h g.start b (key hb hv hs true)) -
      effect f (probeAt h g.start b (key hb hv hs false))) = bilinear f v := by
  have hi (t : Bool) := integrable_effect (interior g h hb (key hb hv hs t)) hf
  unfold effect bilinear
  rw [←integral_sub (hi true) (hi false),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change D * (f z * (probe hv hs true).mean z - f z * (probe hv hs false).mean z) = _
  rw [←mul_sub,probe_mean,probe_mean,←sub_div,part_diff,mul_left_comm,
    mul_div_cancel₀ _ hs.pos.ne']

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem cov_force {Y : Space N → ℝ} (hY : MemLp Y 2 (Law T)) (hf : Continuous f)
    (hy : ∀ q : Keys N b B, cov[Y,value T q d;Law T] =
      if c = d then effect f (probeAt h g.start b q) else 0)
    (hv : Bump v) :
    cov[Y,force g h hb T v d;Law T] = if c = d then bilinear f v else 0 := by
  let hs := (scaling hv b h.positive).choose_spec
  have hl (s : Bool) := pick_lp T.process (key hb hv hs s) d
  rw [force,dite_eq_left hv,forceAt,covariance_smul_right,
    covariance_sub_right hY (hl true) (hl false),hy,hy]
  split
  · exact effect_diff g h hb hf hv hs
  · simp

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_pair (hf : Bump f) (hv : Bump v) (c d : Bool) :
    cov[force g h hb T f c,force g h hb T v d;Law T] =
      if c = d then bilinear f v else 0 :=
  cov_force g h hb T (force_lp g h hb T _ _) hf.smooth.continuous
    (fun q => force_cov g h hb T q hf c d) hv

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_var (hf : Bump f) (c : Bool) :
    Var[force g h hb T f c;Law T] = bilinear f f := by
  rw [←covariance_self (force_lp g h hb T f c).aemeasurable,force_pair g h hb T hf hf,ite_eq_left rfl]

end Rich
end Center
end PeresOne.Lattice
end
end PartRichEnergy

section PartRichInner
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Rich
open Sine

open TopologicalSpace

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p : Keys N b B)

variable {i l t : Tag}
open Mirror Shell

open Push
variable {f v : ℂ → ℝ} {D E : ℝ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def Inner (N j : ℕ) (x : Domain 4) (f : ℂ → ℝ) :=
  ∀ z, f z ≠ 0 → dist z x.val ≤ Shell.radius N j / 2

include hb

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_zero (hf : Bump f) (hi : Inner N j x f)
    (hp : ∀ z, (probeAt h g.start b p).mean z ≠ 0 →
      53/100 * Shell.radius N j ≤ dist z x.val) (c d : Bool) :
    cov[force g h hb T f c,value T p d;Law T] = 0 := by
  rw [force_cov g h hb T p hf]
  split
  · have he (z : ℂ) : f z * (probeAt h g.start b p).mean z = 0 := by
      by_cases hz : f z = 0
      · exact mul_eq_zero_of_left hz _
      apply mul_eq_zero_of_right
      by_contra ht
      linarith only [hi z hz,hp z ht,radius_pos N j]
    simp only [effect,he,integral_zero]
  · rfl

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_away (hf : Bump f) (hi : Inner N j x f)
    (hp : Away N j x (probeAt h g.start b p).mean) (c d : Bool) :
    cov[force g h hb T f c,value T p d;Law T] = 0 :=
  force_zero g h hb T p hf hi (fun z hz => by linarith only [hp z hz,radius_pos N j]) c d

variable (hj : Full b h g.start P)
include hj

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_obs (hf : Bump f) (hi : Inner N j x f) (u : ℝ) (c d : Bool) :
    cov[force g h hb T f c,observe (originalRead N) u d x j;Law T] = 0 := by
  rw [obs_right g h (old g h T hj) (force_lp g h hb T f c)]
  apply Finset.sum_eq_zero
  intro t _
  apply mul_eq_zero_of_right
  let q : Keys N b B := .inl (.inr ((j,t),x))
  change cov[force _ _ _ _ _ _,value T q d;Law T] = 0
  refine force_zero g h hb T q hf hi ?_ c d
  intro z hz
  change (single h N (j,t) x.val).mean z ≠ 0 at hz
  rw [single_mean] at hz
  exact (support_ring hz).1

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem force_direction (hf : Bump f) (hi : Inner N j x f) (u : ℝ) (e : I → Total N) :
    Direction (Law T) (raw g h T) (history g h T u j x) (reader (originalRead N) e)
      (force g h hb T f) (fun q => effect f (testsAt h g.start (e q))) where
  row c := force_combo g h hb T f c
  outside c v := by
    rcases v with ((d|v)|v)
    · exact force_obs g h hb T hj hf hi u c d
    · exact force_away g h hb T (.inl v.1.val) hf hi v.1.property c v.2
    · exact force_away g h hb T v.1.val hf hi v.1.property c v.2
  value c d q := force_cov g h hb T (.inl (e q)) hf c d

end Rich
end Center
end PeresOne.Lattice
end
end PartRichInner
end ArchiveSmoothForcing

section ArchiveDensityMatching
section PartRowProbability
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

set_option maxHeartbeats 560000 in
def law (V : Profile B) : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (V.mean z)

set_option maxHeartbeats 560000 in
theorem integral_eq (V : Profile B) (w : ℂ → ℝ) :
    (∫ z, w z ∂law V) = effect w V := by
  rw [law,integral_withDensity_eq_integral_toReal_smul V.mean_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),effect]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (V.mean_nonneg z),smul_eq_mul,mul_comm]

set_option maxHeartbeats 560000 in
theorem supported (V : Profile B) : ∀ᵐ z ∂law V, V.mean z ≠ 0 := by
  apply (ae_withDensity_iff V.mean_cont.measurable.ennreal_ofReal).2
  exact Eventually.of_forall fun z hz he => hz (by simp [he])

set_option maxHeartbeats 560000 in
theorem int_of_one {f : ℂ → ℝ} (hf : (∫ z, f z) = 1) : Integrable f := by
  by_contra ht
  exact zero_ne_one ((integral_undef ht).symm.trans hf)

set_option maxHeartbeats 560000 in
theorem probability (V : Profile B) (hV : (∫ z, V.mean z) = 1) :
    IsProbabilityMeasure (law V) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (int_of_one hV)
      (Eventually.of_forall V.mean_nonneg),hV,ENNReal.ofReal_one]

set_option maxHeartbeats 560000 in
theorem unit (h : Kernel φ B) (hn : 0 < n) (x : ℂ) :
    (∫ z, (Window.profile h hn 0 x).mean z) = 1 := by
  have ht (i : ℕ) := h.scaled_mass x (rad_pos n 0 i)
  simp only [Window.profile,Profile.mean]
  rw [integral_div,integral_finsetSum _ (fun i _ => int_of_one (ht i))]
  simp [ht,hn.ne']

set_option maxHeartbeats 560000 in
theorem support (h : Kernel φ B) (hn : 0 < n) (x : ℂ) :
    ∀ᵐ z ∂law (Window.profile h hn 0 x), z ∈ Metric.closedBall x (stepSize n) := by
  filter_upwards [supported (Window.profile h hn 0 x)] with z hz
  rw [Metric.mem_closedBall,dist_comm]
  by_contra! hgt
  apply hz
  have he (i : ℕ) : scaled φ x (rad n 0 i) z = 0 := by
    by_contra ht
    apply hgt.not_ge
    refine (h.scaled_support x (rad_pos n 0 i) z ht).trans ?_
    simpa [rad,stepSize] using (step_anti (Nat.le_add_right n i))
  simp [Profile.mean,Window.profile,he]

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowProbability

section PartRowSmoothing
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

set_option maxHeartbeats 560000 in
theorem lip (h : Kernel φ B) (hl : Regular φ M) (hn : 0 < n) (x y z : ℂ) :
    |(Window.profile h hn 0 x).mean y - (Window.profile h hn 0 x).mean z| ≤
      M * 2^(9*n) * dist y z := by
  have he (v : ℂ) : (Window.profile h hn 0 (x-v)).mean 0 =
      (Window.profile h hn 0 x).mean v := by
    simp [Window.profile,Profile.mean,scaled]
  have h0 : (0 : ℤ) ∈ shifts n := by rw [shifts,mem_Icc]; omega
  have hh := profile_diff h hl hn h0 (x-y) (x-z) 0
  rwa [he,he,dist_sub_left] at hh

set_option maxHeartbeats 560000 in
def mollifier (r : ℝ) (z y : ℂ) := scaled density y r z

set_option maxHeartbeats 560000 in
theorem mollifier_cont (r : ℝ) : Continuous (Function.uncurry (mollifier r)) := by
  unfold Function.uncurry mollifier scaled
  exact (density_smooth.continuous.comp (by fun_prop)).div_const _

set_option maxHeartbeats 560000 in
theorem reflect (r : ℝ) (z y : ℂ) : mollifier r z y = scaled density z r y := by
  unfold mollifier scaled
  rw [density_radial (x := r⁻¹ • (y-z)) (y := r⁻¹ • (z-y))
    (by rw [norm_smul,norm_smul,norm_sub_rev])]

set_option maxHeartbeats 560000 in
theorem mollify (h : Kernel density B) (hl : Regular density M) (hn : 0 < n)
    (hr : 0 < r) (x z : ℂ) :
    |(∫ y, mollifier r z y ∂law (Window.profile h hn 0 x)) -
      (Window.profile h hn 0 x).mean z| ≤ M * 2^(9*n) * r := by
  let V := Window.profile h hn 0 x
  let ρ := scaled density z r
  let C := M * 2^(9*n) * r
  have hc : Continuous ρ := (h.cont.comp (by fun_prop)).div_const _
  have hp : Integrable ρ := int_of_one (h.scaled_mass z hr)
  have hs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r) fun y hy => by
      rw [Metric.mem_closedBall,dist_comm]
      exact h.scaled_support z hr y hy
  have he : Integrable (fun y => ρ y * V.mean y) :=
    (hc.mul V.mean_cont).integrable_of_hasCompactSupport hs.mul_right
  have hz : (∫ y, ρ y * V.mean z) = V.mean z := by
    rw [integral_mul_const,show (∫ y, ρ y) = 1 from h.scaled_mass z hr,one_mul]
  have hd (y : ℂ) : |ρ y * V.mean y - ρ y * V.mean z| ≤ ρ y * C := by
    have hh : 0 ≤ ρ y := div_nonneg (h.nn _) (sq_nonneg _)
    rw [←mul_sub,abs_mul,abs_of_nonneg hh]
    by_cases h0 : ρ y = 0
    · simp [h0]
    apply mul_le_mul_of_nonneg_left _ hh
    refine (lip h hl hn x y z).trans ?_
    have hM := hl.1
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left (h.scaled_support z hr y h0) (by positivity)
  have hE : (∫ y, mollifier r z y ∂law V) = ∫ y, ρ y * V.mean y := by
    rw [integral_eq,effect]; simp only [reflect,ρ]
  change |(∫ y, mollifier r z y ∂law V) - V.mean z| ≤ C
  rw [hE,←hz,←integral_sub he (hp.mul_const _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (he.sub
    (hp.mul_const _)).abs (hp.mul_const C) hd).trans_eq ?_)
  rw [integral_mul_const,show (∫ y, ρ y) = 1 from h.scaled_mass z hr,one_mul]

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowSmoothing

section PartRowMatching
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable (h : Kernel density B) (hn : 0 < n) (X₀ : I → ℂ) {W : ℂ → ℂ → ℝ}

set_option maxHeartbeats 560000 in
abbrev cell (n : ℕ) (X₀ : I → ℂ) (i : I) := Metric.closedBall (X₀ i) (stepSize n)
set_option maxHeartbeats 560000 in
abbrev profileAt (i : I) := Window.profile h hn 0 (X₀ i)
set_option maxHeartbeats 560000 in
abbrev probAt (i : I) := law (profileAt h hn X₀ i)

set_option maxHeartbeats 560000 in
def direct (h : Kernel density B) (hn : 0 < n) (X₀ : I → ℂ)
    (W : ℂ → ℂ → ℝ) (z : ℂ) (i : I) :=
  effect (W z) (profileAt h hn X₀ i)

set_option maxHeartbeats 560000 in
def transpose (W : ℂ → ℂ → ℝ) (z y : ℂ) := W y z

set_option maxHeartbeats 560000 in
def rate (M : ℝ) (n : ℕ) := (M+1) * stepSize (12*n)
set_option maxHeartbeats 560000 in
def scale (n : ℕ) := stepSize (21*n)

set_option maxHeartbeats 560000 in
theorem identity (M : ℝ) (n : ℕ) :
    stepSize (12*n) + M * 2^(9*n) * scale n = rate M n := by
  rw [scale,show 21*n = 12*n + 9*n by omega,show stepSize (12*n+9*n) = stepSize (12*n) * stepSize (9*n) by simp [stepSize,pow_add],rate]
  have hs := step_scale (9*n)
  linear_combination M * stepSize (12*n) * hs

set_option maxHeartbeats 560000 in
structure Matched (h : Kernel density B) (hn : 0 < n) (X₀ : I → ℂ)
    (W : ℂ → ℂ → ℝ) (M : ℝ) (S : Set ℂ) where
  rows : Rows (cell n X₀)
  exact_transpose : ∀ i j, matrix rows (direct h hn X₀ (transpose W)) i j =
      matrix rows (direct h hn X₀ W) j i
  smooth : ∀ i, ∀ z ∈ S, |(rows i).avg (mollifier (scale n) z) -
      (profileAt h hn X₀ i).mean z| ≤ rate M n

set_option maxHeartbeats 560000 in
theorem matching [Fintype I] (hl : Regular density M) (hw : Continuous (Function.uncurry W))
    {S : Set ℂ} (hs : IsCompact S) : Nonempty (Matched h hn X₀ W M S) := by
  let _ (i : I) : IsProbabilityMeasure (probAt h hn X₀ i) :=
    probability _ (unit h hn _)
  have he (i : I) : IsCompact (cell n X₀ i) := isCompact_closedBall _ _
  obtain ⟨D,h₁,h₂⟩ := uniform_rule (cell n X₀) (probAt h hn X₀) he
    (fun i => support h hn (X₀ i)) hw hs (mollifier_cont (scale n)) (step_pos (12*n))
  refine ⟨⟨D,?_,?_⟩⟩
  · intro i j
    have h₃ : Quadrature.right (probAt h hn X₀) W = direct h hn X₀ (transpose W) := by
      funext y l
      exact integral_eq _ _
    have h₄ : Quadrature.left (probAt h hn X₀) W = direct h hn X₀ W := by
      funext y l
      exact integral_eq _ _
    rw [←h₃,←h₄,h₁]
  · intro i z hz
    refine (abs_sub_le _ (∫ y, mollifier (scale n) z y ∂probAt h hn X₀ i) _).trans ?_
    exact (add_le_add (h₂ i z hz)
      (mollify h hl hn (step_pos (21*n)) (X₀ i) z)).trans_eq (identity M n)

set_option maxHeartbeats 560000 in
theorem Matched.paired {S : Set ℂ} (D : Matched h hn X₀ W M S)
    {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ} {H : Bool × I → Ω → ℝ}
    {Y₁ Y₂ : ℂ → Bool → Ω → ℝ} (hb : BaseLaw μ Z U H)
    (h₁ : ∀ i, ∀ y ∈ cell n X₀ i, Direction μ Z U H (Y₁ y) (direct h hn X₀ W y))
    (h₂ : ∀ i, ∀ y ∈ cell n X₀ i, Direction μ Z U H (Y₂ y)
      (direct h hn X₀ (transpose W) y)) :
    Pairings μ Z U H (operator D.rows Y₁) (adjust D.rows Y₁ Y₂)
      (matrix D.rows (direct h hn X₀ W)) :=
  pairs hb D.rows h₁ h₂ D.exact_transpose

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowMatching
end ArchiveDensityMatching

section ArchiveSmoothArrays
section PartRowLocal
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

set_option maxHeartbeats 560000 in
structure Weight (N j : ℕ) (x : Domain 4) (w : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  near : ∀ y, w y ≠ 0 → dist y x.val ≤ Shell.radius N j / 100

set_option maxHeartbeats 560000 in
theorem small_radius (N j : ℕ) : Shell.radius N j ≤ 1 := by
  rw [Shell.radius,stepSize,stepSize,←pow_add]
  exact pow_le_one₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 560000 in
theorem to_bump {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hi : Rich.Inner N j x f) :
    Bump f := by
  refine ⟨hf,fun z hz => ?_⟩
  by_contra ht
  have hx := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add x.property.1 x.property.2)
  norm_num at hx
  have hc := hi z ht
  rw [dist_eq_norm] at hc
  linarith only [hx,hz,hc,norm_sub_norm_le z x.val,small_radius N j]

set_option maxHeartbeats 560000 in
theorem Weight.inner (hw : Weight N j x w) : Rich.Inner N j x w := by
  intro z hz
  linarith only [hw.near z hz,Shell.radius_pos N j]

set_option maxHeartbeats 560000 in
theorem Weight.bump (hw : Weight N j x w) : Bump w := to_bump hw.smooth hw.inner

set_option maxHeartbeats 560000 in
theorem local_gap (hy : dist Y x.val ≤ Shell.radius N j / 100)
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ Shell.radius N j / 4)
    (hs' : s ≤ Shell.radius N j / 4) :
    Rich.Inner N j x (gapPot r s Y) := by
  intro z hz
  by_contra! hgt
  have ht := dist_triangle z Y x.val
  rw [dist_eq_norm z Y] at ht
  apply hz
  exact gap_zero hr hs (by linarith only [hgt,ht,hy,hr',Shell.radius_pos N j])
    (by linarith only [hgt,ht,hy,hs',Shell.radius_pos N j])

set_option maxHeartbeats 560000 in
theorem gap_smooth (r s : ℝ) (y : ℂ) : ContDiff ℝ 2 (gapPot r s y) :=
  (pot_c _ _).sub (pot_c _ _)

set_option maxHeartbeats 560000 in
theorem gap_symm (r s : ℝ) (y z : ℂ) : gapPot r s y z = gapPot r s z y := by
  simp only [gapPot,pot,Radial.profile,norm_sub_rev z y]

set_option maxHeartbeats 560000 in
theorem gap_joint (r s : ℝ) : Continuous (Function.uncurry (gapPot r s)) :=
  ((profile_smooth r).continuous.comp
    (continuous_snd.sub continuous_fst)).sub
      ((profile_smooth s).continuous.comp (continuous_snd.sub continuous_fst))

set_option maxHeartbeats 560000 in
def kernel (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (w : ℂ → ℝ)
    (a r s : ℝ) (y z : ℂ) := w y * (gapPot r s y z + a * Shell.core N u x j z)

set_option maxHeartbeats 560000 in
theorem kernel_cont (hw : Weight N j x w) (u a r s : ℝ) :
    Continuous (Function.uncurry (kernel N u x j w a r s)) :=
  (hw.smooth.continuous.comp continuous_fst).mul
    ((gap_joint r s).add (continuous_const.mul
      ((core_cont N u x j).comp continuous_snd)))

set_option maxHeartbeats 560000 in
theorem backward (u a r s : ℝ) (w : ℂ → ℝ) (y z : ℂ) :
    transpose (kernel N u x j w a r s) y z =
    w z * (gapPot r s y z + a * Shell.core N u x j y) := by
  rw [transpose,kernel,gap_symm r s z y]

set_option maxHeartbeats 560000 in
theorem back_inner (hw : Weight N j x w) (u a r s : ℝ) (y : ℂ) :
    Rich.Inner N j x (transpose (kernel N u x j w a r s) y) := by
  intro z hz
  exact hw.inner z (fun he => hz (by rw [backward,he,zero_mul]))

set_option maxHeartbeats 560000 in
theorem back_bump (hw : Weight N j x w) (u a r s : ℝ) (y : ℂ) :
    Bump (transpose (kernel N u x j w a r s) y) := by
  apply to_bump _ (back_inner hw _ _ _ _ _)
  simp_rw [show transpose (kernel N u x j w a r s) y = _ from funext (backward u a r s w y)]
  exact hw.smooth.mul ((gap_smooth r s y).add contDiff_const)

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowLocal

section PartRowAction
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

section Combine
variable {K : Type} {V : K → Ω → ℝ} {U : J → Ω → ℝ} {H : Bool × I → Ω → ℝ}
    {Y₁ Y₂ : Bool → Ω → ℝ} {v₁ v₂ : I → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem scaled_add (hb : BaseLaw μ V U H)
    (h₁ : Direction μ V U H Y₁ v₁) (h₂ : Direction μ V U H Y₂ v₂) (w a : ℝ) :
    Direction μ V U H (fun c => w • (Y₁ c + a • Y₂ c))
      (fun q => w * (v₁ q + a * v₂ q)) where
  row c := ((h₁.row c).add ((h₂.row c).smul _)).smul _
  outside c v := by
    rw [covariance_smul_left,covariance_add_left ((h₁.row c).lp hb.joint)
      (((h₂.row c).lp hb.joint).const_smul _) ((hb.ext v).lp hb.joint),
      covariance_smul_left,h₁.outside,h₂.outside]
    ring
  value c d q := by
    rw [covariance_smul_left,covariance_add_left ((h₁.row c).lp hb.joint)
      (((h₂.row c).lp hb.joint).const_smul _) ((hb.field _).lp hb.joint),
      covariance_smul_left,h₁.value,h₂.value]
    split <;> simp

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem zero_direction :
    Direction μ V U H (fun _ => 0) (fun _ => 0) where
  row _ := Combo.zero _
  outside _ _ := by simp
  value _ _ _ := by simp

end Combine

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem effect_formula {V : Profile B} (hi : Interior b 120 V)
    (u a r s : ℝ) (w : ℂ → ℝ) (y : ℂ) :
    effect (kernel N u x j w a r s y) V =
    w y * (effect (gapPot r s y) V + a * effect (Shell.core N u x j) V) := by
  simp only [effect,kernel,mul_assoc,add_mul]
  rw [integral_const_mul,integral_add (integrable_effect hi (gap_smooth _ _ _).continuous)
    ((integrable_effect hi (core_cont _ _ _ _)).const_mul a),integral_const_mul]

include hj hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem anchor_direction (hu : deviation N u = 0) (hx : 0 < j) (x : Domain 4) :
    Direction (Rich.Law T) (Rich.raw g h T) (Rich.history g h T u j x)
      (reader (Rich.originalRead N) e) (fun c => anchor (Rich.originalRead N) u c x j)
      (fun q => effect (Shell.core N u x j) (testsAt h g.start (e q))) := by
  have he := Rich.response_direction g h hb T hj hu hx (close_self N j x)
    (i := inside j) le_rfl e
  have heq : response N u x x j (inside j) = Shell.core N u x j := by
    ext z
    simp [response,Shell.gap,gapPot]
  rw [heq] at he
  simpa only [Shell.residual,moving,sub_self,zero_add] using he

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def forward (hb : 40 ≤ b) (T : Rich.Universe b h g.start P)
    (u : ℝ) (x : Domain 4) (j : ℕ) (w : ℂ → ℝ) (a r s : ℝ) (y : ℂ) (c : Bool) :=
  w y • (Rich.force g h hb T (gapPot r s y) c +
    a • anchor (Rich.originalRead N) u c x j)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def reverseRow (hb : 40 ≤ b) (T : Rich.Universe b h g.start P)
    (u : ℝ) (x : Domain 4) (j : ℕ) (w : ℂ → ℝ) (a r s : ℝ) (y : ℂ) :=
  Rich.force g h hb T (transpose (kernel N u x j w a r s) y)

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowAction

section PartRowDirections
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

include hj hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem forward_direction (hu : deviation N u = 0) (hx : 0 < j) (hw : Weight N j x w)
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ Shell.radius N j / 4)
    (hs' : s ≤ Shell.radius N j / 4) (a : ℝ) (y : ℂ) :
    Direction (Rich.Law T) (Rich.raw g h T) (Rich.history g h T u j x)
      (reader (Rich.originalRead N) e) (forward g h hb T u x j w a r s y)
      (fun q => effect (kernel N u x j w a r s y) (testsAt h g.start (e q))) := by
  have he (q : I) := effect_formula (N := N) (x := x) (j := j) (enlarged g h hb (e q)) u a r s w y
  simp_rw [he]
  by_cases hy : w y = 0
  · have hh : forward g h hb T u x j w a r s y = (fun _ => 0) := by
      funext c
      rw [forward,hy,zero_smul]
    simp only [hh,hy,zero_mul]
    exact zero_direction (μ := Rich.Law T)
  have hi := local_gap (hw.near y hy) hr hs hr' hs'
  have hf := Rich.force_direction g h hb T hj (to_bump (gap_smooth _ _ _) hi) hi u e
  exact scaled_add (Rich.base g h T hj e u j x) hf (anchor_direction g h hb T hj e hu hx x)
    (w y) a

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem reverse_direction (hw : Weight N j x w) (u a r s : ℝ) (y : ℂ) :
    Direction (Rich.Law T) (Rich.raw g h T) (Rich.history g h T u j x)
      (reader (Rich.originalRead N) e) (reverseRow g h hb T u x j w a r s y)
      (fun q => effect (transpose (kernel N u x j w a r s) y) (testsAt h g.start (e q))) :=
  Rich.force_direction g h hb T hj (back_bump hw _ _ _ _ _) (back_inner hw _ _ _ _ _) u e

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowDirections

section PartRowGrid
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
abbrev positions (loc : I → Domain 4) (q : I) := (loc q).val
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
abbrev entry (q : I) := windowAt (loc q) hn

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem effect_uniform (hN : 0 < N) (f : ℂ → ℝ) (q : I) :
    effect f (testsAt h hN (entry loc hn q)) =
    effect f (profileAt h (hN.trans_le hn) (positions loc) q) := by
  rw [effect,effect,entry,windowAt,plain_eq]
  rfl

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
abbrev Diagram (N b : ℕ) {B : ℝ} (h : Kernel density B) (hN : 0 < N)
    (u : ℝ) (x : Domain 4) (j : ℕ) (w : ℂ → ℝ) (a s M : ℝ)
    (loc : I → Domain 4) (hn : N ≤ n) :=
  Matched h (hN.trans_le hn) (positions loc) (kernel N u x j w a (scale n) s) M
    (solid ((b:ℝ)+1))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem diagram [Fintype I] (hl : Regular density M) (hw : Weight N j x w) (a s u : ℝ) :
    Nonempty (Diagram N b h g.start u x j w a s M loc hn) :=
  matching h _ _ hl (kernel_cont hw _ _ _ _) (solid_compact _)

include hj hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem grid_pair (hu : deviation N u = 0) (hx : 0 < j) (hw : Weight N j x w)
    (hs : 0 < s) (hr' : scale n ≤ Shell.radius N j / 4) (hs' : s ≤ Shell.radius N j / 4)
    (D : Diagram N b h g.start u x j w a s M loc hn) :
    Pairings (Rich.Law T) (Rich.raw g h T) (Rich.history g h T u j x)
      (reader (Rich.originalRead N) (entry loc hn))
      (operator D.rows (forward g h hb T u x j w a (scale n) s))
      (adjust D.rows (forward g h hb T u x j w a (scale n) s)
        (reverseRow g h hb T u x j w a (scale n) s))
      (matrix D.rows (direct h (g.start.trans_le hn) (positions loc)
        (kernel N u x j w a (scale n) s))) := by
  apply Matched.paired h _ _ D (Rich.base g h T hj (entry loc hn) u j x)
  · intro _ y _
    have hf := forward_direction g h hb T hj (entry loc hn) hu hx hw
      (step_pos (21*n)) hs hr' hs' a y
    simp_rw [effect_uniform h loc hn g.start] at hf
    exact hf
  · intro _ y _
    have hf := reverse_direction g h hb T hj (entry loc hn) hw u a (scale n) s y
    simp_rw [effect_uniform h loc hn g.start] at hf
    exact hf

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowGrid
end ArchiveSmoothArrays
