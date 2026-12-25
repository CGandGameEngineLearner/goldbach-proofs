import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage15
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Splines
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.AbsoluteContinuity
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Transverse

section ArchiveSelectedFields
section PartFixedLinks

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace FixedDepth
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

variable {i : Tag} {c : Bool}

def reset (i : Tag) (v : World N) : World N := (v.1,fun _ => v.2 i)

def change (i : Tag) (l : Link) : Link :=
  ⟨(i,l.start.2),(i,l.finish.2),l.color,l.sign⟩

def net (N d : ℕ) (_ : ℕ) (_ : Unit) := Motion.choices N 0 d 0 0

def inc (N : ℕ) (i : Tag) (_ _ : ℕ) (_ : Unit) (l : Link) (v : Omega N) :=
  term allRead l (reset i v.1)

theorem inc_eq (N : ℕ) (i : Tag) (d j : ℕ) (r : Unit) (l : Link) :
    inc N i d j r l = term (allRead ∘ Prod.fst) (change i l) := by
  ext v
  rw [inc,term_eq,term_eq]
  rfl

theorem short {p : Link} {r : Unit} (hp : p ∈ net N l j r) :
    dist p.start.2.val p.finish.2.val ≤ 64 * stepSize l := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hd := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
  simp only [Motion.join]
  by_cases he : l = 0
  · subst l
    rw [ite_eq_left rfl]
    refine (clip_dist 4 (Motion.position 0 0 q.2.1) 0).trans ?_
    linarith only [position_dist 0 0 q.2.1]
  · rw [ite_eq_right he]
    refine (locate_pair 0 0 q.2.1 q.2.2).trans ?_
    rw [show stepSize 0 = 1 by simp [stepSize]]
    linarith only [hd,step_pos l]

def coeff (b N : ℕ) (M : ℝ) (i : Tag) :=
  M * 64 / width N i ^ 3 * (2 * limitBound b)

theorem coeff_nn (b N : ℕ) (hm : 0 < M) (i : Tag) : 0 ≤ coeff b N M i := by
  have hw := width_pos N i
  unfold coeff limitBound
  positivity

theorem fluctuation (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (i : Tag)
    {p : Link} {r : Unit} (hp : p ∈ net N l j r) :
    Var[inc N i l j r p; law P] ≤ 2 * coeff b N M i * ((3/4:ℝ)^l)^2 := by
  have he (x : Domain 4) :
      |gram b N i i x.val p.start.2.val - gram b N i i x.val p.finish.2.val| ≤
        coeff b N M i * stepSize l := by
    refine (gram_diff g h hl i i x _ _).trans ?_
    have ht := mul_le_mul_of_nonneg_left (short hp) hl.1.le
    have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht
      (pow_nonneg (width_pos N i).le 3))
      (show 0 ≤ 2 * limitBound b by unfold limitBound; positivity)
    exact hu.trans_eq (by unfold coeff; ring)
  have hz := realize hj
  have hm := (term_process g h hz).aemeasurable (change i p)
  rw [inc_eq,←covariance_self hm,term_cov g h hz,ite_eq_left rfl]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_direction,one_mul,one_mul]
  refine (abs_sub _ _).trans ((add_le_add (he _) (he _)).trans ?_)
  rw [←two_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (depth_le _) (mul_nonneg (by norm_num) (coeff_nn _ _ hl.1 _))

end FixedDepth
end Smooth
end Peres.Direct
end
end PartFixedLinks

section PartFixedWindow

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace FixedDepth
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

variable {i : Tag} {c : Bool}

def unitPaths (_ : ℕ) : Finset (ℕ → Unit) := {fun _ => ()}

theorem one_sum (a : Level 1 → ℝ) (j : Level 1) : ∑ l, a l = a j := by
  obtain ⟨p,hp⟩ := Fintype.card_eq_one_iff.mp (level_card 1)
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun t _ ht => (ht ((hp t).trans (hp j).symm)).elim)

theorem one_rows (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (i : Tag) :
    GaussianRows (law P) unitPaths (net N) (inc N i)
      1 (capacity N) (8 * coeff b N M i) (3/4) 1 := by
  refine ⟨by simp [unitPaths],fun z _ d => ⟨fun _ => Motion.count _ _ _ _,?_⟩⟩
  intro w hw p hp
  let j : Level 1 := ⟨1,by decide⟩
  have hc : (w j:ℝ)^2 ≤ 4 := by
    have hu := mem_weights.mp hw
    rw [level_card] at hu
    change (∑ i, w i ^ 2) ≤ 4 at hu
    have hh := Finset.single_le_sum (f := fun l => w l ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact_mod_cast hh.trans hu
  have he : Chains.projection (inc N i) d z w p =
      fun v => (w j:ℝ) * inc N i d j.val (z j.val) (p j) v := by
    ext v
    exact one_sum _ j
  have ht := Fintype.mem_piFinset.mp hp j
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rw [inc_eq]
    exact ((term_process g h (realize hj)).hasGaussianLaw_eval _).smul (w j:ℝ)
  · rw [integral_const_mul,inc_eq,term_mean g h (realize hj),mul_zero]
  · have hh := fluctuation g h hl hj i ht
    rw [variance_const_mul]
    refine (mul_le_mul hc hh (variance_nonneg _ _) (by norm_num)).trans_eq ?_
    norm_num
    ring

def diff (N : ℕ) (i : Tag) (c : Bool) (x : Domain 4) (v : Omega N) (_ : ℕ) (_ : Unit) :=
  sensor v.1 c x i - sensor v.1 c (clip 4 0) i

theorem single_cover (v : Omega N) (i : Tag) (c : Bool) (x : Domain 4) :
    Covered (net N) (inc N i) (diff N i c x) v 1 (fun _ => ()) := by
  have hh : dist x.val 0 ≤ 9 * stepSize 0 := by
    rw [dist_zero_right]
    exact (domain_norm x).trans (by norm_num [stepSize])
  let s := Travel.outerAim N c false
  let v' : Omega N := (reset i v.1,v.2)
  obtain ⟨e,r,he⟩ := Travel.signed_at v' 0 0 s (fun _ => x.val) 0 hh
  have hd : Travel.delta 0 s (fun _ => x.val) v' 0 0 = diff N i c x v 0 () := by
    simp only [Travel.delta,Travel.read,clip_eq,gain,pow_zero,one_mul,diff]
    rfl
  rw [hd] at he
  let F (_ : Level 1) (p : Domain 4) := signed v'.1 0 0 0 s e p
  apply Covered.of_nets F (fun d _ p => Window.snap d p)
  · exact fun _ => signed_cont _ _ _ _ _ _
  · exact fun _ p => snap_limit p
  · exact fun _ => ⟨r,he.le.trans (le_add_of_nonneg_right (by norm_num))⟩
  · intro j t
    obtain ⟨l,hl,hh'⟩ := Motion.first v'.1 0 0 0 s e t
    rw [gain,pow_zero,one_mul] at hh'
    exact ⟨l,hl,hh'⟩
  · intro d j t
    obtain ⟨l,hl,hh'⟩ := Motion.next v'.1 0 d 0 0 s e t
    rw [gain,pow_zero,one_mul] at hh'
    exact ⟨l,hl,hh'⟩

end FixedDepth
end Smooth
end Peres.Direct
end
end PartFixedWindow

section PartFixedIntegral

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace FixedDepth
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

variable {i : Tag} {c : Bool}

theorem sensor_envelope (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (i : Tag) (c : Bool) :
    ∃ H : Omega N → ℝ, Measurable H ∧ Integrable H (law P) ∧
      ∀ᵐ v ∂law P, ∀ x : Domain 4, |sensor v.1 c x i| ≤ H v := by
  obtain ⟨H,hm,hi,_,_,ha⟩ :=
    Moment.majorant (by norm_num : (1:ℝ) ≤ 1) (capacity_ge N)
      (mul_nonneg (by norm_num) (coeff_nn b N hl.1 i))
      (by norm_num : (0:ℝ) < 3/4) (by norm_num) (le_refl 1) (one_rows g h hl hj i)
  let a (v : Omega N) := sensor v.1 c (clip 4 0) i
  have hc : Measurable a := (sensor_cont c i).measurable.comp
    (measurable_fst.prodMk measurable_const)
  have he : Integrable a (law P) :=
    (Shell.point_lp g h (realize hj) c (clip 4 0) i).integrable (by norm_num)
  refine ⟨fun v => |a v| + (1 + H v),(continuous_abs.measurable.comp hc).add (measurable_const.add hm),
    he.abs.add ((integrable_const _).add hi),?_⟩
  filter_upwards [ha] with v hv
  intro x
  have ht := hv _ _ (by simp [unitPaths]) (single_cover v i c x)
  have eq : Finset.Ico 1 (2 * 1) = ({1} : Finset ℕ) := by decide
  rw [eq,Finset.sum_singleton,Nat.cast_one,mul_one] at ht
  change (sensor v.1 c x i - a v)^2 ≤ H v at ht
  have ha' (r : ℝ) : |r| ≤ 1+r^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r-1),sq_nonneg (r+1)]
  exact (abs_sub_abs_le_abs_sub _ _).trans (ha' _)
    |>.trans (add_le_add le_rfl ht) |> fun hu => by linarith only [hu]

variable (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P)
    {e : Ξ → Omega N} (he : Measurable e) (hd : ν.map e ≤ law P)
include hl hj he hd

theorem sensor_integrable (c : Bool) (i : Tag) {X : Ξ → ℂ} (hx : Measurable X) :
    Integrable (fun ξ => sensor (e ξ).1 c (clip 4 (X ξ)) i) ν := by
  obtain ⟨H,_,hi,ha⟩ := sensor_envelope g h hl hj i c
  have hm : Measurable (fun ξ => sensor (e ξ).1 c (clip 4 (X ξ)) i) :=
    (sensor_cont c i).measurable.comp (he.fst.prodMk ((clip_cont 4).measurable.comp hx))
  refine ((hi.mono_measure hd).comp_measurable he).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_of_ae_map he.aemeasurable ((ae_mono hd) ha)] with ξ hξ
  exact hξ _

theorem center_integrable (u : ℝ) (c : Bool) (m j : ℕ) {X : Ξ → ℂ} (hx : Measurable X) :
    Integrable (fun ξ => Travel.centerValue u c (e ξ) m j (X ξ)) ν := by
  simp only [Travel.outer_expand]
  exact ((sensor_integrable g h hl hj he hd c (earlier m j,true) hx).const_mul u).add
    ((sensor_integrable g h hl hj he hd c (earlier m j,false) hx).const_mul (1-u))

theorem retained_integrable (u : ℝ) (c : Bool) (m j : ℕ) {X Y : Ξ → ℂ}
    (hx : Measurable X) (hy : Measurable Y) :
    Integrable (fun ξ => Travel.retainedValue u c (e ξ) m j (X ξ) (Y ξ)) ν :=
  (center_integrable g h hl hj he hd u c m j hy).add
    ((sensor_integrable g h hl hj he hd c (Shell.inside (earlier m j)) hx).sub
      (sensor_integrable g h hl hj he hd c (Shell.inside (earlier m j)) hy))

end FixedDepth
end Smooth
end Peres.Direct
end
end PartFixedIntegral
end ArchiveSelectedFields

section ArchiveLocationResolution
section PartLocationTrace

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

set_option maxRecDepth 3500 in
def mark (E : Extension D) (ω : E.Ω) := (E.sample.x ω).val

set_option maxRecDepth 3500 in
theorem mark_meas (E : Extension D) : Measurable (mark E) :=
  measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp E.measurable))

set_option maxRecDepth 3500 in
theorem sample_meas (E : Extension D) : Measurable E.sample.base :=
  measurable_fst.comp E.measurable

set_option maxRecDepth 3500 in
def reading (E : Extension D) (m : ℕ) (c : Bool) (j : ℕ) :=
  E.sample.read (if c then A.Y.fields.H else A.Y.fields.G) (Motion.pad m) j

set_option maxRecDepth 3500 in
theorem reading_eq (E : Extension D) (m : ℕ) (c : Bool) (j : ℕ) (ω : E.Ω) :
    reading E m c j ω = centerValue A.u c (E.sample.base ω) m j (mark E ω) := by
  unfold centerValue mark
  rw [clip_site]
  cases c <;> rfl

set_option maxRecDepth 3500 in
theorem reading_int (E : Extension D) (m : ℕ) (c : Bool) (j : ℕ) :
    Integrable (reading E m c j) E.ν := by
  rw [show reading E m c j = _ from funext (reading_eq E m c j)]
  exact FixedDepth.center_integrable A.g A.h A.hl A.hj (sample_meas E)
    E.sample.dominated A.u c m j (mark_meas E)

set_option maxRecDepth 3500 in
structure Trace (E : Extension D) where
  t : ℕ → E.Ω → ℂ
  meas : ∀ j, Measurable (t j)
  near : ∀ᶠ j in atTop, ∀ᵐ ω ∂E.ν, dist (mark E ω) (t j ω) ≤ 8 * stepSize j

namespace Trace
variable (T : Trace E)

set_option maxRecDepth 3500 in
def atCenter (m : ℕ) (c : Bool) (j : ℕ) (ω : E.Ω) :=
  centerValue A.u c (E.sample.base ω) m j (T.t j ω)

set_option maxRecDepth 3500 in
def exterior (m : ℕ) (c : Bool) (j : ℕ) (ω : E.Ω) :=
  retainedValue A.u c (E.sample.base ω) m j (mark E ω) (T.t j ω)

set_option maxRecDepth 3500 in
theorem atCenter_int (m : ℕ) (c : Bool) (j : ℕ) : Integrable (T.atCenter m c j) E.ν :=
  FixedDepth.center_integrable A.g A.h A.hl A.hj (sample_meas E)
    E.sample.dominated A.u c m j (T.meas j)

set_option maxRecDepth 3500 in
theorem exterior_int (m : ℕ) (c : Bool) (j : ℕ) : Integrable (T.exterior m c j) E.ν :=
  FixedDepth.retained_integrable A.g A.h A.hl A.hj (sample_meas E)
    E.sample.dominated A.u c m j (mark_meas E) (T.meas j)

set_option maxRecDepth 3500 in
def drift (m : ℕ) (j : ℕ) (ω : E.Ω) :=
  |T.exterior m false j ω - T.atCenter m false j ω| +
  |T.exterior m true j ω - T.atCenter m true j ω|

set_option maxRecDepth 3500 in
def move (m : ℕ) (j : ℕ) (ω : E.Ω) :=
  |reading E m false j ω - T.atCenter m false j ω| +
  |reading E m true j ω - T.atCenter m true j ω|

set_option maxRecDepth 3500 in
theorem drift_int (m j : ℕ) : Integrable (T.drift m j) E.ν :=
  ((T.exterior_int m false j).sub (T.atCenter_int m false j)).abs.add
    ((T.exterior_int m true j).sub (T.atCenter_int m true j)).abs

set_option maxRecDepth 3500 in
theorem move_int (m j : ℕ) : Integrable (T.move m j) E.ν :=
  ((reading_int E m false j).sub (T.atCenter_int m false j)).abs.add
    ((reading_int E m true j).sub (T.atCenter_int m true j)).abs

set_option maxRecDepth 3500 in
theorem cost_eq (m j : ℕ) (ω : E.Ω) :
    T.drift m j ω + T.move m j ω =
      costBoth A.u (E.sample.base ω) m j (mark E ω) (T.t j ω) := by
  unfold drift move atCenter exterior costBoth costOne
  rw [reading_eq,reading_eq]
  ring

set_option maxRecDepth 3500 in
theorem location (m : ℕ) :
    ∀ᶠ J in atTop, Transverse.block (fun j =>
      (∫ ω, T.drift m j ω ∂E.ν) + (∫ ω, T.move m j ω ∂E.ν)) J ≤
      price 40 A.N A.M A.u / gain m := by
  have he := expected A.g A.h A.hl A.hj (sample_meas E) E.sample.dominated A.u m
    E.sample.x T.t (fun j ω => T.drift m j ω + T.move m j ω)
    (fun j => (T.drift_int m j).add (T.move_int m j))
    (T.near.mono fun j hj => hj.mono fun ω hω => ⟨hω,T.cost_eq m j ω⟩)
  simpa only [integral_add (T.drift_int m _) (T.move_int m _)] using he

end Trace

end Setup
end Smooth
end Peres.Direct
end
end PartLocationTrace

section PartLocationExit

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Trace

variable (T : Trace E) (F : Filtration ℕ (inferInstance : MeasurableSpace E.Ω))
    (m : ℕ) (c : Bool) (j : ℕ)

open scoped Classical in
set_option maxRecDepth 3500 in
def fieldData : Transverse.Field E.ν (F j) (reading E m c j) where
  center := if AEStronglyMeasurable[F j] (T.atCenter m c j) E.ν then T.atCenter m c j else 0
  exterior := T.exterior m c j
  center_meas := by
    split
    · assumption
    · exact aestronglyMeasurable_const
  center_int := by
    split
    · exact T.atCenter_int _ _ _
    · exact integrable_zero _ _ _
  exterior_int := T.exterior_int _ _ _
  circle_int := reading_int _ _ _ _

set_option maxRecDepth 3500 in
theorem center_eq (hs : AEStronglyMeasurable[F j] (T.atCenter m c j) E.ν) :
    (T.fieldData F m c j).center = T.atCenter m c j := by
  simp only [fieldData,ite_eq_left hs]

end Trace

set_option maxRecDepth 3500 in
structure Dynamics (E : Extension D) (m : ℕ) where
  trace : Trace E
  filtration : Filtration ℕ (inferInstance : MeasurableSpace E.Ω)
  visible : StronglyMeasurable[filtration 0] E.sample.b
  seen : ∀ᶠ j in atTop, ∀ c, AEStronglyMeasurable[filtration j] (trace.atCenter m c j) E.ν
  signed : TransverseData E.ν filtration
  corr : Correction E.ν (slope E.ν filtration E.sample.q) (slopeLimit E.ν filtration E.sample.q)
  B : ℝ
  budget : 0 < B
  energy : ∀ᶠ J in atTop, Transverse.block corr.fieldEnergy J ≤ B
  rotation : ∀ᶠ j in atTop, ∀ φ : E.Ω → ℝ, Measurable[filtration j] φ → (∀ ω, |φ ω| ≤ 1) →
    |∫ ω, φ ω * (signed.density j ω - trace.exterior m false j ω +
      slopeLimit E.ν filtration E.sample.q ω * trace.exterior m true j ω) ∂E.ν| ≤ corr.cost j

namespace Dynamics
variable (R : Dynamics E m)

set_option maxRecDepth 3500 in
def resolution {ε : ℝ} (hc : price 40 A.N A.M A.u / gain m ≤ ε) :
    Resolution A.Y.fields E.sample (Motion.pad m) ε where
  filtration := R.filtration
  visible := R.visible
  signed := R.signed
  G := R.trace.fieldData R.filtration m false
  H := R.trace.fieldData R.filtration m true
  corr := R.corr
  B := R.B
  budget := R.budget
  energy := R.energy
  rotation := R.rotation
  location := by
    obtain ⟨j₀,h₀⟩ := eventually_atTop.1 R.seen
    filter_upwards [R.trace.location m,eventually_ge_atTop j₀] with J hJ hj₀
    refine le_trans (Transverse.block_mono fun j hj => ?_) (hJ.trans hc)
    have he := h₀ j (hj₀.trans hj)
    rw [R.trace.center_eq R.filtration m false j (he false),
      R.trace.center_eq R.filtration m true j (he true)]
    exact le_rfl

end Dynamics

set_option maxRecDepth 3500 in
def RotationGoal (A : Setup) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ D : A.Mark L, 0 < A.mass D →
    ∃ᶠ m in atTop, ∃ E : Extension D, Nonempty (Dynamics E m)

set_option maxRecDepth 3500 in
theorem last_of_dynamics (A : Setup) (h : A.RotationGoal) : A.LastStep := by
  intro L hL D hp
  obtain ⟨m,⟨E,⟨R⟩⟩,hc⟩ := ((h L hL D hp).and_eventually
    (cheap 40 A.N A.M A.u (A.tolerance_pos D hp))).exists
  exact ⟨E,Motion.pad m,⟨R.resolution hc⟩⟩

end Setup

set_option maxRecDepth 3500 in
theorem refute_of_dynamics (h : fixed.RotationGoal) : ¬ Peres.Problem :=
  refute_of_resolution (fixed.last_of_dynamics h)
end Smooth
end Peres.Direct
end
end PartLocationExit
end ArchiveLocationResolution

section ArchiveLabelProcess
section PartSoftSpace

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

set_option maxRecDepth 3500 in
theorem bounded : Bornology.IsBounded (Frame.Grid.square (0:ℂ) 4) :=
  (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Site)).isBounded

set_option maxRecDepth 3500 in
def labelsAt (j : ℕ) := Splines.relevant bounded 9 j

set_option maxRecDepth 3500 in
theorem labels_closed : ParentClosed labelsAt :=
  relevant_parentClosed bounded (by norm_num)

set_option maxRecDepth 3500 in
theorem labels_cover (x : Site) : Splines.Covers labelsAt x.val :=
  relevant_covers bounded (by norm_num) x.property

set_option maxRecDepth 3500 in
def ctr (j : ℕ) (k : Label) := clip 4 (Splines.center j k)

set_option maxRecDepth 3500 in
def Wide (N m : ℕ) := N + 12 ≤ Motion.pad m

set_option maxRecDepth 3500 in
theorem wide_eventually (N : ℕ) : ∀ᶠ m in atTop, Wide N m := by
  filter_upwards [eventually_ge_atTop (N+12)] with m hm
  unfold Wide Motion.pad
  omega

set_option maxRecDepth 3500 in
theorem magnified (hw : Wide N m) (hj : Motion.pad m ≤ j) :
    4096 * stepSize j ≤ Shell.radius N (Motion.earlier m j) := by
  have he := step_anti hw
  rw [step_add,show stepSize 12 = 1/4096 by norm_num [stepSize]] at he
  have ht := mul_le_mul_of_nonneg_left he (step_pos (Motion.earlier m j)).le
  rw [←step_add,earlier_add hj] at ht
  unfold Shell.radius
  linarith only [ht]

set_option maxRecDepth 3500 in
theorem center_close (hw : Wide N m) (hj : Motion.pad m ≤ j)
    (x : Site) (hx : dist x.val (Splines.center j k) ≤ 8 * stepSize j) :
    Shell.Close N (Motion.earlier m j) (ctr j k) (enter x) := by
  have he := clip_dist 4 x.val (Splines.center j k)
  rw [clip_site,dist_comm (enter x).val] at he
  unfold Shell.Close ctr
  linarith only [he,hx,step_pos j,magnified hw hj]

set_option maxRecDepth 3500 in
theorem successive (hw : Wide A.N m) (hj : Motion.pad m ≤ j) (hb : 0 < beta k k') :
    Shell.info A.h A.g.start A.u (Motion.earlier m j) (ctr j k) ≤
    Shell.info A.h A.g.start A.u (Motion.earlier m (j+1)) (ctr (j+1) k') := by
  have hs : Motion.earlier m j < Motion.earlier m (j+1) := by unfold Motion.earlier; omega
  apply Shell.info_mono A.h A.g.start A.u hs
  have he := center_step j hb
  rw [dist_comm,div_eq_mul_inv,←inv_pow,←one_div] at he
  have ht := clip_dist 4 (Splines.center j k) (Splines.center (j+1) k')
  change dist (ctr j k).val (ctr (j+1) k').val ≤ 2 *
    dist (Splines.center j k) (Splines.center (j+1) k') at ht
  change dist _ _ ≤ 8 * stepSize (j+1) at he
  linarith only [he,ht,magnified hw (hj.trans (Nat.le_succ j)),
    step_pos (j+1),Shell.radius_pos A.N (Motion.earlier m j)]

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftSpace

section PartSoftExtension

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

set_option maxRecDepth 3500 in
def direct (D : A.Mark L) : Extension D where
  Ω := Raw (World A.N)
  meas := inferInstance
  ν := D.law
  finite := inferInstance
  raw := id
  measurable := measurable_id
  projected := Measure.map_id

set_option maxRecDepth 3500 in
def attach (E : Extension D) : Extension D where
  Ω := Augmented E.Ω
  meas := inferInstance
  ν := Splines.extend E.ν (mark_meas E)
  finite := inferInstance
  raw := E.raw ∘ Prod.fst
  measurable := E.measurable.comp measurable_fst
  projected := by
    rw [←Measure.map_map E.measurable measurable_fst,
      (Splines.measurePreserving_fst E.ν (mark_meas E)).map_eq,E.projected]

set_option maxRecDepth 3500 in
def route (E : Extension D) : Trace (attach E) where
  t j := fun w : Augmented E.Ω => Splines.center j (w.2 j)
  meas j := (measurable_of_countable (Splines.center j)).comp
    ((measurable_pi_apply j).comp measurable_snd)
  near := Eventually.of_forall fun j => (Splines.ae_location E.ν (mark_meas E)).mono
    fun w hw => by simpa only [stepSize,one_mul,inv_pow,div_eq_mul_inv] using! hw j

set_option maxRecDepth 3500 in
def baseOf (E : Extension D) (v : E.Ω) := (E.sample.base v).1

set_option maxRecDepth 3500 in
theorem base_meas (E : Extension D) : Measurable (baseOf E) := (sample_meas E).fst

set_option maxRecDepth 3500 in
theorem aperture_meas (E : Extension D) : Measurable E.sample.b := (sample_meas E).snd

set_option maxRecDepth 3500 in
abbrev exterior (E : Extension D) (m j : ℕ) (k : Label) : MeasurableSpace E.Ω :=
  (Shell.info A.h A.g.start A.u (Motion.earlier m j) (ctr j k)).comap (baseOf E) ⊔
    MeasurableSpace.comap E.sample.b inferInstance

set_option maxRecDepth 3500 in
abbrev unmarked (E : Extension D) : MeasurableSpace E.Ω :=
  MeasurableSpace.comap (mark E) inferInstance ⊔
    MeasurableSpace.comap E.sample.base inferInstance

set_option maxRecDepth 3500 in
theorem exterior_le (E : Extension D) (m j : ℕ) (k : Label) :
    exterior E m j k ≤ unmarked E := by
  refine le_sup_of_le_right (sup_le ?_ ?_)
  · have hm := MeasurableSpace.comap_mono (g := baseOf E)
      (Shell.info_le A.h A.g.start A.u (Motion.earlier m j) (ctr j k))
    have ht := MeasurableSpace.comap_mono (g := E.sample.base)
      (show Measurable (@Prod.fst (World A.N) ℝ) from measurable_fst).comap_le
    rw [MeasurableSpace.comap_comp] at ht
    exact hm.trans ht
  · have ht := MeasurableSpace.comap_mono (g := E.sample.base)
      (show Measurable (@Prod.snd (World A.N) ℝ) from measurable_snd).comap_le
    rw [MeasurableSpace.comap_comp] at ht
    exact ht

set_option maxRecDepth 3500 in
theorem unmarked_le (E : Extension D) : unmarked E ≤ E.meas :=
  sup_le (mark_meas E).comap_le (sample_meas E).comap_le

set_option maxRecDepth 3500 in
structure Extra (E : Extension D) (m : ℕ) where
  base : MeasurableSpace E.Ω
  ext : ℕ → Label → MeasurableSpace E.Ω
  le : base ≤ E.meas
  observed : ∀ j k, ext j k ≤ base
  nested : ∀ j, Motion.pad m + 1 ≤ j → ∀ k ∈ labelsAt j, ∀ k' ∈ labelsAt (j+1),
    0 < beta k k' → ext j k ≤ ext (j+1) k'

set_option maxRecDepth 3500 in
def plain (E : Extension D) (m : ℕ) : Extra E m where
  base := ⊥
  ext := fun _ _ => ⊥
  le := bot_le
  observed := fun _ _ => le_rfl
  nested := fun _ _ _ _ _ _ _ => le_rfl

set_option maxRecDepth 3500 in
def scheme (hw : Wide A.N m) (W : Extra E m) : Scheme E.Ω where
  K := labelsAt
  start := Motion.pad m + 1
  base := unmarked E ⊔ W.base
  ext := fun j k => exterior E m j k ⊔ W.ext j k
  base_le := sup_le (unmarked_le E) W.le
  ext_le := fun j k => sup_le_sup (exterior_le E _ _ _) (W.observed j k)
  deeper := by
    intro j hj k hk t ht hb
    refine sup_le_sup (sup_le_sup ?_ le_rfl) (W.nested _ hj _ hk _ ht hb)
    exact MeasurableSpace.comap_mono (successive hw (by omega) hb)

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftExtension

section PartSoftFilter

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable (hw : Wide A.N m) (W : Extra E m)

set_option maxRecDepth 3500 in
def start (m : ℕ) := Motion.pad m + 1

set_option maxRecDepth 3500 in
def filtration : Filtration ℕ (attach E).meas where
  seq j := (scheme hw W).filtration (j-start m)
  mono' := fun _ _ h => (scheme hw W).filtration.mono (Nat.sub_le_sub_right h _)
  le' _ := (scheme hw W).filtration.le _

set_option maxRecDepth 3500 in
theorem filter_late (hj : start m ≤ j) :
    filtration hw W j = (scheme hw W).raw j := by
  change (scheme hw W).raw (start m + (j-start m)) = _
  rw [Nat.add_sub_of_le hj]

set_option maxRecDepth 3500 in
theorem aperture_local (j : ℕ) (k : Label) :
    Measurable[(scheme hw W).ext j k] E.sample.b :=
  Measurable.of_comap_le (le_sup_of_le_left le_sup_right)

set_option maxRecDepth 3500 in
theorem aperture_visible (j : ℕ) :
    StronglyMeasurable[filtration hw W j] (attach E).sample.b :=
  ((scheme hw W).measurable_selected (start m + (j-start m))
    (fun _ => E.sample.b) (aperture_local hw W _)).stronglyMeasurable

set_option maxRecDepth 3500 in
theorem center_local (j : ℕ) (k : Label) (c : Bool) :
    Measurable[(scheme hw W).ext j k] (fun v =>
      centerValue A.u c (E.sample.base v) m j (Splines.center j k)) := by
  have hm : Measurable[(scheme hw W).ext j k,
      Shell.info A.h A.g.start A.u (Motion.earlier m j) (ctr j k)] (baseOf E) :=
    Measurable.of_comap_le (le_sup_of_le_left le_sup_left)
  exact (Shell.center_seen A.h A.g.start A.u (Motion.earlier m j) (ctr j k) c).comp hm

set_option maxRecDepth 3500 in
theorem center_visible (hj : start m ≤ j) (c : Bool) :
    Measurable[filtration hw W j] ((route E).atCenter m c j) := by
  rw [filter_late hw W hj]
  exact (scheme hw W).measurable_selected j
    (fun k v => centerValue A.u c (E.sample.base v) m j (Splines.center j k))
    (fun k => center_local hw W j k c)

set_option maxRecDepth 3500 in
theorem visible :
    ∀ᶠ j in atTop, ∀ c, AEStronglyMeasurable[filtration hw W j]
      ((route E).atCenter m c j) (attach E).ν := by
  filter_upwards [eventually_ge_atTop (start m)] with j hj
  exact fun c => (center_visible hw W hj c).aestronglyMeasurable

set_option maxRecDepth 3500 in
theorem mark_visible :
    AEStronglyMeasurable[⨆ j, filtration hw W j] (mark (attach E)) (attach E).ν := by
  have he : (⨆ l, (scheme hw W).filtration l) ≤ ⨆ j, filtration hw W j := by
    refine iSup_le fun l => le_iSup_of_le (l + start m) ?_
    change (scheme hw W).filtration l ≤ (scheme hw W).filtration (l+start m-start m)
    rw [Nat.add_sub_cancel]
  exact ((scheme hw W).mark_revealed E.ν (mark_meas E)).mono he

set_option maxRecDepth 3500 in
theorem label_visible (hj : start m ≤ j) :
    Measurable[filtration hw W j] (fun w : Augmented E.Ω => w.2 j) := by
  rw [filter_late hw W hj]
  exact (scheme hw W).raw_label _

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftFilter
end ArchiveLabelProcess

section ArchiveSignedLimits
section PartSoftPre

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

open Peres.Localization
open scoped Topology ENNReal

set_option maxRecDepth 3500 in
abbrev before (D : A.Mark L) (n : ℕ) : Measure (Raw (World A.N)) :=
  GridMark.sequence (π A.P) (H A.N) (G A.N) L (D.φ n)

set_option maxRecDepth 3500 in
def across (D : A.Mark L) (n : ℕ) : Raw (World A.N) → ℝ :=
  (Frame.Grid.paths (D.φ n)).markedTransverse (values (H A.N) (D.φ n)) (values (G A.N) (D.φ n))

set_option maxRecDepth 3500 in
theorem first_moment (D : A.Mark L) (hL : 0 ≤ L) (n : ℕ) :
    Integrable (across D n) (before D n) ∧
      (∫ z, |across D n z| ∂before D n) ≤ 21 / 2 * (L+2) :=
  (Frame.Grid.paths (D.φ n)).marked_first_moment (π A.P) (site (D.φ n))
    (observable_H _ _) (observable_G _ _) (by linarith)

set_option maxRecDepth 3500 in
structure Pre (E : Extension D) where
  seq : ℕ → Measure E.Ω
  finite : ∀ n, IsFiniteMeasure (seq n)
  proj : ∀ n, (seq n).map E.raw = before D n

set_option maxRecDepth 3500 in
def original (D : A.Mark L) : Pre (direct D) where
  seq := before D
  finite n := inferInstanceAs (IsFiniteMeasure (before D n))
  proj _ := Measure.map_id

set_option maxRecDepth 3500 in
def quantity (E : Extension D) (n : ℕ) := across D n ∘ E.raw

namespace Pre

variable (R : Pre E)
set_option maxRecDepth 3500 in
instance finite_law (n : ℕ) : IsFiniteMeasure (R.seq n) := R.finite n

set_option maxRecDepth 3500 in
theorem moment (hL : 0 ≤ L) (n : ℕ) :
    Integrable (quantity E n) (R.seq n) ∧
      (∫ z, |quantity E n z| ∂R.seq n) ≤ 21 / 2 * (L+2) := by
  have hh := first_moment D hL n
  rw [←R.proj n] at hh
  exact ⟨hh.1.comp_measurable E.measurable,
    (integral_map E.measurable.aemeasurable hh.1.abs.aestronglyMeasurable).symm.trans_le hh.2⟩

end Pre

variable {hw : Wide A.N m} {W : Extra E m}

set_option maxRecDepth 3500 in
abbrev IdentityAt (R : Pre E) (hw : Wide A.N m) (W : Extra E m)
    (j : ℕ) (k : Label) (w : ℂ → ℝ) :=
  RotationLaw E.ν R.seq (mark E) (quantity E) ((scheme hw W).ext j k) w

set_option maxRecDepth 3500 in
structure Laws (R : Pre E) (hw : Wide A.N m) (W : Extra E m) where
  main : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j, IdentityAt R hw W j k (weight j k)
  sub : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j, ∀ f : DiskTest (weight j k),
    IdentityAt R hw W j k f.weight
  localized : ∀ (j) (hj : start m ≤ j) (k) (hk : k ∈ labelsAt j) (f : DiskTest (weight j k)),
    ∀ᵐ ω ∂E.ν, mark E ω ∉ closedBall f.center f.radius → (sub j hj k hk f).value ω = 0

namespace Laws

variable {R : Pre E} (U : Laws R hw W)

set_option maxRecDepth 3500 in
def piece (j : ℕ) (hj : start m ≤ j) (k : Label) (hk : k ∈ labelsAt j) :
    Branch E.ν R.seq (mark E) (quantity E) where
  exterior := (scheme hw W).ext j k
  le := ((scheme hw W).ext_le j k).trans (scheme hw W).base_le
  weight := weight j k
  continuous := (weight_contDiff j k).continuous
  compact := weight_compactSupport j k
  nonneg := weight_nonneg j k
  whole := U.main j hj k hk
  smaller := fun _ _ => (scheme hw W).ext j k
  nested := fun _ _ _ _ => Recovers.of_le le_rfl
  localLaw := U.sub j hj k hk
  outside := U.localized j hj k hk

end Laws

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftPre

section PartSoftSystem

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

open Peres.Localization
open scoped Topology ENNReal

variable {hw : Wide A.N m} {W : Extra E m} {R : Pre E}
namespace Laws
variable (U : Laws R hw W)

set_option maxRecDepth 3500 in
def sheet (j : ℕ) (hj : start m ≤ j) (q : histories labelsAt j) :
    History E.ν R.seq (mark E) (quantity E) ((scheme hw W).raw j) where
  branch := U.piece j hj (fill j q j) ((valid_fill q.property).1 j le_rfl)
  coeff := backMass j (fill j q)
  coeff_nonneg := backMass_nonneg _ _
  tag := tag (fill j q)
  measurable_tag := (scheme hw W).tag_measurable (valid_fill q.property)

set_option maxRecDepth 3500 in
def order (j : ℕ) := (Fintype.equivFin (histories labelsAt j)).symm

set_option maxRecDepth 3500 in
def panel (j : ℕ) (hj : start m ≤ j) :
    Localization.Level E.ν R.seq (mark E) (quantity E) ((scheme hw W).raw j) where
  count := Fintype.card (histories labelsAt j)
  entry p := U.sheet j hj (order j p)

set_option maxRecDepth 3500 in
theorem panel_law (j : ℕ) (hj : start m ≤ j) (ρ : Measure E.Ω) [IsFiniteMeasure ρ] :
    (U.panel j hj).Law Prod.fst (Splines.extend ρ (mark_meas E)) ρ := by
  refine ⟨measurable_fst,?_,?_⟩
  · exact Eventually.of_forall fun ω =>
      (Equiv.sum_comp (order j) (fun q => probability j q (mark E ω))).trans
        (normalized (labels_cover (E.sample.x ω)) j)
  · intro s hs
    have hc : ∀ᵐ ω ∂ρ, Splines.Covers (scheme hw W).K (mark E ω) :=
      Eventually.of_forall fun ω => labels_cover (E.sample.x ω)
    rw [(scheme hw W).split ρ (mark_meas E) hc j hs]
    exact (Equiv.sum_comp (order j) (fun q => (U.sheet j hj q).weighted ρ s)).symm

set_option maxRecDepth 3500 in
def build (hL : 0 ≤ L) :
    ObservationSystem E.ν R.seq (mark E) (quantity E) (attach E).ν
      (fun n => Splines.extend (R.seq n) (mark_meas E)) (filtration hw W) where
  forget := Prod.fst
  level j := U.panel (start m + (j-start m)) (Nat.le_add_right _ _)
  law j := U.panel_law (start m + (j-start m)) (Nat.le_add_right _ _) E.ν
  prelaw j n := U.panel_law (start m + (j-start m)) (Nat.le_add_right _ _) (R.seq n)
  measurableX := mark_meas E
  integrableM n := (R.moment hL n).1
  C := 21 / 2 * (L+2)
  bound n := (R.moment hL n).2

set_option maxRecDepth 3500 in
def signed (hL : 0 ≤ L) : TransverseData (attach E).ν (filtration hw W) :=
  (U.build hL).data

set_option maxRecDepth 3500 in
theorem limit_test (hL : 0 ≤ L) (j : ℕ) {Y : Augmented E.Ω → ℝ} {K : ℝ}
    (hY : Measurable[filtration hw W j] Y) (hK : ∀ w, |Y w| ≤ K) :
    Tendsto (fun n => ∫ w, Y w * quantity E n w.1 ∂Splines.extend (R.seq n) (mark_meas E)) atTop
      (𝓝 (∫ w, Y w * (U.signed hL).density j w ∂(attach E).ν)) :=
  (U.build hL).tendsto_test j hY hK

set_option maxRecDepth 3500 in
theorem moment (hL : 0 ≤ L) (j : ℕ) :
    eLpNorm ((U.signed hL).density j) 1 (attach E).ν ≤ ENNReal.ofReal (21 / 2 * (L+2)) :=
  (U.build hL).density_norm_le j

end Laws

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftSystem
end ArchiveSignedLimits

section ArchiveErasure
section PartProjectionDual

noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Transverse
open scoped Topology
namespace Peres.Direct.Projection

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {q p r : Ω → ℝ}

structure UnitVar (μ : Measure Ω) (q : Ω → ℝ) : Prop where
  int : Integrable q μ
  bound : ∀ᵐ ω ∂μ, |q ω| ≤ 1

omit [IsFiniteMeasure μ] in
theorem UnitVar.test (hp : UnitVar μ p) (hr : Integrable r μ) :
    Integrable (fun ω => p ω * r ω) μ :=
  hr.bdd_mul hp.int.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hp.bound)

theorem UnitVar.project (hq : UnitVar μ q) (hF : F ≤ mΩ) :
    UnitVar μ (μ[q | F]) := by
  have ht := condExp_mono (m := F) hq.int (integrable_const (1:ℝ))
    (hq.bound.mono fun _ h => (abs_le.mp h).2)
  have hl := condExp_mono (m := F) (integrable_const (-1:ℝ)) hq.int
    (hq.bound.mono fun _ h => (abs_le.mp h).1)
  rw [condExp_const hF] at ht hl
  exact ⟨integrable_condExp,(hl.and ht).mono fun _ h => abs_le.mpr h⟩

theorem test_project (hF : F ≤ mΩ) (hp : UnitVar μ p) (hq : UnitVar μ q)
    (hm : AEStronglyMeasurable[F] p μ) :
    (∫ ω, p ω * μ[q | F] ω ∂μ) = ∫ ω, p ω * q ω ∂μ :=
  Transverse.project_integral hF hm hq.int (hp.test hq.int) EventuallyEq.rfl

theorem swap (p q : Ω → ℝ) (μ : Measure Ω) :
    (∫ ω, p ω * q ω ∂μ) = ∫ ω, q ω * p ω ∂μ := by simp only [mul_comm]

theorem compare (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hq : UnitVar μ q)
    (hg : AEStronglyMeasurable[G] q μ) (hp : UnitVar μ p) (hf : AEStronglyMeasurable[F] p μ)
    (hd : AEStronglyMeasurable[F] (μ[p | G]) μ) :
    (∫ ω, p ω * μ[q | F] ω ∂μ) = ∫ ω, p ω * μ[μ[q | F] | G] ω ∂μ := by
  have hx := hq.project hF
  have hy := hp.project hG
  have hz := hx.project hG
  have h₁ : AEStronglyMeasurable[G] (μ[p | G]) μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have h₂ : AEStronglyMeasurable[G] (μ[μ[q | F] | G]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  calc
    _ = ∫ ω, p ω * q ω ∂μ := test_project hF hp hq hf
    _ = ∫ ω, q ω * p ω ∂μ := swap _ _ _
    _ = ∫ ω, q ω * μ[p | G] ω ∂μ := (test_project hG hq hp hg).symm
    _ = ∫ ω, μ[p | G] ω * q ω ∂μ := swap _ _ _
    _ = ∫ ω, μ[p | G] ω * μ[q | F] ω ∂μ := (test_project hF hy hq hd).symm
    _ = ∫ ω, μ[p | G] ω * μ[μ[q | F] | G] ω ∂μ := (test_project hG hy hx h₁).symm
    _ = ∫ ω, μ[μ[q | F] | G] ω * μ[p | G] ω ∂μ := swap _ _ _
    _ = ∫ ω, μ[μ[q | F] | G] ω * p ω ∂μ := test_project hG hz hp h₂
    _ = _ := swap _ _ _

end Peres.Direct.Projection
end
end PartProjectionDual

section PartProjectionLimit
noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Transverse
open scoped Topology
namespace Peres.Direct.Projection

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {q p r : Ω → ℝ}

theorem erase_limit (ℱ : Filtration ℕ mΩ) (hG : G ≤ mΩ)
    (hq : UnitVar μ q) (hg : AEStronglyMeasurable[G] q μ)
    (hv : ∀ᶠ j in atTop, AEStronglyMeasurable[⨆ i, ℱ i] (μ[slope μ ℱ q j | G]) μ) :
    AEStronglyMeasurable[G] (slopeLimit μ ℱ q) μ := by
  let F := ⨆ i, ℱ i
  have hF : F ≤ mΩ := iSup_le ℱ.le
  let P := slopeLimit μ ℱ q
  let Z := μ[P | G]
  let p := slope μ ℱ q
  have hx : UnitVar μ P := hq.project hF
  have hz : UnitVar μ Z := hx.project hG
  have hp (j) : UnitVar μ (p j) := hq.project (ℱ.le j)
  have he (j) : AEStronglyMeasurable[F] (p j) μ :=
    (stronglyMeasurable_condExp.mono (le_iSup (fun i => ℱ i) j)).aestronglyMeasurable
  have hint : Integrable (fun ω => P ω - Z ω) μ := hx.int.sub hz.int
  have hzero : ∀ᶠ j in atTop, (∫ ω, p j ω * (P ω - Z ω) ∂μ) = 0 := by
    filter_upwards [hv] with j hj
    simp only [mul_sub]
    rw [integral_sub ((hp j).test hx.int) ((hp j).test hz.int)]
    exact sub_eq_zero.mpr (compare hF hG hq hg (hp j) (he j) hj)
  have hlim : Tendsto (fun j => ∫ ω, p j ω * (P ω - Z ω) ∂μ) atTop
      (𝓝 (∫ ω, P ω * (P ω - Z ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |P ω - Z ω|)
      (fun j => ((hp j).test hint).aestronglyMeasurable) hint.abs
    · intro j
      filter_upwards [(hp j).bound] with ω hω
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hω
    · filter_upwards [ae_tendsto_slope μ ℱ q] with ω hω
      exact hω.mul tendsto_const_nhds
  have h₁ : (∫ ω, P ω * (P ω - Z ω) ∂μ) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hzero))
  have hm : AEStronglyMeasurable[G] Z μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have h₂ : (∫ ω, Z ω * (P ω - Z ω) ∂μ) = 0 := by
    simp only [mul_sub]
    rw [integral_sub (hz.test hx.int) (hz.test hz.int)]
    exact sub_eq_zero.mpr (test_project hG hz hx hm).symm
  have hs : Integrable (fun ω => (P ω - Z ω) * (P ω - Z ω)) μ := by
    simp only [sub_mul]
    exact (hx.test hint).sub (hz.test hint)
  have hd : (fun ω => (P ω - Z ω) * (P ω - Z ω)) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) hs).mp
    simp only [sub_mul]
    rw [integral_sub (hx.test hint) (hz.test hint), h₁, h₂, sub_zero]
  apply hm.congr
  filter_upwards [hd] with ω hω
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp hω)).symm

end Peres.Direct.Projection
end
end PartProjectionLimit

section PartProjectionMean
noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Transverse
open scoped Topology
namespace Peres.Direct.Projection

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {q p r : Ω → ℝ}

omit [IsFiniteMeasure μ] in
theorem finite_sum {ι : Type} {s : Finset ι} {u : ι → Ω → ℝ}
    (hu : ∀ i ∈ s, AEStronglyMeasurable[F] (u i) μ) :
    AEStronglyMeasurable[F] (∑ i ∈ s, u i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aestronglyMeasurable_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem erase_mean {ι : Type} {K : Finset ι} {pick : Ω → ι} {w : ι → Ω → ℝ}
    (S : LabelSections μ F G K pick w)
    (hq : UnitVar μ q) (hg : AEStronglyMeasurable[G] q μ) {H : MeasurableSpace Ω}
    (hv : ∀ k ∈ K, ∀ d : Ω → ℝ, StronglyMeasurable[S.G k] d →
      AEStronglyMeasurable[H] (w k * d) μ) :
    AEStronglyMeasurable[H] (μ[μ[q | F] | G]) μ := by
  classical
  obtain ⟨d,hd,hb,hs⟩ := S.exists_selected (v := μ[q | F]) EventuallyEq.rfl hg hq.bound
  let I := fun k => {x | pick x = k}.indicator (fun _ => (1:ℝ))
  have hi (k) : Integrable (I k) μ := (integrable_const _).indicator (S.F_le _ (S.label_meas k))
  have hm (k) : AEStronglyMeasurable[G] (d k) μ :=
    ((hd k).mono (S.exterior_le k)).aestronglyMeasurable
  have ht (k) : Integrable (I k * d k) μ :=
    (hi k).mul_bdd ((hm k).mono S.base_le)
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb k x))
  have he : μ[q | F] =ᵐ[μ] ∑ k ∈ K, I k * d k := by
    filter_upwards [hs] with x hx
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (pick x) hx.1]
    · simp [I,hx.2]
    · intro k _ hne
      simp [I,Ne.symm hne]
  have hw (k) : μ[I k * d k | G] =ᵐ[μ] w k * d k := by
    refine (condExp_mul_of_aestronglyMeasurable_right (hm k) (ht k) (hi k)).trans ?_
    exact (S.label_law k).symm.mul EventuallyEq.rfl
  have ha := condExp_finsetSum (s := K) (f := fun k => I k * d k) (fun k _ => ht k) G
  have hl : ∀ᵐ x ∂μ, ∀ k ∈ K, μ[I k * d k | G] x = (w k * d k) x :=
    (ae_ball_iff K.countable_toSet).mpr fun k _ => hw k
  apply (finite_sum (s := K) (u := fun k => w k * d k) (fun k hk => hv k hk _ (hd k))).congr
  symm
  refine (condExp_congr_ae (m := G) he).trans (ha.trans ?_)
  filter_upwards [hl] with x hx
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl hx

end Peres.Direct.Projection
end
end PartProjectionMean
end ArchiveErasure

section ArchiveSplineProjection
section PartSoftCompatible
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

set_option maxRecDepth 3500 in
def Nearby (i : ℕ) (k : Label) (j : ℕ) (k' : Label) :=
  dist (Splines.center i k) (Splines.center j k') ≤ 8 * stepSize i + 8 * stepSize j

set_option maxRecDepth 3500 in
def Compatible (W : Extra E m) : Prop :=
  ∀ ⦃i j⦄, start m ≤ i → i < j → ∀ ⦃k k'⦄, Nearby i k j k' → W.ext i k ≤ W.ext j k'

set_option maxRecDepth 3500 in
theorem plain_compatible (E : Extension D) (m : ℕ) : Compatible (plain E m) :=
  fun _ _ _ _ _ _ _ => le_rfl

set_option maxRecDepth 3500 in
theorem Compatible.lift (hc : Compatible W) (hw : Wide A.N m)
    (hi : start m ≤ i) (hij : i < j) (hn : Nearby i k j k') :
    (scheme hw W).ext i k ≤ (scheme hw W).ext j k' := by
  refine sup_le_sup (sup_le_sup (MeasurableSpace.comap_mono ?_) le_rfl) (hc hi hij hn)
  have he : Motion.pad m ≤ i := le_trans (Nat.le_succ _) hi
  have hs : Motion.earlier m i < Motion.earlier m j := by unfold Motion.earlier; omega
  apply Shell.info_mono A.h A.g.start A.u hs
  have ht := clip_dist 4 (Splines.center i k) (Splines.center j k')
  change dist (ctr i k).val (ctr j k').val ≤ 2 *
    dist (Splines.center i k) (Splines.center j k') at ht
  unfold Nearby at hn
  linarith only [ht,hn,magnified hw he,magnified hw (he.trans hij.le),step_pos i,step_pos j]

set_option maxRecDepth 3500 in
theorem nearby_of_weight {x : ℂ} (ha : 0 < weight i k x)
    (hb : dist x (Splines.center j k') ≤ 8 / 2 ^ j) : Nearby i k j k' := by
  have ht := dist_triangle_left (Splines.center i k) (Splines.center j k') x
  unfold Nearby
  have hh := ht.trans (add_le_add (dist_center_le ha) hb)
  simpa only [stepSize,one_mul,inv_pow,div_eq_mul_inv] using hh

set_option maxRecDepth 3500 in
theorem Compatible.visible_weight (hc : Compatible W) (hw : Wide A.N m)
    (hj : start m ≤ j) (k : Label) (d : Augmented E.Ω → ℝ)
    (hd : StronglyMeasurable[((scheme hw W).ext j k).comap Prod.fst] d) :
    AEStronglyMeasurable[⨆ i, filtration hw W i]
      ((fun v => weight j k (mark E v.1)) * d) (attach E).ν := by
  classical
  obtain ⟨f,hf,rfl⟩ := Measurable.exists_eq_measurable_comp
    (mY := (scheme hw W).ext j k) hd.measurable
  let g (l : Label) := if Nearby j k (j+1) l then f else (0 : E.Ω → ℝ)
  have hm (l : Label) : Measurable[(scheme hw W).ext (j+1) l] (g l) := by
    unfold g
    split
    · exact hf.mono (hc.lift hw hj (Nat.lt_succ_self j) ‹_›) le_rfl
    · exact measurable_const
  have hn := (scheme hw W).measurable_selected (j+1) g hm
  have ht : (scheme hw W).raw (j+1) ≤ ⨆ i, filtration hw W i :=
    le_iSup_of_le (j+1) (filter_late hw W (hj.trans (Nat.le_succ j))).ge
  have hu := (weight_contDiff j k).continuous.comp_aestronglyMeasurable (mark_visible hw W)
  apply (hu.mul (hn.stronglyMeasurable.mono ht).aestronglyMeasurable).congr
  filter_upwards [Splines.ae_location E.ν (mark_meas E)] with v hv
  change weight j k (mark E v.1) * g (v.2 (j+1)) v.1 = weight j k (mark E v.1) * f v.1
  rcases (weight_nonneg j k (mark E v.1)).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  · rw [show g (v.2 (j+1)) = f from ite_eq_left (nearby_of_weight he (hv _))]

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftCompatible

section PartSoftLabels
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

set_option maxRecDepth 3500 in
def level (m j : ℕ) := start m + (j - start m)

set_option maxRecDepth 3500 in
theorem level_eq (hj : start m ≤ j) : level m j = j := Nat.add_sub_of_le hj

set_option maxRecDepth 3500 in
def sections (hw : Wide A.N m) (W : Extra E m) (j : ℕ) :
    LabelSections (attach E).ν (filtration hw W j) (beforeLabels E.Ω)
      (labelsAt (level m j)) (fun w : Augmented E.Ω => w.2 (level m j))
      (fun k w => weight (level m j) k (mark E w.1)) :=
  (scheme hw W).labelSections E.ν (mark_meas E) labels_closed
    (Eventually.of_forall fun v => labels_cover (E.sample.x v)) (level m j)

set_option maxRecDepth 3500 in
theorem tilt_meas (E : Extension D) : Measurable E.sample.q :=
  measurable_subtype_coe.comp E.measurable.snd.snd

set_option maxRecDepth 3500 in
theorem tilt_base (E : Extension D) :
    AEStronglyMeasurable[beforeLabels E.Ω] (attach E).sample.q (attach E).ν :=
  ((tilt_meas E).comp (show Measurable[beforeLabels E.Ω] (@Prod.fst E.Ω (ℕ → Label)) from
    Measurable.of_comap_le le_rfl)).aestronglyMeasurable

set_option maxRecDepth 3500 in
theorem tilt_unit (E : Extension D) : Projection.UnitVar E.ν E.sample.q := by
  have he : ∀ᵐ ω ∂E.ν, |E.sample.q ω| ≤ 1 :=
    E.sample.q_bound.mono fun _ h => h.trans (by norm_num)
  exact ⟨Integrable.of_bound (tilt_meas E).aestronglyMeasurable 1
    (he.mono fun _ h => (Real.norm_eq_abs _).trans_le h),he⟩

set_option maxRecDepth 3500 in
theorem Compatible.erase (hc : Compatible W) (hw : Wide A.N m) :
    AEStronglyMeasurable[beforeLabels E.Ω]
      (slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q) (attach E).ν := by
  apply Projection.erase_limit (Ω := (attach E).Ω) (mΩ := (attach E).meas)
    (μ := (attach E).ν) (filtration hw W) beforeLabels_le (tilt_unit (attach E)) (tilt_base E)
  refine Eventually.of_forall fun j => Projection.erase_mean (sections hw W j)
    (tilt_unit (attach E)) (tilt_base E) ?_
  intro k _ d hd
  exact hc.visible_weight hw (Nat.le_add_right _ (j - start m)) k d hd

set_option maxRecDepth 3500 in
theorem end_bound (hw : Wide A.N m) (W : Extra E m) :
    ∀ᵐ ω ∂(attach E).ν, |slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q ω| ≤ 1 :=
  ae_slopeLimit_bound _ _ _ zero_le_one (tilt_unit (attach E)).bound

set_option maxRecDepth 3500 in
def Compatible.labels (hc : Compatible W) (hw : Wide A.N m) :
    Transverse.Labels (attach E).ν (slope (attach E).ν (filtration hw W) (attach E).sample.q)
      (slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q) :=
  Labels.ofSections (sections hw W) (slope_ae_eq_condExp _ _ _) (hc.erase hw) (end_bound hw W)

set_option maxRecDepth 3500 in
theorem Compatible.d_local (hc : Compatible W) (hw : Wide A.N m) (j : ℕ) (k : Label) :
    StronglyMeasurable[((scheme hw W).ext (level m j) k).comap Prod.fst]
      ((hc.labels hw).d j k) :=
  Labels.ofSections_exterior (sections hw W) (slope_ae_eq_condExp _ _ _)
    (hc.erase hw) (end_bound hw W) j k

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftLabels
end ArchiveSplineProjection

section ArchiveSplineCorrection
section PartSoftCoarse
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

set_option maxRecDepth 3500 in
def Ready (m j : ℕ) := start m + Motion.pad m ≤ j

set_option maxRecDepth 3500 in
theorem ready_late (m : ℕ) : ∀ᶠ j in atTop, Ready m j :=
  eventually_ge_atTop _

set_option maxRecDepth 3500 in
theorem Ready.late (hj : Ready m j) : start m ≤ j :=
  le_trans (Nat.le_add_right _ _) hj

set_option maxRecDepth 3500 in
theorem Ready.old (hj : Ready m j) : start m ≤ j - Motion.pad m :=
  Nat.le_sub_of_add_le hj

set_option maxRecDepth 3500 in
theorem Ready.add (hj : Ready m j) : j - Motion.pad m + Motion.pad m = j :=
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hj)

set_option maxRecDepth 3500 in
theorem Ready.before (hj : Ready m j) : j - Motion.pad m < j := by
  have he := hj.add
  unfold Motion.pad at *
  omega

set_option maxRecDepth 3500 in
theorem Ready.near (hj : Ready m j) (k : Label) :
    Nearby (j-Motion.pad m) (coarse (Motion.pad m) k) j k := by
  have hu := center_coarse_le (Motion.pad m) (j-Motion.pad m) k
  rw [hj.add,dist_comm, div_eq_mul_inv,←inv_pow,←one_div] at hu
  change _ ≤ 2 * stepSize (j-Motion.pad m) at hu
  unfold Nearby
  linarith only [hu,step_pos (j-Motion.pad m),step_pos j]

set_option maxRecDepth 3500 in
theorem pad_big (m : ℕ) : (9:ℝ) ≤ 2 ^ Motion.pad m :=
  (show (9:ℝ) ≤ 2^4 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (show 4 ≤ Motion.pad m by unfold Motion.pad; omega))

set_option maxRecDepth 3500 in
theorem Ready.image (hj : Ready m j) (hk : k ∈ labelsAt j) :
    coarse (Motion.pad m) k ∈ labelsAt (j-Motion.pad m) :=
  coarse_relevant bounded (by norm_num) (pad_big m) (by rw [hj.add]; exact hk)

set_option maxRecDepth 3500 in
def region (m j : ℕ) (k : Label) :=
  closedBall (Splines.center j k) ((2:ℝ)^Motion.pad m / 2^j)

set_option maxRecDepth 3500 in
def inside (E : Extension D) (m j : ℕ) (k : Label) := mark E ⁻¹' region m j k

set_option maxRecDepth 3500 in
theorem inside_meas (E : Extension D) (m j : ℕ) (k : Label) :
    MeasurableSet (inside E m j k) :=
  isClosed_closedBall.measurableSet.preimage (mark_meas E)

set_option maxRecDepth 3500 in
theorem Ready.covers (hj : Ready m j) (k : Label) {z : ℂ} (hz : z ∈ region m j k) :
    1 ≤ coarse_cover.choose * weight (j-Motion.pad m) (coarse (Motion.pad m) k) z :=
  coarse_cover.choose_spec.2 _ _ le_rfl _ _ z (by rw [hj.add]; exact hz)

set_option maxRecDepth 3500 in
theorem Compatible.exists_d (hc : Compatible W) (hw : Wide A.N m) (j : ℕ) (k : Label) :
    ∃ d : E.Ω → ℝ, Measurable[(scheme hw W).ext (level m j) k] d ∧
      (hc.labels hw).d j k = d ∘ Prod.fst :=
  Measurable.exists_eq_measurable_comp (mY := (scheme hw W).ext (level m j) k)
    (hc.d_local hw j k).measurable

set_option maxRecDepth 3500 in
def Compatible.angle (hc : Compatible W) (hw : Wide A.N m) (j : ℕ) (k : Label) :=
  (hc.exists_d hw (j-Motion.pad m) (coarse (Motion.pad m) k)).choose

set_option maxRecDepth 3500 in
theorem Compatible.angle_meas (hc : Compatible W) (hw : Wide A.N m) (hj : Ready m j) (k : Label) :
    Measurable[(scheme hw W).ext j k] (hc.angle hw j k) := by
  have he := (hc.exists_d hw (j-Motion.pad m) (coarse (Motion.pad m) k)).choose_spec.1
  refine he.mono ?_ le_rfl
  rw [level_eq hj.old]
  exact hc.lift hw hj.old hj.before (hj.near k)

set_option maxRecDepth 3500 in
theorem Compatible.angle_bound (hc : Compatible W) (hw : Wide A.N m) (j : ℕ) (k : Label) (v : E.Ω) :
    |hc.angle hw j k v| ≤ 1 := by
  have he := (hc.exists_d hw (j-Motion.pad m) (coarse (Motion.pad m) k)).choose_spec.2
  have hb := (hc.labels hw).d_bound (j-Motion.pad m) (coarse (Motion.pad m) k)
    ((v,fun _ => (0,0)) : Augmented E.Ω)
  rw [he] at hb
  exact hb

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftCoarse

section PartSoftResponse
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

set_option maxRecDepth 3500 in
theorem forget (E : Extension D) :
    MeasurePreserving (@Prod.fst E.Ω (ℕ → Label)) (attach E).ν E.ν :=
  Splines.measurePreserving_fst E.ν (mark_meas E)

set_option maxRecDepth 3500 in
theorem forget_integral (E : Extension D) {f : E.Ω → ℝ} (hf : AEStronglyMeasurable f E.ν) :
    (∫ v : Augmented E.Ω, f v.1 ∂(attach E).ν) = ∫ x, f x ∂E.ν := by
  have he := (forget E).map_eq
  exact (integral_map (forget E).measurable.aemeasurable (f := f) (by rw [he]; exact hf)).symm.trans
    (by rw [he])

set_option maxRecDepth 3500 in
structure Response (E : Extension D) (m : ℕ) where
  r : Bool → ℕ → Label → E.Ω → ℝ
  measurable : ∀ c j k, Measurable (r c j k)
  support : ∀ c j k v, v ∉ inside E m j k → r c j k v = 0
  square : ∀ j k, Integrable (fun v => r true j k v ^ 2 + r false j k v ^ 2) E.ν

namespace Response
variable (T : Response E m) (hc : Compatible W) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
def power (j : ℕ) (k : Label) (v : E.Ω) := T.r true j k v ^ 2 + T.r false j k v ^ 2

set_option maxRecDepth 3500 in
def total (j : ℕ) := ∑ k ∈ labelsAt j, ∫ v, T.power j k v ∂E.ν

set_option maxRecDepth 3500 in
def lift (c : Bool) (j : ℕ) (k : Label) (v : Augmented E.Ω) := T.r c j k v.1

set_option maxRecDepth 3500 in
def correction :
    Correction (attach E).ν (slope (attach E).ν (filtration hw W) (attach E).sample.q)
      (slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q) where
  labels := hc.labels hw
  lag := Motion.pad m
  coarse := fun _ => coarse (Motion.pad m)
  disk := inside (attach E) m
  disk_meas := inside_meas _ _
  M := coarse_cover.choose
  M_nonneg := coarse_cover.choose_spec.1.le
  N := 4 ^ Motion.pad m
  maps := by
    filter_upwards [ready_late m] with j hj
    change ∀ k ∈ labelsAt (level m j), coarse (Motion.pad m) k ∈
      labelsAt (level m (j-Motion.pad m))
    rw [level_eq hj.late,level_eq hj.old]
    exact fun _ hk => hj.image hk
  fibres := by
    refine Eventually.of_forall fun j l _ => ?_
    have hf := coarse_fibres (Motion.pad m) (labelsAt (level m j)) l
    convert! hf using 3
  cover := by
    filter_upwards [ready_late m] with j hj
    intro k _ x hx
    change 1 ≤ coarse_cover.choose * weight (level m (j-Motion.pad m))
      (coarse (Motion.pad m) k) (mark E x.1)
    rw [level_eq hj.old]
    exact hj.covers k hx
  Rh := T.lift true
  Rg := T.lift false
  square_integrable := Eventually.of_forall fun j k _ =>
    ((forget E).integrable_comp_of_integrable (T.square j k)).integrableOn

set_option maxRecDepth 3500 in
theorem energy (hj : start m ≤ j) :
    (T.correction hc hw).fieldEnergy j = T.total j := by
  change (∑ k ∈ labelsAt (level m j), ∫ v : Augmented E.Ω in inside (attach E) m j k,
    T.power j k v.1 ∂(attach E).ν) = _
  rw [level_eq hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←forget_integral E (show AEStronglyMeasurable (T.power j k) E.ν from
    (T.square j k).aestronglyMeasurable)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
  have hz : v.1 ∉ inside E m j k := hv
  simp [power,T.support _ j k v.1 hz]

set_option maxRecDepth 3500 in
theorem angle_eq (j : ℕ) (k : Label) :
    (T.correction hc hw).coarseSlope j k = hc.angle hw j k ∘ Prod.fst :=
  (hc.exists_d hw (j-Motion.pad m) (coarse (Motion.pad m) k)).choose_spec.2

end Response

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftResponse

section PartSoftHistories
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

variable {R : Pre E} {hL : 0 ≤ L} {hc : Compatible W} {T : Response E m}

set_option maxRecDepth 3500 in
theorem measurable_before {ρ : Measure E.Ω} [IsFiniteMeasure ρ]
    {f : E.Ω → ℝ} (hf : AEStronglyMeasurable f ρ) :
    AEStronglyMeasurable[beforeLabels E.Ω] (f ∘ Prod.fst) (Splines.extend ρ (mark_meas E)) := by
  refine ⟨hf.mk f ∘ Prod.fst,
    hf.stronglyMeasurable_mk.comp_measurable (Measurable.of_comap_le le_rfl),?_⟩
  exact (Splines.measurePreserving_fst ρ (mark_meas E)).quasiMeasurePreserving.ae hf.ae_eq_mk

set_option maxRecDepth 3500 in
def Compatible.paths (hc : Compatible W) (hw : Wide A.N m) (j : ℕ) :
    Histories (hc.labels hw) j :=
  Histories.ofSections (sections hw W) (slope_ae_eq_condExp _ _ _) (hc.erase hw)
    (end_bound hw W) j

set_option maxRecDepth 3500 in
theorem Compatible.law (hc : Compatible W) (hw : Wide A.N m) (j : ℕ)
    (ρ : Measure E.Ω) [IsFiniteMeasure ρ] :
    (hc.paths hw j).Law (Splines.extend ρ (mark_meas E)) where
  supported := ae_ancestors ρ (mark_meas E) labels_closed
    (Eventually.of_forall fun v => labels_cover (E.sample.x v)) (level m j)
  conditional k _ i _ := current_earlier_law ρ (mark_meas E) (level m j) k i

set_option maxRecDepth 3500 in
theorem Compatible.raw (hc : Compatible W) (hw : Wide A.N m) (j : ℕ)
    (k : Label) (hk : k ∈ labelsAt (level m j)) (t : (hc.paths hw j).ι)
    (ht : t ∈ (hc.paths hw j).I k) :
    RawSections (filtration hw W j) (((scheme hw W).ext (level m j) k).comap Prod.fst)
      ((hc.paths hw j).atom k t) :=
  Histories.ofSections_raw (sections hw W) (slope_ae_eq_condExp _ _ _) (hc.erase hw)
    (end_bound hw W) j k hk t ht

set_option maxRecDepth 3500 in
def localField (E : Extension D) (m : ℕ) (c : Bool) (j : ℕ) (k : Label) (v : E.Ω) :=
  retainedValue A.u c (E.sample.base v) m j (mark E v) (Splines.center j k)

set_option maxRecDepth 3500 in
theorem localField_int (E : Extension D) (m : ℕ) (c : Bool) (j : ℕ) (k : Label) :
    Integrable (localField E m c j k) E.ν :=
  FixedDepth.retained_integrable A.g A.h A.hl A.hj (sample_meas E)
    E.sample.dominated A.u c m j (mark_meas E) measurable_const

set_option maxRecDepth 3500 in
def Laws.step (U : Laws R hw W) (hL : 0 ≤ L) (j : ℕ) :
    Level (attach E).ν ((U.signed hL).density j) (reading (attach E) m false j)
      (slope (attach E).ν (filtration hw W) (attach E).sample.q j)
      (reading (attach E) m true j)
      (slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q) where
  F := filtration hw W j
  le := (filtration hw W).le j
  m_meas := ((U.signed hL).adapted j).aestronglyMeasurable
  m_int := (U.signed hL).integrable j
  G := (route E).fieldData (filtration hw W) m false j
  H := (route E).fieldData (filtration hw W) m true j
  projection := slope_ae_eq_condExp _ _ _ _

set_option maxRecDepth 3500 in
def liftedLaws (R : Pre E) (n : ℕ) := Splines.extend (R.seq n) (mark_meas E)

set_option maxRecDepth 3500 in
theorem Response.dom (T : Response E m) (c : Bool) (j : ℕ) (k : Label)
    (v : Augmented E.Ω) :
    |T.lift c j k v| ≤ (inside (attach E) m j k).indicator (fun z => |T.lift c j k z|) v := by
  by_cases hv : v ∈ inside (attach E) m j k
  · exact (indicator_of_mem hv (fun z => |T.lift c j k z|)).ge
  · refine le_trans (b := 0) ?_ (indicator_of_notMem hv (fun z => |T.lift c j k z|)).ge
    simp [Response.lift,T.support c j k v.1 hv]

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftHistories

section PartSoftExpansion
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

variable {R : Pre E} {hL : 0 ≤ L} {hc : Compatible W} {T : Response E m}

set_option maxRecDepth 3500 in
theorem field_selected (hc : Compatible W) (hw : Wide A.N m) (hj : start m ≤ j) (c : Bool)
    (w : Augmented E.Ω) :
    (route E).exterior m c j w = localField E m c j ((hc.labels hw).pick j w) w.1 := by
  change _ = localField E m c j (w.2 (level m j)) w.1
  rw [level_eq hj]
  rfl

set_option maxRecDepth 3500 in
theorem Response.meas (T : Response E m) (c : Bool) (j : ℕ) (k : Label) :
    Measurable (T.lift c j k) := (T.measurable c j k).comp measurable_fst

set_option maxRecDepth 3500 in
def Laws.view (U : Laws R hw W) (hL : 0 ≤ L) (T : Response E m)
    (hc : Compatible W) (j : ℕ) (hj : start m ≤ j) :
    HistoryExpansion (T.correction hc hw) j (U.step hL j) (liftedLaws R)
      (fun n => quantity E n ∘ Prod.fst) where
  paths := hc.paths hw j
  markedLaw := hc.law hw j E.ν
  prelaw n := hc.law hw j (R.seq n)
  finite n := inferInstanceAs (IsFiniteMeasure (Splines.extend (R.seq n) (mark_meas E)))
  M_meas n := measurable_before (E := E) (R.moment hL n).1.aestronglyMeasurable
  M_int n := (Splines.measurePreserving_fst (R.seq n) (mark_meas E)).integrable_comp_of_integrable
    (R.moment hL n).1
  G k := localField E m false j k ∘ Prod.fst
  H k := localField E m true j k ∘ Prod.fst
  G_meas k _ := measurable_before (E := E) (localField_int E m false j k).aestronglyMeasurable
  H_meas k _ := measurable_before (E := E) (localField_int E m true j k).aestronglyMeasurable
  G_eq := Eventually.of_forall (field_selected hc hw hj false)
  H_eq := Eventually.of_forall (field_selected hc hw hj true)
  rG k := T.lift false j k
  rH k := T.lift true j k
  rG_meas k _ := (T.meas _ j k).aestronglyMeasurable
  rH_meas k _ := (T.meas _ j k).aestronglyMeasurable
  rG_bound k _ := Eventually.of_forall (T.dom _ j k)
  rH_bound k _ := Eventually.of_forall (T.dom _ j k)
  norm_meas k _ := ((continuous_abs.measurable.comp (T.meas true j k)).add
    (continuous_abs.measurable.comp (T.meas false j k))).aestronglyMeasurable

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftExpansion

section PartRotatedSections
noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Transverse
open scoped Topology
namespace Peres.Direct.Projection

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → ℝ}

variable {a : ℕ → Ω → ℝ} {j : ℕ} {m g h : Ω → ℝ} {D : Correction μ a p}
    {E : Level μ m g (a j) h p} {ν : ℕ → Measure Ω} {M : ℕ → Ω → ℝ}

set_option maxRecDepth 3500 in
def GoodTests (A : HistoryExpansion D j E ν M) (H : D.labels.ι → MeasurableSpace Ω) :=
  ∀ k ∈ D.labels.K j, ∀ Y : Ω → ℝ, StronglyMeasurable[H k] Y → (∀ x, |Y x| ≤ 1) →
    Tendsto (fun n => ∫ x, Y x * D.labels.w j k x * M n x ∂ν n) atTop
      (𝓝 (∫ x, Rotation.test (Y x) (D.labels.w j k x) (p x) (D.coarseSlope j k x)
        (A.H k x) (A.G k x) (A.R k x) ∂μ))

omit [IsFiniteMeasure μ] in
set_option maxRecDepth 3500 in
theorem lift_tests (A : HistoryExpansion D j E ν M)
    {H : D.labels.ι → MeasurableSpace Ω} (hle : ∀ k, H k ≤ D.labels.base)
    (hs : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k, RawSections E.F (H k) (A.paths.atom k i))
    (hr : GoodTests A H)
    (φ : Ω → ℝ) (hm : Measurable[E.F] φ) (hb : ∀ x, |φ x| ≤ 1) :
    Nonempty (A.Lift φ) := by
  classical
  have hex (k : D.labels.ι) (i : A.paths.ι) :
      ∃ Y : Ω → ℝ, StronglyMeasurable[H k] Y ∧ (∀ x, |Y x| ≤ 1) ∧
        (k ∈ D.labels.K j → i ∈ A.paths.I k → Set.EqOn φ Y (A.paths.atom k i)) := by
    by_cases h : k ∈ D.labels.K j ∧ i ∈ A.paths.I k
    · obtain ⟨Y,hy,hb,he⟩ := (hs k h.1 i h.2).bounded_test hm hb
      exact ⟨Y,hy,hb,fun _ _ => he⟩
    · exact ⟨fun _ => 0,stronglyMeasurable_const,fun _ => by simp,
        fun hk hi => (h ⟨hk,hi⟩).elim⟩
  choose Y hy hbound he using hex
  have recover (ρ : Measure Ω) (hl : A.paths.Law ρ) :
      ∀ᵐ x ∂ρ, φ x = Y (D.labels.pick j x) (A.paths.prior x) x := by
    filter_upwards [hl.supported] with x hx
    exact he _ _ hx.1 hx.2 ⟨rfl,rfl⟩
  exact ⟨{
    Y := Y
    bounded := fun k _ i _ => hbound k i
    measurable := fun k _ i _ => (hy k i).mono (hle k)
    marked := recover _ A.markedLaw
    approx := fun n => recover _ (A.prelaw n)
    rotation := fun k hk i _ => hr k hk (Y k i) (hy k i) (hbound k i) }⟩

end Peres.Direct.Projection
end
end PartRotatedSections
end ArchiveSplineCorrection
