import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage14
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage09
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage13
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.RotationLimit
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage11
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Annuli
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage12

section ArchiveMarkedLimit
section PartWorldRegular

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Center.Push

theorem grid_diffuse (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hb : 40 ≤ b) (hj : Full b h g.start P) :
    Diffuse (π P) (H N) := by
  filter_upwards [eventually_ge_atTop N] with n hn
  intro v w hne
  have he : enter (GridMark.site n v) ≠ enter (GridMark.site n w) := by
    intro ht
    have hu := congrArg Subtype.val ht
    change (grid (resolution n)).center v = (grid (resolution n)).center w at hu
    exact hne (Frame.Grid.injective (resolution_pos n) hu)
  change NullSingletonClass ((π P).map (Push.difference n (enter (GridMark.site n v))
    (enter (GridMark.site n w))))
  exact Push.diffuse g h hl hb hj hn he

theorem clip_inner {y : ℂ} (hy : ‖y‖ ≤ 3) : (clip 4 y).val = y := by
  have he : ‖y‖ ≤ ((4:ℕ):ℝ) := hy.trans (by norm_num)
  exact congrArg Subtype.val (clip_eq (K := 4) ⟨y,(Complex.abs_re_le_norm _).trans he,
    (Complex.abs_im_le_norm _).trans he⟩)

theorem outer_shifts (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hb : 40 ≤ b) (hj : Full b h g.start P) :
    Macroscopic.OuterShifts (π P) (H N) (G N) := by
  intro L _
  let t := -(3*L+10)
  refine ⟨_,translate_meas h g.start belt t,translate_ac g h hl hb belt_bump hj t,?_⟩
  filter_upwards [field_shift g h hl hb belt_bump hj t] with v hv
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨?_,?_,?_⟩
  · funext y
    have he := congrArg Prod.snd (hv n hn y)
    exact he
  · intro y hy
    rw [mem_closedBall,dist_zero_right] at hy
    have he := congrArg Prod.fst (hv n hn y)
    rw [clip_inner (hy.trans (by norm_num)),belt_core g h hn hy] at he
    simp only [mul_zero,add_zero] at he
    exact he
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hy
    rw [mem_closedBall,dist_zero_right] at h₁
    rw [mem_ball,dist_zero_right,not_lt] at h₂
    have he := congrArg Prod.fst (hv n hn y)
    rw [clip_inner h₁,belt_band g h hn h₂ h₁] at he
    simp only [mul_one,t] at he
    rw [sub_eq_add_neg]
    exact he

end Smooth
end Peres.Direct
end
end PartWorldRegular

section PartWorldSetup

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

structure Setup where
  B : ℝ
  M : ℝ
  N : ℕ
  h : Kernel Radial.density B
  hl : Window.Regular Radial.density M
  g : Geometry 4 40 N 1
  P : ProbabilityMeasure (World N)
  hj : Full 40 h g.start P
  u : ℝ
  hu : deviation N u = 0

theorem setup_exists : Nonempty Setup := by
  obtain ⟨B,h⟩ := Radial.density_kernel
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  obtain ⟨N,hN,hs⟩ := onset zero_lt_one
  have g : Geometry 4 40 N 1 := ⟨hN,by norm_num,hs⟩
  obtain ⟨P,hP⟩ := world_exists g h hl
  obtain ⟨u,hu⟩ := root_exists g
  exact ⟨⟨B,M,N,h,hl,g,P,hP,u,hu⟩⟩

def fixed : Setup := Classical.choice setup_exists

namespace Setup
variable (A : Setup)

def Y : Circles (π A.P) := centers A.g A.h A.hl A.hj A.hu

abbrev Mark (L : ℝ) := Limit (π A.P) (H A.N) (G A.N) L

abbrev mass {L : ℝ} (D : A.Mark L) :=
  ((D.law : Measure (Raw (World A.N))) GridMark.interior).toReal

theorem positive_limit (hp : Peres.Problem) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D : A.Mark L, 0 < A.mass D := by
  have hb := on_world hp A.g A.h A.hj
  have hm := mesh_ae A.g A.h A.hl A.hj
  obtain ⟨L,hL,D,hpos⟩ := mesh_localized (P := A.P) hb hm
    (outer_shifts A.g A.h A.hl le_rfl A.hj)
  exact ⟨L,hL,D,ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)⟩

theorem frames (hp : Peres.Problem) {L : ℝ} (hL : 0 ≤ L) (D : A.Mark L)
    (E : Extension D) : Nonempty (LocalFrames A.Y.fields E.sample ℂ) :=
  mesh_frames (P := A.P) (process A.g A.h A.hl A.hj A.hu) (on_world hp A.g A.h A.hj)
    (mesh_ae A.g A.h A.hl A.hj) (grid_diffuse A.g A.h A.hl le_rfl A.hj) hL D E

theorem positive_frames (hp : Peres.Problem) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D : A.Mark L, 0 < A.mass D ∧
      ∀ E : Extension D, Nonempty (LocalFrames A.Y.fields E.sample ℂ) := by
  obtain ⟨L,hL,D,hpos⟩ := A.positive_limit hp
  exact ⟨L,hL,D,hpos,A.frames hp hL D⟩

end Setup

end Smooth
end Peres.Direct
end
end PartWorldSetup

section PartWorldExit

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

namespace Setup
variable (A : Setup)

set_option maxRecDepth 3000 in
def tolerance {L : ℝ} (D : A.Mark L) := A.Y.fields.τ / 10 / 2 * A.mass D / 2

set_option maxRecDepth 3000 in
theorem tolerance_pos {L : ℝ} (D : A.Mark L) (hp : 0 < A.mass D) :
    0 < A.tolerance D := by
  have ht : 0 < A.Y.fields.τ := CircleObservations.τ_pos A.Y.fields
  unfold tolerance
  positivity

set_option maxRecDepth 3000 in
theorem no_resolution {L : ℝ} (D : A.Mark L) (hp : 0 < A.mass D) (E : Extension D)
    (F : LocalFrames A.Y.fields E.sample ℂ) (a : ℕ) :
    IsEmpty (Resolution A.Y.fields E.sample a (A.tolerance D)) := by
  have ht : 0 < A.Y.fields.τ := CircleObservations.τ_pos A.Y.fields
  have hm : 0 < A.Y.fields.τ / 10 / 2 * A.mass D := by positivity
  constructor
  intro d
  have hb := d.bound F (A.tolerance_pos D hp).le
  rw [E.mass] at hb
  exact (half_lt_self hm).not_ge hb

set_option maxRecDepth 3000 in
def LastStep : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ D : A.Mark L, 0 < A.mass D →
    ∃ (E : Extension D) (a : ℕ), Nonempty (Resolution A.Y.fields E.sample a (A.tolerance D))

set_option maxRecDepth 3000 in
theorem refute (h : A.LastStep) : ¬ Peres.Problem := by
  intro hp
  obtain ⟨L,hL,D,hpos,hh⟩ := A.positive_frames hp
  obtain ⟨E,a,⟨d⟩⟩ := h L hL D hpos
  obtain ⟨F⟩ := hh E
  exact (A.no_resolution D hpos E F a).false d

end Setup

set_option maxRecDepth 3000 in
theorem localized_of_problem (hp : Peres.Problem) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D : fixed.Mark L, 0 < fixed.mass D ∧
      ∀ E : Extension D, Nonempty (LocalFrames fixed.Y.fields E.sample ℂ) :=
  fixed.positive_frames hp

set_option maxRecDepth 3000 in
theorem refute_of_resolution (h : fixed.LastStep) : ¬ Peres.Problem :=
  fixed.refute h

end Smooth
end Peres.Direct
end
end PartWorldExit
end ArchiveMarkedLimit

section ArchiveFiniteStationarity
section PartActiveClip
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Active

variable {Ω I J K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ} {L : ℝ} [Fintype I]

def row (x : Bool × I → Ω → ℝ) (c : Bool) (ω : Ω) (i : I) := x (c,i) ω

def value (P : PathFamily I) (L : ℝ) (v : ℝ × (Bool × I → ℝ)) :=
  Rotation.clip L (P.threshold (fun i => v.2 (true,i)) (fun i => v.2 (false,i)) v.1)

theorem value_meas (P : PathFamily I) (L : ℝ) : Measurable (value P L) := by
  let e (b : Bool) (v : ℝ × (Bool × I → ℝ)) := fun i => v.2 (b,i)
  have he (b) : Measurable (e b) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp measurable_snd
  exact measurable_const.max ((P.measurable_threshold (he true) (he false) measurable_fst).min
    measurable_const)

omit [Fintype I] in
theorem value_le (P : PathFamily I) (hL : 0 ≤ L) (v : ℝ × (Bool × I → ℝ)) :
    |value P L v| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

def speed (a r : Bool × I → Ω → ℝ) (d : ℝ) (z : Ω × ℝ) :=
  ‖row (velocity a r d) true z.1‖₊ + ‖row (velocity a r d) false z.1‖₊

theorem speed_integrable (h : Pairings μ Z U x a r C) (d : ℝ) :
    Integrable (fun z => (speed a r d z : ℝ)) (μ.prod apertureLaw) := by
  have hi (c : Bool) : Integrable (row (velocity a r d) c) μ :=
    integrable_pi_iff.mpr fun i => ((h.vel d (c,i)).lp h.joint).integrable (by norm_num)
  exact measurePreserving_fst.integrable_comp_of_integrable
    ((hi true).norm.add (hi false).norm)

omit [MeasurableSpace Ω] in
theorem value_lip (P : PathFamily I) (L d : ℝ) (x a r : Bool × I → Ω → ℝ)
    (z : Ω × ℝ) (hz : z.2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    LipschitzWith (speed a r d z) (fun t => value P L (z.2,grid x a r d t z)) := by
  have hl (c : Bool) := vector_lip (row x c z.1) (row (velocity a r d) c z.1)
  have hp := ((Rotation.threshold_lipschitz P z.2 (hl true) (hl false)).min_const L).const_max (-L)
  have hb : ‖z.2‖₊ ≤ 1 := by
    change ‖z.2‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact hp.weaken (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hb))

def chosen (P : PathFamily I) (L : ℝ) (x a r : Bool × I → Ω → ℝ) (d : ℝ) (z : Ω × ℝ) :=
  Rotation.selectedVelocity P z.2 L (row x true z.1) (row x false z.1)
    (row (velocity a r d) true z.1) (row (velocity a r d) false z.1)

omit [MeasurableSpace Ω] in
theorem value_derivative (P : PathFamily I) (hL : 0 ≤ L) (d : ℝ) (x a r : Bool × I → Ω → ℝ)
    (z : Ω × ℝ) (hz : Rotation.Regular P z.2 L (row x true z.1) (row x false z.1)) :
    HasDerivAt (fun t => value P L (z.2,grid x a r d t z)) (chosen P L x a r d z) 0 := by
  let f (c : Bool) (t : ℝ) (i : I) := grid x a r d t z (c,i)
  have he (c : Bool) : f c 0 = row x c z.1 := by ext; simp [f,row,grid]
  have hd (c : Bool) (i : I) : HasDerivAt (fun t => f c t i)
      (row (velocity a r d) c z.1 i) 0 := by
    simpa [f,grid,row] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (velocity a r d (c,i) z.1)).const_add (x (c,i) z.1)
  have ht := Rotation.hasDerivAt_clipped P z.2 L hL (h := f true) (g := f false)
    (hd true) (hd false) (by rwa [he,he])
  rw [he,he] at ht
  exact ht

end Peres.Direct.Active
end
end PartActiveClip

section PartActiveSymmetry
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Active

variable {Ω I J K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ} {L : ℝ} [Fintype I]

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem avoid {h g : Ω → ℝ} (hh : Measurable h) (hg : Measurable g)
    (hn : ∀ᵐ ω ∂μ, g ω ≠ 0) (c : ℝ) :
    ∀ᵐ z ∂μ.prod apertureLaw, h z.1 - z.2 * |g z.1| ≠ c := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hn] with ω hω
    have he : ∀ᵐ b ∂apertureLaw, b ≠ (h ω - c) / |g ω| := by rw [ae_iff]; simp
    filter_upwards [he] with b hb hf
    apply hb
    rw [eq_div_iff (abs_ne_zero.mpr hω)]
    change h ω - b * |g ω| = c at hf
    linarith
  · exact (measurableSet_eq_fun
      ((hh.comp measurable_fst).sub (measurable_snd.mul
        (continuous_abs.measurable.comp (hg.comp measurable_fst)))) measurable_const).compl

def Admissible (μ : Measure Ω) (x : Bool × I → Ω → ℝ) : Prop :=
  (∀ i j, i ≠ j → NullSingletonClass (μ.map (x (true,i) - x (true,j)))) ∧
  (∀ i, ∀ᵐ ω ∂μ, x (false,i) ω ≠ 0)

omit [IsProbabilityMeasure μ] in
theorem regular (h : Pairings μ Z U x a r C) (P : PathFamily I)
    (hL : 0 ≤ L) (hx : Admissible μ x) :
    ∀ᵐ z ∂μ.prod apertureLaw, Rotation.Regular P z.2 L (row x true z.1) (row x false z.1) := by
  have hm (p : Bool × I) := (h.field p).measurable h.meas
  have hr (c) : Measurable (row x c) := measurable_pi_iff.mpr fun i => hm (c,i)
  have he := ae_apertureScore_injective_of_diffuse μ (hr true) (hr false) hx.1
  have hz : ∀ᵐ z ∂μ.prod apertureLaw, ∀ i, x (false,i) z.1 ≠ 0 :=
    ae_all_iff.mpr fun i => measurePreserving_fst.quasiMeasurePreserving.ae (hx.2 i)
  have hu (b : ℝ) : ∀ᵐ z ∂μ.prod apertureLaw, ∀ i,
      x (true,i) z.1 - z.2 * |x (false,i) z.1| ≠ b :=
    ae_all_iff.mpr fun i => avoid (hm (true,i)) (hm (false,i)) (hx.2 i) b
  filter_upwards [he,hz,hu L,hu (-L)] with z h₁ h₂ h₃ h₄
  refine ⟨h₁,h₂ _,?_⟩
  rw [P.threshold_eq_critical,Ne,abs_eq hL]
  exact not_or.mpr ⟨h₃ _,h₄ _⟩

theorem stationary (h : Pairings μ Z U x a r C) (P : PathFamily I)
    (hL : 0 ≤ L) (hx : Admissible μ x) (d : ℝ)
    {Y : Ω × ℝ → ℝ} (hy : Measurable[info U] Y) {M : ℝ≥0}
    (hY : ∀ z, |Y z| ≤ (M:ℝ)) :
    Integrable (fun z => Y z * chosen P L x a r d z) (μ.prod apertureLaw) ∧
      (∫ z, Y z * chosen P L x a r d z ∂μ.prod apertureLaw) = 0 := by
  refine h.variation d hy hY (value_meas P L) (value_le P hL) (speed_integrable h d) ?_ ?_
  · have hb : ∀ᵐ z ∂μ.prod apertureLaw, z.2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
      measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_aperture
    exact hb.mono fun z hz => value_lip _ _ _ _ _ _ _ hz
  · exact (regular h P hL hx).mono fun z hz => value_derivative _ hL d _ _ _ z hz

end Peres.Direct.Active
end
end PartActiveSymmetry

section PartActiveInterpolation
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Active

variable {Ω I J K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ} {L : ℝ} [Fintype I]

def c₀ (d : ℝ) := (1-d^2)/(1+d^2)
def c₁ (d : ℝ) := d*(d+1)/(1+d^2)
def c₂ (d : ℝ) := d*(d-1)/(1+d^2)

theorem c_bound (d : ℝ) : |c₀ d| ≤ 2 ∧ |c₁ d| ≤ 2 ∧ |c₂ d| ≤ 2 := by
  have hp : 0 < 1+d^2 := by positivity
  simp only [c₀,c₁,c₂,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor
  · constructor <;> nlinarith [sq_nonneg d]
  constructor <;> constructor <;> nlinarith [sq_nonneg (d-1),sq_nonneg (d+1)]

theorem interpolate (d q a b h g : ℝ) :
    let V := fun t => Rotation.smoothedVelocity q t a b (h+t*g)
    V d = c₀ d * V 0 + c₁ d * V 1 + c₂ d * V (-1) := by
  have hp : 0 < 1+d^2 := by positivity
  dsimp only [Rotation.smoothedVelocity,c₀,c₁,c₂]
  field_simp
  ring

omit [Fintype I] [MeasurableSpace Ω] in
theorem velocity_eq (a r : Bool × I → Ω → ℝ) (i : I) (ω : Ω) (q d : ℝ) :
    velocity a r d (true,i) ω + q * velocity a r d (false,i) ω =
      Rotation.smoothedVelocity q d (a (true,i) ω) (a (false,i) ω)
        (r (true,i) ω + d * r (false,i) ω) := by
  have hp : 0 < 1+d^2 := by positivity
  simp [velocity,mix,Rotation.smoothedVelocity]
  field_simp
  ring

omit [Fintype I] [MeasurableSpace Ω] in
theorem chosen_interpolate (P : PathFamily I) (L : ℝ) (x a r : Bool × I → Ω → ℝ)
    (z : Ω × ℝ) (d : ℝ) :
    chosen P L x a r d z = c₀ d * chosen P L x a r 0 z +
      c₁ d * chosen P L x a r 1 z + c₂ d * chosen P L x a r (-1) z := by
  unfold chosen Rotation.selectedVelocity
  split
  · simp only [row,velocity_eq]
    exact interpolate _ _ _ _ _ _
  · simp

theorem stationary_random (h : Pairings μ Z U x a r C) (P : PathFamily I)
    (hL : 0 ≤ L) (hx : Admissible μ x)
    {Y d : Ω × ℝ → ℝ} (hy : Measurable[info U] Y) (hd : Measurable[info U] d)
    {M : ℝ≥0} (hY : ∀ z, |Y z| ≤ (M:ℝ)) :
    Integrable (fun z => Y z * chosen P L x a r (d z) z) (μ.prod apertureLaw) ∧
      (∫ z, Y z * chosen P L x a r (d z) z ∂μ.prod apertureLaw) = 0 := by
  let V (t : ℝ) (c : ℝ → ℝ) (z : Ω × ℝ) := (Y z * c (d z)) * chosen P L x a r t z
  have hs (t : ℝ) (c : ℝ → ℝ) (hc : Measurable c) (hb : ∀ y, |c y| ≤ 2) :
      Integrable (V t c) (μ.prod apertureLaw) ∧ (∫ z, V t c z ∂μ.prod apertureLaw) = 0 := by
    refine stationary h P hL hx t (hy.mul (hc.comp hd)) (M := M*2) ?_
    intro z
    rw [abs_mul,NNReal.coe_mul,NNReal.coe_ofNat]
    exact mul_le_mul (hY z) (hb _) (abs_nonneg _) M.2
  obtain ⟨i₀,h₀⟩ := hs 0 c₀ (by unfold c₀; fun_prop) fun t => (c_bound t).1
  obtain ⟨i₁,h₁⟩ := hs 1 c₁ (by unfold c₁; fun_prop) fun t => (c_bound t).2.1
  obtain ⟨i₂,h₂⟩ := hs (-1) c₂ (by unfold c₂; fun_prop) fun t => (c_bound t).2.2
  have he : (fun z => Y z * chosen P L x a r (d z) z) = V 0 c₀ + V 1 c₁ + V (-1) c₂ := by
    ext z
    rw [chosen_interpolate]
    simp only [V,Pi.add_apply,mul_add,mul_assoc]
  constructor
  · rw [he]
    exact (i₀.add i₁).add i₂
  · change (∫ z, (fun v => Y v * chosen P L x a r (d v) v) z ∂μ.prod apertureLaw) = 0
    rw [he,integral_add' (i₀.add i₁) i₂,integral_add' i₀ i₁,h₀,h₁,h₂,add_zero,add_zero]

end Peres.Direct.Active
end
end PartActiveInterpolation

section PartActiveSelected
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Active

variable {Ω I J K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ} {L : ℝ} [Fintype I]

variable {S : Type} [MeasurableSpace S] {Y d : Ω × ℝ → ℝ}

def atChoice (P : PathFamily I) (x v : Bool × I → Ω → ℝ) (c : Bool) (z : Ω × ℝ) :=
  row v c z.1 (P.critical (row x true z.1) (row x false z.1) z.2)

omit [IsProbabilityMeasure μ] in
theorem choice_meas (h : Pairings μ Z U x a r C) (P : PathFamily I)
    {v : Bool × I → Ω → ℝ} (hv : ∀ i, Combo Z (v i)) (c : Bool) :
    Measurable (atChoice P x v c) := by
  have hm (b : Bool) : Measurable (row x b) :=
    measurable_pi_iff.mpr fun i => (h.field _).measurable h.meas
  have ht : Measurable (row v c) := measurable_pi_iff.mpr fun i => (hv _).measurable h.meas
  exact P.measurable_at_critical (ht.comp measurable_fst) ((hm true).comp measurable_fst)
    ((hm false).comp measurable_fst) measurable_snd

def sample (S : Type) (P : PathFamily I) (x a r : Bool × I → Ω → ℝ)
    (d : Ω × ℝ → ℝ) : Rotation.Sample (ApertureSample Ω S) where
  h z := atChoice P x x true z.1
  g z := atChoice P x x false z.1
  mh z := atChoice P x a true z.1
  mg z := atChoice P x a false z.1
  r z := atChoice P x r true z.1 + d z.1 * atChoice P x r false z.1

abbrev law (μ : Measure Ω) [IsProbabilityMeasure μ] (P : PathFamily I) (loc : I → S)
    (x : Bool × I → Ω → ℝ) (L : ℝ) : Measure (ApertureSample Ω S) :=
  P.marked μ loc (row x true) (row x false) L

abbrev drift (S : Type) (P : PathFamily I) (x a r : Bool × I → Ω → ℝ) (Y d : Ω × ℝ → ℝ) :=
  (sample S P x a r d).drift (Y ∘ Prod.fst) Rotation.readTilt (d ∘ Prod.fst)

omit [IsProbabilityMeasure μ] in
theorem drift_meas (h : Pairings μ Z U x a r C) (P : PathFamily I)
    (hy : Measurable[info U] Y) (hd : Measurable[info U] d) :
    Measurable (drift S P x a r Y d) := by
  have ha (b) := choice_meas h P h.act b
  have hr (b) := choice_meas h P h.comm b
  have hy' := hy.mono h.info_le le_rfl
  have hd' := hd.mono h.info_le le_rfl
  have hq : Measurable (Rotation.readTilt (X := Ω) (T := S)) :=
    measurable_subtype_coe.comp measurable_snd.snd
  unfold drift Rotation.Sample.drift sample
  dsimp only [Rotation.smoothedVelocity,Function.comp_apply]
  fun_prop

theorem transverse [MeasurableEq S] (h : Pairings μ Z U x a r C)
    (P : PathFamily I) (loc : I → S) (L : ℝ) (d : Ω × ℝ → ℝ) :
    ∀ᵐ z ∂law μ P loc x L, P.markedTransverse (row x true) (row x false) z =
      (sample S P x a r d).g z - Rotation.readTilt z * (sample S P x a r d).h z := by
  have hm (b) : Measurable (row x b) :=
    measurable_pi_iff.mpr fun i => (h.field _).measurable h.meas
  filter_upwards [P.ae_marked_spec μ loc (hm true) (hm false) L] with z hz
  change _ = _ - z.2.2.val * _
  rw [hz.2.2.1]
  rfl

end Peres.Direct.Active
end
end PartActiveSelected

section PartActiveStationary
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Active

variable {Ω I J K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ} {L : ℝ} [Fintype I]

variable {S : Type} [MeasurableSpace S] {Y d : Ω × ℝ → ℝ}

theorem stationary_marked (h : Pairings μ Z U x a r C) (P : PathFamily I)
    (loc : I → S) (hL : 0 ≤ L) (hx : Admissible μ x)
    (hy : Measurable[info U] Y) (hd : Measurable[info U] d)
    {M : ℝ≥0} (hY : ∀ z, |Y z| ≤ (M:ℝ)) :
    Integrable (drift S P x a r Y d) (law μ P loc x L) ∧
      (∫ z, drift S P x a r Y d z ∂law μ P loc x L) = 0 := by
  let A := P.inBand (row x true) (row x false) L
  let f (z : Ω × ℝ) := (z,P.criticalMark loc (row x true) (row x false) z)
  have hm (b : Bool) : Measurable (row x b) :=
    measurable_pi_iff.mpr fun i => (h.field _).measurable h.meas
  have ha : MeasurableSet A := P.measurableSet_inBand (hm true) (hm false) L
  have hf : Measurable f :=
    measurable_id.prodMk (P.measurable_criticalMark loc (hm true) (hm false))
  have hg := drift_meas (S := S) h P hy hd
  have hb : ∀ᵐ z ∂μ.prod apertureLaw, z.2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_aperture
  have he : A.indicator (drift S P x a r Y d ∘ f)
      =ᵐ[μ.prod apertureLaw] fun z => Y z * chosen P L x a r (d z) z := by
    filter_upwards [hb] with z hz
    have hq : Rotation.readTilt (f z) = P.tilt (row x true z.1) (row x false z.1) z.2 :=
      P.criticalMark_tilt_eq loc _ _ z hz
    unfold chosen Rotation.selectedVelocity
    by_cases hband : |P.threshold (row x true z.1) (row x false z.1) z.2| ≤ L
    · rw [Set.indicator_of_mem (show z ∈ A from hband),ite_eq_left hband,
        Function.comp_apply,drift,Rotation.Sample.drift,hq]
      simp only [row,velocity_eq]
      rfl
    · rw [Set.indicator_of_notMem (show z ∉ A from hband),ite_eq_right hband,mul_zero]
  obtain ⟨hi,hz⟩ := stationary_random h P hL hx hy hd hY
  change Integrable _ (((μ.prod apertureLaw).restrict A).map f) ∧
    (∫ z, drift S P x a r Y d z ∂((μ.prod apertureLaw).restrict A).map f) = 0
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mpr
    ((integrable_indicator_iff ha).mp (hi.congr he.symm)),?_⟩
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  exact (integral_indicator (f := drift S P x a r Y d ∘ f) ha).symm.trans ((integral_congr_ae he).trans hz)

end Peres.Direct.Active
end
end PartActiveStationary

section PartActiveActual
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

abbrev Nodes (n : ℕ) := Vertex (resolution n)

def data (N n : ℕ) (p : Bool × Nodes n) (v : World N) :=
  if p.1 then values (H N) n v p.2 else values (G N) n v p.2

theorem data_meas (N n : ℕ) (p : Bool × Nodes n) : Measurable (data N n p) := by
  rcases p with ⟨b,i⟩
  cases b
  · exact (observable_G N n).eval (a := i)
  · exact (observable_H N n).eval (a := i)

theorem data_good (A : Setup) (hn : A.N ≤ n) :
    Active.Admissible (π A.P) (data A.N n) := by
  constructor
  · intro v w hne
    have he : enter (GridMark.site n v) ≠ enter (GridMark.site n w) := by
      intro ht
      have hu := congrArg Subtype.val ht
      change (grid (resolution n)).center v = (grid (resolution n)).center w at hu
      exact hne (Frame.Grid.injective (resolution_pos n) hu)
    change NullSingletonClass ((π A.P).map (Push.difference n (enter (GridMark.site n v))
      (enter (GridMark.site n w))))
    exact Push.diffuse A.g A.h A.hl le_rfl A.hj hn he
  · intro i
    have ht : NullSingletonClass ((π A.P).map (data A.N n (false,i))) := by
      change NullSingletonClass ((π A.P).map (fun v =>
        (field (main v.1) n 0 (GridMark.site n i).val).2))
      exact Push.one_diffuse A.g A.h A.hl le_rfl A.hj hn (GridMark.site n i).val
    have hz : ((π A.P).map (data A.N n (false,i))) {0} = 0 := measure_singleton _
    rw [Measure.map_apply (data_meas _ _ _) (measurableSet_singleton _),
      measure_eq_zero_iff_ae_notMem] at hz
    exact hz

def pullGrid (W : Ω → World N) (n : ℕ) (p : Bool × Nodes n) := data N n p ∘ W

omit [IsProbabilityMeasure μ] in
theorem pull_good (hW : MeasurePreserving W μ (π A.P)) (hn : A.N ≤ n) :
    Active.Admissible μ (pullGrid W n) := by
  have he := A.data_good hn
  constructor
  · intro i j hij
    have h := he.1 i j hij
    rw [←hW.map_eq,Measure.map_map ((data_meas _ _ _).sub (data_meas _ _ _)) hW.measurable] at h
    exact h
  · intro i
    exact hW.quasiMeasurePreserving.ae (he.2 i)

end Setup
end Smooth
end Peres.Direct
end
end PartActiveActual
end ArchiveFiniteStationarity

section ArchiveDisplacements
section PartMotionSize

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

namespace Motion
open Energy
variable {l m D J₀ : ℕ} {v : World N} {r : Domain 4} {x₀ y₀ z₀ : ℂ}

theorem clamp_dist (K : ℕ) (x y : ℝ) : |clamp K x - clamp K y| ≤ |x-y| := by
  unfold clamp
  cases le_total x y with
  | inl h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max le_rfl (min_le_min le_rfl h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  | inr h =>
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [max_def,min_def]
    split_ifs <;> linarith

theorem clip_dist (K : ℕ) (z w : ℂ) :
    dist (clip K z).val (clip K w).val ≤ 2 * dist z w := by
  rw [dist_eq_norm,dist_eq_norm,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact (clamp_dist _ _ _).trans (Complex.abs_re_le_norm (z-w))
  · exact (clamp_dist _ _ _).trans (Complex.abs_im_le_norm (z-w))

def pad (m : ℕ) := 2*m+4
def earlier (m j : ℕ) := j-pad m

theorem earlier_add (hj : pad m ≤ j) : earlier m j + pad m = j :=
  Nat.sub_add_cancel hj

theorem step_add (j l : ℕ) : stepSize (j+l) = stepSize j * stepSize l := by
  simp [stepSize,pow_add]

theorem scaled_step (hj : pad m ≤ j) :
    16 * stepSize j = stepSize (earlier m j) * stepSize (2*m) := by
  have he := step_add (earlier m j) (pad m)
  rw [earlier_add hj,pad,step_add] at he
  rw [he,show stepSize 4 = 1/16 by norm_num [stepSize]]
  ring

theorem coarse_step (hj : pad m ≤ j) : 16 * stepSize j ≤ stepSize (earlier m j) := by
  rw [scaled_step hj]
  exact mul_le_of_le_one_right (step_pos _).le
    ((step_anti (Nat.zero_le _)).trans_eq (by simp [stepSize]))

def position (j : ℕ) (y : ℂ) (r : Domain 4) := y + (4 * stepSize j) • r.val

def locate (j : ℕ) (y : ℂ) (r : Domain 4) := clip 4 (position j y r)

theorem locate_cont (j : ℕ) (y : ℂ) : Continuous (locate j y) :=
  (clip_cont 4).comp (show Continuous (position j y) by unfold position; fun_prop)

theorem position_dist (j : ℕ) (y : ℂ) (r : Domain 4) :
    dist (position j y r) y ≤ 32 * stepSize j := by
  rw [position,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by have := step_pos j; positivity)]
  exact (mul_le_mul_of_nonneg_left (domain_norm r)
    (by have := step_pos j; positivity : (0:ℝ) ≤ 4 * stepSize j)).trans_eq (by ring)

theorem locate_pair (j : ℕ) (y : ℂ) (r t : Domain 4) :
    dist (locate j y r).val (locate j y t).val ≤ 8 * stepSize j * dist r.val t.val := by
  refine (clip_dist _ _ _).trans_eq ?_
  rw [position,position,dist_add_left,dist_eq_norm,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by have := step_pos j; positivity),dist_eq_norm]
  ring

theorem locate_exists (hy : dist x₀ y₀ ≤ 9 * stepSize j) :
    ∃ r : Domain 4, locate j y₀ r = clip 4 x₀ := by
  have hp := step_pos j
  have ht : 0 < 4 * stepSize j := by positivity
  let z := (4 * stepSize j)⁻¹ • (x₀-y₀)
  have hz : ‖z‖ ≤ 4 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht,←dist_eq_norm]
    linarith only [hy,hp]
  have hw : ‖z‖ ≤ ((4:ℕ):ℝ) := by norm_num; exact hz
  let r : Domain 4 := ⟨z,(Complex.abs_re_le_norm _).trans hw,(Complex.abs_im_le_norm _).trans hw⟩
  refine ⟨r,congrArg (clip 4) ?_⟩
  change y₀ + (4 * stepSize j) • ((4 * stepSize j)⁻¹ • (x₀-y₀)) = x₀
  rw [smul_inv_smul₀ ht.ne',add_sub_cancel]

end Motion

end Center
end PeresOne.Lattice
end
end PartMotionSize

section PartMotionOptions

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

namespace Motion
open Energy
variable {l m D J₀ : ℕ} {v : World N} {r : Domain 4} {x₀ y₀ z₀ : ℂ}

theorem near_locate (hj : pad m ≤ j) (hy : dist x₀ y₀ ≤ stepSize j / 4)
    (s : Aim N) (r : Domain 4) :
    Near N (earlier m j) (clip 4 x₀).val (offset (earlier m j) s,locate j y₀ r) := by
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ s.1.isLt) _,?_⟩
  refine (clip_dist 4 (position j y₀ r) x₀).trans ?_
  have he := (dist_triangle (position j y₀ r) y₀ x₀).trans
    (add_le_add (position_dist _ _ _) (by rwa [dist_comm] : dist y₀ x₀ ≤ stepSize j / 4))
  linarith only [he,coarse_step hj,step_pos j]

theorem near_grid (hj : pad m ≤ j) (hy : dist x₀ y₀ ≤ stepSize j / 4) (s : Aim N) :
    Near N (earlier m j) (clip 4 x₀).val (offset (earlier m j) s,clip 4 y₀) := by
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ s.1.isLt) _,?_⟩
  refine (clip_dist 4 y₀ x₀).trans ?_
  rw [dist_comm]
  linarith only [hy,coarse_step hj,step_pos j]

def join (m l j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r t : Domain 4) : Link :=
  ⟨(offset (earlier m j) s,locate j y r),
    (offset (earlier m j) s,if l = 0 then clip 4 y else locate j y t),s.2.2,e⟩

theorem join_valid (hj : pad m ≤ j) (hy : dist x₀ y₀ ≤ stepSize j / 4)
    (s : Aim N) (e : Bool) (r t : Domain 4) (hd : dist r.val t.val ≤ 6 * stepSize l) :
    Valid N (2*m+l) (earlier m j) (clip 4 x₀).val (join m l j y₀ s e r t) := by
  refine ⟨near_locate hj hy s r,?_,?_⟩
  · simp only [join]
    split_ifs
    · exact near_grid hj hy s
    · exact near_locate hj hy s t
  · simp only [join,sub_self,abs_zero,add_zero,step_add (2*m) l]
    rw [←mul_assoc, mul_assoc (12:ℝ),←scaled_step hj]
    by_cases h : l = 0
    · subst l
      rw [ite_eq_left rfl,show stepSize 0 = 1 by simp [stepSize]]
      exact (clip_dist 4 (position j y₀ r) y₀).trans
        (by linarith only [position_dist j y₀ r,step_pos j])
    · rw [ite_eq_right h]
      refine (locate_pair j y₀ r t).trans ?_
      have he := mul_le_mul_of_nonneg_left hd (step_pos j).le
      linarith only [he,mul_pos (step_pos j) (step_pos l)]

open scoped Classical in
def choices (N m l j : ℕ) (y : ℂ) : Finset Link :=
  ((univ : Finset (Aim N × Bool)) ×ˢ pairs l).image fun t =>
    join m l j y t.1.1 t.1.2 t.2.1 t.2.2

theorem link_valid (hj : pad m ≤ j) (hy : dist x₀ y₀ ≤ stepSize j / 4) {L : Link}
    (hL : L ∈ choices N m l j y₀) :
    Valid N (2*m+l) (earlier m j) (clip 4 x₀).val L := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hL
  exact join_valid hj hy _ _ _ _ (mem_filter.mp (mem_product.mp hp).2).2

theorem count (N l j : ℕ) (y : ℂ) :
    ((choices N m l j y).card : ℝ) ≤ capacity N ^ (l+1) := by
  classical
  unfold choices
  refine ((Nat.cast_le (α := ℝ)).mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul,card_univ,capacity,mul_pow]
  refine mul_le_mul ?_ (pair_count l) (Nat.cast_nonneg _) (by positivity)
  have hc := Nat.cast_nonneg (α := ℝ) (Fintype.card (Aim N × Bool))
  exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith only [hc]) (by omega))

theorem join_mem (s : Aim N) (e : Bool) {r t : Domain 4}
    (hr : r ∈ nodes 4 l) (ht : t ∈ nodes 4 (l-1)) (hd : dist r.val t.val ≤ 6*stepSize l) :
    join m l j y₀ s e r t ∈ choices N m l j y₀ := by
  classical
  exact mem_image.mpr ⟨((s,e),(r,t)),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_product.mpr ⟨hr,ht⟩,hd⟩⟩,rfl⟩

end Motion

end Center
end PeresOne.Lattice
end
end PartMotionOptions

section PartMotionGain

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

namespace Motion
open Energy
variable {l m D J₀ : ℕ} {v : World N} {r : Domain 4} {x₀ y₀ z₀ : ℂ}

def gain (m : ℕ) := (2:ℝ)^m

theorem gain_pos (m : ℕ) : 0 < gain m := by unfold gain; positivity

theorem gain_step (m : ℕ) : gain m ^ 2 * stepSize (2*m) = 1 := by
  rw [gain,stepSize,←pow_mul,mul_comm m 2,←mul_pow]
  norm_num

def signal (v : World N) (m j : ℕ) (y : ℂ) (s : Aim N) (r : Domain 4) :=
  sensor v s.2.2 (locate j y r) (offset (earlier m j) s) -
    sensor v s.2.2 (clip 4 y) (offset (earlier m j) s)

def signed (v : World N) (m j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r : Domain 4) :=
  gain m * (direction e * signal v m j y s r)

theorem signed_cont (v : World N) (m j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) :
    Continuous (signed v m j y s e) :=
  continuous_const.mul (continuous_const.mul
    (((sensor_cont s.2.2 (offset (earlier m j) s)).comp
      (continuous_const.prodMk (locate_cont j y))).sub continuous_const))

theorem first (v : World N) (m j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r : Domain 4) :
    ∃ i ∈ choices N m 0 j y, gain m * term allRead i v = signed v m j y s e (snap 0 r) := by
  refine ⟨_,join_mem s e (snap_mem 0 r) (snap_mem 0 r) (by simp [stepSize]),?_⟩
  rw [term_eq]
  rfl

theorem next (v : World N) (m l j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r : Domain 4) :
    ∃ i ∈ choices N m (l+1) j y, gain m * term allRead i v =
      signed v m j y s e (snap (l+1) r) - signed v m j y s e (snap l r) := by
  refine ⟨_,join_mem s e (snap_mem (l+1) r) (snap_mem l r) (snap_pair l r),?_⟩
  rw [term_eq]
  change gain m * (direction e * (sensor v s.2.2 (locate j y (snap (l+1) r))
      (offset (earlier m j) s) - sensor v s.2.2 (locate j y (snap l r))
      (offset (earlier m j) s))) = _
  unfold signed signal
  ring

variable [Fintype I] {f : I → ℕ}

theorem raw_bound (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hz : Realizes μ b (testsAt h g.start) Z) (hlate : Late N J₀)
    (hf : Function.Injective f) (hj : ∀ i, J₀ ≤ f i) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, (w i)^2 ≤ 4 * (D:ℝ))
    {p : I → Link} (hp : ∀ i, Valid N l (f i) y₀ (p i)) :
    Var[test Z w p; μ] ≤ budget b N M * D * stepSize l := by
  rw [test_variance g h hz]
  let C := 24 * speed b N M * stepSize l
  have hd : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (speed_nn _ _ hl.1)) (step_pos _).le
  have h₀ : C * (4 * ∑ i, (w i)^2) ≤ budget b N M * D * stepSize l := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) hd).trans ?_
    unfold C budget
    exact le_of_eq (by ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (weighted_lag hf w) hd).trans h₀)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hcov := link_rate g h hl hz hlate (hj i) (hj t) (hp i) (hp t)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcov)
    (mul_nonneg (hw i) (hw t))).trans_eq (by unfold C; ring)

theorem scaled_bound (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hz : Realizes μ b (testsAt h g.start) Z) (hlate : Late N J₀)
    (hf : Function.Injective f) (hj : ∀ i, J₀ ≤ f i) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, (w i)^2 ≤ 4 * (D:ℝ))
    {p : I → Link} (hp : ∀ i, Valid N (2*m+l) (f i) y₀ (p i)) :
    Var[fun ω => gain m * test Z w p ω; μ] ≤ budget b N M * D * ((3/4:ℝ)^l)^2 := by
  rw [variance_const_mul]
  have hb := budget_nn b N hl.1
  refine (mul_le_mul_of_nonneg_left (raw_bound g h hl hz hlate hf hj hw hs hp)
    (sq_nonneg _)).trans ?_
  rw [step_add]
  calc
    _ = budget b N M * D * (gain m ^ 2 * stepSize (2*m)) * stepSize l := by ring
    _ ≤ _ := by
      rw [gain_step,mul_one]
      exact mul_le_mul_of_nonneg_left (depth_le l) (mul_nonneg hb (Nat.cast_nonneg _))

end Motion

end Center
end PeresOne.Lattice
end
end PartMotionGain
end ArchiveDisplacements

section ArchiveChainMoments
section PartMomentThreshold

noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Annuli Peres.Annuli.Chains
namespace Peres.Direct.Moment

variable {Ω Ξ Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {J : ℕ} {K Q A V q : ℝ} {lists : ℕ → Finset (ℕ → Z)}
    {options : ℕ → ℕ → Z → Finset ι} {Y : ℕ → ℕ → Z → ι → Ω → ℝ}
    {U : Ω → ℕ → Z → ℝ}

def level (n : ℕ) := (n:ℝ)+1

theorem level_one (n : ℕ) : 1 ≤ level n := by simp [level]

theorem level_pos (n : ℕ) : 0 < level n := zero_lt_one.trans_le (level_one n)

theorem decay (ha : 2 ≤ A) (n : ℕ) :
    A * level n * Real.exp (-(A * level n)) ≤ (1/2:ℝ)^(n+1) := by
  let a := A * level n
  have hp : 0 ≤ a := mul_nonneg (by linarith only [ha]) (level_pos _).le
  have he : a ≤ Real.exp (a/2) := by
    have hh := pow_le_pow_left₀ (by linarith only [hp] : (0:ℝ) ≤ a/4 + 1)
      (Real.add_one_le_exp (a/4)) 2
    rw [sq (Real.exp _),← Real.exp_add,show a/4 + a/4 = a/2 by ring] at hh
    nlinarith only [hh,sq_nonneg (a-4)]
  have he' : Real.exp (-(A/2)) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [ha,Real.add_one_le_exp (A/2)]
  calc
    _ ≤ Real.exp (a/2) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (-(A/2))^(n+1) := by
      rw [←Real.exp_add,←Real.exp_nat_mul]
      unfold a level
      push_cast
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he' _

omit [IsFiniteMeasure μ] in
theorem increase (hK : 1 ≤ K) (hr : GaussianRows μ lists options Y K Q V q J) (n : ℕ) :
    GaussianRows μ lists options Y (K * level n) Q V q J :=
  ⟨hr.1.trans (pow_le_pow_left₀ (zero_le_one.trans hK)
    (le_mul_of_one_le_right (zero_le_one.trans hK) (level_one n)) _),hr.2⟩

def failure (lists : ℕ → Finset (ℕ → Z)) (options : ℕ → ℕ → Z → Finset ι)
    (Y : ℕ → ℕ → Z → ι → Ω → ℝ) (A V q : ℝ) (J n : ℕ) :=
  ⋃ d, badLinks lists options Y (A * level n) V q J d

theorem large (hK : 1 ≤ K) (hQ : 1 ≤ Q) : 2 ≤ K*32*Q :=
  (show 2 ≤ K*32 by linarith).trans (le_mul_of_one_le_right
    (by linarith only [hK]) hQ)

theorem failure_le (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hq : 0 < q) (hJ : 1 ≤ J)
    (hr : GaussianRows μ lists options Y K Q V q J) (n : ℕ) :
    μ.real (failure lists options Y (K*32*Q) V q J n) ≤ 4 * (1/2:ℝ)^n := by
  let r := (1/2:ℝ)^(n+1)
  have hp : 0 ≤ r := by unfold r; positivity
  have ht : r ≤ 1/2 := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ n+1 by omega)).trans_eq (pow_one _)
  have hs : r < 1 := by linarith
  have he (d : ℕ) : μ.real (badLinks lists options Y (K*32*Q*level n) V q J d)
      ≤ 2 * r ^ ((d+1)*J) := by
    have hl := badLinks_bound (one_le_mul_of_one_le_of_one_le hK (level_one n))
      hQ hq (increase hK hr n) d
    rw [show K * level n * 32 * Q = K * 32 * Q * level n by ring] at hl
    have ha := large hK hQ
    have hb : 0 < K * 32 * Q := by linarith
    have hn := level_pos n
    exact hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (decay ha n) _) (by norm_num))
  refine (union_depth_le hp hs hJ he).trans ?_
  rw [(hasSum_geometric_of_lt_one hp hs).tsum_eq]
  have hl : (1-r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  refine mul_le_mul (by linarith only [hl]) ?_ (by positivity) (by norm_num)
  exact (pow_le_pow_of_le_one hp hs.le hJ).trans
    ((pow_one _).le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))

end Peres.Direct.Moment
end
end PartMomentThreshold

section PartMomentSeries

noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Annuli Peres.Annuli.Chains
namespace Peres.Direct.Moment

variable {Ω Ξ Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {J : ℕ} {K Q A V q : ℝ} {lists : ℕ → Finset (ℕ → Z)}
    {options : ℕ → ℕ → Z → Finset ι} {Y : ℕ → ℕ → Z → ι → Ω → ℝ}
    {U : Ω → ℕ → Z → ℝ}

variable {F : ℕ → Set Ω}

def bill (n : ℕ) := 8 * (level n)^2 * (1/2:ℝ)^n

theorem bill_sum : Summable bill := by
  have he : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 he).mul_left (8:ℝ)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 he).mul_left (16:ℝ)
  have h₀ := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (8:ℝ)
  refine ((h₂.add h₁).add h₀).congr fun n => ?_
  unfold bill level
  ring

def cap := ∑' n, bill n

theorem cap_pos : 0 < cap := by
  have he : 0 < bill 0 := by norm_num [bill,level]
  exact he.trans_le (bill_sum.le_tsum 0 fun n _ => by unfold bill; positivity)

def fee (μ : Measure Ω) (F : ℕ → Set Ω) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n+1 => (toMeasurable μ (F n)).indicator (fun _ => (level (n+1))^2)

omit [IsProbabilityMeasure μ] in
theorem fee_nn (n : ℕ) (ω : Ω) : 0 ≤ fee μ F n ω := by
  cases n
  · exact zero_le_one
  · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

omit [IsProbabilityMeasure μ] in
theorem fee_meas (n : ℕ) : Measurable (fee μ F n) := by
  cases n
  · exact measurable_const
  · exact measurable_const.indicator (measurableSet_toMeasurable _ _)

theorem fee_int (n : ℕ) : Integrable (fee μ F n) μ := by
  cases n
  · exact integrable_const _
  · exact (integrable_const _).indicator (measurableSet_toMeasurable _ _)

theorem fee_bound (hf : ∀ n : ℕ, μ.real (F n) ≤ 4 * (1/2:ℝ)^n)
    (n : ℕ) : (∫ ω, fee μ F n ω ∂μ) ≤ bill n := by
  cases n with
  | zero => norm_num [fee,bill,level]
  | succ n =>
    rw [fee,integral_indicator_const _ (measurableSet_toMeasurable _ _),smul_eq_mul,
      measureReal_def,measure_toMeasurable]
    refine (mul_le_mul_of_nonneg_right (hf n) (sq_nonneg _)).trans_eq ?_
    unfold bill
    rw [pow_succ (1/2:ℝ)]
    ring

def bank (μ : Measure Ω) (F : ℕ → Set Ω) (ω : Ω) := ∑' n, fee μ F n ω

omit [IsProbabilityMeasure μ] in
theorem bank_meas : Measurable (bank μ F) := Measurable.tsum fee_meas

omit [IsProbabilityMeasure μ] in
theorem bank_nn (ω : Ω) : 0 ≤ bank μ F ω := tsum_nonneg fun n => fee_nn n _

theorem bank_int (hf : ∀ n : ℕ, μ.real (F n) ≤ 4 * (1/2:ℝ)^n) :
    Integrable (bank μ F) μ ∧ (∫ ω, bank μ F ω ∂μ) ≤ cap := by
  have hn (n : ℕ) : 0 ≤ ∫ ω, fee μ F n ω ∂μ :=
    integral_nonneg (fee_nn _)
  have hs := Summable.of_nonneg_of_le hn (fee_bound hf) bill_sum
  have ha : Summable fun n => ∫ ω, ‖fee μ F n ω‖ ∂μ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (fee_nn _ _)] using hs
  have he : (∫ ω, bank μ F ω ∂μ) = ∑' n, ∫ ω, fee μ F n ω ∂μ :=
    (integral_tsum_of_summable_integral_norm fee_int ha).symm
  refine ⟨Integrable.of_integral_ne_zero ?_,he.le.trans (hs.tsum_le_tsum (fee_bound hf) bill_sum)⟩
  have h₀ : (0:ℝ) < ∫ ω, fee μ F 0 ω ∂μ := by simp [fee]
  exact ne_of_gt ((h₀.trans_le (hs.le_tsum 0 fun n _ => hn n)).trans_eq he.symm)

end Peres.Direct.Moment
end
end PartMomentSeries

section PartMomentGood

noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Annuli Peres.Annuli.Chains
namespace Peres.Direct.Moment

variable {Ω Ξ Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {J : ℕ} {K Q A V q : ℝ} {lists : ℕ → Finset (ℕ → Z)}
    {options : ℕ → ℕ → Z → Finset ι} {Y : ℕ → ℕ → Z → ι → Ω → ℝ}
    {U : Ω → ℕ → Z → ℝ}

variable {F : ℕ → Set Ω}

theorem first_good (hf : ∀ n : ℕ, μ.real (F n) ≤ 4 * (1/2:ℝ)^n) :
    ∀ᵐ ω ∂μ, ∃ n, ω ∉ F n ∧ (level n)^2 ≤ bank μ F ω := by
  classical
  have he (n : ℕ) : μ.real (toMeasurable μ (F n)) ≤ 4 * (1/2:ℝ)^n := by
    rw [measureReal_def,measure_toMeasurable]
    exact hf n
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (4:ℝ)
  filter_upwards [Peres.Strip.ae_avoid hs (Eventually.of_forall he)] with ω hω
  obtain ⟨m,hm⟩ := eventually_atTop.1 hω
  have hb : Summable (fun n => fee μ F n ω) := by
    apply summable_of_ne_finset_zero (s := Finset.range (m+1))
    intro n hn
    rw [Finset.mem_range] at hn
    cases n with
    | zero => omega
    | succ n => exact Set.indicator_of_notMem (hm n (by omega)) (fun _ => level (n+1)^2)
  have hx : ∃ n, ω ∉ toMeasurable μ (F n) := ⟨m,hm _ le_rfl⟩
  let i := Nat.find hx
  have hi : ω ∉ toMeasurable μ (F i) := Nat.find_spec hx
  refine ⟨i,fun hw => hi (subset_toMeasurable _ _ hw),?_⟩
  have hk : ∀ n < i, ω ∈ toMeasurable μ (F n) := fun _ h => not_not.mp (Nat.find_min hx h)
  refine le_trans ?_ (hb.le_tsum i fun k _ => fee_nn k ω)
  clear hi
  generalize i = l at hk ⊢
  cases l with
  | zero => simp [fee,level]
  | succ l => exact (Set.indicator_of_mem (hk l (Nat.lt_succ_self _)) (fun _ => level (l+1)^2)).symm.le

def charge (A V q : ℝ) := (4 + ∑' d, cost A V q d)^2

theorem charge_bound (hA : 1 ≤ A) (hV : 0 ≤ V) (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    charge (A * level n) V q ≤ charge A V q * (level n)^2 := by
  have hl := level_one n
  have ha := zero_le_one.trans hA
  have hp := level_pos n
  have he (d : ℕ) : cost (A * level n) V q d ≤ cost A V q d * level n := by
    unfold cost
    rw [mul_right_comm _ (q^d)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hl hV])
      (pow_nonneg hq.le d)
  have ht := (cost_summable (A * level n) V hq hq').tsum_le_tsum he
    ((cost_summable A V hq hq').mul_right (level n))
  rw [tsum_mul_right] at ht
  unfold charge
  rw [←mul_pow]
  apply pow_le_pow_left₀
  · have hs : 0 ≤ ∑' d, cost (A * level n) V q d :=
      tsum_nonneg fun d => by unfold cost; positivity
    positivity
  · linarith only [ht,hl]

omit [MeasurableSpace Ω] in
theorem off_failure {ω : Ω} {z : ℕ → Z} {n : ℕ} (hA : 1 ≤ A)
    (hV : 0 ≤ V) (hq : 0 < q) (hq' : q < 1)
    (hz : z ∈ lists J) (hc : Covered options Y U ω J z)
    (hf : ω ∉ failure lists options Y A V q J n) :
    (∑ j ∈ Finset.Ico J (2*J), U ω j (z j)^2) ≤ charge A V q * level n ^ 2 * J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge_bound hA hV hq hq' n)
    (Nat.cast_nonneg J))
  refine energy_of_covered (one_le_mul_of_one_le_of_one_le hA (level_one n)) hV hq hq' hc ?_
  intro d w hw p hp
  apply le_of_not_gt
  intro hlarge
  exact hf (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion₂.mpr ⟨z,hz,Set.mem_iUnion₂.mpr
    ⟨w,hw,Set.mem_iUnion₂.mpr ⟨p,hp,hlarge.le⟩⟩⟩⟩)

end Peres.Direct.Moment
end
end PartMomentGood

section PartMomentEnvelope

noncomputable section
open Filter MeasureTheory ProbabilityTheory Peres.Annuli Peres.Annuli.Chains
namespace Peres.Direct.Moment

variable {Ω Ξ Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {J : ℕ} {K Q A V q : ℝ} {lists : ℕ → Finset (ℕ → Z)}
    {options : ℕ → ℕ → Z → Finset ι} {Y : ℕ → ℕ → Z → ι → Ω → ℝ}
    {U : Ω → ℕ → Z → ℝ}

variable {F : ℕ → Set Ω}

def budget (K Q V q : ℝ) := charge (K*32*Q) V q * cap

theorem budget_nn (K Q V q : ℝ) : 0 ≤ budget K Q V q :=
  mul_nonneg (sq_nonneg _) cap_pos.le

theorem majorant (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hV : 0 ≤ V)
    (hq : 0 < q) (hq' : q < 1) (hJ : 1 ≤ J) (hr : GaussianRows μ lists options Y K Q V q J) :
    ∃ H : Ω → ℝ, Measurable H ∧ Integrable H μ ∧ (∀ ω, 0 ≤ H ω) ∧
      (∫ ω, H ω ∂μ) ≤ budget K Q V q ∧
      ∀ᵐ ω ∂μ, ∀ (u : Ω → ℕ → Z → ℝ) (z : ℕ → Z), z ∈ lists J →
        Covered options Y u ω J z →
        (∑ j ∈ Finset.Ico J (2*J), u ω j (z j)^2) ≤ H ω * J := by
  let A := K * 32 * Q
  let B := charge A V q
  have hb : 0 ≤ B := sq_nonneg _
  let f := failure lists options Y A V q J
  have hf : ∀ n : ℕ, μ.real (f n) ≤ 4 * (1/2:ℝ)^n := failure_le hK hQ hq hJ hr
  obtain ⟨hi,he⟩ := bank_int hf
  refine ⟨fun ω => B * bank μ f ω,measurable_const.mul bank_meas,hi.const_mul B,
    fun ω => mul_nonneg hb (bank_nn _),?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he hb
  · filter_upwards [first_good hf] with ω hω
    obtain ⟨n,hn,ht⟩ := hω
    intro u z hz hc
    exact (off_failure ((by norm_num : (1:ℝ) ≤ 2).trans (large hK hQ)) hV hq hq' hz hc hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hb) (Nat.cast_nonneg J))

omit [IsFiniteMeasure ν] [IsProbabilityMeasure μ] in
theorem dominated {e : Ξ → Ω} (he : Measurable e) (hdom : ν.map e ≤ μ)
    {H : Ω → ℝ} (hm : Measurable H) (hi : Integrable H μ) (hn : ∀ ω, 0 ≤ H ω) :
    Integrable (fun ξ => H (e ξ)) ν ∧
    (∫ ξ, H (e ξ) ∂ν) ≤ ∫ ω, H ω ∂μ := by
  refine ⟨(hi.mono_measure hdom).comp_measurable he,?_⟩
  rw [←integral_map he.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono_measure hdom (Eventually.of_forall hn) hi

omit [IsFiniteMeasure ν] in
theorem selected_energy (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hV : 0 ≤ V)
    (hq : 0 < q) (hq' : q < 1) (hJ : 1 ≤ J) (hr : GaussianRows μ lists options Y K Q V q J)
    {e : Ξ → Ω} (he : Measurable e) (hdom : ν.map e ≤ μ)
    {S : Ξ → ℝ} (hs : AEStronglyMeasurable S ν)
    (hc : ∀ᵐ ξ ∂ν, ∃ (u : Ω → ℕ → Z → ℝ) (z : ℕ → Z), z ∈ lists J ∧
      Covered options Y u (e ξ) J z ∧ |S ξ| ≤ ∑ j ∈ Finset.Ico J (2*J), u (e ξ) j (z j)^2) :
    Integrable S ν ∧ (∫ ξ, |S ξ| ∂ν) ≤ budget K Q V q * J := by
  obtain ⟨H,hm,hi,hn,hb,ha⟩ := majorant hK hQ hV hq hq' hJ hr
  obtain ⟨ht,hu⟩ := dominated he hdom hm hi hn
  have hh : ∀ᵐ ξ ∂ν, |S ξ| ≤ H (e ξ) * J := by
    filter_upwards [hc,ae_of_ae_map he.aemeasurable ((ae_mono hdom) ha)] with ξ hξ hg
    obtain ⟨u,z,hz,hc',h⟩ := hξ
    exact h.trans (hg u z hz hc')
  have hi' : Integrable S ν := (ht.mul_const (J:ℝ)).mono' hs (by simpa only [Real.norm_eq_abs])
  refine ⟨hi',(integral_mono_ae hi'.abs (ht.mul_const (J:ℝ)) hh).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hu.trans hb) (Nat.cast_nonneg _)

end Peres.Direct.Moment
end
end PartMomentEnvelope
end ArchiveChainMoments

section ArchiveLocationBudget
section PartTravelRows

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace Travel
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

def series (N m : ℕ) (_ _ : ℕ) (_ : ℂ) (i : Link) (x : Omega N) :=
  gain m * term allRead i x.1

abbrev paths (J : ℕ) := planarLists 4 (square 0 4) J

def Start (N m J : ℕ) := Motion.pad m ≤ J ∧ Late N (earlier m J)

theorem start_eventually (N m : ℕ) : ∀ᶠ J in atTop, Start N m J := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (late_eventually N)
  filter_upwards [eventually_ge_atTop (Motion.pad m + D)] with J hJ
  exact ⟨by omega,hD _ (by unfold earlier; omega)⟩

theorem path_point {z : ℕ → ℂ} (hz : z ∈ paths J) :
    ∃ x : ℂ, ∀ j : Level J, dist x (z j.val) ≤ stepSize j.val/4 := by
  classical
  obtain ⟨x,_,he⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨x,fun j => (mem_ball.mp (he j.val j.property).2).le⟩

theorem stage (ht : Start N m J) : 1 ≤ J := by
  have hh := ht.1
  unfold Motion.pad at hh
  omega

theorem projections (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (ht : Start N m J) :
    GaussianRows (law P) paths (Motion.choices N m) (series N m)
      (Annuli.rate 4) (capacity N) (Energy.budget b N M) (3/4) J := by
  classical
  refine ⟨planarLists_card 4 _ (stage ht),fun z hz d => ⟨fun _ => Motion.count _ _ _ _,?_⟩⟩
  intro w hw p hp
  have he (j : Level J) : J ≤ j.val := (Finset.mem_Ico.mp j.property).1
  obtain ⟨x,hnear⟩ := path_point hz
  let f (j : Level J) := earlier m j.val
  have hv (j : Level J) : Valid N (2*m+d) (f j) (clip 4 x).val (p j) :=
    link_valid (ht.1.trans (he j)) (hnear j) (Fintype.mem_piFinset.mp hp j)
  have hc : ∑ j : Level J, (w j:ℝ)^2 ≤ 4 * (J:ℝ) := by
    have hu := mem_weights.mp hw
    rw [level_card] at hu
    exact_mod_cast hu
  let W (j : Level J) : ℝ := w j
  have hi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hu := earlier_add (ht.1.trans (he i))
    have ht' := earlier_add (ht.1.trans (he j))
    exact hu.symm.trans ((congrArg (fun t => t + Motion.pad m) hij).trans ht')
  have hf (j : Level J) : earlier m J ≤ f j := Nat.sub_le_sub_right (he j) _
  have hr := realize hj
  have eq : Chains.projection (series N m) d z w p = fun v => gain m * test (allRead ∘ Prod.fst) W p v := by
    ext v
    simp only [Chains.projection,series,test,W,Finset.mul_sum,mul_left_comm]
    rfl
  rw [eq]
  refine ⟨(test_gaussian g h hr W p).smul (gain m),?_,
    scaled_bound g h hl hr ht.2 hi hf (fun j => Nat.cast_nonneg (w j)) hc hv⟩
  rw [integral_const_mul,test_mean g h hr,mul_zero]

end Travel
end Smooth
end Peres.Direct
end
end PartTravelRows

section PartTravelPairs

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace Travel
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

def read (v : Omega N) (m j : ℕ) (s : Aim N) (t : ℂ) :=
  sensor v.1 s.2.2 (clip 4 t) (offset (earlier m j) s)

def delta (m : ℕ) (s : Aim N) (t : ℕ → ℂ) (v : Omega N) (j : ℕ) (y : ℂ) :=
  gain m * (read v m j s (t j) - read v m j s y)

theorem signed_at (v : Omega N) (m j : ℕ) (s : Aim N) (t : ℕ → ℂ) (y : ℂ)
    (ht : dist (t j) y ≤ 9 * stepSize j) :
    ∃ (e : Bool) (r : Domain 4), |delta m s t v j y| = signed v.1 m j y s e r := by
  obtain ⟨r,hr⟩ := locate_exists ht
  have he : delta m s t v j y = gain m * Motion.signal v.1 m j y s r := by
    unfold delta Motion.signal read
    rw [hr]
  rw [he,abs_mul,abs_of_pos (gain_pos m)]
  rcases le_total 0 (Motion.signal v.1 m j y s r) with h | h
  · exact ⟨true,r,by simp [abs_of_nonneg h,signed,direction]⟩
  · exact ⟨false,r,by simp [abs_of_nonpos h,signed,direction]⟩

theorem delta_covered (v : Omega N) (m : ℕ) (s : Aim N) (t z : ℕ → ℂ)
    (ht : ∀ j : Level J, dist (t j.val) (z j.val) ≤ 9 * stepSize j.val) :
    Covered (Motion.choices N m) (series N m) (delta m s t) v J z := by
  choose e r he using fun j : Level J => signed_at v m j.val s t (z j.val) (ht j)
  let F (j : Level J) (p : Domain 4) := signed v.1 m j.val (z j.val) s (e j) p
  apply Covered.of_nets F (fun d _ p => Window.snap d p)
  · exact fun _ => signed_cont _ _ _ _ _ _
  · exact fun _ p => snap_limit p
  · exact fun j => ⟨r j,(he j).le.trans (le_add_of_nonneg_right (by norm_num))⟩
  · exact fun j p => Motion.first v.1 m j.val (z j.val) s (e j) p
  · exact fun d j p => Motion.next v.1 m d j.val (z j.val) s (e j) p

def Eligible (J : ℕ) (x : ℂ) (t : ℕ → ℂ) :=
  ∀ j ∈ Finset.Ico J (2*J), dist x (t j) ≤ 8 * stepSize j

def Controls (v : Omega N) (m J : ℕ) (D : ℝ) :=
  ∀ u z, z ∈ paths J → Covered (Motion.choices N m) (series N m) u v J z →
    (∑ j ∈ Finset.Ico J (2*J), u v j (z j)^2) ≤ D * J

def amount (v : Omega N) (m j : ℕ) (s : Aim N) (x y : ℂ) :=
  gain m * (read v m j s x - read v m j s y)

theorem movement {v : Omega N} {D : ℝ} (hc : Controls v m J D) (s : Aim N)
    (x : Site) {t : ℕ → ℂ} (ht : Eligible J x.val t) :
    (∑ j ∈ Finset.Ico J (2*J), amount v m j s x.val (t j) ^ 2) ≤ 4 * (D * J) := by
  obtain ⟨z,hz,he⟩ := planarLists_cover (N := 4) (R := square 0 4)
    (Set.Subset.refl _) J x.property
  have hn (j : Level J) : dist x.val (z j.val) ≤ stepSize j.val / 4 :=
    (mem_ball.mp (he j.val j.property).2).le
  have ha := hc _ z hz (delta_covered v m s (fun _ => x.val) z fun j =>
    by linarith only [hn j,step_pos j.val])
  have hb := hc _ z hz (delta_covered v m s t z fun j => by
    refine (dist_triangle _ x.val _).trans ?_
    rw [dist_comm _ x.val]
    linarith only [ht j.val j.property,hn j,step_pos j.val])
  have hsub (j : ℕ) : amount v m j s x.val (t j) =
      delta m s (fun _ => x.val) v j (z j) - delta m s t v j (z j) := by
    unfold amount delta
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hsub]
  nlinarith only [sq_nonneg (delta m s (fun _ => x.val) v j (z j) + delta m s t v j (z j))]

end Travel
end Smooth
end Peres.Direct
end
end PartTravelPairs

section PartTravelCost

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace Travel
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

theorem two (g : Geometry 4 b N 1) : 2 ≤ N := by
  by_contra! h
  have he := (step_anti (show N ≤ 1 by omega)).trans (step_small g)
  norm_num [stepSize] at he

def innerAim (h : 2 ≤ N) (c : Bool) : Aim N := (⟨2,Nat.lt_succ_of_le h⟩,false,c)
def outerAim (N : ℕ) (c d : Bool) : Aim N := (0,d,c)

def centerValue (u : ℝ) (c : Bool) (v : Omega N) (m j : ℕ) (y : ℂ) :=
  observe allRead u c (clip 4 y) (earlier m j) v.1

def retainedValue (u : ℝ) (c : Bool) (v : Omega N) (m j : ℕ) (x y : ℂ) :=
  Shell.retained allRead u c (clip 4 y) (clip 4 x) (earlier m j) v.1

def costOne (u : ℝ) (c : Bool) (v : Omega N) (m j : ℕ) (x y : ℂ) :=
  |retainedValue u c v m j x y - centerValue u c v m j y| +
    |centerValue u c v m j x - centerValue u c v m j y|

def costBoth (u : ℝ) (v : Omega N) (m j : ℕ) (x y : ℂ) :=
  costOne u false v m j x y + costOne u true v m j x y

theorem outer_expand (u : ℝ) (c : Bool) (v : Omega N) (m j : ℕ) (x : ℂ) :
    centerValue u c v m j x = u * read v m j (outerAim N c true) x +
      (1-u) * read v m j (outerAim N c false) x := by
  simp only [centerValue,observe,linear,Fintype.sum_bool,Center.weights,
    ite_true,Bool.false_eq_true,ite_false]
  rfl

theorem cost_bound (h : 2 ≤ N) (u : ℝ) (c : Bool) (v : Omega N) (m j : ℕ) (x y : ℂ) :
    gain m * costOne u c v m j x y ≤ |amount v m j (innerAim h c) x y| +
      (|u| * |amount v m j (outerAim N c true) x y| +
       |1-u| * |amount v m j (outerAim N c false) x y|) := by
  have hi : gain m * (retainedValue u c v m j x y - centerValue u c v m j y) =
      amount v m j (innerAim h c) x y := by
    simp only [retainedValue,Shell.retained,Pi.add_apply,Pi.sub_apply,centerValue,add_sub_cancel_left]
    rfl
  have he : gain m * (centerValue u c v m j x - centerValue u c v m j y) =
      u * amount v m j (outerAim N c true) x y +
        (1-u) * amount v m j (outerAim N c false) x y := by
    rw [outer_expand,outer_expand]
    unfold amount
    ring
  unfold costOne
  rw [mul_add,←abs_of_pos (gain_pos m),←abs_mul,←abs_mul,hi,he]
  refine add_le_add le_rfl ((abs_add_le _ _).trans_eq ?_)
  rw [abs_mul,abs_mul]

theorem sum_abs {v : Omega N} {D : ℝ} (hc : Controls v m J D) (s : Aim N)
    (x : Site) {t : ℕ → ℂ} (ht : Eligible J x.val t) :
    (∑ j ∈ Finset.Ico J (2*J), |amount v m j s x.val (t j)|) ≤ (1+4*D)*J := by
  have hk : (∑ _j ∈ Finset.Ico J (2*J), (1:ℝ)) = J := by
    simp [Nat.card_Ico,two_mul]
  have ha (a : ℝ) : |a| ≤ 1 + a^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1)]
  refine (Finset.sum_le_sum (fun j _ => ha (amount v m j s x.val (t j)))).trans ?_
  rw [Finset.sum_add_distrib,hk]
  linarith only [movement hc s x ht]

def factorCost (u : ℝ) := 2 * (1 + |u| + |1-u|)

theorem factor_pos (u : ℝ) : 0 < factorCost u := by unfold factorCost; positivity

theorem sum_cost (g : Geometry 4 b N 1) {v : Omega N} {D : ℝ} (hc : Controls v m J D)
    (u : ℝ) (x : Site) {t : ℕ → ℂ} (ht : Eligible J x.val t) :
    gain m * (∑ j ∈ Finset.Ico J (2*J), costBoth u v m j x.val (t j)) ≤
      factorCost u * (1+4*D)*J := by
  have he (c : Bool) :
      gain m * (∑ j ∈ Finset.Ico J (2*J), costOne u c v m j x.val (t j)) ≤
        (1+|u|+|1-u|) * (1+4*D)*J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun j _ => cost_bound (two g) u c v m j x.val (t j))).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    exact (add_le_add (sum_abs hc _ x ht)
      (add_le_add (mul_le_mul_of_nonneg_left (sum_abs hc _ x ht) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (sum_abs hc _ x ht) (abs_nonneg _)))).trans_eq (by ring)
  unfold costBoth factorCost
  rw [Finset.sum_add_distrib,mul_add]
  exact (add_le_add (he _) (he _)).trans_eq (by ring)

end Travel
end Smooth
end Peres.Direct
end
end PartTravelCost

section PartTravelExpected

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}
namespace Travel
open Center.Motion
variable {J j m l : ℕ} {x y : ℂ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}

open Transverse

def price (b N : ℕ) (M u : ℝ) :=
  factorCost u * (1 + 4 * Moment.budget (Annuli.rate 4) (capacity N) (Energy.budget b N M) (3/4))

theorem price_pos (b N : ℕ) (M u : ℝ) : 0 < price b N M u :=
  mul_pos (factor_pos u) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (Moment.budget_nn _ _ _ _)))

theorem envelope (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (ht : Start N m J) (u : ℝ) :
    ∃ H : Omega N → ℝ, Measurable H ∧ Integrable H (law P) ∧ (∀ v, 0 ≤ H v) ∧
      (∫ v, H v ∂law P) ≤ price b N M u ∧
      ∀ᵐ v ∂law P, ∀ (x : Site) (t : ℕ → ℂ), Eligible J x.val t →
        gain m * (∑ j ∈ Finset.Ico J (2*J), costBoth u v m j x.val (t j)) ≤ H v * J := by
  obtain ⟨H,hm,hi,hn,hb,ha⟩ :=
    Moment.majorant (rate_ge_one 4) (capacity_ge N) (Energy.budget_nn b N hl.1)
      (by norm_num : (0:ℝ) < 3/4) (by norm_num) (stage ht) (projections g h hl hj ht)
  let f (v : Omega N) := factorCost u * (1 + 4 * H v)
  have he : Measurable f := measurable_const.mul (measurable_const.add (measurable_const.mul hm))
  have hs : Integrable f (law P) :=
    ((integrable_const (1:ℝ)).add (hi.const_mul 4)).const_mul _
  refine ⟨f,he,hs,fun v => mul_nonneg (factor_pos u).le (add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (hn _))),?_,?_⟩
  · unfold f price
    rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
      (by norm_num))) (factor_pos u).le
  · filter_upwards [ha] with v hv
    exact fun x _ hx => sum_cost g (v := v) (m := m) (D := H v) hv u x hx

theorem expected (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P)
    {e : Ξ → Omega N} (he : Measurable e) (hd : ν.map e ≤ law P)
    (u : ℝ) (m : ℕ) (X : Ξ → Site) (t : ℕ → Ξ → ℂ) (f : ℕ → Ξ → ℝ)
    (hi : ∀ j, Integrable (f j) ν)
    (hs : ∀ᶠ j in atTop, ∀ᵐ ξ ∂ν, dist (X ξ).val (t j ξ) ≤ 8 * stepSize j ∧
      f j ξ = costBoth u (e ξ) m j (X ξ).val (t j ξ)) :
    ∀ᶠ J in atTop, Transverse.block (fun j => ∫ ξ, f j ξ ∂ν) J ≤ price b N M u / gain m := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.1 hs
  filter_upwards [start_eventually N m,eventually_ge_atTop j₀] with J hJ hj₀
  obtain ⟨H,hm,hI,hn,hb,ha⟩ := envelope g h hl hj hJ u
  obtain ⟨ht,hu⟩ := Moment.dominated he hd hm hI hn
  have hh (j : Level J) := h₀ j.val (hj₀.trans (Finset.mem_Ico.mp j.property).1)
  have hh' : ∀ᵐ ξ ∂ν, gain m * (∑ j ∈ Finset.Ico J (2*J), f j ξ) ≤ H (e ξ) * J := by
    filter_upwards [ae_all_iff.mpr hh,ae_of_ae_map he.aemeasurable ((ae_mono hd) ha)] with ξ hξ hg
    have hc : Eligible J (X ξ).val (fun j => t j ξ) := fun j hj' => (hξ ⟨j,hj'⟩).1
    have hv := hg (X ξ) _ hc
    exact le_trans (le_of_eq (congrArg (fun r => gain m * r)
      (Finset.sum_congr rfl fun j hj' => (hξ ⟨j,hj'⟩).2))) hv
  have hp : (0:ℝ) < J := by exact_mod_cast (show 0 < J from stage hJ)
  have hf : Integrable (fun ξ => ∑ j ∈ Finset.Ico J (2*J), f j ξ) ν :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hg := integral_mono_ae (hf.const_mul (gain m)) (ht.mul_const (J:ℝ)) hh'
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j),integral_mul_const] at hg
  rw [Transverse.block,div_le_div_iff₀ hp (gain_pos m),mul_comm _ (gain m)]
  exact hg.trans (mul_le_mul_of_nonneg_right (hu.trans hb) hp.le)

theorem cheap (b N : ℕ) (M u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, price b N M u / gain m ≤ ε := by
  have he := step_limit.const_mul (price b N M u)
  rw [mul_zero] at he
  filter_upwards [he.eventually_lt_const hε] with m hm
  simpa only [gain,div_eq_mul_inv,stepSize,one_mul,inv_pow] using hm.le

end Travel
end Smooth
end Peres.Direct
end
end PartTravelExpected
end ArchiveLocationBudget
