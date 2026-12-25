import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage06
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Function.Jacobian

section ArchiveInversion
section PartByParts

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

def dir (w : ℂ) (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z w

def lap (u : ℂ → ℝ) (z : ℂ) := dir 1 (dir 1 u) z + dir Complex.I (dir Complex.I u) z

theorem dir_compact (hu : HasCompactSupport u) (w : ℂ) : HasCompactSupport (dir w u) := by
  apply (hu.fderiv ℝ).mono
  intro z hz h
  change fderiv ℝ u z = 0 at h
  exact hz (by simp [dir,h])

theorem dir_c1 (hu : ContDiff ℝ 2 u) (w : ℂ) : ContDiff ℝ 1 (dir w u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem dir_cont (hu : ContDiff ℝ 1 u) (w : ℂ) : Continuous (dir w u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pair_int (hu : Continuous u) (hs : HasCompactSupport u) (hv : Continuous v) :
    Integrable (fun z => u z * v z) :=
  (hu.mul hv).integrable_of_hasCompactSupport (hs.mul_right (f' := v))

theorem ibp (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (w : ℂ) :
    (∫ z, u z * dir w v z) = -(∫ z, dir w u z * v z) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (pair_int (dir_cont hu _) (dir_compact hs _) hv.continuous)
    (pair_int hu.continuous hs (dir_cont hv _))
    (pair_int hu.continuous hs hv.continuous)
    (fun z _ => hu.differentiable one_ne_zero z)
    (fun z _ => hv.differentiable one_ne_zero z)

theorem ibp_twice (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hv : ContDiff ℝ 2 v) (w : ℂ) :
    (∫ z, dir w (dir w u) z * v z) = ∫ z, u z * dir w (dir w v) z := by
  rw [ibp (hu.of_le (by norm_num)) hs (dir_c1 hv w),
    ibp (dir_c1 hu w) (dir_compact hs w) (hv.of_le (by norm_num)),neg_neg]

theorem lap_cont (hu : ContDiff ℝ 2 u) : Continuous (lap u) :=
  (dir_cont (dir_c1 hu _) _).add (dir_cont (dir_c1 hu _) _)

theorem lap_compact (hs : HasCompactSupport u) : HasCompactSupport (lap u) :=
  (dir_compact (dir_compact hs 1) 1).add
    (dir_compact (dir_compact hs Complex.I) Complex.I)

theorem lap_pair (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hv : ContDiff ℝ 2 v) :
    (∫ z, lap u z * v z) = ∫ z, u z * lap v z := by
  have ha (w : ℂ) := pair_int (dir_cont (dir_c1 hu w) w)
    (dir_compact (dir_compact hs w) w) hv.continuous
  have hb (w : ℂ) := pair_int hu.continuous hs (dir_cont (dir_c1 hv w) w)
  simp only [lap,add_mul,mul_add]
  rw [integral_add (ha _) (ha _),integral_add (hb _) (hb _),
    ibp_twice hu hs hv,ibp_twice hu hs hv]

end Local
end PeresOne.Lattice
end
end PartByParts

section PartEigen

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Real

def phase (D : ℝ) (k : ℤ) (p : ℂ →L[ℝ] ℝ) (z : ℂ) := freq D k * (p z + D)

theorem phase_der (D : ℝ) (k : ℤ) (p : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (phase D k p) (freq D k • p) z :=
  (p.hasFDerivAt.add_const D).const_mul (freq D k)

theorem basis_c2 (D : ℝ) (k l : ℤ) : ContDiff ℝ 2 (basis D k l) := by
  change ContDiff ℝ 2 (fun z => sin (phase D k Complex.reCLM z) *
    sin (phase D l Complex.imCLM z))
  unfold phase
  fun_prop

theorem basis_x (D : ℝ) (k l : ℤ) :
    dir 1 (basis D k l) = fun z =>
      (cos (phase D k Complex.reCLM z) * freq D k) * sin (phase D l Complex.imCLM z) := by
  funext z
  have he := ((phase_der D k Complex.reCLM z).sin.mul (phase_der D l Complex.imCLM z).sin)
  unfold dir
  change fderiv ℝ (fun x => sin (phase D k Complex.reCLM x) *
    sin (phase D l Complex.imCLM x)) z 1 = _
  erw [he.fderiv]
  simp [mul_comm,mul_left_comm]

theorem basis_y (D : ℝ) (k l : ℤ) :
    dir Complex.I (basis D k l) = fun z =>
      sin (phase D k Complex.reCLM z) * (cos (phase D l Complex.imCLM z) * freq D l) := by
  funext z
  have he := ((phase_der D k Complex.reCLM z).sin.mul (phase_der D l Complex.imCLM z).sin)
  unfold dir
  change fderiv ℝ (fun x => sin (phase D k Complex.reCLM x) *
    sin (phase D l Complex.imCLM x)) z Complex.I = _
  erw [he.fderiv]
  simp

theorem lap_basis (D : ℝ) (k l : ℤ) (z : ℂ) :
    lap (basis D k l) z = -(value D k l) * basis D k l z := by
  have hx := (((phase_der D k Complex.reCLM z).cos.mul_const (freq D k)).mul
    (phase_der D l Complex.imCLM z).sin)
  have hy := ((phase_der D k Complex.reCLM z).sin.mul
    ((phase_der D l Complex.imCLM z).cos.mul_const (freq D l)))
  rw [lap,basis_x,basis_y]
  unfold dir
  erw [hx.fderiv,hy.fderiv]
  simp [phase,basis,tone,value]
  ring

end Local
end PeresOne.Lattice
end
end PartEigen

section PartAreaSupport

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

variable {B a r : ℝ} {F : Profile B} {b : ℕ}

theorem area_eq (hD : 0 < D) (hc : Continuous f) (hi : Integrable f)
    (hs : ∀ z, f z ≠ 0 → ‖z‖ < D) :
    area D f = ∫ z, f z := by
  let g := f ∘ inSquare D
  let c := (D:ℂ) + (D:ℂ)*Complex.I
  have he : g ∘ ⇑Complex.measurableEquivRealProd = fun z : ℂ => f (z-c) := by
    funext z
    apply congrArg f
    apply Complex.ext <;> simp [inSquare,c]
  have hg : Integrable g (volume.prod volume) := by
    apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mp
    rw [he]
    exact ((measurePreserving_sub_right volume c).integrable_comp
      hc.aestronglyMeasurable).mpr hi
  let A := Set.Ioc 0 (2*D)
  have hz : ∀ z ∉ A ×ˢ A, g z = 0 := by
    intro z h
    by_contra ht
    have hu := hs (inSquare D z) ht
    have hx := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hu)
    have hy := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hu)
    simp [inSquare] at hx hy
    exact h ⟨⟨by linarith only [hx],by linarith only [hx]⟩,
      ⟨by linarith only [hy],by linarith only [hy]⟩⟩
  have ha := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.prod volume) hz
  rw [setIntegral_prod g hg.integrableOn] at ha
  have hd : 0 ≤ 2*D := by positivity
  unfold area Quadrature.plane
  simp_rw [intervalIntegral.integral_of_le hd]
  refine ha.trans ?_
  change (∫ y : ℝ × ℝ, g y) = ∫ z, f z
  rw [←Complex.volume_preserving_equiv_real_prod.integral_comp' g]
  change (∫ z, (g ∘ ⇑Complex.measurableEquivRealProd) z) = ∫ z, f z
  rw [he,integral_sub_right_eq_self]

theorem mean_compact (s : F.Fits b a r) (hr : 0 < r) : HasCompactSupport F.mean :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (b:ℝ))
    fun z hz => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact le_of_not_gt fun h => hz (mean_outside s hr _ h))

theorem area_mul (s : F.Fits b a r) (hr : 0 < r) (hg : Continuous g) :
    area ((b:ℝ)+1) (fun z => F.mean z * g z) = ∫ z, F.mean z * g z := by
  apply area_eq (by positivity) (F.mean_cont.mul hg) (pair_int F.mean_cont (mean_compact s hr) hg)
  intro z hz
  by_contra! h
  exact hz (by rw [Pi.mul_apply,mean_outside s hr _ (by linarith only [h]),zero_mul])

end Local
end PeresOne.Lattice
end
end PartAreaSupport

section PartGreenMode

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

variable {B B' B'' a r : ℝ} {F : Profile B} {G : Profile B'} {U : Profile B''} {b : ℕ}

structure Solves (b : ℕ) (u f g : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  inside : ∀ z, u z ≠ 0 → ‖z‖ ≤ (b:ℝ)
  equation : ∀ z, f z - g z = -lap u z

theorem Solves.compact (hu : Solves b u f g) : HasCompactSupport u :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (b:ℝ))
    fun z hz => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hu.inside z hz)

theorem Solves.integrable (hu : Solves b u f g) : Integrable u :=
  hu.smooth.continuous.integrable_of_hasCompactSupport hu.compact

theorem Solves.coeff (hu : Solves b u F.mean G.mean)
    (s : F.Fits b a r) (t : G.Fits b a r) (hr : 0 < r) (k l : ℤ) :
    coefficient ((b:ℝ)+1) F.mean k l - coefficient ((b:ℝ)+1) G.mean k l =
      ∫ z, u z * basis ((b:ℝ)+1) k l z := by
  let D := (b:ℝ)+1
  let v := basis D k l
  have hc : Continuous v := basis_cont D k l
  unfold coefficient
  rw [area_mul s hr hc,area_mul t hr hc,←sub_div,←integral_sub
    (pair_int F.mean_cont (mean_compact s hr) hc) (pair_int G.mean_cont (mean_compact t hr) hc)]
  by_cases hk : k = 0
  · simp [basis,tone,Sine.freq,hk,v,D]
  by_cases hl : l = 0
  · simp [basis,tone,Sine.freq,hl,v,D]
  have hv := value_pos (D := D) (l := l) (by unfold D; positivity) hk
  apply (div_eq_iff hv.ne').mpr
  change (∫ z, F.mean z * v z - G.mean z * v z) = (∫ z, u z * v z) * value D k l
  simp_rw [←sub_mul,hu.equation,neg_mul]
  rw [integral_neg,lap_pair hu.smooth hu.compact (basis_c2 D k l)]
  simp_rw [lap_basis]
  have he (z : ℂ) : u z * (-value D k l * v z) = -((u z * v z) * value D k l) := by ring
  change -(∫ z, u z * (-value D k l * v z)) = _
  simp_rw [he]
  rw [integral_neg,neg_neg,integral_mul_const]

theorem mode_limit (hu : Solves b u F.mean G.mean)
    (s : F.Fits b a r) (t : G.Fits b a r) (hr : 0 < r)
    (hv : v ∈ modes ((b:ℝ)+1)) :
    Continuous v ∧ Tendsto (fun n => probe F b n v - probe G b n v) atTop
      (𝓝 (∫ z, u z * v z)) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hw
    refine ⟨basis_cont _ _ _,?_⟩
    rw [←hu.coeff s t hr]
    exact (probe_basis (F := F) b k l).sub (probe_basis (F := G) b k l)
  | zero => exact ⟨continuous_const,by simp⟩
  | add v w _ _ hv hw =>
    refine ⟨hv.1.add hw.1,?_⟩
    simp only [map_add,Pi.add_apply,mul_add]
    rw [integral_add (pair_int hu.smooth.continuous hu.compact hv.1)
      (pair_int hu.smooth.continuous hu.compact hw.1)]
    convert hv.2.add hw.2 using 1
    ext n
    ring
  | smul c v _ hv =>
    refine ⟨continuous_const.mul hv.1,?_⟩
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,←mul_sub,
      mul_left_comm (u _) c,integral_const_mul]
    exact hv.2.const_mul c

end Local
end PeresOne.Lattice
end
end PartGreenMode

section PartGreenInvert

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

variable {B B' B'' a r : ℝ} {F : Profile B} {G : Profile B'} {U : Profile B''} {b : ℕ}

theorem Solves.error (hu : Solves b u f g) (hf : Continuous v) {w : ℂ → ℝ}
    (hw : Continuous w) {δ : ℝ} (he : ∀ z ∈ solid ((b:ℝ)+1), |v z - w z| ≤ δ) :
    |(∫ z, u z * v z) - (∫ z, u z * w z)| ≤ (∫ z, |u z|) * δ := by
  have ha := pair_int hu.smooth.continuous hu.compact hf
  have hb := pair_int hu.smooth.continuous hu.compact hw
  rw [←integral_sub ha hb,←integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (ha.sub hb).abs (hu.integrable.abs.mul_const δ) ?_)
  intro z
  change |u z * v z - u z * w z| ≤ |u z| * δ
  rw [←mul_sub,abs_mul]
  by_cases hz : u z = 0
  · simp [hz]
  · have hu' := (hu.inside z hz).trans (le_add_of_nonneg_right zero_le_one)
    have hs : z ∈ solid ((b:ℝ)+1) := ⟨(Complex.abs_re_le_norm _).trans hu',
      (Complex.abs_im_le_norm _).trans hu'⟩
    exact mul_le_mul_of_nonneg_left (he z hs) (abs_nonneg _)

theorem Solves.response (hu : Solves b u F.mean G.mean)
    (s : F.Fits b a r) (t : G.Fits b a r) (t' : U.Fits b a r) (hr : 0 < r) :
    green ((b:ℝ)+1) F.mean U.mean - green ((b:ℝ)+1) G.mean U.mean =
      ∫ z, u z * U.mean z := by
  have hlim := (probe_limit s t' hr).sub (probe_limit t t' hr)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := ∫ z, |u z|
  have hc : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  let M := 4*limitBound b+c
  have hM : 0 < M := by unfold M limitBound; positivity
  let δ := ε/M
  have hd : 0 < δ := div_pos hε hM
  obtain ⟨v,hv,he⟩ := mean_approx t' hr hd
  obtain ⟨hv',hh⟩ := mode_limit hu s t hr hv
  have hb : |green ((b:ℝ)+1) F.mean U.mean - green ((b:ℝ)+1) G.mean U.mean -
      (∫ z, u z * v z)| ≤ δ*(4*limitBound b) := by
    apply le_of_tendsto (hlim.sub hh).abs
    filter_upwards [probe_sub s hr hd.le he,probe_sub t hr hd.le he] with n hn hm
    change |probe F b n U.mean - probe G b n U.mean -
      (probe F b n v - probe G b n v)| ≤ _
    rw [show ∀ x y z w : ℝ, x-y-(z-w) = x-z-(y-w) by intros; ring]
    exact (abs_sub _ _).trans ((add_le_add hn hm).trans_eq (by ring))
  refine (abs_sub_le _ (∫ z, u z * v z) _).trans ((add_le_add hb
    ((abs_sub_comm _ _).trans_le (hu.error U.mean_cont hv' he))).trans ?_)
  change δ*(4*limitBound b) + c*δ ≤ _
  rw [zero_add,show δ*(4*limitBound b)+c*δ = δ*M by unfold M; ring]
  exact (div_mul_cancel₀ ε hM.ne').le

end Local
end PeresOne.Lattice
end
end PartGreenInvert
end ArchiveInversion

section ArchiveLocalKernel
section PartRadialLog

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open scoped ContDiff
namespace Radial
variable {x r t : ℝ}

def cutoff (t : ℝ) := Real.smoothTransition (2*t-1)
def rate (t : ℝ) := cutoff t / t
def primitive (t : ℝ) := ∫ x in (1:ℝ)..t, rate x

theorem cutoff_zero (ht : t ≤ 1/2) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [ht])
theorem cutoff_one (ht : 1 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ht])

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutoff_mono : Monotone cutoff :=
  fun _ _ he => Real.smoothTransition.monotone (by linarith only [he])

theorem rate_smooth : ContDiff ℝ ∞ rate := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with z hz
    exact (congrArg (fun a => a / z) (cutoff_zero (le_of_lt hz))).trans (zero_div z)
  · exact cutoff_smooth.contDiffAt.div contDiffAt_id hy

theorem rate_identity (t : ℝ) : rate t + deriv rate t * t = deriv cutoff t := by
  have he : (rate * fun y => y) = cutoff := by
    funext y
    by_cases hz : y = 0
    · simp [hz,cutoff_zero (show (0:ℝ) ≤ 1/2 by norm_num)]
    exact div_mul_cancel₀ _ hz
  have h := ((rate_smooth.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_id' t)).deriv
  rw [he] at h
  linarith only [h]

theorem primitive_der (t : ℝ) : HasDerivAt primitive (rate t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (rate_smooth.continuous.intervalIntegrable _ _)
    rate_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    rate_smooth.continuous.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (primitive_der z).differentiableAt,?_⟩
  rw [show deriv primitive = rate from funext fun z => (primitive_der z).deriv]
  exact rate_smooth

theorem primitive_log (ht : 1 ≤ t) : primitive t = Real.log t := by
  have he : (0:ℝ) ∉ Set.uIcc (1:ℝ) t := by rw [Set.uIcc_of_le ht]; simp
  unfold primitive
  refine Eq.trans ?_ ((integral_one_div he).trans (congrArg Real.log (div_one t)))
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le ht] at hz
  rw [rate,cutoff_one hz.1]

end Radial
end Local
end PeresOne.Lattice
end
end PartRadialLog

section PartRadialProfile

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open scoped ContDiff
namespace Radial
variable {x r t : ℝ}

def raw (z : ℂ) := deriv cutoff (‖z‖^2)
def mass := ∫ z, raw z
def density (z : ℂ) := raw z / mass

theorem raw_smooth : ContDiff ℝ ∞ raw :=
  (contDiff_infty_iff_deriv.mp cutoff_smooth).2.comp (contDiff_norm_sq ℝ)

theorem raw_nn (z : ℂ) : 0 ≤ raw z := cutoff_mono.deriv_nonneg

theorem raw_support (z : ℂ) (h : raw z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra! hz
  have he : cutoff =ᶠ[𝓝 (‖z‖^2)] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (show (1:ℝ) < ‖z‖^2 by nlinarith)] with u hu
    exact cutoff_one (le_of_lt hu)
  exact h ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq he).deriv

theorem raw_compact : HasCompactSupport raw :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1) fun z h =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact raw_support z h)

theorem raw_nonzero : ∃ z, raw z ≠ 0 := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope cutoff (show (0:ℝ)<1 by norm_num)
    cutoff_smooth.continuous.continuousOn
    (cutoff_smooth.differentiable (by simp)).differentiableOn
  rw [cutoff_zero (by norm_num : (0:ℝ) ≤ 1/2),cutoff_one le_rfl] at he
  refine ⟨(Real.sqrt x : ℂ),?_⟩
  rw [raw,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx.1.le,he]
  norm_num

theorem mass_pos : 0 < mass := by
  obtain ⟨z,hz⟩ := raw_nonzero
  exact raw_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    raw_compact raw_nn hz

theorem density_smooth : ContDiff ℝ ∞ density := raw_smooth.div_const _

theorem density_radial {x y : ℂ} (h : ‖x‖ = ‖y‖) : density x = density y := by
  simp only [density,raw,h]

theorem density_compact : HasCompactSupport density := by
  apply raw_compact.mono
  intro z hz h
  exact hz (by rw [density,h,zero_div])

theorem density_kernel : ∃ B, Window.Kernel density B := by
  obtain ⟨B,hB⟩ := density_compact.exists_bound_of_continuous density_smooth.continuous
  refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,density_smooth.continuous,
    fun z => div_nonneg (raw_nn z) mass_pos.le,?_,?_,?_⟩
  · intro z
    exact (le_abs_self _).trans ((hB z).trans (le_max_right _ _))
  · rw [show density = fun z => raw z / mass from rfl,integral_div]
    exact div_self mass_pos.ne'
  · intro z hz
    exact raw_support z fun he => hz (by rw [density,he,zero_div])

def profile (r : ℝ) (z : ℂ) := -(primitive (‖z‖^2/r^2) + Real.log (r^2)) / (4*mass)

theorem profile_smooth (r : ℝ) : ContDiff ℝ ∞ (profile r) :=
  (((primitive_smooth.comp ((contDiff_norm_sq ℝ).div_const (r^2))).add
    contDiff_const).neg.div_const _)

theorem outside (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖) :
    profile r z = -Real.log (‖z‖^2) / (4*mass) := by
  have hp := hr.trans_le hz
  rw [profile,primitive_log ((one_le_div (by positivity)).mpr (by nlinarith)),
    Real.log_div (by positivity) (by positivity),sub_add_cancel]

theorem scaled_eq (hr : 0 < r) (y z : ℂ) :
    Window.scaled density y r z =
      deriv cutoff (‖z-y‖^2/r^2) / mass / r^2 := by
  rw [Window.scaled,density,raw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    norm_sub_rev z y,mul_pow,inv_pow,inv_mul_eq_div]

end Radial
end Local
end PeresOne.Lattice
end
end PartRadialProfile

section PartDirectional

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

variable {z w : ℂ}

theorem dir_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : ℂ) :
    dir w (fun x => u x + v x) z = dir w u z + dir w v z := by
  simp only [dir,fderiv_fun_add hu hv,add_apply]

theorem dir_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : ℂ) :
    dir w (fun x => u x - v x) z = dir w u z - dir w v z := by
  simp only [dir,fderiv_fun_sub hu hv,sub_apply]

theorem dir_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : ℂ) :
    dir w (fun x => u x * v x) z = u z * dir w v z + v z * dir w u z := by
  simp only [dir,fderiv_fun_mul hu hv,add_apply,
    smul_apply,smul_eq_mul]

theorem dir_div (hu : DifferentiableAt ℝ u z) (w : ℂ) (c : ℝ) :
    dir w (fun x => u x / c) z = dir w u z / c := by
  simp only [div_eq_inv_mul,dir,fderiv_const_mul hu,
    smul_apply,smul_eq_mul]

theorem dir_chain {p : ℝ → ℝ} {a : ℝ} (hu : DifferentiableAt ℝ u z)
    (hp : HasDerivAt p a (u z)) (w : ℂ) :
    dir w (fun x => p (u x)) z = a * dir w u z := by
  unfold dir
  change fderiv ℝ (p ∘ u) z w = _
  rw [(hp.comp_hasFDerivAt z hu.hasFDerivAt).fderiv]
  rfl

theorem lap_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    lap (fun x => u x - v x) z = lap u z - lap v z := by
  have he (w : ℂ) : dir w (fun x => u x - v x) = fun x => dir w u x - dir w v x :=
    funext fun _ => dir_sub (hu.differentiable (by norm_num) _)
      (hv.differentiable (by norm_num) _) w
  have hd (w : ℂ) := dir_sub ((dir_c1 hu w).differentiable one_ne_zero z)
    ((dir_c1 hv w).differentiable one_ne_zero z) w
  rw [lap,he,he,hd,hd,lap,lap]
  ring

theorem lap_div (hu : ContDiff ℝ 2 u) (c : ℝ) (z : ℂ) :
    lap (fun x => u x / c) z = lap u z / c := by
  have he (w : ℂ) : dir w (fun x => u x / c) = fun x => dir w u x / c :=
    funext fun _ => dir_div (hu.differentiable (by norm_num) _) w c
  have hd (w : ℂ) := dir_div ((dir_c1 hu w).differentiable one_ne_zero z) w c
  rw [lap,he,he,hd,hd,lap,add_div]

theorem negative_lap (hu : ContDiff ℝ 2 u) (c : ℝ) (z : ℂ) :
    lap (fun x => -(u x+c)) z = -lap u z := by
  have he : (fun x => -(u x+c)) = (fun x => -c-u x) := by ext; ring
  rw [he,lap_sub contDiff_const hu]
  have hd (w : ℂ) : dir w (fun _ => -c) = fun _ => 0 := by ext; simp [dir]
  rw [lap,hd,hd]
  simp [dir]

end Local
end PeresOne.Lattice
end
end PartDirectional

section PartHolomorphic

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

variable {F G : ℂ → ℂ}

def modSq (F : ℂ → ℂ) (z : ℂ) := ‖F z‖^2

theorem modSq_c2 (hf : Differentiable ℂ F) : ContDiff ℝ 2 (modSq F) :=
  (contDiff_norm_sq ℝ).comp (hf.contDiff.restrict_scalars ℝ)

theorem dir_coord (hf : Differentiable ℂ F) (p : ℂ →L[ℝ] ℝ) (w z : ℂ) :
    dir w (fun x => p (F x)) z = p (w * deriv F z) := by
  have he := p.hasFDerivAt.comp z ((hf z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (p ∘ F) z w = _
  rw [he.fderiv]
  rfl

theorem coord_diff (hf : Differentiable ℂ F) (p : ℂ →L[ℝ] ℝ) :
    Differentiable ℝ (fun x => p (F x)) :=
  p.differentiable.comp (hf.restrictScalars ℝ)

def compD (p : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) (z : ℂ) := p (F z) * p (F z)

theorem compD_diff (hf : Differentiable ℂ F) (p : ℂ →L[ℝ] ℝ) :
    Differentiable ℝ (compD p F) :=
  (coord_diff hf p).mul (coord_diff hf p)

theorem compD_dir (hf : Differentiable ℂ F) (p : ℂ →L[ℝ] ℝ) (w : ℂ) :
    dir w (compD p F) = fun z =>
      p (F z) * p (w * deriv F z) + p (F z) * p (w * deriv F z) := by
  funext z
  unfold compD
  rw [dir_mul (coord_diff hf p z) (coord_diff hf p z),dir_coord hf]

theorem compD_second (hf : Differentiable ℂ F) (p : ℂ →L[ℝ] ℝ) (w z : ℂ) :
    dir w (dir w (compD p F)) z =
      2 * (p (F z) * p (w * (w * deriv (deriv F) z)) + p (w * deriv F z)^2) := by
  let G := fun x => w * deriv F x
  have hg : Differentiable ℂ G := hf.deriv.const_mul w
  have he : deriv G z = w * deriv (deriv F) z := deriv_const_mul w (hf.deriv z)
  have hc : DifferentiableAt ℝ (fun x => p (F x) * p (G x)) z := (coord_diff hf p z).mul (coord_diff hg p z)
  rw [compD_dir hf,dir_add hc hc,dir_mul (coord_diff hf p z) (coord_diff hg p z),
    dir_coord hf,dir_coord hg,he]
  unfold G
  ring

theorem modSq_split (F : ℂ → ℂ) :
    modSq F = fun z => compD Complex.reCLM F z + compD Complex.imCLM F z := by
  funext z
  rw [modSq,Complex.sq_norm,Complex.normSq_apply]
  rfl

theorem modSq_dir (hf : Differentiable ℂ F) (w : ℂ) :
    dir w (modSq F) = fun z =>
      dir w (compD Complex.reCLM F) z + dir w (compD Complex.imCLM F) z := by
  rw [modSq_split]
  exact funext fun _ => dir_add (compD_diff hf _ _) (compD_diff hf _ _) _

theorem modSq_second (hf : Differentiable ℂ F) (w z : ℂ) :
    dir w (dir w (modSq F)) z = dir w (dir w (compD Complex.reCLM F)) z +
      dir w (dir w (compD Complex.imCLM F)) z := by
  have hc (p : ℂ →L[ℝ] ℝ) : ContDiff ℝ 2 (compD p F) := by
    have hu : ContDiff ℝ 2 (fun z => p (F z)) :=
      p.contDiff.comp (hf.contDiff.restrict_scalars ℝ)
    exact hu.mul hu
  rw [modSq_dir hf]
  exact dir_add ((dir_c1 (hc _) _).differentiable one_ne_zero _)
    ((dir_c1 (hc _) _).differentiable one_ne_zero _) _

theorem lap_modSq (hf : Differentiable ℂ F) (z : ℂ) :
    lap (modSq F) z = 4 * ‖deriv F z‖^2 := by
  simp only [lap,modSq_second hf,compD_second hf,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

theorem sq_modSq (hf : Differentiable ℂ F) (z : ℂ) :
    dir 1 (modSq F) z ^ 2 + dir Complex.I (modSq F) z ^ 2 =
      4 * modSq F z * ‖deriv F z‖^2 := by
  simp only [modSq_dir hf,compD_dir hf]
  simp [modSq,Complex.sq_norm,Complex.normSq_apply]
  ring

end Local
end PeresOne.Lattice
end
end PartHolomorphic

section PartRadialChange

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open scoped ContDiff
namespace Radial
variable {x r t : ℝ}

variable {F : ℂ → ℂ}

theorem primitive_second (hu : ContDiff ℝ 2 u) (w z : ℂ) :
    dir w (dir w (fun x => primitive (u x))) z =
      rate (u z) * dir w (dir w u) z + deriv rate (u z) * (dir w u z)^2 := by
  have hd := hu.differentiable (by norm_num)
  have he : dir w (fun x => primitive (u x)) = fun x => rate (u x) * dir w u x :=
    funext fun _ => dir_chain (hd _) (primitive_der _) _
  have hv := rate_smooth.differentiable (by simp)
  have hg : DifferentiableAt ℝ (fun x => rate (u x)) z := (hv.comp hd) z
  rw [he,dir_mul hg ((dir_c1 hu w).differentiable one_ne_zero z),
    dir_chain (hd _) (hv _).hasDerivAt]
  ring

theorem primitive_lap (hu : ContDiff ℝ 2 u) (z : ℂ) :
    lap (fun x => primitive (u x)) z =
      rate (u z) * lap u z + deriv rate (u z) *
        (dir 1 u z ^ 2 + dir Complex.I u z ^ 2) := by
  rw [lap,primitive_second hu,primitive_second hu,lap]
  ring

theorem ratio_lap (hf : Differentiable ℂ F) (r : ℝ) (z : ℂ) :
    lap (fun x => primitive (modSq F x/r^2)) z =
      deriv cutoff (modSq F z/r^2) * (4 * ‖deriv F z‖^2 / r^2) := by
  have hu := modSq_c2 hf
  have hd := hu.differentiable (by norm_num)
  rw [primitive_lap (hu.div_const _),lap_div hu,lap_modSq hf,dir_div (hd z),dir_div (hd z),
    div_pow,div_pow,←add_div,sq_modSq hf,←rate_identity]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem profile_lap (hf : Differentiable ℂ F) (r : ℝ) (z : ℂ) :
    -lap (fun x => profile r (F x)) z =
      ‖deriv F z‖^2 * (deriv cutoff (‖F z‖^2/r^2) / mass / r^2) := by
  have hu : ContDiff ℝ 2 (fun x => primitive (modSq F x/r^2)) :=
    (primitive_smooth.of_le (by simp)).comp ((modSq_c2 hf).div_const _)
  change -lap (fun x => -(primitive (modSq F x/r^2) + Real.log (r^2)) / (4*mass)) z = _
  rw [lap_div ((hu.add contDiff_const).neg),negative_lap hu,ratio_lap hf]
  unfold modSq
  ring

theorem pullback_lap (hf : Differentiable ℂ F) (hr : 0 < r) (y z : ℂ) :
    -lap (fun x => profile r (F x-y)) z =
      ‖deriv F z‖^2 * Window.scaled density y r (F z) := by
  have hg : Differentiable ℂ (fun x => F x-y) := hf.sub_const _
  rw [profile_lap hg,deriv_sub_const,scaled_eq hr]

end Radial
end Local
end PeresOne.Lattice
end
end PartRadialChange
end ArchiveLocalKernel

section ArchiveConformal
section PartPatch

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

def core (K : ℕ) := closedBall (0:ℂ) (K:ℝ)
def patch (K : ℕ) := ball (0:ℂ) ((K:ℝ)+1)
def buffered (K : ℕ) := closedBall (0:ℂ) ((K:ℝ)+1)
abbrev Point (K : ℕ) := ↥(core K)

theorem core_patch (K : ℕ) : core K ⊆ patch K :=
  closedBall_subset_ball (lt_add_one _)

theorem patch_buffer (K : ℕ) : patch K ⊆ buffered K := ball_subset_closedBall

structure Chart (K : ℕ) where
  map : ℂ → ℂ
  analytic : Differentiable ℂ map
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo ≤ hi
  bound : ∀ x ∈ buffered K, ∀ y ∈ buffered K, lo * dist x y ≤ dist (map x) (map y) ∧
    dist (map x) (map y) ≤ hi * dist x y
  range : ∀ x ∈ core K, map x ∈ solid 4

namespace Chart
variable (c : Chart K)

theorem inj : InjOn c.map (buffered K) := by
  intro x hx y hy he
  by_contra hn
  have hh := (c.bound x hx y hy).1
  rw [he,dist_self] at hh
  exact (not_lt_of_ge hh) (mul_pos c.positive (dist_pos.mpr hn))

theorem open_map : IsOpenMap c.map := by
  have ha : AnalyticOnNhd ℂ c.map univ := fun z _ => c.analytic.analyticAt z
  apply ha.is_constant_or_isOpenMap.resolve_left
  rintro ⟨_,hw⟩
  have h₀ : (0:ℂ) ∈ buffered K := mem_closedBall.mpr (by simp; positivity)
  have h₁ : (1:ℂ) ∈ buffered K := mem_closedBall.mpr (by simp)
  exact zero_ne_one (c.inj h₀ h₁ ((hw _).trans (hw _).symm))

theorem buffer_exists :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ core K, closedBall (c.map x) r ⊆ c.map '' patch K := by
  have hc : IsCompact (c.map '' core K) :=
    (isCompact_closedBall _ _).image c.analytic.continuous
  obtain ⟨δ,hδ,he⟩ := hc.exists_thickening_subset_open
    (c.open_map _ isOpen_ball) (image_mono (core_patch K))
  refine ⟨δ/2,half_pos hδ,fun x hx z hz => he ?_⟩
  exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hx,(mem_closedBall.mp hz).trans_lt
    (half_lt_self hδ)⟩

def jac (z : ℂ) := ‖deriv c.map z‖^2

theorem jac_nn (z : ℂ) : 0 ≤ c.jac z := sq_nonneg _

theorem jac_cont : Continuous c.jac := c.analytic.deriv.continuous.norm.pow 2

theorem det_scale (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two,Complex.sq_norm,Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply]

theorem change (g : ℂ → ℝ) :
    (∫ y in c.map '' patch K, g y) = ∫ z in patch K, c.jac z * g (c.map z) := by
  have hf (x : ℂ) (_ : x ∈ patch K) :=
    ((c.analytic x).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s := patch K)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (show MeasurableSet (patch K) from isOpen_ball.measurableSet) hf (c.inj.mono (patch_buffer _))]
  simp only [det_scale,abs_of_nonneg (sq_nonneg (_:ℝ)),smul_eq_mul,jac]

end Chart

end Local
end PeresOne.Lattice
end
end PartPatch

section PartPatchSupport

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

structure Small (c : Chart K) (r : ℝ) : Prop where
  positive : 0 < r
  short : r ≤ c.lo/2
  inner : ∀ x : Point K, closedBall (c.map x.val) r ⊆ c.map '' patch K

theorem small_exists (c : Chart K) : ∃ r, c.Small r := by
  obtain ⟨r,hr,h⟩ := c.buffer_exists
  exact ⟨min r (c.lo/2),lt_min hr (half_pos c.positive),min_le_right _ _,
    fun x => (closedBall_subset_closedBall (min_le_left _ _)).trans (h _ x.property)⟩

theorem Small.mono {s : ℝ} (h : c.Small r) (hs : 0 < s) (he : s ≤ r) : c.Small s :=
  ⟨hs,he.trans h.short,fun x => (closedBall_subset_closedBall he).trans (h.inner x)⟩

def Near (c : Chart K) (x : Point K) (r : ℝ) (g : ℂ → ℝ) :=
  ∀ y, g y ≠ 0 → dist (c.map x.val) y ≤ r

def back (c : Chart K) (g : ℂ → ℝ) := (patch K).indicator (g ∘ c.map)
def pull (c : Chart K) (g : ℂ → ℝ) := fun z => c.jac z * c.back g z

theorem Near.dist (hg : c.Near x r g) (hz : c.back g z ≠ 0) :
    dist x.val z ≤ r/c.lo := by
  have he : z ∈ patch K := by
    by_contra ht
    exact hz (indicator_of_notMem ht _)
  rw [back,indicator_of_mem he] at hz
  rw [le_div_iff₀ c.positive,mul_comm]
  exact (c.bound _ (patch_buffer _ (core_patch _ x.property)) _
    (patch_buffer _ he)).1.trans (hg _ hz)

theorem Near.le (hg : c.Near x r g) (h : c.Small r) (hz : c.back g z ≠ 0) :
    ‖z‖ ≤ (K:ℝ)+1/2 := by
  have hx := mem_closedBall.mp x.property
  rw [dist_zero_right] at hx
  exact (norm_center x.val z).trans (add_le_add hx
    ((hg.dist hz).trans ((div_le_iff₀ c.positive).mpr (by linarith only [h.short]))))

theorem back_in (c : Chart K) (g : ℂ → ℝ) (hz : z ∈ patch K) :
    c.back g =ᶠ[𝓝 z] g ∘ c.map := by
  filter_upwards [(show IsOpen (patch K) from isOpen_ball).eventually_mem hz] with y hy
  exact indicator_of_mem hy _

theorem Near.off (hg : c.Near x r g) (h : c.Small r) (hz : z ∉ patch K) :
    c.back g =ᶠ[𝓝 z] fun _ => 0 := by
  have he : (K:ℝ)+1 ≤ ‖z‖ := le_of_not_gt fun hu => hz (mem_ball.mpr
    (by rw [dist_zero_right]; exact hu))
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (show (K:ℝ)+1/2 < ‖z‖ by linarith only [he]))] with y hy
  exact not_ne_iff.mp fun hn => not_lt_of_ge (hg.le h hn) hy

theorem Near.smooth (hg : c.Near x r g) (h : c.Small r) (hc : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (c.back g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ patch K
  · exact (hc.comp (c.analytic.contDiff.restrict_scalars ℝ)).contDiffAt.congr_of_eventuallyEq
      (back_in c g hy)
  · exact contDiffAt_const.congr_of_eventuallyEq (hg.off h hy)

theorem Near.cont (hg : c.Near x r g) (h : c.Small r) (hc : Continuous g) :
    Continuous (c.pull g) := by
  apply c.jac_cont.mul
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ patch K
  · exact (hc.comp c.analytic.continuous).continuousAt.congr (back_in c g hy).symm
  · exact (hg.off h hy).continuousAt

theorem Near.integral (hg : c.Near x r g) (h : c.Small r) :
    (∫ z, c.pull g z) = ∫ y, g y := by
  have he : c.pull g = (patch K).indicator (fun z => c.jac z * g (c.map z)) := by
    ext z
    by_cases hz : z ∈ patch K <;> simp [pull,back,hz]
  rw [he,integral_indicator (show MeasurableSet (patch K) from isOpen_ball.measurableSet),←c.change]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  exact not_ne_iff.mp fun hz => hy (h.inner x (mem_closedBall.mpr
    ((dist_comm _ _).trans_le (hg y hz))))

theorem Near.integral_pair (hg : c.Near x r g) (h : c.Small r) (f : ℂ → ℝ) :
    (∫ z, c.back f z * c.pull g z) = ∫ y, f y * g y := by
  have hf : c.Near x r (fun y => f y * g y) :=
    fun y hy => hg y (right_ne_zero_of_mul hy)
  refine Eq.trans ?_ (hf.integral h)
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ patch K <;> simp [pull,back,hz,mul_left_comm]

end Chart
end Local
end PeresOne.Lattice
end
end PartPatchSupport

section PartAveraged

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

theorem lap_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    lap (fun x => u x + v x) z = lap u z + lap v z := by
  have he (w : ℂ) : dir w (fun x => u x + v x) = fun x => dir w u x + dir w v x :=
    funext fun _ => dir_add (hu.differentiable (by norm_num) _)
      (hv.differentiable (by norm_num) _) w
  have hd (w : ℂ) := dir_add ((dir_c1 hu w).differentiable one_ne_zero z)
    ((dir_c1 hv w).differentiable one_ne_zero z) w
  rw [lap,he,he,hd,hd,lap,lap]
  ring

theorem lap_zero (z : ℂ) : lap (fun _ => 0) z = 0 := by
  have hd (w : ℂ) : dir w (fun _ => 0) = fun _ => 0 := by ext; simp [dir]
  rw [lap,hd,hd,hd,hd,add_zero]

theorem lap_sum (A : Finset ℕ) {u : ℕ → ℂ → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i)) (z : ℂ) :
    lap (fun x => ∑ i ∈ A, u i x) z = ∑ i ∈ A, lap (u i) z := by
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,lap_zero]
  | @insert i A hi ih =>
    simp_rw [sum_insert hi]
    rw [lap_add (hu i) (ContDiff.sum (fun j _ => hu j)),ih]

theorem lap_local {z : ℂ} (h : u =ᶠ[𝓝 z] v) : lap u z = lap v z := by
  have hd (w : ℂ) : dir w u =ᶠ[𝓝 z] dir w v :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (fun L : ℂ →L[ℝ] ℝ => L w) he
  rw [lap,lap]
  exact congrArg₂ (· + ·) (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) ((hd 1).fderiv_eq (𝕜 := ℝ)))
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) ((hd Complex.I).fderiv_eq (𝕜 := ℝ)))

namespace Radial
open Window
variable {B : ℝ} {F : ℂ → ℂ} {n : ℕ} {t : ℤ}

def potential (n : ℕ) (t : ℤ) (y z : ℂ) :=
  (∑ i ∈ range n, Radial.profile (rad n t i) (z-y)) / (n:ℝ)

theorem pot_c2 (n : ℕ) (t : ℤ) (y : ℂ) : ContDiff ℝ 2 (potential n t y) :=
  (ContDiff.sum (fun i _ => ((profile_smooth _).of_le (by simp)).comp
    (contDiff_id.sub contDiff_const))).div_const _

theorem pot_outside (hn : 0 < n) (y z : ℂ) (he : ∀ i, rad n t i ≤ dist y z) :
    potential n t y z = -Real.log (‖z-y‖^2) / (4*mass) := by
  have ho (i : ℕ) := outside (rad_pos n t i) (z := z-y)
    ((he i).trans_eq ((dist_comm y z).trans (dist_eq_norm z y)))
  simp only [potential,ho,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)

theorem pot_lap (hf : Differentiable ℂ F) (h : Kernel density B)
    (hn : 0 < n) (t : ℤ) (y z : ℂ) :
    -lap (fun x => potential n t y (F x)) z =
      ‖deriv F z‖^2 * (Window.profile h hn t y).mean (F z) := by
  let a := fun i x => Radial.profile (rad n t i) (F x-y)
  have hc : ∀ i, ContDiff ℝ 2 (a i) := fun i =>
    ((profile_smooth _).of_le (by simp)).comp
      ((hf.contDiff.restrict_scalars ℝ).sub contDiff_const)
  change -lap (fun x => (∑ i ∈ range n, a i x) / (n:ℝ)) z = _
  rw [lap_div (ContDiff.sum fun i _ => hc i),lap_sum _ hc,←neg_div,←sum_neg_distrib]
  simp only [a,pullback_lap hf (rad_pos _ _ _),Profile.mean,Window.profile,←mul_sum,mul_div_assoc]

end Radial

end Local
end PeresOne.Lattice
end
end PartAveraged

section PartRelative

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B : ℝ} {n m b : ℕ} {t s : ℤ}

def rel (y : ℂ) (n : ℕ) (t : ℤ) (m : ℕ) (s : ℤ) (z : ℂ) :=
  Radial.potential n t y z - Radial.potential m s y z

theorem rel_c2 (y : ℂ) (n : ℕ) (t : ℤ) (m : ℕ) (s : ℤ) :
    ContDiff ℝ 2 (rel y n t m s) :=
  (Radial.pot_c2 _ _ _).sub (Radial.pot_c2 _ _ _)

theorem rel_lap {F : ℂ → ℂ} (hf : Differentiable ℂ F) (h : Kernel Radial.density B)
    (hn : 0 < n) (hm : 0 < m) (t s : ℤ) (y z : ℂ) :
    ‖deriv F z‖^2 * ((profile h hn t y).mean (F z) - (profile h hm s y).mean (F z)) =
      -lap (rel y n t m s ∘ F) z := by
  have hc : ContDiff ℝ 2 F := hf.contDiff.restrict_scalars _
  change _ = -lap (fun x => Radial.potential n t y (F x) - Radial.potential m s y (F x)) z
  erw [lap_sub ((Radial.pot_c2 n t y).comp hc) ((Radial.pot_c2 m s y).comp hc),
    mul_sub,←Radial.pot_lap hf h hn,←Radial.pot_lap hf h hm]
  unfold Function.comp
  ring

theorem near_window (c : Chart K) (x : Point K) (h : Kernel Radial.density B)
    (hn : 0 < n) (he : ∀ i, rad n t i ≤ r) :
    c.Near x r (profile h hn t (c.map x.val)).mean := by
  intro z hz
  by_contra! hgt
  apply hz
  rw [Profile.mean,sum_eq_zero,zero_div]
  intro i _
  exact not_ne_iff.mp fun h' => hgt.not_ge
    ((h.scaled_support _ (rad_pos n t i) _ h').trans (he i))

theorem near_rel (c : Chart K) (x : Point K) (hn : 0 < n) (hm : 0 < m)
    (he : ∀ i, rad n t i ≤ r) (he' : ∀ i, rad m s i ≤ r) :
    c.Near x r (rel (c.map x.val) n t m s) := by
  intro z hz
  by_contra! hgt
  exact hz (sub_eq_zero.mpr ((Radial.pot_outside hn _ _ (fun i => (he i).trans hgt.le)).trans
    (Radial.pot_outside hm _ _ (fun i => (he' i).trans hgt.le)).symm))

theorem solves_target (h : Kernel Radial.density B)
    (hn : 0 < n) (hm : 0 < m) (he : ∀ i, rad n t i ≤ r) (he' : ∀ i, rad m s i ≤ r)
    (c : Chart K) (x : Point K) (hb : ‖c.map x.val‖ + r ≤ (b:ℝ)) :
    Solves b (rel (c.map x.val) n t m s) (profile h hn t (c.map x.val)).mean
      (profile h hm s (c.map x.val)).mean := by
  refine ⟨rel_c2 _ _ _ _ _,fun z hz => ?_,fun z => ?_⟩
  · exact (norm_center _ _).trans ((add_le_add le_rfl (near_rel c x hn hm he he' z hz)).trans hb)
  · simpa only [deriv_id,norm_one,one_pow,one_mul,id_eq,Function.comp_id] using
      rel_lap (F := id) differentiable_id h hn hm t s (c.map x.val) z

theorem solves_source (h : Kernel Radial.density B)
    (hn : 0 < n) (hm : 0 < m) (he : ∀ i, rad n t i ≤ r) (he' : ∀ i, rad m s i ≤ r)
    (x : Point K) (hr : c.Small r) (hb : K+1 ≤ b) :
    Solves b (c.back (rel (c.map x.val) n t m s))
      (c.pull (profile h hn t (c.map x.val)).mean)
      (c.pull (profile h hm s (c.map x.val)).mean) := by
  have ht := near_rel c x hn hm he he'
  refine ⟨ht.smooth hr (rel_c2 _ _ _ _ _),fun z hz => ?_,fun z => ?_⟩
  · refine (ht.le hr hz).trans ?_
    have hl : (K:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast hb
    linarith only [hl]
  · by_cases hz : z ∈ patch K
    · rw [lap_local (c.back_in _ hz)]
      simp only [pull,back,indicator_of_mem hz,Function.comp_apply,←mul_sub,jac]
      exact rel_lap c.analytic h hn hm t s (c.map x.val) z
    · rw [lap_local (ht.off hr hz),lap_zero]
      simp [pull,back,hz]

end Chart
end Local
end PeresOne.Lattice
end
end PartRelative

section PartBoundPull

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

def spread (c : Chart K) := max 2 (1/c.lo)

theorem spread_lo (c : Chart K) : 2 ≤ c.spread := le_max_left _ _
theorem spread_pos (c : Chart K) : 0 < c.spread := lt_of_lt_of_le (by norm_num) c.spread_lo

theorem cap_exists (c : Chart K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ buffered K, c.jac z ≤ C := by
  obtain ⟨C,hC⟩ := (show IsCompact (buffered K) from
    isCompact_closedBall _ _).exists_bound_of_continuousOn c.jac_cont.continuousOn
  exact ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun z hz =>
    (le_abs_self _).trans ((hC z hz).trans (le_max_right _ _))⟩

def cap (c : Chart K) := c.cap_exists.choose
theorem cap_pos (c : Chart K) : 0 < c.cap := c.cap_exists.choose_spec.1
theorem jac_le (c : Chart K) : ∀ z ∈ buffered K, c.jac z ≤ c.cap :=
  c.cap_exists.choose_spec.2

def height (c : Chart K) (B : ℝ) := c.cap * B * c.spread^2

theorem height_pos (c : Chart K) (h : Kernel Radial.density B) : 0 < c.height B :=
  mul_pos (mul_pos c.cap_pos h.positive) (pow_pos c.spread_pos _)

theorem pull_nn (c : Chart K) (hg : ∀ z, 0 ≤ g z) (z : ℂ) : 0 ≤ c.pull g z := by
  apply mul_nonneg (c.jac_nn _)
  by_cases hz : z ∈ patch K
  · rw [back,indicator_of_mem hz]
    exact hg _
  · rw [back,indicator_of_notMem hz]

theorem pull_le (c : Chart K) (hg : ∀ z, g z ≤ B/r^2) (hB : 0 < B) (z : ℂ) :
    c.pull g z ≤ c.height B / (c.spread*r)^2 := by
  have he : c.height B / (c.spread*r)^2 = c.cap * (B/r^2) := by
    rw [height,mul_pow,div_mul_eq_div_div]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 c.spread_pos.ne'),mul_div_assoc]
  rw [he,pull]
  by_cases hz : z ∈ patch K
  · rw [back,indicator_of_mem hz]
    exact (mul_le_mul_of_nonneg_left (hg _) (c.jac_nn z)).trans
      (mul_le_mul_of_nonneg_right (c.jac_le z (patch_buffer _ hz)) (by positivity))
  · rw [back,indicator_of_notMem hz,mul_zero]
    exact mul_nonneg c.cap_pos.le (by positivity)

theorem Near.radius (hg : c.Near x r g) (hr : 0 < r) (hz : c.pull g z ≠ 0) :
    Dist.dist x.val z ≤ c.spread*r := by
  refine (hg.dist (right_ne_zero_of_mul hz)).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by rw [←one_div]; exact le_max_right _ _) hr.le

theorem near_scaled (c : Chart K) (x : Point K) (h : Kernel Radial.density B) (hr : 0 < r) :
    c.Near x r (scaled Radial.density (c.map x.val) r) :=
  h.scaled_support _ hr

def test (c : Chart K) (x : Point K) (h : Kernel Radial.density B)
    (hn : 0 < n) (t : ℤ) (hs : ∀ i, c.Small (rad n t i)) : Profile (c.height B) where
  n := n
  hn := hn
  center := x.val
  tol := 2*tol n
  R := fun i => c.spread * rad n t i
  pos := fun i => mul_pos c.spread_pos (rad_pos _ _ _)
  half := fun i => by rw [rad_half,mul_div_assoc]
  f := fun i => c.pull (scaled Radial.density (c.map x.val) (rad n t i))
  cont := fun i _ => (c.near_scaled x h (rad_pos n t i)).cont (hs i)
    ((h.cont.comp (by fun_prop)).div_const _)
  nn := fun _ _ => c.pull_nn (fun _ => div_nonneg (h.nn _) (sq_nonneg _))
  height := fun _ _ => c.pull_le
    (fun _ => div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)) h.positive
  support := fun _ _ _ => (c.near_scaled x h (rad_pos _ _ _)).radius (rad_pos _ _ _)

end Chart
end Local
end PeresOne.Lattice
end
end PartBoundPull

section PartTestFit

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

theorem test_mean (c : Chart K) (x : Point K) (h : Kernel Radial.density B)
    (hn : 0 < n) (t : ℤ) (hs : ∀ i, c.Small (rad n t i)) :
    (c.test x h hn t hs).mean = c.pull (profile h hn t (c.map x.val)).mean := by
  ext z
  by_cases hz : z ∈ patch K
  · simp only [Profile.mean,test,profile,pull,back,indicator_of_mem hz,Function.comp_apply,
      ←mul_sum,mul_div_assoc]
  · simp [Profile.mean,test,pull,back,hz]

theorem test_mass (c : Chart K) (x : Point K) (h : Kernel Radial.density B)
    (hn : 0 < n) (t : ℤ) (hs : ∀ i, c.Small (rad n t i)) (i : ℕ) :
    (∫ z, (c.test x h hn t hs).f i z) = 1 :=
  ((c.near_scaled x h (rad_pos n t i)).integral (hs i)).trans
    (h.scaled_mass _ (rad_pos n t i))

theorem test_fits (c : Chart K) (x : Point K) (h : Kernel Radial.density B)
    (hn : 0 < n) (ht : t ∈ shifts n) (hs : ∀ i, c.Small (rad n t i))
    (he : ∀ i, c.spread * rad n t i ≤ a/12)
    (hb : (K:ℝ) + a/3 ≤ (b:ℝ)) :
    (c.test x h hn t hs).Fits b a (2*tol n) := by
  have hoff (i : ℕ) (hi : i < n) : 2*(2*tol n) ≤ c.spread * rad n t i :=
    mul_le_mul c.spread_lo (tol_le ht hi) (mul_nonneg (by norm_num) (tol_pos n).le)
      c.spread_pos.le
  refine ⟨le_rfl,hoff,fun i _ => he i,?_,?_⟩
  · have hx := mem_closedBall.mp x.property
    rw [dist_zero_right] at hx
    change ‖x.val‖ + 2*(2*tol n) + a/4 ≤ (b:ℝ)
    linarith only [hx,hb,hoff 0 hn,he 0]
  · intro i hi
    exact square_mass (by positivity) ((c.test x h hn t hs).nn i hi)
      (c.test_mass x h hn t hs i)

theorem pull_diff (c : Chart K) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ z, |f z - g z| ≤ ε) (z : ℂ) :
    |c.pull f z - c.pull g z| ≤ c.cap * ε := by
  rw [pull,pull,←mul_sub,abs_mul,abs_of_nonneg (c.jac_nn z)]
  by_cases hz : z ∈ patch K
  · rw [back,back,indicator_of_mem hz,indicator_of_mem hz]
    exact mul_le_mul (c.jac_le z (patch_buffer _ hz)) (he _) (abs_nonneg _) c.cap_pos.le
  · simp only [back,indicator_of_notMem hz,sub_zero,abs_zero,mul_zero]
    exact mul_nonneg c.cap_pos.le hε

theorem test_diff (c : Chart K) (x y : Point K) (h : Kernel Radial.density B)
    (hl : Regular Radial.density M) (hn : 0 < n) (ht : t ∈ shifts n)
    (hs : ∀ i, c.Small (rad n t i)) (z : ℂ) :
    |(c.test x h hn t hs).mean z - (c.test y h hn t hs).mean z| ≤
      c.cap * M * (2:ℝ)^(9*n) * dist (c.map x.val) (c.map y.val) := by
  have hm := hl.1
  rw [test_mean,test_mean]
  exact (c.pull_diff (by positivity) (profile_diff h hl hn ht _ _) z).trans_eq (by ring)

end Chart
end Local
end PeresOne.Lattice
end
end PartTestFit

section PartDiskProject

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

open Window
def factor (K : ℕ) (z : ℂ) : ℝ := if ‖z‖ ≤ (K:ℝ) then 1 else K/‖z‖

theorem factor_bound (K : ℕ) (z : ℂ) : 0 ≤ factor K z ∧ factor K z ≤ 1 := by
  unfold factor
  split
  · simp
  · next h =>
    have hp := lt_of_le_of_lt (Nat.cast_nonneg K) (lt_of_not_ge h)
    exact ⟨by positivity,(div_le_one hp).mpr (lt_of_not_ge h).le⟩

theorem factor_mul (K : ℕ) (z : ℂ) : factor K z * max ‖z‖ (K:ℝ) = K := by
  unfold factor
  split
  · next h => rw [max_eq_right h,one_mul]
  · next h =>
    have hp := lt_of_le_of_lt (Nat.cast_nonneg K) (lt_of_not_ge h)
    rw [max_eq_left (lt_of_not_ge h).le,div_mul_cancel₀ _ hp.ne']

def project (K : ℕ) (z : ℂ) : Point K :=
  ⟨factor K z • z,mem_closedBall.mpr (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (factor_bound K z).1]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (factor_bound K z).1).trans_eq
      (factor_mul K z))⟩

theorem project_same (x : Point K) : project K x.val = x := by
  have he := mem_closedBall.mp x.property
  rw [dist_zero_right] at he
  apply Subtype.ext
  simp [project,factor,he]

theorem project_bound (K : ℕ) (x y : ℂ) :
    dist (project K x).val (project K y).val ≤ 2 * dist x y := by
  let a := factor K x
  let b := factor K y
  let X := max ‖x‖ (K:ℝ)
  let Y := max ‖y‖ (K:ℝ)
  have he : (a-b)*Y = a*(Y-X) := by
    rw [sub_mul,mul_sub]
    exact congrArg (a*Y-·) ((factor_mul K y).trans (factor_mul K x).symm)
  have hf : |Y-X| ≤ dist x y := (abs_max_sub_max_le_abs _ _ _).trans
    ((abs_norm_sub_norm_le y x).trans_eq ((dist_eq_norm y x).symm.trans (dist_comm _ _)))
  have ht : |a-b| * ‖y‖ ≤ dist x y := by
    refine (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ Y from le_max_left _ _) (abs_nonneg _)).trans ?_
    have hp : 0 ≤ Y := (norm_nonneg y).trans (le_max_left _ _)
    rw [←abs_of_nonneg hp,←abs_mul,he,abs_mul,abs_of_nonneg (factor_bound K x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (factor_bound K x).2).trans hf
  refine (dist_triangle (a • x) (a • y) (b • y)).trans ?_
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (factor_bound K x).1,
    dist_eq_norm (a • y),←sub_smul,norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add (mul_le_of_le_one_left dist_nonneg (factor_bound K x).2) ht

def asSquare (x : Point K) : Domain K :=
  ⟨x.val,ball_solid le_rfl x.property⟩

def Chart.locate (c : Chart K) (x : Domain K) : Domain 4 :=
  ⟨c.map (project K x.val).val,by
    norm_num
    exact c.range _ (project K x.val).property⟩

theorem Chart.locate_bound (c : Chart K) (x y : Domain K) :
    dist (c.locate x).val (c.locate y).val ≤ c.hi * (2 * dist x.val y.val) :=
  (c.bound _ (patch_buffer _ (core_patch _ (project K x.val).property))
    _ (patch_buffer _ (core_patch _ (project K y.val).property))).2.trans
    (mul_le_mul_of_nonneg_left (project_bound _ _ _) (c.positive.le.trans c.ordered))

theorem Chart.locate_same (c : Chart K) (x : Point K) :
    (c.locate (asSquare x)).val = c.map x.val := by
  change c.map (project K x.val).val = _
  rw [project_same]

end Local
end PeresOne.Lattice
end
end PartDiskProject
end ArchiveConformal

section ArchiveChartLaw
section PartSiting

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

structure Layout (c : Chart K) (a : ℝ) (b d N T : ℕ) (r : ℝ) : Prop where
  target : Geometry 4 d T 1
  levels : T ≤ N
  buffer : c.Small r
  tiny : r ≤ 1/12
  size : c.spread * r ≤ a/12
  fine : ∀ n ≥ N, ∀ t ∈ shifts n, ∀ i, rad n t i ≤ r
  inside : K+1 ≤ b
  margin : (K:ℝ) + a/3 ≤ (b:ℝ)

theorem layout_exists (c : Chart K) (ha : 0 < a) (R : ℝ) (gt : Geometry 4 d T 1) :
    ∃ (b N : ℕ) (r : ℝ), 1+R ≤ (b:ℝ) ∧ c.Layout a b d N T r := by
  obtain ⟨r₀,h₀⟩ := c.small_exists
  let r := min r₀ (min (1/12) ((a/12)/c.spread))
  have hs := c.spread_pos
  have hp := h₀.positive
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨n₀,_,hn⟩ := onset (show 0 < 12*r by positivity)
  obtain ⟨b,hb⟩ := exists_nat_gt (max (1+R) (max ((K:ℝ)+1) ((K:ℝ)+a/3)))
  obtain ⟨hR,hb⟩ := max_le_iff.mp hb.le
  obtain ⟨hK,ha'⟩ := max_le_iff.mp hb
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hr₂ : r ≤ min (1/12) ((a/12)/c.spread) := min_le_right _ _
  obtain ⟨ht,hu⟩ := le_min_iff.mp hr₂
  refine ⟨b,max T n₀,r,hR,gt,le_max_left _ _,h₀.mono hr hr₁,ht,?_,?_,?_,ha'⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hs).mp hu
  · intro n h t he i
    exact (hn n (le_trans (le_max_right _ _) h) t he i).trans_eq (by ring)
  · exact_mod_cast hK

namespace Layout
variable (w : c.Layout a b d N T r)

theorem start (w : c.Layout a b d N T r) : 0 < N := w.target.start.trans_le w.levels

theorem small (w : c.Layout a b d N T r) (s : Slot N) (i : ℕ) :
    c.Small (rad s.val.1 s.val.2 i) :=
  w.buffer.mono (rad_pos _ _ _) (w.fine _ s.property.1 _ s.property.2 i)

def src (w : c.Layout a b d N T r) (h : Kernel Radial.density B) (i : Index K N) :
    Profile (c.height B) :=
  c.test (project K i.2.val) h (w.start.trans_le i.1.property.1) i.1.val.2 (w.small i.1)

def place (w : c.Layout a b d N T r) (i : Index K N) : Index 4 T :=
  (⟨i.1.val,w.levels.trans i.1.property.1,i.1.property.2⟩,c.locate i.2)

def tgt (w : c.Layout a b d N T r) (h : Kernel Radial.density B) (i : Index K N) :
    Profile B :=
  profiles 4 h w.target.start (w.place i)

theorem src_fits (h : Kernel Radial.density B) (i : Index K N) :
    (w.src h i).Fits b a (2*tol i.1.val.1) :=
  c.test_fits _ h _ i.1.property.2 (w.small i.1)
    (fun j => (mul_le_mul_of_nonneg_left (w.fine _ i.1.property.1 _ i.1.property.2 j)
      c.spread_pos.le).trans w.size) w.margin

theorem tgt_fits (h : Kernel Radial.density B) (i : Index K N) :
    (w.tgt h i).Fits d 1 (tol i.1.val.1) :=
  w.target.fits h (w.place i)

theorem plan (h : Kernel Radial.density B) :
    Plan b a (cost K) (w.src h) (windowsAt K N) := by
  refine ⟨c.height_pos h,sq_nonneg _,fun i =>
    ⟨_,mul_pos (by norm_num) (tol_pos _),w.src_fits h i⟩,?_,level_size K w.start⟩
  exact fun _ _ hi => mem_slots.mp (mem_product.mp hi).1

theorem mean_eq (h : Kernel Radial.density B) (i : Index K N) :
    (w.src h i).mean = c.pull (w.tgt h i).mean :=
  c.test_mean _ h _ _ (w.small i.1)

theorem close (h : Kernel Radial.density B) (i : Index K N) :
    c.Near (project K i.2.val) r (w.tgt h i).mean :=
  c.near_window _ h (w.start.trans_le i.1.property.1) (t := i.1.val.2)
    (w.fine _ i.1.property.1 _ i.1.property.2)

end Layout

end Chart
end Local
end PeresOne.Lattice
end
end PartSiting

section PartRowEquality

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open ScaleProcess Window

theorem Solves.interior_response {B C E a : ℝ} {b : ℕ}
    {F : Profile B} {G : Profile C} {V : Profile E}
    (hu : Solves b u F.mean G.mean) (hF : Interior b a F)
    (hG : Interior b a G) (hV : Interior b a V) :
    green ((b:ℝ)+1) F.mean V.mean - green ((b:ℝ)+1) G.mean V.mean =
      ∫ z, u z * V.mean z := by
  obtain ⟨r,hr,hf,hg,hv⟩ :=
    (eventually_mem_nhdsWithin.and (hF.small.and (hG.small.and hV.small))).exists
  exact hu.response hf hg hv hr

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

namespace Layout
variable (w : c.Layout a b d N T r)

def baseSlot (N : ℕ) : Slot N :=
  ⟨(N,0),le_rfl,mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩

def base (i : Index K N) : Index K N := (baseSlot N,i.2)

def diffPot (c : Chart K) (i : Index K N) :=
  rel (c.locate i.2).val i.1.val.1 i.1.val.2 N 0

theorem source_solution (h : Kernel Radial.density B) (i : Index K N) :
    Solves b (c.back (diffPot c i)) (w.src h i).mean (w.src h (base i)).mean := by
  rw [w.mean_eq,w.mean_eq]
  exact solves_source h (w.start.trans_le i.1.property.1) w.start
    (w.fine _ i.1.property.1 _ i.1.property.2)
    (w.fine N le_rfl 0 (baseSlot N).property.2)
    (project K i.2.val) w.buffer w.inside

theorem target_solution (h : Kernel Radial.density B) (i : Index K N) :
    Solves d (diffPot c i) (w.tgt h i).mean (w.tgt h (base i)).mean := by
  have he := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (c.locate i.2).property.1 (c.locate i.2).property.2)
  change ‖c.map (project K i.2.val).val‖ ≤ _ at he
  exact solves_target h (w.start.trans_le i.1.property.1) w.start
    (w.fine _ i.1.property.1 _ i.1.property.2)
    (w.fine N le_rfl 0 (baseSlot N).property.2)
    c (project K i.2.val) (by
      have hd := w.target.margin
      norm_num at he hd
      linarith only [he,w.tiny,hd])

theorem row_match (h : Kernel Radial.density B) (i j : Index K N) :
    greenMatrix b (w.src h) i j - greenMatrix b (w.src h) (base i) j =
    greenMatrix d (w.tgt h) i j - greenMatrix d (w.tgt h) (base i) j := by
  have hs := (w.plan h).interior
  have ht (u : Index K N) : Interior d 1 (w.tgt h u) := ⟨_,tol_pos _,w.tgt_fits h u⟩
  unfold greenMatrix
  rw [(w.source_solution h i).interior_response (hs i) (hs _) (hs j),
    (w.target_solution h i).interior_response (ht i) (ht _) (ht j),w.mean_eq h j]
  exact (w.close h j).integral_pair w.buffer _

end Layout
end Chart
end Local
end PeresOne.Lattice
end
end PartRowEquality

section PartDifferenceLaw

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

namespace Shift
open ScaleProcess
variable {I J L : Type} {B C : ℝ} {F : I → Profile B} {G : L → Profile C}
    {b d : ℕ} {ν : ProbabilityMeasure (Sample I)} {μ : ProbabilityMeasure (Sample L)}

def relative (e f : J → I) (z : Sample I) : Sample J :=
  fun i => z (e i) - z (f i)

def bothIds (e f : J → I) : J × Bool → I := fun p => if p.2 then e p.1 else f p.1

def signed (w : J → ℝ) : J × Bool → ℝ := fun p => if p.2 then w p.1 else -w p.1

def lift (w : Twin J) : Twin (J × Bool) := (signed w.1,signed w.2)

def diff (A : I → I → ℝ) (e f : J → I) (i j : J) :=
  (A (e i) (e j) - A (f i) (e j)) - (A (e i) (f j) - A (f i) (f j))

theorem relative_meas (e f : J → I) : Measurable (relative e f) := by
  unfold relative
  fun_prop

variable [Fintype J]

theorem projected (e f : J → I) (w : Twin J) :
    projection (lift w) ∘ ScaleProcess.eval (bothIds e f) =
      projection w ∘ (ScaleProcess.eval (id : J → J)) ∘ relative e f := by
  ext z
  simp only [Function.comp_apply,lift,projection,pair,Fintype.sum_prod_type,Fintype.sum_bool,
    ScaleProcess.eval,bothIds,signed,relative,id_eq,Prod.fst_sub,Prod.snd_sub,ite_true,
    Bool.false_eq_true,ite_false,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem quad_signed (A : I → I → ℝ) (e f : J → I) (w : J → ℝ) :
    quadratic (fun i j => A (bothIds e f i) (bothIds e f j)) (signed w) =
      quadratic (diff A e f) w := by
  simp only [quadratic,Fintype.sum_prod_type,Fintype.sum_bool,bothIds,signed,ite_true,
    Bool.false_eq_true,ite_false,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold diff
  ring

theorem quad_lift (A : I → I → ℝ) (e f : J → I) (w : Twin J) :
    twinQuad (fun i j => A (bothIds e f i) (bothIds e f j)) (lift w) =
      twinQuad (diff A e f) w := by
  exact congrArg₂ (· + ·) (quad_signed A e f w.1) (quad_signed A e f w.2)

theorem shifted (hj : Joint b F ν) (e f : J → I) :
    GaussianTwin ((ν.map (relative e f)).map (ScaleProcess.eval (id : J → J)))
      (twinQuad (diff (greenMatrix b F) e f)) := by
  intro w
  have hw := hj.apply (bothIds e f) (lift w)
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map
    (projection_continuous _).measurable (eval_meas _),projected] at hw
  have he : twinQuad (greenMatrix b (F ∘ bothIds e f)) (lift w) =
      twinQuad (diff (greenMatrix b F) e f) w := quad_lift (greenMatrix b F) e f w
  rw [he] at hw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (eval_meas (id : J → J)) (relative_meas e f),Measure.map_map
      (projection_continuous w).measurable ((eval_meas (id : J → J)).comp (relative_meas e f))]
  exact hw

end Shift
end Local
end PeresOne.Lattice
end
end PartDifferenceLaw

section PartMatchLaw

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

namespace Shift
open ScaleProcess
variable {I J L : Type} {B C : ℝ} {F : I → Profile B} {G : L → Profile C}
    {b d : ℕ} {ν : ProbabilityMeasure (Sample I)} {μ : ProbabilityMeasure (Sample L)}

theorem projected_equal [Fintype J] (hj : Joint b F ν) (hk : Joint d G μ)
    (e f : J → I) (p q : J → L)
    (he : diff (greenMatrix b F) e f = diff (greenMatrix d G) p q) :
    ν.map (relative e f) = μ.map (relative p q) := by
  have hx := shifted hj e f
  rw [he] at hx
  have hu := GaussianTwin.ext hx (shifted hk p q)
  have ht := congrArg (fun u : ProbabilityMeasure (Twin J) =>
    (u : Measure (Twin J)).map columns) hu
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map columns_meas (eval_meas _),
    show columns ∘ ScaleProcess.eval (id : J → J) = id from rfl,Measure.map_id] at ht
  exact Subtype.ext ht

theorem process_equal (hj : Joint b F ν) (hk : Joint d G μ)
    (e f : J → I) (p q : J → L)
    (he : ∀ i j, diff (greenMatrix b F) e f i j = diff (greenMatrix d G) p q i j) :
    ν.map (relative e f) = μ.map (relative p q) := by
  let m := fun s : Finset J =>
    (ν : Measure (Sample I)).map (relative (e ∘ fun i : s => i.val) (f ∘ fun i : s => i.val))
  have hs : IsProjectiveLimit (α := fun _ => ℝ × ℝ)
      (ν.map (relative e f) : Measure (Sample J)) m := by
    intro s
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map s.measurable_restrict
      (relative_meas e f)]
    rfl
  have ht : IsProjectiveLimit (α := fun _ => ℝ × ℝ)
      (μ.map (relative p q) : Measure (Sample J)) m := by
    intro s
    let a := fun i : s => i.val
    have hu := projected_equal hj hk (e ∘ a) (f ∘ a) (p ∘ a) (q ∘ a)
      (funext fun i => funext fun j => he (a i) (a j))
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map s.measurable_restrict
      (relative_meas p q)]
    exact congrArg Subtype.val hu.symm
  exact Subtype.ext (hs.unique ht)

end Shift

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

namespace Layout
variable (w : c.Layout a b d N T r)

open Shift

theorem same_law (h : Kernel Radial.density B)
    {ν : ProbabilityMeasure (Data K N)} {μ : ProbabilityMeasure (Data 4 T)}
    (hj : Joint b (w.src h) ν) (hk : Joint d (profiles 4 h w.target.start) μ) :
    ν.map (relative id base) = μ.map (relative w.place (w.place ∘ base)) := by
  apply process_equal hj hk
  intro i j
  exact congrArg₂ (· - ·) (w.row_match h i j) (w.row_match h i (base j))

end Layout
end Chart
end Local
end PeresOne.Lattice
end
end PartMatchLaw
end ArchiveChartLaw
