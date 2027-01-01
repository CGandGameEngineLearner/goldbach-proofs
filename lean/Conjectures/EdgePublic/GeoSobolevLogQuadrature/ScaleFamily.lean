import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleCoeff

noncomputable section
namespace GSQ.EllScale
open Filter Metric Set Topology
open scoped ContDiff

abbrev Frame := (ℂ × ℂ) × Data

def coord (i : Fin 10) (z : Frame) : ℝ := z.2.2.2.2 i

def changeV (z : Frame) : ℂ := z.2.2.1 + z.1.2 - z.1.1

def changeP (z : Frame) : ℂ := z.2.1 + coord 0 z * z.1.1

def cutoff (i : Fin 10) (z : Frame) : ℝ :=
  window 1 (coord i z * changeV z)

def raw (ξ : ℂ) (f : ℂ → ℝ) (z : Frame) : ℝ :=
  ellForm z.2.2.2.1 ξ (changeV z) (changeP z) (coord 1 z) (coord 2 z) f (cutoff 2 z)
    (coord 4 z) (coord 5 z) (coord 6 z) (coord 7 z) (coord 8 z) (coord 9 z)

def trim (ξ : ℂ) (f : ℂ → ℝ) (z : Frame) : ℝ :=
  (1 - cutoff 3 z) * raw ξ f z

def zone : Set Frame := {z | |z.2.2.2.1| < 1 ∧ changeV z ≠ 0}

lemma coord_smooth (i : Fin 10) : ContDiff ℝ ∞ (coord i) := by
  have hc : ContDiff ℝ ∞ (fun z : Frame => z.2.2.2.2) := by fun_prop
  exact (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) i).comp hc

lemma changeV_smooth : ContDiff ℝ ∞ changeV := by
  unfold changeV
  fun_prop

lemma changeP_smooth : ContDiff ℝ ∞ changeP := by
  have hc : ContDiff ℝ ∞ (fun z : Frame => (coord 0 z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (coord_smooth 0)
  have ha : ContDiff ℝ ∞ (fun z : Frame => z.2.1) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun z : Frame => z.1.1) := by fun_prop
  exact ha.add (hc.mul hb)

lemma cutoff_smooth (i : Fin 10) : ContDiff ℝ ∞ (cutoff i) := by
  have hc : ContDiff ℝ ∞ (fun z : Frame => (coord i z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (coord_smooth i)
  exact (smooth_window 1).comp (hc.mul changeV_smooth)

lemma zone_open : IsOpen zone :=
  (isOpen_lt (f := fun z : Frame => |z.2.2.2.1|) (by fun_prop) continuous_const).inter
    (isOpen_ne_fun changeV_smooth.continuous continuous_const)

lemma in_zone {a : Data} (ha : a ∈ box) : ((0,0),a) ∈ zone := by
  have hs : ‖a.2.2.1‖ ≤ 1/4 := mem_closedBall_zero_iff.mp ha.2.2.1
  have hd : ‖a.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp ha.2.1
  change |a.2.2.1| < 1 ∧ a.2.1 + 0 - 0 ≠ 0
  rw [← Real.norm_eq_abs, add_zero, sub_zero]
  exact ⟨lt_of_le_of_lt hs (by norm_num), norm_ne_zero_iff.mp (by rw [hd]; norm_num)⟩

variable {ξ : ℂ} {f : ℂ → ℝ}

lemma raw_smooth (hf : ContDiff ℝ ∞ f) (hξ : ‖ξ‖ = 1) :
    ContDiffOn ℝ ∞ (raw ξ f) zone := by
  have hs : ContDiffOn ℝ ∞ (fun z : Frame => z.2.2.2.1) zone := by fun_prop
  have hx (z : Frame) (hz : z ∈ zone) : ‖(z.2.2.2.1 : ℂ)*ξ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hξ, mul_one]
    exact hz.1
  have hh (z : Frame) (_ : z ∈ zone) (v : ℂ) :
      ContDiffAt ℝ ∞ (fun _ : Frame => f).uncurry (z,v) :=
    (hf.comp contDiff_snd).contDiffAt
  exact ellForm_on zone_open hs (contDiffOn_const (c := ξ)) changeV_smooth.contDiffOn
    changeP_smooth.contDiffOn (coord_smooth 1).contDiffOn (coord_smooth 2).contDiffOn
    (cutoff_smooth 2).contDiffOn hx (fun _ hz => hz.2) hh (coord_smooth 4).contDiffOn
    (coord_smooth 5).contDiffOn (coord_smooth 6).contDiffOn (coord_smooth 7).contDiffOn
    (coord_smooth 8).contDiffOn (coord_smooth 9).contDiffOn

lemma trim_smooth (hf : ContDiff ℝ ∞ f) (hξ : ‖ξ‖ = 1) :
    ContDiffOn ℝ ∞ (trim ξ f) zone :=
  (contDiffOn_const.sub (cutoff_smooth 3).contDiffOn).mul (raw_smooth hf hξ)

lemma raw_bound (hf : ContDiff ℝ ∞ f) (hξ : ‖ξ‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ box, |raw ξ f ((0,0),a)| ≤ C := by
  have hh : ContinuousOn (fun a => raw ξ f ((0,0),a)) box :=
    (raw_smooth hf hξ).continuousOn.comp (continuous_const.prodMk continuous_id').continuousOn
      (fun _ ha => in_zone ha)
  obtain ⟨C,hC⟩ := box_compact.exists_bound_of_continuousOn hh
  exact ⟨max 1 C, by positivity, fun a ha =>
    (Real.norm_eq_abs _).ge.trans ((hC a ha).trans (le_max_right _ _))⟩

lemma trim_bound (hf : ContDiff ℝ ∞ f) (hξ : ‖ξ‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ box, ∀ (H : ℂ → ℂ → ℝ) (p q : ℂ) (t A : ℝ),
      (∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * trim ξ f (z,a)) →
      t^4 * |lapPair H p q| ≤ C * |A| := by
  apply lapPair_local_bound box_compact
  intro a ha
  exact ((trim_smooth hf hξ).contDiffAt (zone_open.mem_nhds (in_zone ha))).of_le (by simp)

end GSQ.EllScale
