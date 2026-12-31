import Conjectures.EdgePublic.TothCenteredSpectralDensity
import Conjectures.EdgePublic.TothCoupledClockSkeleton

noncomputable section
open RefreshPath MeasureTheory Usha414
open scoped Classical
namespace HC10.Density

variable {u v f : Y → ℝ} {p : ℝ}

lemma kernel_col (h : Col u) : Col (kernel u) := by
  have he : op 1 u = kernel u := by ext x; simp [op]
  rw [← he]
  exact colStep h zero_le_one le_rfl

lemma kernel_it (h : Col u) (n : ℕ) : Col (kernel^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact kernel_col ih

lemma op_it (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Col u) (n : ℕ) : Col ((op p)^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact colStep ih hp hp'

def ext (f : Y → ℝ) (x : Y) : ℝ := if State x then f x else 0

lemma ext_meas (h : Col f) : Measurable (ext f) := by
  have he : ext f = fun x =>
      if hx : x ∈ {z | State z} then (fun z : {z | State z} => f z.val) ⟨x,hx⟩ else 0 := by
    ext x
    simp [ext]
  rw [he]
  exact h.1.dite (measurable_const (a := (0:ℝ))) TothMixing.measurableSet_state

lemma ext_int (h : Col f) (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (ext f) μ := by
  apply Integrable.of_bound (ext_meas h).aestronglyMeasurable 1
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, ext]
  split
  · exact h.2 _ (by assumption)
  · simp

lemma ext_eval (h : Col f) {x : Y} (hx : State x) :
    (∫ y, ext f y ∂TothP3.κ x) = kernel f x := by
  let _ := TothP3.κ_isProbability hx
  rw [TothP3.integral_κ_eq_kernel (ext_meas h) hx (ext_int h _)]
  exact TothP3.kernel_congr (fun y hy => ite_eq_left hy) hx

lemma kernel_lin (a b : ℝ) (hu : Col u) (hv : Col v)
    (he : ∀ x, State x → f x = a*u x + b*v x) (x : Y) (hx : State x) :
    kernel f x = a*kernel u x + b*kernel v x := by
  let _ := TothP3.κ_isProbability hx
  let F (z : Y) := a * ext u z + b * ext v z
  have hf : Measurable F := ((ext_meas hu).const_mul a).add ((ext_meas hv).const_mul b)
  have hi := (ext_int hu (TothP3.κ x)).const_mul a
  have hj := (ext_int hv (TothP3.κ x)).const_mul b
  have he' : ∀ z, State z → f z = F z := by
    intro z hz
    simp only [F, ext, ite_eq_left hz, he z hz]
  rw [TothP3.kernel_congr he' hx, ← TothP3.integral_κ_eq_kernel hf hx (hi.add hj)]
  unfold F
  rw [integral_add hi hj, integral_const_mul, integral_const_mul,
    ext_eval hu hx, ext_eval hv hx]

lemma kernel_iter_lin (a b : ℝ) (hu : Col u) (hv : Col v)
    (he : ∀ x, State x → f x = a*u x + b*v x) (k : ℕ) (x : Y) (hx : State x) :
    (kernel^[k] f) x = a * (kernel^[k] u) x + b * (kernel^[k] v) x := by
  induction k generalizing x with
  | zero => exact he x hx
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact kernel_lin a b (kernel_it hu k) (kernel_it hv k) ih x hx

lemma kernel_keep (k : ℕ) (x : Y) (hx : State x) :
    (kernel^[k] (fun _ => 1)) x = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', TothP3.kernel_congr (g := fun _ => 1) ih hx,
      TothP3.kernel_const _ hx]

lemma kernel_center (hu : Col u) (a : ℝ) (k : ℕ) (x : Y) (hx : State x) :
    (kernel^[k] (fun z => u z-a)) x = (kernel^[k] u) x - a := by
  have h1 : Col (fun _ => 1) := ⟨measurable_const, fun _ _ => by simp⟩
  rw [kernel_iter_lin 1 (-a) hu h1 (f := fun z => u z-a)
    (fun _ _ => by ring) k x hx, kernel_keep k x hx]
  ring

lemma kernel_step (hu : Col u) (p : ℝ) (k : ℕ) (x : Y) (hx : State x) :
    (kernel^[k] (op p u)) x =
      (1-p) * (kernel^[k] u) x + p * (kernel^[k+1] u) x := by
  rw [Function.iterate_succ_apply]
  exact kernel_iter_lin (1-p) p hu (kernel_col hu) (fun _ _ => rfl) k x hx

end HC10.Density
end
