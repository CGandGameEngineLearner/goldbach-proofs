
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Diagonal
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Poles


/-! The half-line with Robin boundary condition
w (u+u⁻¹) x₀ = d x₀ + x₁. In raw coordinates the waves are multiplied
by q^(n/2), and vertex n has mass q^(-n) except at the base. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped ComplexConjugate InnerProductSpace
open Sum Filter Topology

def half (w d : ℝ) (hw : 0 < w) : Jacobi Empty where
  w := w
  pos := hw
  potential := d
  column := 0
  A := 0
  symmetric := by simp [basePair]

def series (u m : ℂ) : Wave Empty
  | inl c => c.elim
  | inr (_,n) => plane u m n

theorem empty_cusp {φ : Wave Empty} (h : constantTerm φ = 0) : φ = 0 := by
  funext x
  cases x with
  | inl e => exact e.elim
  | inr p => exact congrFun h (inr p)

theorem half_eigen {w d : ℝ} (hw : 0 < w) {u m : ℂ} (hu : u ≠ 0) :
    (half w d hw).Eigen u (series u m) ↔
      (d : ℂ) * (1 + m) + (u + m * u⁻¹) = eigenvalue u * (1 + m) * w := by
  have hn : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have start : (half w d hw).hecke (series u m) (inr ((),0)) =
      (eigenvalue u • series u m) (inr ((),0)) ↔
      (d : ℂ) * (1 + m) + (u + m * u⁻¹) = eigenvalue u * (1 + m) * w := by
    simp [Jacobi.hecke, half, ray, series, plane, basePair, div_eq_iff hn]
  constructor
  · exact fun h => start.mp (congrFun h _)
  · intro h
    funext x
    rcases x with (e | ⟨⟨⟩, _ | n⟩)
    · exact e.elim
    · exact start.mpr h
    · exact plane_recurrence hu m n

def dirichlet : Jacobi Empty := half 1 0 one_pos
def reflection (u : ℂ) := -(u⁻¹)^2

theorem dirichlet_family {u : ℂ} (hu : u ≠ 0) :
    Eisenstein dirichlet u (reflection u) (series u (reflection u)) := by
  refine ⟨hu, (half_eigen one_pos hu).mpr ?_, fun _ => rfl⟩
  simp only [reflection, eigenvalue, Complex.ofReal_zero, Complex.ofReal_one]
  field_simp
  ring

def genusZero (q : ℝ) (hq : 1 < q) : Jacobi Empty :=
  half (q/(q+1)) ((1-q)/(q+1)) (by have := zero_lt_one.trans hq; positivity)

def scattering (q : ℝ) (u : ℂ) : ℂ := (q-u)/(1-q*u)

theorem genus_boundary {q : ℝ} (hq : 1 < q) {u m : ℂ} (hu : u ≠ 0) :
    (genusZero q hq).Eigen u (series u m) ↔ (u+1) * (m * (1 - q*u) - (q-u)) = 0 := by
  have hq' : (q : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show q + 1 ≠ 0 by linarith)
  unfold genusZero
  rw [half_eigen _ hu]
  unfold eigenvalue
  push_cast
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

theorem genus_scattering_iff {q : ℝ} (hq : 1 < q) {u m : ℂ} (hu : u ≠ 0)
    (hd : 1 - q*u ≠ 0) (he : u ≠ -1) :
    (genusZero q hq).Eigen u (series u m) ↔ m = scattering q u := by
  rw [genus_boundary hq hu, mul_eq_zero, or_iff_right (by simpa using sub_ne_zero.mpr he), sub_eq_zero, scattering, eq_div_iff hd]

theorem genus_family {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : u ≠ 0) (hd : 1 - q*u ≠ 0) :
    Eisenstein (genusZero q hq) u (scattering q u) (series u (scattering q u)) :=
  ⟨hu, (genus_boundary hq hu).mpr (by rw [scattering, div_mul_cancel₀ _ hd, sub_self, mul_zero]),
    fun _ => rfl⟩

theorem unit_regular {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : ‖u‖ = 1) :
    1 - q*u ≠ 0 := by
  intro e
  have h := congrArg norm (sub_eq_zero.mp e)
  rw [norm_one, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hq)] at h
  exact hq.ne h

theorem genus_unitary {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖scattering q u‖ = 1 := by
  have hd := unit_regular hq hu
  have h : scattering q u * conj (scattering q u) = 1 := by
    have hc : 1 - q*conj u ≠ 0 := unit_regular hq (by rw [Complex.norm_conj, hu])
    simp only [scattering, map_div₀, map_sub, map_mul, map_one, Complex.conj_ofReal]
    field_simp
    linear_combination (1 - (q : ℂ)^2) * unit_product hu
  apply_fun norm at h
  rw [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (scattering q u)]

theorem genus_derivative (q : ℝ) {u : ℂ} (hd : 1 - q*u ≠ 0) :
    deriv (scattering q) u = ((q : ℂ)^2 - 1) / (1 - q*u)^2 := by
  have h := ((hasDerivAt_const u (q : ℂ)).fun_sub (hasDerivAt_id' u)).div
    ((hasDerivAt_const u (1 : ℂ)).fun_sub ((hasDerivAt_id' u).const_mul (q : ℂ))) hd
  change deriv ((fun z : ℂ => (q : ℂ) - z) / (fun z : ℂ => 1 - q*z)) u = _
  rw [h.deriv]
  ring

end LanglandsAutomorphic.TraceMaassSelberg
