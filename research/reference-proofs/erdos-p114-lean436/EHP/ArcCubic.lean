module

public import EHP.CriticalValueScaling

/-! The monic cubic used to enclose the critical values of a polynomial
whose critical values lie on a circular arc. -/

@[expose] public section
noncomputable section
open Complex Polynomial
open scoped ComplexConjugate
namespace EHP

def arcCubicPolynomial (r : ℝ) : ℂ[X] :=
  (X-1)^3 + C (3*(r:ℂ)^2)*X*(X-1)

theorem arcCubic_monic_degree (r : ℝ) :
    (arcCubicPolynomial r).Monic ∧ (arcCubicPolynomial r).natDegree = 3 := by
  let P : ℂ[X] := (X-1)^3
  let T : ℂ[X] := C (3*(r:ℂ)^2)*X*(X-1)
  have hlin : (X-1:ℂ[X]).Monic := by simpa only [map_one] using monic_X_sub_C (1:ℂ)
  have hlinD : (X-1:ℂ[X]).natDegree=1 := by simpa only [map_one] using natDegree_X_sub_C (1:ℂ)
  have hP : P.Monic := hlin.pow 3
  have hdP : P.natDegree=3 := by dsimp only [P]; rw [natDegree_pow,hlinD]
  have hdT : T.natDegree≤2 := by dsimp [T]; compute_degree
  have hdeg : T.degree < P.degree :=
    degree_lt_degree (by omega)
  exact ⟨hP.add_of_left hdeg, (natDegree_add_eq_left_of_degree_lt hdeg).trans hdP⟩

private theorem arcCubic_eval (r : ℝ) (u : ℂ) :
    (arcCubicPolynomial r).eval u = (u-1)^3+3*(r:ℂ)^2*u*(u-1) := by
  simp [arcCubicPolynomial]

private theorem arcCubic_critical_eq (r : ℝ) (u : ℂ)
    (h : (arcCubicPolynomial r).derivative.eval u = 0) :
    (u-1)^2 + (r:ℂ)^2*(2*(u-1)+1) = 0 := by
  norm_num [arcCubicPolynomial, derivative_mul, derivative_pow, derivative_sub] at h
  linear_combination h / 3

private theorem arcCubic_unit_identity (u : ℂ) (hu : ‖u‖=1) :
    (u-1)^2 = -(‖u-1‖:ℂ)^2 * u := by
  have hn : u*conj u=1 := by simpa [hu] using Complex.mul_conj' u
  have hh := Complex.mul_conj' (u-1)
  rw [map_sub,map_one] at hh
  linear_combination (u-1)*hn - u*hh

theorem arcCubic_norm_on_arc (r : ℝ) (hr : 0≤r) (u : ℂ) (hu : ‖u‖=1)
    (hs : ‖u-1‖ ≤ 2*r) : ‖(arcCubicPolynomial r).eval u‖ ≤ 2*r^3 := by
  let s := ‖u-1‖
  change s ≤ 2*r at hs
  have hs0 : 0≤s := norm_nonneg _
  have he : (arcCubicPolynomial r).eval u =
      u*(u-1)*((3*r^2-s^2:ℝ):ℂ) := by
    rw [arcCubic_eval]
    push_cast
    dsimp only [s]
    linear_combination (u-1)*arcCubic_unit_identity u hu
  rw [he,norm_mul,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs]
  change s*|3*r^2-s^2|≤2*r^3
  rw [show s*|3*r^2-s^2|=|s*(3*r^2-s^2)| by rw [abs_mul,abs_of_nonneg hs0]]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (s+r))]
  · nlinarith only [mul_nonneg (sq_nonneg (s-r)) (show 0≤s+2*r by positivity)]

private theorem arcCubic_critical_radii (r : ℝ) (hr : 0<r) (hr1 : r<1) (t : ℂ)
    (h : t^2 + (r:ℂ)^2*(2*t+1)=0) : ‖t‖=r ∧ ‖t+1‖≤1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  have hp : 0<r^2*(1-r^2) :=
    mul_pos (sq_pos_of_pos hr)
      (by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1+r by linarith)])
  have hn : t.im≠0 := by
    intro he
    rw [he] at hre
    nlinarith only [hre,sq_nonneg (t.re+r^2),hp]
  have hf : t.im*(t.re+r^2)=0 := by linear_combination him/2
  have ht : t.re=-r^2 := by linarith only [(mul_eq_zero.mp hf).resolve_left hn]
  rw [ht] at hre
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply,ht]
    nlinarith only [hre]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero,ht]
    nlinarith only [hre,sq_nonneg r]

theorem arcCubic_norm_at_critical (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (u : ℂ) (h : (arcCubicPolynomial r).derivative.eval u=0) :
    ‖(arcCubicPolynomial r).eval u‖ ≤ 2*r^3 := by
  have he := arcCubic_critical_eq r u h
  obtain ⟨hc,hu⟩ := arcCubic_critical_radii r hr hr1 (u-1) he
  rw [sub_add_cancel] at hu
  have eq : (arcCubicPolynomial r).eval u=(r:ℂ)^2*(u-1)*(u+1) := by
    rw [arcCubic_eval]; linear_combination (u-1)*he
  have hup : ‖u+1‖≤2 := by
    have ht := norm_add_le u (1:ℂ)
    rw [norm_one] at ht
    linarith
  rw [eq,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hc]
  nlinarith only [mul_le_mul_of_nonneg_left hup (pow_nonneg hr.le 3)]

theorem arcCubic_norm_critical_comp (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (p : ℂ[X]) (hcv : ∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-1‖≤2*r)
    (ζ : ℂ) (hd : ((arcCubicPolynomial r).comp p).derivative.eval ζ=0) :
    ‖((arcCubicPolynomial r).comp p).eval ζ‖ ≤ 2*r^3 := by
  rw [derivative_comp,eval_mul,eval_comp] at hd
  rw [eval_comp]
  rcases mul_eq_zero.mp hd with h | h
  · exact arcCubic_norm_on_arc r hr.le _ (hcv ζ h).1 (hcv ζ h).2
  · exact arcCubic_norm_at_critical r hr hr1 _ h

/-- Rotate the cubic along with the arc. Scaling its roots by a unit
complex number preserves monicity and the critical-value bound. -/
theorem rotated_arcCubic_norm_critical_comp (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (u : ℂ) (hu : ‖u‖=1) (p : ℂ[X])
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (ζ : ℂ) (hζ : IsCriticalPoint (((arcCubicPolynomial r).scaleRoots u).comp p) ζ) :
    ‖(((arcCubicPolynomial r).scaleRoots u).comp p).eval ζ‖ ≤ 2*r^3 := by
  let Q := arcCubicPolynomial r
  have hun : u≠0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have heval (v : ℂ) : ‖(Q.scaleRoots u).eval v‖=‖Q.eval (v/u)‖ := by
    have he := scaleRoots_eval_mul Q (v/u) u
    rw [show u*(v/u)=v by field_simp] at he
    rw [he,norm_mul,norm_pow,hu,one_pow,one_mul]
  change (((Q.scaleRoots u).comp p).derivative.eval ζ)=0 at hζ
  rw [derivative_comp,eval_mul,eval_comp] at hζ
  change ‖((Q.scaleRoots u).comp p).eval ζ‖≤_
  rw [eval_comp,heval]
  rcases mul_eq_zero.mp hζ with hp | hQ
  · obtain ⟨hv,hd⟩ := hcv ζ hp
    apply arcCubic_norm_on_arc r hr.le
    · rw [norm_div,hv,hu,div_one]
    · rw [show p.eval ζ/u-1=(p.eval ζ-u)/u by field_simp,norm_div,hu,div_one]
      exact hd
  · exact arcCubic_norm_at_critical r hr hr1 _ ((criticalPoint_scaleRoots_iff Q u _ hun).mp hQ)

end EHP
