import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbTiling

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set Polynomial
open scoped ComplexConjugate

variable {n m : ℕ} {R : ℝ}

def bb (n : ℕ) (z y : Y) : ℂ := (Real.sqrt n:ℂ)*lin (lift y) (lift z)
def coord (n : ℕ) (z y : Y) : ℂ := bb n z y / aa z y

lemma coord_meas (n : ℕ) (z : Y) : Measurable (coord n z) := by
  have := lift_meas
  unfold coord bb aa lin
  fun_prop

lemma bb_sq (n : ℕ) (z y : Y) : ‖bb n z y‖^2 = (n:ℝ)*(dist z y/2)^2 := by
  rw [bb,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),lin_dist,dist_comm]

lemma coord_sq (n : ℕ) (z y : Y) : ‖coord n z y‖^2 = (n:ℝ)*(dist z y/2)^2 / ‖aa z y‖^2 := by
  rw [coord,norm_div,div_pow,bb_sq]

lemma coord_relation (hn : 1 ≤ n) {z y : Y} (ha : 0 < ‖aa z y‖) :
    ‖aa z y‖^2*(1+‖coord n z y‖^2/n) = 1 := by
  have := np hn
  rw [coord_sq]
  field_simp
  linarith [aa_sq z y]

lemma coord_near (hn : 1 ≤ n) (hR : 2*R ≤ n) {z y : Y} (h : n*(dist z y/2)^2 ≤ R) :
    0 < ‖aa z y‖ ∧ ‖coord n z y‖^2 ≤ 2*R := by
  have hn' := np hn
  have hR' : 0 ≤ R := le_trans (by positivity) h
  have hh : 1/2 ≤ ‖aa z y‖^2 := by
    rw [aa_sq]
    nlinarith
  have ha : 0 < ‖aa z y‖ := by nlinarith [norm_nonneg (aa z y)]
  refine ⟨ha,?_⟩
  rw [coord_sq,div_le_iff₀ (by positivity)]
  nlinarith

lemma form (n : ℕ) (z : Y) (a b : ℂ) :
    ∃ (c : ℝ) (x : Y), ∀ y, ‖a * bb n z y + b * aa z y‖ = c * dist y x := by
  let r := (Real.sqrt n:ℂ)
  obtain ⟨c,x,hx⟩ := factor_any (a*r*(lift z).2 + b*conj (lift z).1)
    (-a*r*(lift z).1 + b*conj (lift z).2)
  refine ⟨c,x,fun y => ?_⟩
  rw [← hx]
  congr 1
  unfold bb aa lin r
  ring

lemma factor_profile (n : ℕ) (z : Y) (p : ℂ[X]) (hp : p.natDegree ≤ m) :
    ∃ (c : ℝ) (v : Fin (m+1) → Y), ∀ y : Y,
      ‖aa z y ^ (m+1) * p.eval (coord n z y)‖ = c * amp v y := by
  induction m generalizing p with
  | zero =>
    obtain ⟨c,x,hx⟩ := form n z 0 (p.coeff 0)
    refine ⟨c,fun _ => x,fun y => ?_⟩
    rw [eq_C_of_natDegree_le_zero hp,eval_C]
    simpa [amp,mul_comm] using hx y
  | succ m ih =>
    obtain ⟨a,b,q,_,hq,e⟩ := factor_step p hp
    obtain ⟨d,x,hx⟩ := form n z a b
    obtain ⟨c,v,hv⟩ := ih q hq
    refine ⟨d*c,Fin.cons x v,fun y => ?_⟩
    have he : aa z y ^ (m+1+1) * p.eval (coord n z y) =
        (a*bb n z y + b*aa z y) * (aa z y ^ (m+1)*q.eval (coord n z y)) := by
      by_cases ha : aa z y = 0
      · simp [ha]
      rw [e,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C,pow_succ _ (m+1),coord]
      field_simp
    rw [he,norm_mul,hx,hv]
    simp only [amp,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring

theorem transplant (hn : m+1 ≤ n) (z : Y) (p : ℂ[X]) (hp : p.natDegree ≤ m) :
    ∃ f : Y → ℂ, BddM f ∧ (∀ y, proj n f y = f y) ∧
      ∀ y, ‖f y‖ = ‖aa z y‖^n*‖p.eval (coord n z y)‖ := by
  have h : p.natDegree ≤ n-1 := by omega
  have hout := factor_profile n z p h
  rw [show n-1+1 = n by omega] at hout
  obtain ⟨c,v,hv⟩ := hout
  let d : ℂ := ((c*2^n:ℝ):ℂ)
  refine ⟨fun y => d*wave v y,bmconst (wave_bdd v) _,fun y => ?_,fun y => ?_⟩
  · unfold proj
    simp_rw [mul_left_comm (ker n y _) d,integral_const_mul,reproduce]
  rw [norm_mul,wave_norm,← norm_pow,← norm_mul,hv]
  have hc : 0 ≤ c := by
    obtain ⟨w,hw⟩ := (amp_ae v).exists
    exact nonneg_of_mul_nonneg_left (by rw [← hv]; exact norm_nonneg _ : 0 ≤ c*amp v w) hw
  unfold d
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp

end GLim.Perturbation
end
