
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.ScalarZeta



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped Classical Topology
open Filter
namespace Lines
open VectorRR
open scoped LFInfra.ParabolicEisensteinTheta.VectorRR.CurveInst LFInfra.ParabolicEisensteinTheta LFInfra.ParabolicEisensteinTheta.VectorRR
variable {X : Curve} {n : ℕ}
variable (T : Picard X) (D : Frame X n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem analytic_eval (L : Polynomial ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun t => L.eval t) s := by
  induction L using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.eval_add]; exact ha.add hb
  | monomial n c => simp only [Polynomial.eval_monomial]; fun_prop

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def Cone (X : Curve) (n : ℕ) (u : ℂ) := u ≠ 0 ∧ ‖(X.q : ℂ)^n*u‖ < 1

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem descending {u : ℂ} (h : Cone X n u) {j : ℕ} (e : j ≤ n) : ‖((X.q : ℂ))^j*u‖ < 1 := by
  apply lt_of_le_of_lt _ h.2
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast X.large.le) e) (norm_nonneg _)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem flatten (hn : 1 ≤ n) {u : ℂ} (h : Cone X n u) :
    Summable (fun x => u^degree T D x) ∧ numerator T D u =
      (∑' x, u^degree T D x)*zeta ((X.q : ℂ)) T.P u*(1-u)*(1-(((X.q : ℂ)^n))*u) := by
  have hu : ‖((X.q : ℂ))*u‖ < 1 := by simpa using descending h hn
  have c := (mirror T D).summable h.2 (shrink hu)
  have s := expand T D
  let f := fun p : ℤ × Ray X n => (T.eff (p.1-degree T D p.2) : ℂ) * u^p.1
  have sf : Summable f := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun p => norm_nonneg (f p))).mpr
    refine ⟨fun n => ((s n).mul_right (u^n)).summable.norm,c.norm.congr fun n => ?_⟩
    have m := (Complex.hasSum_re (s n))
    have l : (shell T D n).re = ‖shell T D n‖ := by
      have b₁ : 0 ≤ (shell T D n).re := by
        rw [← m.tsum_eq]; exact tsum_nonneg fun i => by simp
      have b₂ : (shell T D n).im = 0 := by rw [← (Complex.hasSum_im (s n)).tsum_eq]; simp
      rw [← Complex.norm_of_nonneg b₁,show ((shell T D n).re : ℂ) = shell T D n from Complex.ext rfl (by exact b₂.symm)]
    rw [norm_mul,← l,← m.tsum_eq,← tsum_mul_right]
    exact tsum_congr fun x => by simp [f]
  have su : Summable (fun x => u^degree T D x) := by
    refine (sf.comp_injective (i := fun x => (degree T D x,x)) (fun x z e => congrArg Prod.snd e)).congr
      (fun x => by simp [f,T.origin])
  refine ⟨su,?_⟩
  have a : HasSum (fun n => shell T D n*u^n) (∑' p, f p) := sf.hasSum.prod_fiberwise (fun n => (s n).mul_right (u^n))
  have z := T.series h.1 hu
  have z' (x : Ray X n) : HasSum (fun n => f (n,x)) (u^degree T D x*zeta ((X.q : ℂ)) T.P u) := by
    simpa only [f,sub_eq_add_neg,neg_neg,mul_comm (u^degree T D x)] using translate h.1 z (-degree T D x)
  have a' := ((Equiv.prodComm _ _).hasSum_iff.mpr sf.hasSum).prod_fiberwise z'
  have w := a'.unique (su.hasSum.mul_right (zeta ((X.q : ℂ)) T.P u))
  rw [← w,← a.tsum_eq]
  exact (mirror T D).value h.1 c.hasSum

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Maximal line parabolic, arbitrary adelic matrix translates. -/
def eisenstein (u : ℂ) := numerator T D u * (1-((X.q : ℂ))*u) / T.P.eval u / (1-(((X.q : ℂ)^n))*u)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem disk (hn : 1 ≤ n) {u : ℂ} (h : Cone X n u) :
    HasSum (fun x => u^degree T D x) (eisenstein T D u) := by
  obtain ⟨sm,e⟩ := flatten T D hn h
  have hu : ‖((X.q : ℂ))*u‖ < 1 := by simpa using descending h hn
  apply sm.hasSum_iff.mpr
  rw [eisenstein,e,zeta]
  have := T.disk_P h.1 hu
  have := unit_away (shrink hu)
  have := unit_away hu
  have := unit_away h.2
  generalize 1-((X.q : ℂ))*u = a at *
  generalize 1-(((X.q : ℂ)^n))*u = c at *
  field_simp

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem rational (u : ℂ) : eisenstein T D u =
    (∑ m ∈ Finset.Icc (-radius D) (((2*(X.genus : ℤ)-2))+2-(-radius D)),
      diff (((X.q : ℂ)^n)) (shell T D) m * u^m) * (1-((X.q : ℂ))*u) / T.P.eval u / (1-(((X.q : ℂ)^n))*u) := by
  rw [eisenstein,numerator,(mirror T D).finite]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mero (u : ℂ) : MeromorphicAt (eisenstein T D) u := by
  rw [funext (rational T D)]
  have c : MeromorphicAt (fun t : ℂ => ∑ m ∈ Finset.Icc (-radius D) (((2*(X.genus : ℤ)-2))+2-(-radius D)),
      diff (((X.q : ℂ)^n)) (shell T D) m * t^m) u :=
    MeromorphicAt.fun_sum (G := fun m t => diff (((X.q : ℂ)^n)) (shell T D) m * t^m)
      (fun m _ => (MeromorphicAt.const _ u).mul (analyticAt_id.meromorphicAt.zpow m))
  exact ((c.mul (show MeromorphicAt (fun t : ℂ => 1-((X.q : ℂ))*t) u by fun_prop)).div
    (analytic_eval _ _).meromorphicAt).div (show MeromorphicAt (fun t : ℂ => 1-(((X.q : ℂ)^n))*t) u by fun_prop)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem cleared {u : ℂ} (hp : T.P.eval u ≠ 0) (h : 1-(((X.q : ℂ)^n))*u ≠ 0)
    (z : 1-((X.q : ℂ))*u ≠ 0) :
    eisenstein T D u * (1-(((X.q : ℂ)^n))*u) * T.P.eval u / (1-((X.q : ℂ))*u) = numerator T D u := by
  rw [eisenstein,div_mul_cancel₀ _ h,div_mul_cancel₀ _ hp,mul_div_cancel_right₀ _ z]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem reflected {u : ℂ} (hu : u ≠ 0) (hp : T.P.eval u ≠ 0)
    (h : 1-(((X.q : ℂ)^n))*u ≠ 0) (z : 1-((X.q : ℂ))*u ≠ 0)
    (hv : T.P.eval (u⁻¹/(((X.q : ℂ)^n))) ≠ 0)
    (a : 1-(((X.q : ℂ)^n))*(u⁻¹/(((X.q : ℂ)^n))) ≠ 0) (c : 1-((X.q : ℂ))*(u⁻¹/(((X.q : ℂ)^n))) ≠ 0) :
    eisenstein T D u * (1-(((X.q : ℂ)^n))*u) * T.P.eval u / (1-((X.q : ℂ))*u) =
      scale D * (((X.q : ℂ)^n))^(((2*(X.genus : ℤ)-2))+1) * u^(((2*(X.genus : ℤ)-2))+2) *
        (eisenstein T (twist D) (u⁻¹/(((X.q : ℂ)^n))) * (1-(((X.q : ℂ)^n))*(u⁻¹/(((X.q : ℂ)^n)))) * T.P.eval (u⁻¹/(((X.q : ℂ)^n))) /
          (1-((X.q : ℂ))*(u⁻¹/(((X.q : ℂ)^n))))) := by
  rw [cleared T D hp h z,cleared T (twist D) hv a c,functional_equation T D hu]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem qgt : 1 < ‖((X.q : ℂ))‖ := by
  rw [Complex.norm_natCast]
  exact_mod_cast X.large

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem fast (hn : 2 ≤ n) : ‖((X.q : ℂ)) * (((X.q : ℂ)^n))⁻¹‖ < 1 := by
  rw [norm_mul,norm_inv,norm_pow,← div_eq_mul_inv,div_lt_one (pow_pos (zero_lt_one.trans qgt) _)]
  exact lt_self_pow₀ qgt hn

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem nonzero_at_pole (hn : 2 ≤ n) : numerator T D (((X.q : ℂ)^n))⁻¹ ≠ 0 := by
  rw [residue_value]
  exact mul_ne_zero (mul_ne_zero (H0 T) (VectorRR.vol_nonzero D))
    (unit_away (shrink (fast (X := X) hn)))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def residue (u : ℂ) := numerator T D u * (1-((X.q : ℂ))*u) / T.P.eval u / (-(((X.q : ℂ)^n)))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem simple (hn : 2 ≤ n) :
    meromorphicOrderAt (eisenstein T D) (((X.q : ℂ)^n))⁻¹ = ((-1 : ℤ) : WithTop ℤ) := by
  let a := (((X.q : ℂ)^n))⁻¹
  have b : (((X.q : ℂ)^n)) ≠ 0 := pow_ne_zero _ (q0 X)
  have h : a ≠ 0 := inv_ne_zero b
  have c : T.P.eval a ≠ 0 := T.disk_P h (fast hn)
  apply (meromorphicOrderAt_eq_int_iff (mero T D _)).mpr
  refine ⟨residue T D,?_,?_,?_⟩
  · have y : AnalyticAt ℂ (numerator T D) a := (mirror T D).analytic a h
    exact ((y.mul (show AnalyticAt ℂ (fun t : ℂ => 1-((X.q : ℂ))*t) a by fun_prop)).div
      (analytic_eval _ _) c).div analyticAt_const (neg_ne_zero.mpr b)
  · exact div_ne_zero (div_ne_zero
      (mul_ne_zero (nonzero_at_pole T D hn) (unit_away (fast hn))) c) (neg_ne_zero.mpr b)
  filter_upwards with z
  rw [eisenstein,zpow_neg_one,smul_eq_mul,mul_comm _ (residue T D z),← div_eq_mul_inv,residue,
    ← div_mul_eq_div_div _ (-(((X.q : ℂ)^n)))]
  rw [show -(((X.q : ℂ)^n))*(z-(((X.q : ℂ)^n))⁻¹) = 1-(((X.q : ℂ)^n))*z by rw [neg_mul,mul_sub,mul_inv_cancel₀ b]; ring]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem vanishing : eisenstein T D ((X.q : ℂ))⁻¹ = 0 := by
  rw [eisenstein,mul_inv_cancel₀ (q0 X),sub_self,mul_zero,zero_div,zero_div]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem regular_zero (hn : 2 ≤ n) : AnalyticAt ℂ (eisenstein T D) ((X.q : ℂ))⁻¹ := by
  have a : AnalyticAt ℂ (numerator T D) ((X.q : ℂ))⁻¹ := (mirror T D).analytic _ (inv_ne_zero (q0 X))
  have b : 1-(((X.q : ℂ)^n))*((X.q : ℂ))⁻¹ ≠ 0 := by
    intro e
    have m := (sub_eq_zero.mp e).symm
    have eq : (((X.q : ℂ)^n)) = ((X.q : ℂ)) := (mul_inv_eq_one₀ (q0 X)).mp m
    have z := fast (X := X) hn
    rw [eq,mul_inv_cancel₀ (q0 X),norm_one] at z
    exact lt_irrefl _ z
  exact ((a.mul (show AnalyticAt ℂ (fun t : ℂ => 1-((X.q : ℂ))*t) ((X.q : ℂ))⁻¹ by fun_prop)).div
    (analytic_eval _ _) T.near_pole).div (show AnalyticAt ℂ (fun t : ℂ => 1-(((X.q : ℂ)^n))*t) ((X.q : ℂ))⁻¹ by fun_prop) b

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem outside (hn : 2 ≤ n) : ¬ Cone X n ((X.q : ℂ))⁻¹ := by
  intro h
  have y := descending h (show 1 ≤ n by omega)
  rw [pow_one,mul_inv_cancel₀ (q0 X),norm_one] at y
  exact lt_irrefl _ y

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem boundary (hn : 2 ≤ n) : ¬ Summable (fun x => (((X.q : ℂ)^n))⁻¹ ^ degree T D x) := by
  intro h
  let u := (((X.q : ℂ)^n))⁻¹
  have hu : u ≠ 0 := inv_ne_zero (pow_ne_zero _ (q0 X))
  have z := T.series hu (fast hn)
  let f := fun p : ℤ × Ray X n => (T.eff (p.1-degree T D p.2) : ℂ) * u^p.1
  have sf : Summable f := by
    have s := summable_mul_of_summable_norm z.summable.norm h.norm
    have inj : Function.Injective (fun p : ℤ × Ray X n => (p.1-degree T D p.2,p.2)) := by
      rintro ⟨a,x⟩ ⟨b,y⟩ e
      obtain ⟨r,rfl⟩ := Prod.mk.inj e
      exact Prod.ext (sub_left_inj.mp r) rfl
    refine (s.comp_injective inj).congr (fun p => ?_)
    change (T.eff _ : ℂ) * u^(p.1-degree T D p.2) * u^degree T D p.2 = (T.eff _ : ℂ) * u^p.1
    rw [mul_assoc,← zpow_add₀ hu,sub_add_cancel]
  have a : HasSum (fun m => shell T D m*u^m) (∑' p, f p) :=
    sf.hasSum.prod_fiberwise (fun m => (expand T D m).mul_right (u^m))
  apply nonzero_at_pole T D hn
  rw [numerator,(mirror T D).value hu a]
  dsimp only [u]
  rw [mul_inv_cancel₀ (pow_ne_zero _ (q0 X)),sub_self,mul_zero]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem summable_iff (hn : 2 ≤ n) {u : ℂ} (hu : u ≠ 0) :
    Summable (fun x => u ^ degree T D x) ↔ Cone X n u := by
  have hn' : 1 ≤ n := by omega
  refine ⟨fun h => ⟨hu,?_⟩,fun c => (disk T D hn' c).summable⟩
  by_contra! h₀
  let t := (((X.q : ℂ)^n))⁻¹
  have ht : t ≠ 0 := inv_ne_zero (pow_ne_zero _ (q0 X))
  have ht' : ‖t‖ ≤ ‖u‖ := by
    rw [norm_mul] at h₀
    rw [show t = (((X.q : ℂ)^n))⁻¹ from rfl,norm_inv,inv_le_iff_one_le_mul₀
      (norm_pos_iff.mpr (pow_ne_zero _ (q0 X)))]
    rwa [mul_comm]
  have c : Cone X n (t/2) := by
    refine ⟨div_ne_zero ht two_ne_zero,?_⟩
    rw [← mul_div_assoc,show (((X.q : ℂ)^n))*t = 1 from mul_inv_cancel₀ (pow_ne_zero _ (q0 X)),
      norm_div,norm_one,Complex.norm_ofNat]
    norm_num
  apply boundary T D hn
  apply Summable.of_norm_bounded (h.norm.add (disk T D hn' c).summable.norm)
  intro x
  change ‖t^degree T D x‖ ≤ ‖u^degree T D x‖ + ‖(t/2)^degree T D x‖
  rcases le_total 0 (degree T D x) with e|e
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    rw [norm_zpow,norm_zpow]
    exact zpow_le_zpow_left₀ e (norm_nonneg _) ht'
  apply le_add_of_nonneg_of_le (norm_nonneg _)
  rw [norm_zpow,norm_zpow,← neg_neg (degree T D x),zpow_neg ‖t‖,zpow_neg ‖t/2‖]
  apply (inv_le_inv₀ (by positivity) (by rw [norm_div,Complex.norm_ofNat]; positivity)).mpr
  rw [norm_div,Complex.norm_ofNat]
  exact zpow_le_zpow_left₀ (neg_nonneg.mpr e) (by positivity) (by linarith [norm_nonneg t])

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem barriers (hn : 2 ≤ n) :
    meromorphicOrderAt (eisenstein T D) (((X.q : ℂ)^n))⁻¹ = ((-1 : ℤ) : WithTop ℤ) ∧
    AnalyticAt ℂ (eisenstein T D) ((X.q : ℂ))⁻¹ ∧ eisenstein T D ((X.q : ℂ))⁻¹ = 0 ∧
    ¬ Summable (fun x => (((X.q : ℂ)^n))⁻¹ ^ degree T D x) ∧
    ¬ Summable (fun x => ((X.q : ℂ))⁻¹ ^ degree T D x) :=
  ⟨simple T D hn, regular_zero T D hn, vanishing T D, boundary T D hn,
    fun s => outside hn ((summable_iff T D hn (inv_ne_zero (q0 X))).mp s)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem equation {u : ℂ} (hu : u ≠ 0) :
    numerator T D u = volume D * (((X.q : ℂ)^n))^(2*(X.genus : ℤ)-1) * u^(2*X.genus) *
      numerator T (dual D) (1/((((X.q : ℂ)^n))*u)) := by
  rw [functional_equation T D hu, show ((2*(X.genus : ℤ)-2))+1 = 2*(X.genus : ℤ)-1 by omega,
    show ((2*(X.genus : ℤ)-2))+2 = ((2*X.genus : ℕ) : ℤ) by omega, zpow_natCast, one_div, mul_inv_rev, div_eq_mul_inv]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem quotient (u : ℂ) :
    eisenstein T D u = numerator T D u * (1-((X.q : ℂ))*u) / (T.P.eval u * (1-(((X.q : ℂ)^n))*u)) :=
  (div_mul_eq_div_div _ _ _).symm

end Lines

end LFInfra.ParabolicEisensteinTheta
end
