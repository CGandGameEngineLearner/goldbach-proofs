import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup011
import Conjectures.Goldbach.Ogp06SquareLiouville.Lower

-- Self
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C y : ℝ}

lemma main_real [NeZero n] (h : ψ^2 = 1) (ha : Regular n k C a)
    (hb : Regular n k C (twist a ψ)) : conj (main k a (twist a ψ)) = main k a (twist a ψ) := by
  have hl := heat_limit ha hb
  have hc := Complex.continuous_conj.continuousAt.tendsto.comp hl
  exact tendsto_nhds_unique (hc.congr' (f₂ := heat0 k a (twist a ψ)) (Eventually.of_forall
    (real_heat a k h))) hl

lemma self_heat (f : Form N k χ a) (hy : 0 < y) :
    heat0 k a a y = ((y^k * E a y hy : ℝ):ℂ) := by
  unfold heat0 heat
  rw [← (f.wave.parseval y hy).tsum_eq,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_tsum]
  refine congrArg _ (tsum_congr fun m => ?_)
  rw [lterm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rfl

lemma main_nonzero (f : Form N k χ a) : main k a a ≠ 0 := by
  have : NeZero N := ⟨f.level.ne'⟩
  obtain ⟨C,h⟩ := form_bound f
  have hf := form_regular f h dvd_rfl
  obtain ⟨c,hc,he⟩ := f.wave.lineLower
  have hm : c ≤ (main k a a).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (heat_limit hf hf)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [Function.comp_apply,self_heat f ht.1,Complex.ofReal_re]
    exact (div_le_iff₀' (pow_pos ht.1 k)).mp (he t ht.1 ht.2)
  intro e
  rw [e,Complex.zero_re] at hm
  exact (not_lt.mpr hm) hc

lemma twist_one (a : ℕ → ℂ) : twist a (1:DirichletCharacter ℂ 1) = a := by
  funext m
  rw [twist,MulChar.one_apply (isUnit_of_subsingleton _),mul_one]

end DM
end

-- Eigen
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C y : ℝ}

lemma eigen_algebra {A c e X Y l : ℂ}
    (hp : p.Prime) (hk : 2 ≤ k) (ha : A ≠ 0) (hr : conj A = A)
    (h1 : l * A = X + c * (p:ℂ)^(k-1) * Y)
    (h2 : X = (c * (p:ℂ)^k) * Y)
    (h3 : (p:ℂ)^k * Y = e * conj X) :
    l = c * e * conj l := by
  have h : (p:ℂ) * (p:ℂ)^(k-1) = (p:ℂ)^k := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have eq : l * ((p:ℂ)*A) = ((p:ℂ)+1)*X := by
    have h4 : (p:ℂ) * (c * (p:ℂ)^(k-1) * Y) = X := by
      rw [h2,← h]; ring
    linear_combination (p:ℂ)*h1 + h4
  have r : X = c * e * conj X := by
    calc
      _ = (c * (p:ℂ)^k) * Y := h2
      _ = _ := by rw [mul_assoc c,h3,mul_assoc c]
  have eq' := congrArg (conj : ℂ → ℂ) eq
  simp only [map_mul,map_add,map_one,map_natCast,hr] at eq'
  apply mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0) ha)
  calc
    _ = ((p:ℂ)+1)*X := eq
    _ = ((p:ℂ)+1)*(c * e * conj X) := congrArg _ r
    _ = c * e * (((p:ℂ)+1)*conj X) := by ring
    _ = _ := by rw [← eq']; ring

lemma prime_eigen [NeZero q] (f : Form N k χ a) (hψ : ψ^2 = 1) (hp : p.Prime)
    (hpc : p.Coprime (N*q^2)) (hne : main k a (twist a ψ) ≠ 0) :
    a p = χ p * ψ p * conj (a p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let m := N*q^2
  let n := p*m
  have : NeZero n := ⟨(mul_pos hp.pos (mul_pos f.level (pow_pos (NeZero.pos q) 2))).ne'⟩
  obtain ⟨C,hC⟩ := form_bound f
  have hd : m ∣ n := dvd_mul_left _ _
  have hd' : p*N ∣ n := Nat.mul_dvd_mul_left p (dvd_mul_right _ _)
  have ha := both f hC hd
  have hb := twist_regular f hC ψ hd
  have h1 := dot_hecke f hp hd' ha hb
  have h2 := dot_bridge f (dvd_mul_right _ _) hpc (n := n) dvd_rfl hb.nice
    (twist_rule f ψ) (by simp [twistNeb,neb])
  have h3 := dot_reflect f hp hd' hψ hb
  rw [dot_main ha hb] at h1
  refine eigen_algebra hp f.weight (mul_ne_zero
    (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0) hne) ?_ h1 h2 h3
  rw [map_mul,map_natCast,main_real hψ ha hb]

lemma self_prime (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N) :
    a p = χ p * conj (a p) := by
  have h := prime_eigen f (one_pow 2 : (1:DirichletCharacter ℂ 1)^2 = 1) hp
    (by simpa using hc) (by rw [twist_one]; exact main_nonzero f)
  rw [MulChar.one_apply (isUnit_of_subsingleton _),mul_one] at h
  exact h

end DM
end

-- Cancellation
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def CM (a : ℕ → ℂ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {C r A y : ℝ} {v : ℂ}

theorem main_zero [NeZero q] (f : Form N k χ a) (h : ¬ CM a) (ψ : DirichletCharacter ℂ q)
    (hn : ψ ≠ 1) : main k a (twist a ψ) = 0 := by
  by_cases hψ : ψ^2 = 1
  · by_contra hne
    apply h
    refine ⟨q,NeZero.pos q,ψ,hn,hψ,N*q^2+1,fun p hp hp' => ?_⟩
    have hpc : p.Coprime (N*q^2) := hp'.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_lt hp (Nat.le_of_dvd (mul_pos f.level (pow_pos (NeZero.pos q) 2)) hd)
    have hc : p.Coprime N := hpc.of_dvd_right (dvd_mul_right _ _)
    calc
      a p * ψ p = χ p * conj (a p) * ψ p := congrArg (· * ψ p) (self_prime f hp' hc)
      _ = a p := by rw [mul_right_comm]; exact (prime_eigen f hψ hp' hpc hne).symm
  · exact diamond_zero f ψ hψ

theorem twist_rate [NeZero q] (f : Form N k χ a) (h : ¬ CM a)
    (hf : Moderate k C (series a)) (ψ : DirichletCharacter ℂ q) (hne : ψ ≠ 1)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k (q*C) r ≤ A)
    (hd : ((N*q^2:ℕ):ℝ)*riseCost k (q*C) r ≤ A) (hn : ((N*q^2:ℕ):ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a (twist a ψ) (height y v)‖ ≤ expense/A := by
  have : NeZero (N*q^2) := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have he := heat_rate (both f hf (q := q) dvd_rfl) (twist_regular f hf ψ dvd_rfl)
    hr hv hA hc hd hn hy hu
  rwa [main_zero f h ψ hne,sub_zero] at he

theorem self_rate (f : Form N k χ a) (hf : Moderate k C (series a))
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : (N:ℝ)*riseCost k C r ≤ A) (hn : (N:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a a (height y v) - main k a a‖ ≤ expense/A := by
  have : NeZero N := ⟨f.level.ne'⟩
  exact heat_rate (form_regular f hf dvd_rfl) (form_regular f hf dvd_rfl)
    hr hv hA hc hd hn hy hu

end DM
end

-- Stirling
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def ratio (z : ℂ) := (dslope Complex.exp 0 (-z))⁻¹

lemma ratio_val : ratio 0 = 1 := by
  simp [ratio,dslope_same,Complex.deriv_exp]

lemma ratio_eq {z : ℂ} (hz : z ≠ 0) :
    ratio z = z/(1-Complex.exp (-z)) := by
  rw [ratio,dslope_of_ne _ (neg_ne_zero.mpr hz),slope_def_field,Complex.exp_zero,
    sub_zero,inv_div,neg_div,← div_neg,neg_sub]

lemma ratio_holo : DifferentiableAt ℂ ratio 0 := by
  have he : AnalyticAt ℂ Complex.exp 0 := by fun_prop
  have hd := (he.dslope 0).differentiableAt
  have h : DifferentiableAt ℂ (fun z => dslope Complex.exp 0 (-z)) 0 := by
    exact DifferentiableAt.comp (f := fun z : ℂ => -z) (g := dslope Complex.exp 0) 0
      (by rw [neg_zero];exact hd) (by fun_prop)
  exact h.inv (by simp [dslope_same,Complex.deriv_exp])

def seriesCoef (l j : ℕ) (z : ℂ) :=
  (l.stirlingSecond j:ℂ) * j.factorial * Complex.exp (-z)^j * (ratio z)^(j+1) * z^(l-j)

def gammaModel (l : ℕ) (z : ℂ) := ∑ j ∈ range (l+1), seriesCoef l j z

lemma gammaModel_zero (l : ℕ) : gammaModel l 0 = (l.factorial:ℂ) := by
  rw [gammaModel,sum_range_succ,sum_eq_zero (fun j hj => ?_),zero_add]
  · simp [seriesCoef,ratio_val,Nat.stirlingSecond_self]
  · rw [seriesCoef,zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj)),mul_zero]

lemma gammaModel_diff (l : ℕ) : DifferentiableAt ℂ (gammaModel l) 0 := by
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have := ratio_holo
  unfold seriesCoef
  fun_prop

lemma gammaModel_rate (l : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖gammaModel l z - (l.factorial:ℂ)‖ ≤ C * ‖z‖ := by
  obtain ⟨C,hC,h⟩ := (gammaModel_diff l).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨C,δ,hC,hδ,fun z hz => ?_⟩
  simpa only [gammaModel_zero,sub_zero] using he (by rwa [dist_zero_right] : dist z 0 < δ)

lemma gammaModel_sum (l : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun m : ℕ => z^(l+1) * ((m:ℂ)^l * Complex.exp (-(m*z))))
      (gammaModel l z) := by
  have hn : z ≠ 0 := fun h => by rw [h,Complex.zero_re] at hz; exact lt_irrefl _ hz
  have h1 : ‖Complex.exp (-z)‖ < 1 := by rw [Complex.norm_exp,Complex.neg_re]; simpa using hz
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one l h1).mul_left (z^(l+1))
  have he : z^(l+1) * (∑ j ∈ range (l+1),
        (l.stirlingSecond j:ℂ) * j.factorial * Complex.exp (-z)^j / (1-Complex.exp (-z))^(j+1)) =
      gammaModel l z := by
    rw [mul_sum,gammaModel]
    refine sum_congr rfl fun j hj => ?_
    have h2 : l+1 = j+1+(l-j) := by rw [mem_range] at hj;omega
    rw [seriesCoef,ratio_eq hn,div_pow,h2,pow_add]
    ring
  rw [he] at h
  exact h.congr_fun fun m => by rw [← Complex.exp_nat_mul,mul_neg]

end DM
end

-- Cone
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def hzeta (t : ℝ) := 1 - (t:ℂ)*Complex.I

def cone (t : ℝ) := (-(t:ℂ)*Complex.I)/hzeta t

def margin (R : ℝ) := (2*(1+R^2))⁻¹

def baseY (X : ℝ) := (4*π*X)⁻¹

def beamQ (X t : ℝ) := hzeta t / (X:ℂ)

variable {t R X : ℝ}

lemma hzeta_re (t : ℝ) : (hzeta t).re = 1 := by simp [hzeta]

lemma hzeta_ge (t : ℝ) : 1 ≤ ‖hzeta t‖ := by
  rw [← hzeta_re t]; exact Complex.re_le_norm _

lemma hzeta_ne (t : ℝ) : hzeta t ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (hzeta_ge t)))

lemma hzeta_sq (t : ℝ) : ‖hzeta t‖^2 = 1 + t^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [hzeta,sq]

lemma hzeta_upper (t : ℝ) : ‖hzeta t‖ ≤ 1 + |t| := by
  refine (norm_sub_le _ _).trans ?_
  simp

lemma margin_pos (R : ℝ) : 0 < margin R := by unfold margin; positivity

lemma cone_low (t : ℝ) : 1 - ‖cone t‖^2 = (1+t^2)⁻¹ := by
  simp only [cone,norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,div_pow,sq_abs,hzeta_sq]
  field_simp
  ring

lemma cone_bound (ht : |t| ≤ R) : ‖cone t‖ ≤ 1 - margin R := by
  have h : (1+R^2)⁻¹ ≤ (1+t^2)⁻¹ := inv_anti₀ (by positivity) (add_le_add le_rfl (sq_le_sq.mpr (ht.trans (le_abs_self _))))
  rw [← cone_low t] at h
  rw [margin,mul_inv]
  nlinarith [sq_nonneg (1-‖cone t‖)]

lemma cone_height (X t : ℝ) :
    (4:ℂ)*π * height (baseY X) (cone t) = beamQ X t := by
  have hz : 1-cone t = (hzeta t)⁻¹ := by
    rw [cone,← div_self (hzeta_ne t),← sub_div]
    rw [show hzeta t - -↑t * Complex.I = 1 by unfold hzeta; ring,one_div]
  rw [height,hz,div_inv_eq_mul,baseY,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,beamQ]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [div_eq_mul_inv,mul_inv]
  rw [show (4:ℂ) * π * ((4⁻¹ * (π:ℂ)⁻¹ * (X:ℂ)⁻¹) * hzeta t) =
    ((4:ℂ) * 4⁻¹) * ((π:ℂ)*(π:ℂ)⁻¹) * (hzeta t * (X:ℂ)⁻¹) by ring,
    mul_inv_cancel₀ hp,mul_inv_cancel₀ (by norm_num : (4:ℂ) ≠ 0),mul_one,one_mul]

lemma beamQ_pos (hx : 0 < X) (t : ℝ) : 0 < (beamQ X t).re := by
  rw [beamQ,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,hzeta_re,mul_zero,sub_zero,one_mul]
  exact inv_pos.mpr hx

lemma beamQ_le (hx : 0 < X) (ht : |t| ≤ R) :
    ‖beamQ X t‖ ≤ (1+R)/X := by
  rw [beamQ,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  exact div_le_div_of_nonneg_right ((hzeta_upper t).trans (by linarith)) hx.le

end DM
end

-- Pulse
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def ph (x : ℝ) := Complex.exp (x * Complex.I)
def atom (k : ℕ) (X : ℝ) (m : ℕ) := (m:ℝ)^(k-1)/X^k * Real.exp (-(m/X))
def pulse (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) (m : ℕ) :=
  (atom k X m:ℂ) * W m * ph (t*(m/X))
def plain (k : ℕ) (a : ℕ → ℂ) (m : ℕ) := (wt k a m:ℂ)
def twisted {q : ℕ} (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (m : ℕ) :=
  plain k a m * conj (ψ m)
def amp (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) := ∑' m, pulse k X t W m

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {C X : ℝ}

lemma ph_norm (t : ℝ) : ‖ph t‖ = 1 := by simp [ph,Complex.norm_exp]

lemma ph_add (x y : ℝ) : ph (x+y) = ph x * ph y := by
  rw [ph,ph,ph,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma pulse_raw (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) (m : ℕ) :
    (hzeta t)^k * pulse k X t W m =
      (beamQ X t)^k * ((m:ℂ)^(k-1) * W m * Complex.exp (-(m*beamQ X t))) := by
  rw [pulse,atom,ph,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  have h : Complex.exp (-(↑m/↑X)) * Complex.exp (↑t * (↑m/↑X) * Complex.I) =
      Complex.exp (-(m*beamQ X t)) := by
    rw [← Complex.exp_add,beamQ,hzeta]; congr 1; ring
  rw [← h,beamQ,div_pow]
  ring

lemma flat_sum (hk : 1 ≤ k) (hX : 0 < X) (t : ℝ) :
    HasSum (fun m => (hzeta t)^k * pulse k X t 1 m) (gammaModel (k-1) (beamQ X t)) := by
  have h := gammaModel_sum (k-1) (beamQ_pos hX t)
  rw [Nat.sub_add_cancel hk] at h
  exact h.congr_fun fun m => by rw [pulse_raw,Pi.one_apply,mul_one]

lemma flat_amp (hk : 1 ≤ k) (hX : 0 < X) (t : ℝ) :
    (hzeta t)^k * amp k X t 1 = gammaModel (k-1) (beamQ X t) := by
  rw [amp,← tsum_mul_left,(flat_sum hk hX t).tsum_eq]

lemma wt_mul (f : Form N k χ a) (m : ℕ) :
    (m:ℂ)^(k-1)*plain k a m = a m * conj (a m) := by
  rw [plain,Complex.mul_conj,Complex.normSq_eq_norm_sq,wt_eq f.weight]
  rcases m.eq_zero_or_pos with rfl|hm
  · simp [f.zero]
  rw [Complex.ofReal_div,Complex.ofReal_pow (m:ℝ) (k-1),Complex.ofReal_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hm.ne'))]

lemma conic_sum {a b : ℕ → ℂ} (ha : Fourier a) (hb : Fourier b)
    (hg : Moderate k C (series b)) (hX : 0 < X) (t : ℝ)
    (W : ℕ → ℂ) (hw : ∀ m : ℕ, (m:ℂ)^(k-1) * W m = a m * conj (b m)) :
    HasSum (fun m => (hzeta t)^k * pulse k X t W m)
      (((4:ℂ)*π)^k * heat k a b (height (baseY X) (cone t))) := by
  have ht : ‖cone t‖ < 1 := (cone_bound (le_refl |t|)).trans_lt
    (sub_lt_self _ (margin_pos _))
  have hy : 0 < baseY X := by unfold baseY; positivity
  have h := (heat_sum ha hb hg hy ht).summable.hasSum
  rw [heat,← mul_assoc,← mul_pow,cone_height]
  refine (h.mul_left ((beamQ X t)^k)).congr_fun fun m => ?_
  rw [pulse_raw,hw,lterm,← cone_height]
  ring

end DM
end

-- Budget
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

structure Poly (f : ℝ → ℝ) : Prop where
  bound : ∃ d : ℕ, ∀ᶠ t : ℝ in atTop, 0 ≤ f t ∧ f t ≤ t^d

variable {f g : ℝ → ℝ}

lemma Poly.id : Poly (fun t => t) := by
  refine ⟨⟨1,?_⟩⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact ⟨ht,by simp⟩

lemma Poly.const {c : ℝ} (hc : 0 ≤ c) : Poly (fun _ => c) := by
  refine ⟨⟨1,?_⟩⟩
  filter_upwards [eventually_ge_atTop c] with t ht
  exact ⟨hc,by simpa using ht⟩

lemma Poly.add (h : Poly f) (k : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  refine ⟨⟨a+b+1,?_⟩⟩
  filter_upwards [ha,hb,eventually_ge_atTop (2:ℝ)] with t ht hu hv
  have h1 : 1 ≤ t := by linarith
  refine ⟨add_nonneg ht.1 hu.1,?_⟩
  rw [pow_succ]
  nlinarith [ht.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_right a b)),
    hu.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_left b a)),
    show 0 ≤ t^(a+b) by positivity]

lemma Poly.mul (h : Poly f) (k : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  refine ⟨⟨a+b,?_⟩⟩
  filter_upwards [ha,hb] with t ht hu
  rw [pow_add]
  exact ⟨mul_nonneg ht.1 hu.1,mul_le_mul ht.2 hu.2 hu.1 (ht.1.trans ht.2)⟩

lemma Poly.pow (h : Poly f) (k : ℕ) : Poly (fun t => f t ^ k) := by
  obtain ⟨a,ha⟩ := h.bound
  refine ⟨⟨a*k,?_⟩⟩
  filter_upwards [ha] with t ht
  rw [pow_mul]
  exact ⟨pow_nonneg ht.1 _,pow_le_pow_left₀ ht.1 ht.2 _⟩

def budget (k N : ℕ) (C t : ℝ) :=
  diskCost k (t*C) (margin t) + N*t^2 * riseCost k (t*C) (margin t) + N*t^2 + t^3

lemma budget_poly (k N : ℕ) {C : ℝ} (hc : 0 ≤ C) : Poly (budget k N C) := by
  have hi : Poly (fun t => (margin t)⁻¹) := by
    simp only [margin,inv_inv]
    exact (Poly.const (by norm_num)).mul ((Poly.const zero_le_one).add (Poly.id.pow 2))
  have h2 : Poly (fun t => (margin t / 2)⁻¹) := by
    simp only [inv_div,div_eq_mul_inv (2:ℝ)]
    exact (Poly.const (by norm_num)).mul hi
  have h {f : ℝ → ℝ} (hp : Poly (fun t => (f t)⁻¹)) :
      Poly (fun t => cost k (t*C) (f t)) := by
    simp only [cost,div_eq_mul_inv,← inv_pow]
    exact (((Poly.const (by norm_num)).mul (hp.pow 2)).pow k).mul
      ((Poly.id.mul (Poly.const hc)).pow 2)
  have hn := (Poly.const (Nat.cast_nonneg N : 0 ≤ (N:ℝ))).mul (Poly.id.pow 2)
  have hD : Poly (fun t => diskCost k (t*C) (margin t)) := by
    simp only [diskCost,div_eq_mul_inv _ (margin _ / 2)]
    exact ((Poly.const zero_le_one).add (h hi)).add (((h h2).add (h h2)).mul h2)
  have hR : Poly (fun t => riseCost k (t*C) (margin t)) := by
    simp only [riseCost,div_eq_mul_inv _ (_ / (64:ℝ)),inv_div,div_eq_mul_inv (64:ℝ),← inv_pow]
    exact ((h hi).add (h hi)).mul ((Poly.const (by norm_num)).mul (hi.pow 2))
  exact ((hD.add (hn.mul hR)).add hn).add (Poly.id.pow 3)


lemma scale_radius {A X : ℝ} {m : ℕ} (ha : 0 < A) (hh : A^m ≤ X) :
    baseY X ≤ (A^m)⁻¹ :=
  inv_anti₀ (pow_pos ha _) (hh.trans (le_mul_of_one_le_left
    ((pow_pos ha _).le.trans hh) (by linarith [Real.pi_gt_three])))

lemma budget_radius (k N : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^d ≤ X →
      R^4 ≤ X ∧ baseY X ≤ radius (budget k N C R) := by
  obtain ⟨a,h⟩ := (budget_poly k N hc).bound
  refine ⟨a*210+4,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R hR hr X hx
  have h4 : R^4 ≤ X := (pow_le_pow_right₀ hr (Nat.le_add_left _ _)).trans hx
  have hb : budget k N C R ^ 210 ≤ X := by
    have he := pow_le_pow_left₀ hR.1 hR.2 210
    rw [← pow_mul] at he
    exact he.trans ((pow_le_pow_right₀ hr (Nat.le_add_right _ _)).trans hx)
  have hp : 0 < budget k N C R := by
    have ht : 0 < R := zero_lt_one.trans_le hr
    unfold budget diskCost riseCost cost margin
    positivity
  rw [radius,← pow_mul,← pow_mul,show 7*5*6=(210:ℕ) by decide]
  exact ⟨h4,scale_radius hp hb⟩

end DM
end
