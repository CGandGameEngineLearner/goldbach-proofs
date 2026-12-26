import Conjectures.Goldbach.Ogp06ModelDivisor.Grid.Reflection

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def fejer (M : ℕ) (x : ℝ) := ‖∑ i ∈ range M, tone i x‖^2 / (M:ℝ)^2

lemma fejer_pos (M : ℕ) (x : ℝ) : 0 ≤ fejer M x := by unfold fejer;positivity

lemma one_mode (M i j r : ℕ) (x : ℝ) :
    tone i (x-r/M)*conj (tone j (x-r/M)) =
      character ((i:ℤ)-j) x * phase M (((j:ℤ)-i)*r) := by
  rw [tone_sub,tone_sub,map_mul,starRingEnd_self_apply,tone_rat,tone_rat,← phase_neg,
    char_sub,sub_mul,sub_eq_add_neg,phase_add]
  ring

lemma fejer_expansion (M r : ℕ) (x : ℝ) :
    (fejer M (x-r/M):ℂ) = (∑ i ∈ range M, ∑ j ∈ range M,
      character ((i:ℤ)-j) x * phase M (((j:ℤ)-i)*r)) / (M:ℂ)^2 := by
  rw [fejer,Complex.ofReal_div,Complex.ofReal_pow (M:ℝ),Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul_sum]
  simp only [one_mode]

lemma diff_range (hi : i < M) (hj : j < M) : ((M:ℤ) ∣ (j:ℤ)-i) ↔ i = j := by
  rw [← Nat.modEq_iff_dvd]
  exact show i % M = j % M ↔ i = j by rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

lemma one_mode_sum (hm : 0 < M) (hi : i ∈ range M) (hj : j ∈ range M) (x : ℝ) :
    (∑ r ∈ range M, character ((i:ℤ)-j) x * phase M (((j:ℤ)-i)*r)) =
      if i = j then (M:ℂ) else 0 := by
  rw [← mul_sum,orthogonality hm]
  simp only [diff_range (mem_range.mp hi) (mem_range.mp hj)]
  split
  · subst j;simp [character]
  rw [mul_zero]

lemma fejer_sum (hm : 0 < M) (x : ℝ) :
    ∑ r ∈ range M, fejer M (x-r/M) = 1 := by
  apply Complex.ofReal_injective
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Complex.ofReal_sum,Complex.ofReal_one,fejer_expansion]
  rw [← sum_div,div_eq_one_iff_eq (by positivity),sum_comm]
  calc
    _ = ∑ _i ∈ range M, (M:ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      exact (sum_congr rfl fun j hj => one_mode_sum hm hi hj x).trans (by simp [hi])
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,sq]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma sin_lower (hx : 0 ≤ x) (hy : x ≤ 1/2) : x ≤ Real.sin (π*x) := by
  have h := Real.le_sin_mul (by positivity : 0 ≤ 2*x) (by linarith)
  rw [show π/2*(2*x)=π*x by ring] at h
  exact (by linarith : x ≤ 2*x).trans h

lemma sin_far (he : 0 < η) (hx : η ≤ |x|) (hu : |x| ≤ 1-η) :
    η ≤ |Real.sin (π*x)| := by
  have ht : |Real.sin (π*x)| = |Real.sin (π*|x|)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,Real.sin_neg,abs_neg]
  rw [ht]
  refine le_trans ?_ (le_abs_self _)
  rcases le_total |x| (1/2) with h|h
  · exact hx.trans (sin_lower (abs_nonneg _) h)
  have hb := sin_lower (by linarith only [he,hu] : 0 ≤ 1-|x|) (by linarith)
  rw [mul_sub,mul_one,Real.sin_pi_sub] at hb
  linarith

lemma chord (he : 0 < η) (hx : η ≤ |x|) (hu : |x| ≤ 1-η) :
    2*η ≤ ‖tone 1 x-1‖ := by
  rw [tone,Nat.cast_one,mul_one,show (2:ℂ)*π*Complex.I*x =
    Complex.I*↑(2*π*x:ℝ) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,show 2*π*x/2=π*x by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (sin_far he hx hu) (by norm_num)

lemma tone_pow (x : ℝ) (i : ℕ) : tone 1 x ^ i = tone i x := by
  rw [tone,tone,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma fejer_far (M : ℕ) (he : 0 < η) (hx : η ≤ |x|) (hu : |x| ≤ 1-η) :
    fejer M x ≤ 1/(M*η)^2 := by
  let S := ∑ i ∈ range M, tone i x
  have hh : S*(tone 1 x-1)=tone M x-1 := by
    unfold S
    rw [← tone_pow x M,← geom_sum_mul]
    simp only [tone_pow]
  have hb : ‖S‖ * (2*η) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (chord he hx hu) (norm_nonneg S)).trans ?_
    rw [← norm_mul,hh]
    exact (norm_sub_le _ _).trans (by rw [tone_norm,norm_one];norm_num)
  have hs : ‖S‖ ≤ 1/η := (le_div_iff₀ he).mpr (by linarith only [hb])
  rw [fejer,mul_pow,mul_comm ((M:ℝ)^2),← div_div]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg S) hs 2).trans_eq
    (by rw [div_pow,one_pow])) (sq_nonneg _)

lemma fejer_price (hm : 0 < M) (he : 0 < η) {f : ℕ → ℝ} (x : ℝ)
    (h : ∀ r ∈ range M, fejer M (x-r/M)*(f r-B) ≤ C/(M*η)^2) :
    (∑ r ∈ range M, fejer M (x-r/M)*f r) ≤ B+C/(M*η^2) := by
  have hb := sum_le_sum h
  simp only [mul_sub,sum_sub_distrib,← sum_mul,fejer_sum hm,one_mul,sum_const,
    card_range,nsmul_eq_mul] at hb
  have hr : (M:ℝ)*(C/(M*η)^2)=C/(M*η^2) := by field_simp
  rw [hr] at hb
  linarith only [hb]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def lip (k : ℕ) := (((k-1:ℕ):ℝ)*3^((k-1)-1:ℕ) + 3^(k-1)*(4*π))

def cap := Real.exp (8*π)

lemma cap_pos : 0 < cap := Real.exp_pos _
lemma cap_one : 1 ≤ cap := Real.one_le_exp_iff.mpr (by positivity)
lemma lip_pos (k : ℕ) : 0 < lip k := by unfold lip;positivity

lemma exp_diff (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x-y| := by
  have h (x y : ℝ) (h : x ≤ 0) : Real.exp x - Real.exp y ≤ |x-y| := by
    have ha : 1-Real.exp (y-x) ≤ |x-y| := by
      linarith only [Real.add_one_le_exp (y-x),le_abs_self (x-y)]
    have he : Real.exp x * Real.exp (y-x) = Real.exp y := by
      rw [← Real.exp_add,add_sub_cancel]
    rw [← he,← mul_one (Real.exp x),mul_assoc,one_mul,← mul_sub]
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr h))
  exact abs_le.mpr ⟨by linarith only [h y x hy,abs_sub_comm y x],h x y hx⟩

lemma kernel_lip (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ 3) (hv : y ≤ 3) :
    |kernel k x-kernel k y| ≤ |x-y| *lip k := by
  have hp := abs_pow_sub_pow_le x y (k-1)
  have hm : max |x| |y| ≤ 3 := by rw [abs_of_nonneg hx,abs_of_nonneg hy];exact max_le hu hv
  have ha := hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hm ((k-1)-1:ℕ)) (by positivity))
  have he := exp_diff (neg_nonpos.mpr (show 0 ≤ 4*π*x by positivity))
    (neg_nonpos.mpr (show 0 ≤ 4*π*y by positivity))
  rw [show -(4*π*x) - -(4*π*y) = -(4*π*(x-y)) by ring,
    abs_neg,abs_mul,abs_of_pos (show 0 < 4*π by positivity)] at he
  rw [kernel,kernel]
  refine (abs_sub_le _ (y^(k-1)*Real.exp (-(4*π*x))) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg hy _)]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ha)
    (mul_le_mul (pow_le_pow_left₀ hy hv _) he (abs_nonneg _) (by positivity))).trans_eq
      (by unfold lip;ring)

lemma kernel_small (k : ℕ) (hr : 1 ≤ R) (hx : 0 ≤ x) (hu : x ≤ R) :
    kernel k x ≤ R^k := by
  rw [kernel]
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans ((pow_le_pow_left₀ hx hu _).trans
    (pow_le_pow_right₀ hr (by omega)))

lemma kernel_inv (k : ℕ) (hr : 1 ≤ R) (hx : 1/R ≤ x) (hu : x ≤ 2) :
    (kernel k x)⁻¹ ≤ cap*R^k := by
  have hr0 := zero_lt_one.trans_le hr
  have hx0 : 0 < x := (by positivity : 0 < 1/R).trans_le hx
  have he : x⁻¹ ≤ R := by rwa [← one_div,div_le_iff₀ hx0,mul_comm,← div_le_iff₀ hr0]
  rw [kernel,mul_inv_rev,← Real.exp_neg,neg_neg,← inv_pow]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos,hu]))
    ((pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hr (by omega)))
      (by positivity) cap_pos.le

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def degree (k : ℕ) := 4*k+8
def mesh (k : ℕ) (R : ℝ) := ⌈R^(degree k)⌉₊
def eta (k : ℕ) (R : ℝ) := 1/R^(k+3)
def point (M : ℕ) (R : ℝ) (r : ℕ) := R*(r/M)
def valAt (k : ℕ) (R y : ℝ) :=
  if 1/R ≤ y ∧ y ≤ 1+1/R then (kernel k y)⁻¹ else 0
def interp (M : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ r ∈ range M, fejer M (x-r/M)*c r
def table (k : ℕ) (R : ℝ) (M r : ℕ) := valAt k R (point M R r)
def test (k : ℕ) (R : ℝ) (M : ℕ) (x : ℝ) :=
  interp M (table k R M) (x/R)

structure Panel (k : ℕ) (R : ℝ) (M : ℕ) : Prop where
  big : 8 ≤ R
  fine : R^(degree k) ≤ M

lemma mkPanel (k : ℕ) (hr : 8 ≤ R) : Panel k R (mesh k R) := ⟨hr,Nat.le_ceil _⟩

lemma Panel.one (h : Panel k R M) : 1 ≤ R := by linarith only [h.big]
lemma Panel.pos (h : Panel k R M) : 0 < R := zero_lt_one.trans_le h.one
lemma Panel.mp (h : Panel k R M) : 0 < M :=
  Nat.cast_pos (α:=ℝ) |>.mp ((pow_pos h.pos _).trans_le h.fine)
lemma Panel.ep (h : Panel k R M) : 0 < eta k R := by have := h.pos;unfold eta;positivity
lemma Panel.gap (h : Panel k R M) : R*eta k R ≤ 1/R := by
  have hr := h.pos
  rw [eta,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
  exact pow_le_pow_right₀ h.one (by omega)

lemma Panel.fee (h : Panel k R M) :
    (cap*R^(2*k))/(M*(eta k R)^2) ≤ cap/R^2 := by
  have hr := h.pos
  have hm := h.mp
  have he := h.ep
  have hcap := cap_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.fine (sq_nonneg _)) hcap.le)
  rw [eta,degree,div_pow,one_pow]
  apply le_of_eq
  field_simp
  ring

lemma valAt_bd (hr : 1 ≤ R) (k : ℕ) (y : ℝ) :
    0 ≤ valAt k R y ∧ valAt k R y ≤ cap*R^k := by
  have hr' := zero_lt_one.trans_le hr
  have hc := cap_pos
  rw [valAt]
  split
  next h =>
    have hy := (by positivity : 0 < 1/R).trans_le h.1
    exact ⟨(inv_pos.mpr (kernel_pos k hy)).le,kernel_inv k hr h.1
      (by linarith only [h.2,div_le_self zero_le_one hr])⟩
  exact ⟨le_rfl,by positivity⟩

lemma interp_bd (hm : 0 < M) {c : ℕ → ℝ} (h : ∀ r : ℕ, 0 ≤ c r ∧ c r ≤ C) (x : ℝ) :
    0 ≤ interp M c x ∧ interp M c x ≤ C := by
  refine ⟨sum_nonneg (fun r _ => mul_nonneg (fejer_pos _ _) (h r).1),?_⟩
  exact (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r).2 (fejer_pos M (x-r/M))).trans_eq
    (by rw [← sum_mul,fejer_sum hm,one_mul])

lemma Panel.test_bd (h : Panel k R M) (x : ℝ) : 0 ≤ test k R M x ∧ test k R M x ≤ cap*R^k :=
  interp_bd h.mp (fun _ => valAt_bd h.one k _) _

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def loss (k : ℕ) (R : ℝ) := lip k * cap / R^2

lemma Panel.lp (h : Panel k R M) : 0 < loss k R :=
  div_pos (mul_pos (lip_pos k) cap_pos) (pow_pos h.pos _)

lemma Panel.close (h : Panel k R M) (hx : 0 ≤ x)
    (hy : 1/R ≤ y) (hv : y ≤ 1+1/R) (hn : |x-y| ≤ R*eta k R) :
    |kernel k x * valAt k R y - 1| ≤ loss k R := by
  have hr := h.pos
  have he := h.ep
  have hi := div_le_self zero_le_one h.one
  have hy₀ : 0 < y := (by positivity : 0 < 1/R).trans_le hy
  have hhalf : 1/R ≤ 1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith only [h.big])
  have h₃ : x ≤ 3 := by linarith only [hn,le_abs_self (x-y),h.gap,hv,hhalf]
  have hb := kernel_lip k hx hy₀.le h₃ (by linarith only [hv,hi])
  have hk := kernel_pos k hy₀
  rw [valAt,ite_eq_left (And.intro hy hv),show kernel k x * (kernel k y)⁻¹-1 =
    (kernel k x-kernel k y)*(kernel k y)⁻¹ by rw [sub_mul,mul_inv_cancel₀ hk.ne'],abs_mul,
    abs_of_pos (inv_pos.mpr hk)]
  have hc := kernel_inv k h.one hy (by linarith only [hv,hi])
  have hl := lip_pos k
  exact (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right hn hl.le)) hc
    (by positivity) (by positivity)).trans_eq (by rw [loss,eta];field_simp;ring)

lemma Panel.from_gap (h : Panel k R M) (hn : |x/R-y/R| ≤ eta k R) :
    |x-y| ≤ R*eta k R := by
  rw [← sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,mul_comm] at hn
  exact hn

lemma Panel.from_dist (h : Panel k R M) (hx : 0 ≤ x) (hu : x ≤ R/2)
    (hy : 0 ≤ y) (hv : y ≤ R) (ha : 1/R ≤ x ∨ y ≤ 2) :
    |x/R-y/R| ≤ 1-eta k R := by
  have ht : R*eta k R ≤ 1 := h.gap.trans (div_le_self zero_le_one h.one)
  rw [← sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,sub_mul,one_mul,
    mul_comm (eta k R)]
  apply abs_le.mpr
  constructor
  · rcases ha with ha|ha
    · linarith only [ha,h.gap,hv]
    linarith only [ht,hx,ha,h.big]
  linarith only [ht,hu,hy,h.big]

lemma Panel.xy (h : Panel k R M) (hr : r ∈ range M) :
    point M R r / R = (r:ℝ)/M ∧ 0 ≤ point M R r ∧ point M R r ≤ R := by
  have hp := h.pos
  rw [point,mul_div_cancel_left₀ _ hp.ne']
  have hm := h.mp
  exact ⟨rfl,by positivity,mul_le_of_le_one_right hp.le
    ((div_le_one (by positivity)).mpr (by exact_mod_cast (mem_range.mp hr).le))⟩

lemma Panel.xcap (h : Panel k R M) :
    1 ≤ cap*R^(2*k) := one_le_mul_of_one_le_of_one_le cap_one (one_le_pow₀ h.one)

lemma Panel.scale_ball (h : Panel k R M) (hx : 0 ≤ x) (hu : x ≤ R/2) (y : ℝ) :
    0 ≤ kernel k x*valAt k R y ∧ kernel k x*valAt k R y ≤ cap*R^(2*k) := by
  have hm := valAt_bd h.one k y
  have hc := cap_pos
  have hr := h.pos
  exact ⟨mul_nonneg (by unfold kernel;positivity) hm.1,
    (mul_le_mul (kernel_small k h.one hx (by linarith)) hm.2 hm.1 (by positivity)).trans_eq
      (by ring)⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma fejer_piece (M : ℕ) (he : 0 < η) (hc : 0 ≤ C) (hf : y ≤ C)
    (h : 0 < y → η ≤ |x| ∧ |x| ≤ 1-η) :
    fejer M x * y ≤ C/(M*η)^2 := by
  rcases le_or_gt y 0 with hy|hy
  · exact (mul_nonpos_of_nonneg_of_nonpos (fejer_pos _ _) hy).trans (by positivity)
  obtain ⟨hl,hu⟩ := h hy
  exact (mul_le_mul (fejer_far M he hl hu) hf hy.le (by positivity)).trans_eq (by ring)

def toll (k : ℕ) := lip k*cap+cap

lemma toll_pos (k : ℕ) : 0 < toll k := add_pos (mul_pos (lip_pos k) cap_pos) cap_pos

lemma Panel.high (h : Panel k R M) (hx : 0 ≤ x) (hu : x ≤ R/2) :
    kernel k x * test k R M x ≤ (if x ≤ 1+2/R then 1 else 0) + toll k/R^2 := by
  let B := if x ≤ 1+2/R then (1:ℝ) else 0
  have hb : 0 ≤ B := by unfold B;split <;> simp
  have hc := zero_le_one.trans h.xcap
  have hl := h.lp
  have he (r : ℕ) (hr : r ∈ range M) :
      fejer M (x/R-r/M) * (kernel k x*table k R M r - (B+loss k R)) ≤ cap*R^(2*k)/(M*eta k R)^2 := by
    have hcap := (h.scale_ball hx hu (point M R r)).2
    rw [table]
    refine fejer_piece _ h.ep hc ((sub_le_self _ (by positivity)).trans hcap) ?_
    intro ht
    let y := point M R r
    obtain ⟨hy,hy₀,hy₁⟩ := h.xy hr
    have hs : 1/R ≤ y ∧ y ≤ 1+1/R := by
      by_contra hn
      rw [valAt,ite_eq_right hn,mul_zero] at ht
      linarith only [hl,hb,ht]
    rw [← hy]
    refine ⟨le_of_not_gt fun hf => ?_, h.from_dist hx hu hy₀ hy₁ (Or.inr (by
      linarith only [hs.2,div_le_self zero_le_one h.one]))⟩
    have hn := h.from_gap hf.le
    have hm := (abs_le.mp (h.close hx hs.1 hs.2 hn)).2
    have hd : x ≤ 1+2/R := by linarith only [le_abs_self (x-y),hs.2,hn,h.gap,show 2/R = 1/R+1/R by ring]
    have he : B = 1 := ite_eq_left hd
    linarith only [he,hm,ht]
  have hh := fejer_price (B:=B+loss k R) h.mp h.ep (f:=fun r => kernel k x*table k R M r)
    (x/R) he
  have heq : kernel k x * test k R M x = ∑ r ∈ range M,
      fejer M (x/R-r/M)*(kernel k x*table k R M r) := by
    rw [test,interp,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [heq]
  exact hh.trans ((add_le_add le_rfl h.fee).trans_eq
    (by rw [loss,toll,add_div (lip k*cap) cap,add_assoc]))

lemma Panel.low (h : Panel k R M) (hx : 2/R ≤ x) (hu : x ≤ 1) :
    1 ≤ kernel k x * test k R M x + toll k/R^2 := by
  have hr := h.pos
  have h₀ := (by positivity : 0 ≤ 2/R).trans hx
  have h₁ : x ≤ R/2 := by linarith only [hu,h.big]
  have hl := h.lp
  have he (r : ℕ) (hr' : r ∈ range M) :
      fejer M (x/R-r/M) * (-(kernel k x*table k R M r) - (loss k R-1)) ≤ cap*R^(2*k)/(M*eta k R)^2 := by
    have hcap := (h.scale_ball h₀ h₁ (point M R r)).1
    rw [table]
    refine fejer_piece _ h.ep (zero_le_one.trans h.xcap) (le_trans ?_ h.xcap) ?_
    · linarith only [hcap,hl]
    intro ht
    let y := point M R r
    obtain ⟨hy,hy₀,hy₁⟩ := h.xy hr'
    rw [← hy]
    refine ⟨le_of_not_gt fun hf => ?_,h.from_dist h₀ h₁ hy₀ hy₁ (Or.inl
      ((div_le_div_of_nonneg_right (by norm_num) hr.le).trans hx))⟩
    have hn := h.from_gap hf.le
    have hs : 1/R ≤ y ∧ y ≤ 1+1/R := by
      constructor <;> linarith only [le_abs_self (x-y),neg_le_abs (x-y),hu,hx,hn,h.gap,show 2/R = 1/R+1/R by ring]
    have hm := (abs_le.mp (h.close h₀ hs.1 hs.2 hn)).1
    linarith only [hm,ht]
  have hh := (fejer_price (B:=loss k R-1) h.mp h.ep (f:=fun r => -(kernel k x*table k R M r))
    (x/R) he).trans (add_le_add le_rfl h.fee)
  have heq : -(kernel k x * test k R M x) = ∑ r ∈ range M,
      fejer M (x/R-r/M)*(-(kernel k x*table k R M r)) := by
    rw [test,interp,mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← heq,loss] at hh
  rw [toll,add_div]
  linarith only [hh]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


structure Mesh (k : ℕ) (R : ℝ) (M : ℕ)  : Prop extends Panel k R M where
  tail : (2:ℝ)^k * Real.exp (-R) * (cap*R^k) ≤ 1/R
  count : (M:ℝ) ≤ 2*R^(degree k)

theorem fine_mesh (k : ℕ) : ∀ᶠ R in atTop, Mesh k R (mesh k R) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1)).const_mul ((2:ℝ)^k*cap)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 8,ht.eventually (gt_mem_nhds zero_lt_one)]
    with R hr h
  have hh := mkPanel k hr
  have hp := hh.pos
  refine ⟨hh,?_,?_⟩
  · change (2:ℝ)^k*cap*(R^(k+1)*Real.exp (-R)) < 1 at h
    rw [le_div_iff₀ hp]
    exact le_trans (le_of_eq (by ring)) h.le
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R^(degree k))).le.trans
    (by linarith only [one_le_pow₀ hh.one (n:=degree k)])

lemma w_pos (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (n : ℕ) : 0 ≤ (dataAt k a X).w n :=
  sq_nonneg _

lemma weight_double (k : ℕ) (a : ℕ → ℂ) (n : ℕ) (hx : 0 < X) :
    (dataAt k a X).w n = (dataAt k a (2*X)).w n * (2^k * Real.exp (-(2*π*(n/X)))) := by
  rw [weight_eq k a hx,weight_eq k a (by positivity),mul_pow,
    show -(4*π*n/X) = -(4*π*n/(2*X)) + -(2*π*(n/X)) by ring,Real.exp_add]
  field_simp

lemma Mesh.away (h : Mesh k R M) (a : ℕ → ℂ) (hx : 0 < X) (hn : R/2 ≤ n/X) :
    (dataAt k a X).w n * test k R M (n/X) ≤ 1/R * (dataAt k a (2*X)).w n := by
  have ht := h.test_bd (n/X)
  have hr := h.pos
  have he : R ≤ 2*π*(n/X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*π))
    rw [show 2*π*(R/2) = π*R by ring]
    exact le_mul_of_one_le_left hr.le (by linarith only [Real.pi_gt_three])
  rw [weight_double k a n hx,mul_assoc,mul_comm (1/R)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he))
      (by positivity : 0 ≤ (2:ℝ)^k)) ht.2 ht.1 (by positivity)).trans h.tail)
        (w_pos _ _ _ _)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def select (d b n : ℕ) (t : ℝ) := if n ≡ b [MOD d] then t else 0

def part (W : ℕ → ℝ) (d b : ℕ) (n : ℕ) := select d b n (W n)

def normSum (W : ℕ → ℝ) (X : ℝ) := (∑ n ∈ Icc 1 ⌊X⌋₊, W n)/X

def ap (W : ℕ → ℝ) (d b : ℕ) := normSum (part W d b)

def limited (W : ℕ → ℝ) (X : ℝ) (n : ℕ) := if n ∈ Icc 1 ⌊X⌋₊ then W n else 0

def contribution (k : ℕ) (a : ℕ → ℂ) (X R : ℝ) (M d b n : ℕ) :=
  select d b n ((dataAt k a X).w n * test k R M (n/X))

def smoothAP (k : ℕ) (a : ℕ → ℂ) (X R : ℝ) (M d b : ℕ) :=
  ∑' n, contribution k a X R M d b n

variable {W : ℕ → ℝ}

lemma select_nn (d b n : ℕ) (hx : 0 ≤ x) : 0 ≤ select d b n x := by
  rw [select];split <;> simp [hx]

lemma select_le (d b n : ℕ) (hx : 0 ≤ x) : select d b n x ≤ x := by
  rw [select];split <;> simp [hx]

lemma limited_sum (W : ℕ → ℝ) (X : ℝ) :
    HasSum (limited W X) (∑ n ∈ Icc 1 ⌊X⌋₊, W n) := by
  have he : (∑ n ∈ Icc 1 ⌊X⌋₊, limited W X n) = (∑ n ∈ Icc 1 ⌊X⌋₊, W n) :=
    sum_congr rfl fun n hn => ite_eq_left hn
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)

lemma limited_nn (h : ∀ n, 0 ≤ W n) (X : ℝ) (n : ℕ) : 0 ≤ limited W X n := by
  rw [limited];split <;> simp [h]

lemma count_le (_h : ∀ n, 0 ≤ W n) (hB : 0 ≤ B)
    (hb : ∀ Y : ℕ, ∑ n ∈ Ioc 0 Y, W n ≤ B*Y) (hx : 0 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, W n ≤ B*X := by
  have he : Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ := by ext n;simp;omega
  rw [he]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hB)

lemma mean_le (h : ∀ n, 0 ≤ W n) (hB : 0 ≤ B)
    (hb : ∀ Y : ℕ, ∑ n ∈ Ioc 0 Y, W n ≤ B*Y) (hx : 0 < X) (d b : ℕ) :
    ap W d b X ≤ B := by
  rw [ap,normSum,div_le_iff₀ hx]
  exact (sum_le_sum fun n _ => select_le d b n (h n)).trans (count_le h hB hb hx.le)

lemma select_add (d b n : ℕ) (hx : x ≤ y + Z) (hz : 0 ≤ Z) :
    select d b n x ≤ select d b n y + Z := by
  unfold select
  split
  · exact hx
  rw [zero_add];exact hz

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma Energy.squares (h : Energy k a J) (hx : 0 < X) :
    ∃ B : ℝ, B ≤ J ∧ HasSum (dataAt k a X).w B := by
  have ha := (summable_of_sum_range_le (w_pos k a X) (fun n => h X hx (range n))).hasSum
  exact ⟨_,le_of_tendsto ha (Eventually.of_forall fun S => h X hx S),ha⟩

lemma Panel.contrib_nn (h : Panel k R M) (a : ℕ → ℂ) (X : ℝ) (d b n : ℕ) :
    0 ≤ contribution k a X R M d b n :=
  select_nn _ _ _ (mul_nonneg (w_pos _ _ _ _) (h.test_bd _).1)

lemma Panel.contrib_sum (h : Panel k R M) (hz : Energy k a J) (hx : 0 < X) (d b : ℕ) :
    HasSum (contribution k a X R M d b) (smoothAP k a X R M d b) := by
  obtain ⟨_,_,ha⟩ := hz.squares hx
  refine (Summable.of_nonneg_of_le (h.contrib_nn a X d b) (fun n => ?_)
    (ha.summable.mul_right (cap*R^k))).hasSum
  exact (select_le d b n (mul_nonneg (w_pos _ _ _ _) (h.test_bd _).1)).trans
    (mul_le_mul_of_nonneg_left (h.test_bd _).2 (w_pos _ _ _ _))

lemma Panel.below (h : Panel k R M) (f : Form N k χ a) (hx : 0 < X) (d b n : ℕ) :
    limited (part (wt k a) d b) X n / X ≤ contribution k a X R M d b n +
      (toll k/R^2 * (limited (wt k a) X n / X) + limited (wt k a) (2/R*X) n / X) := by
  have hr := h.pos
  have hn := h.contrib_nn a X d b n
  have hl := limited_nn (wt_nonneg (a:=a) (k:=k)) X n
  have hh := limited_nn (wt_nonneg (a:=a) (k:=k)) (2/R*X) n
  have ht := toll_pos k
  by_cases hv : n ∈ Icc 1 ⌊X⌋₊
  · have hn0 := (mem_Icc.mp hv).1
    have hn' := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hv).2
    have hW := wt_nonneg (a:=a) (k:=k) n
    rw [limited,ite_eq_left hv,limited,ite_eq_left hv]
    by_cases hu : (n:ℝ)/X ≤ 2/R
    · have hi : n ∈ Icc 1 ⌊2/R*X⌋₊ := mem_Icc.mpr ⟨hn0,Nat.le_floor ((div_le_iff₀ hx).mp hu)⟩
      rw [limited,ite_eq_left hi]
      exact (div_le_div_of_nonneg_right (select_le d b n hW) hx.le).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left hn))
    by_cases hg : n ≡ b [MOD d]
    · have hp := h.low (le_of_not_ge hu) ((div_le_one hx).mpr hn')
      rw [part,select,ite_eq_left hg,contribution,select,ite_eq_left hg,
        data_weight f.weight a hx hn0]
      have ha := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ wt k a n/X)
      rw [mul_one,mul_add,← mul_assoc,mul_comm _ (toll k/R^2)] at ha
      exact ha.trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
    rw [part,select,ite_eq_right hg,zero_div]
    positivity
  rw [limited,ite_eq_right hv,zero_div]
  positivity

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma Mesh.above (h : Mesh k R M) (f : Form N k χ a) (hx : 0 < X) (d b n : ℕ) :
    contribution k a X R M d b n ≤
    limited (part (wt k a) d b) ((1+2/R)*X) n / X +
      (toll k/R^2 * (limited (wt k a) (R*X) n / X) + 1/R*(dataAt k a (2*X)).w n) := by
  have hr := h.pos
  have ht := toll_pos k
  have hw := wt_nonneg (a:=a) (k:=k)
  have hu := limited_nn (W:=part (wt k a) d b) (fun m => select_nn d b m (hw m)) ((1+2/R)*X) n
  have hv := limited_nn hw (R*X) n
  have hn := w_pos k a (2*X) n
  have ha : 0 ≤ (dataAt k a X).w n * test k R M (n/X) :=
    mul_nonneg (w_pos _ _ _ _) (h.test_bd _).1
  rcases le_total (R/2) (n/X) with hg|hg
  · exact ((select_le d b n ha).trans (h.away a hx hg)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  by_cases he : n ≡ b [MOD d]
  · rcases n.eq_zero_or_pos with e|hp
    · rw [contribution,select,ite_eq_left he,weight_eq k a hx,show a n = 0 by rw [e,f.zero]]
      rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,zero_mul]
      positivity
    have hi : n ∈ Icc 1 ⌊R*X⌋₊ := mem_Icc.mpr ⟨hp,Nat.le_floor
      ((div_le_iff₀ hx).mp (hg.trans (by linarith)))⟩
    have hm : n ∈ Icc 1 ⌊(1+2/R)*X⌋₊ ↔ (n:ℝ)/X ≤ 1+2/R := by
      rw [mem_Icc,and_iff_right (show 1 ≤ n from hp),Nat.le_floor_iff (by positivity),div_le_iff₀ hx]
    have hw' := hw n
    have hb := mul_le_mul_of_nonneg_left (h.high (by positivity) hg)
      (by positivity : 0 ≤ wt k a n/X)
    rw [← mul_assoc,mul_add,mul_comm _ (toll k/R^2)] at hb
    rw [contribution,select,ite_eq_left he,data_weight f.weight a hx hp,
      show limited (wt k a) (R*X) n = wt k a n from ite_eq_left hi]
    refine hb.trans (add_le_add ?_ (le_add_of_nonneg_right (by positivity)))
    rw [limited,part,select,ite_eq_left he]
    simp only [hm]
    split <;> simp
  rw [contribution,select,ite_eq_right he]
  positivity

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


structure Budget (k : ℕ) (a : ℕ → ℂ) (B : ℝ) : Prop where
  pos : 0 < B
  linear : ∀ X : ℕ, ∑ n ∈ Ioc 0 X, wt k a n ≤ B*X
  energy : Energy k a B

lemma budget (f : Form N k χ a) : ∃ B : ℝ, Budget k a B := by
  obtain ⟨C,hc,h⟩ := f.weights.upper
  obtain ⟨D,_,h'⟩ := energy f.wave
  exact ⟨max C D,lt_max_of_lt_left hc,fun X => (h X).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),
    fun X hx S => (h' X hx S).trans (le_max_right _ _)⟩

lemma Budget.cost (g : Budget k a B) (hx : 0 < X) (hy : 0 ≤ Y) :
    (∑ n ∈ Icc 1 ⌊Y*X⌋₊, wt k a n)/X ≤ B*Y :=
  (div_le_iff₀ hx).mpr ((count_le wt_nonneg g.pos.le g.linear
    (mul_nonneg hy hx.le)).trans_eq (mul_assoc _ _ _).symm)

lemma Budget.low (g : Budget k a B) (h : Mesh k R M) (f : Form N k χ a)
    (hx : 0 < X) (d b : ℕ) :
    ap (wt k a) d b X ≤ smoothAP k a X R M d b + (toll k + 2)*B/R := by
  have he := hasSum_le (h.below f hx d b) ((limited_sum (part (wt k a) d b) X).div_const X)
    ((h.contrib_sum g.energy hx d b).add (((limited_sum (wt k a) X).div_const X |>.mul_left
      (toll k/R^2)).add ((limited_sum (wt k a) (2/R*X)).div_const X)))
  have hr := h.pos
  have ht := toll_pos k
  have hb := g.pos
  have hu : (∑ n ∈ Icc 1 ⌊X⌋₊, wt k a n)/X ≤ B :=
    (div_le_iff₀ hx).mpr (count_le wt_nonneg hb.le g.linear hx.le)
  have hm := mul_le_mul (div_le_div_of_nonneg_left ht.le hr
    (le_self_pow₀ h.one (by decide : 2 ≠ 0))) hu
    (div_nonneg (sum_nonneg fun n _ => wt_nonneg n) hx.le) (by positivity)
  exact he.trans (add_le_add le_rfl ((add_le_add hm (g.cost hx (by positivity : 0 ≤ 2/R))).trans_eq
    (by ring)))

lemma Budget.high (g : Budget k a B) (h : Mesh k R M) (f : Form N k χ a)
    (hx : 0 < X) (d b : ℕ) :
    smoothAP k a X R M d b ≤ ap (wt k a) d b ((1+2/R)*X) + (toll k + 3)*B/R := by
  obtain ⟨U,hu,hu'⟩ := g.energy.squares (by positivity : 0 < 2*X)
  have he := hasSum_le (h.above f hx d b) (h.contrib_sum g.energy hx d b)
    (((limited_sum (part (wt k a) d b) ((1+2/R)*X)).div_const X).add
      ((((limited_sum (wt k a) (R*X)).div_const X).mul_left (toll k/R^2)).add
        (hu'.mul_left (1/R))))
  have hr := h.pos
  have ht := toll_pos k
  have hb := g.pos
  have hm := mean_le wt_nonneg hb.le g.linear (by positivity : 0 < (1+2/R)*X) d b
  have hf := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/R)
  have hv : (∑ n ∈ Icc 1 ⌊(1+2/R)*X⌋₊,part (wt k a) d b n)/X =
      (1+2/R)*ap (wt k a) d b ((1+2/R)*X) := by
    have : 0 < 1+2/R := by positivity
    rw [ap,normSum];field_simp
  rw [hv,add_mul,one_mul] at he
  exact he.trans ((add_le_add (add_le_add le_rfl hf) (add_le_add
    (mul_le_mul_of_nonneg_left (g.cost hx hr.le) (by positivity))
    (mul_le_mul_of_nonneg_left hu (by positivity)))).trans_eq (by field_simp;ring))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def tagged (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (d b n : ℕ) :=
  select d b n ((dataAt k a X).w n)

def mode (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (d b : ℕ) (x : ℝ) :=
  ∑' n, (tagged k a X d b n:ℂ) * tone n (x/X)

def spot (k : ℕ) (a : ℕ → ℂ) (d b : ℕ) :=
  (∑ j ∈ range d, mass k a 1 (j/d) * conj (tone b (j/d))) / (d:ℂ)

lemma class_filter (hd : 0 < d) (hu : u.Coprime d) (n b : ℕ) :
    (∑ j ∈ range d, tone n (↑(j*u:ℕ)/d) * conj (tone (b*u) (j/d))) =
    if n ≡ b [MOD d] then (d:ℂ) else 0 := by
  have he (j : ℕ) : tone n (↑(j*u:ℕ)/d) * conj (tone (b*u) (j/d)) =
      phase d (((↑(n*u:ℕ):ℤ)-↑(b*u:ℕ))*j) := by
    rw [tone_rat,tone_rat,← phase_neg,← phase_add]
    congr 1
    push_cast
    ring
  simp only [he,orthogonality hd,← Nat.modEq_iff_dvd,
    show b*u ≡ n*u [MOD d] ↔ n ≡ b [MOD d] from
      ⟨fun h => (Nat.ModEq.cancel_right_of_coprime hu.symm.gcd_eq_one h).symm,fun h => h.symm.mul_right _⟩]

def class_grid (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (d b u : ℕ) (x : ℝ) :=
  (∑ j ∈ range d, wave k a X (↑(j*u:ℕ)/d+x/X) * conj (tone (b*u) (j/d))) / (d:ℂ)

lemma Energy.class_grid (h : Energy k a J) (hx : 0 < X) (hd : 0 < d)
    (hu : u.Coprime d) (b : ℕ) (x : ℝ) :
    HasSum (fun n => (tagged k a X d b n:ℂ)*tone n (x/X))
      (class_grid k a X d b u x) := by
  refine ((hasSum_sum (s:=range d) (fun j _ =>
    (h.wave hx (↑(j*u:ℕ)/d+x/X)).mul_right (conj (tone (b*u) (j/d))))).div_const
      (d:ℂ)).congr_fun ?_
  intro n
  let w := (dataAt k a X).w n
  have he (j : ℕ) : (w:ℂ)*tone n (↑(j*u:ℕ)/d+x/X)*conj (tone (b*u) (j/d)) =
      ((w:ℂ)*tone n (x/X)) * (tone n (↑(j*u:ℕ)/d) * conj (tone (b*u) (j/d))) := by
    rw [tone_add];ring
  simp only [← show w = (dataAt k a X).w n by rfl,he]
  rw [← mul_sum,class_filter hd hu,tagged,select]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)]
  simp

lemma Energy.mode_sum (h : Energy k a J) (hx : 0 < X) (hd : 0 < d) (b : ℕ) (x : ℝ) :
    HasSum (fun n => (tagged k a X d b n:ℂ)*tone n (x/X)) (mode k a X d b x) :=
  (h.class_grid hx hd (Nat.coprime_one_left _) b x).summable.hasSum

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma avg_lip (hd : 0 < d) (f g : ℕ → ℂ) (h : ∀ j ∈ range d, ‖f j - g j‖ ≤ E) :
    ‖(∑ j ∈ range d, f j)/(d:ℂ) - (∑ j ∈ range d, g j)/(d:ℂ)‖ ≤ E := by
  have hd' : 0 < (d:ℝ) := by positivity
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hd']
  exact (norm_sum_le_of_le _ h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm])

lemma Tilted.mode_bd (h : Tilted N k a D X) (f : Form N k χ a) (hn : ¬ CM a)
    (hx : 0 < X) (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ size X)
    (hu : u.Coprime d) (b : ℕ) (ht : |x|+1 ≤ size X) :
    ‖mode k a X d b x - shape k x * spot k a d (b*u)‖ ≤ D/size X := by
  obtain ⟨J,_,hj⟩ := energy f.wave
  rw [mode,(hj.class_grid hx hd hu b x).tsum_eq,spot,class_grid,← mul_div_assoc,mul_sum]
  refine avg_lip hd _ _ ?_
  intro j _
  have hm := h d hd he (j*u) x ht
  rw [mass_mul f hn hd hu j] at hm
  rw [← mul_assoc,← sub_mul,norm_mul,Complex.norm_conj,tone_norm,mul_one]
  exact hm

lemma diff_le {z z' w : ℂ} (h : ‖z-w‖ ≤ D) (h' : ‖z'-w‖ ≤ E) : ‖z-z'‖ ≤ D+E := by
  rw [norm_sub_rev] at h'
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add h h')

lemma mode_diff (h : Tilted N k a D X) (h' : Tilted N k a D Y) (f : Form N k χ a) (hn : ¬ CM a)
    (hx : 0 < X) (hy : 0 < Y) (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ size X)
    (he' : (↑(d*(N*d):ℕ):ℝ) ≤ size Y) (hu : u.Coprime d) (b : ℕ)
    (ht : |x|+1 ≤ size X) (ht' : |x|+1 ≤ size Y) :
    ‖mode k a X d b x - mode k a Y d (b*u) x‖ ≤ D/size X + D/size Y := by
  have hw := h'.mode_bd f hn hy hd he' (Nat.coprime_one_left _) (b*u) ht'
  rw [mul_one] at hw
  exact diff_le (h.mode_bd f hn hx hd he hu b ht) hw

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def threshold (k : ℕ) := degree k + k + 2

lemma threshold_pos (k : ℕ) : 0 < threshold k := by unfold threshold;omega

lemma grade (k : ℕ) (hr : 8 ≤ R) : 2*R^(degree k) ≤ R^(threshold k) := by
  have hr' : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr'
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ R by linarith)
    (pow_nonneg hr0.le (degree k))).trans ((pow_succ' _ _).symm.le.trans
    (pow_le_pow_right₀ hr' (by unfold threshold;omega)))

structure Ready (N k : ℕ) (a : ℕ → ℂ) (D R X : ℝ) : Prop where
  pos : 0 < X
  scale : R^(threshold k) ≤ size X
  input : Tilted N k a D X

lemma Mesh.dense (h : Mesh k R M) (hi : i ∈ range M) (hj : j ∈ range M) :
    |((↑((i:ℤ)-j):ℝ)/R)|+1 ≤ R^(threshold k) := by
  have hm := h.mp
  have hp := h.pos
  rw [abs_div,abs_of_pos hp,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have h₁ : (i:ℝ)+1 ≤ M := by exact_mod_cast (show i+1 ≤ M from mem_range.mp hi)
  have h₂ : (j:ℝ)+1 ≤ M := by exact_mod_cast (show j+1 ≤ M from mem_range.mp hj)
  have hu : |(i:ℝ)-j| ≤ M-1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (show |(i:ℝ)-j|/R+1 ≤ M by linarith only [hu,div_le_self (abs_nonneg ((i:ℝ)-j)) h.one]).trans
    (h.count.trans (grade k h.big))

lemma Ready.valid (h : Ready N k a D R X) (hr : 1 ≤ R) (hs : (↑(d*(N*d):ℕ):ℝ) ≤ R) :
    (↑(d*(N*d):ℕ):ℝ) ≤ size X :=
  hs.trans ((le_self_pow₀ hr (threshold_pos k).ne').trans h.scale)

lemma Mesh.release (h : Mesh k R M) (hD : 0 < D) :
    (M:ℝ)*(cap*R^k*(D/R^(threshold k) + D/R^(threshold k))) ≤ (4*cap*D)/R := by
  have hr := h.pos
  have hc := cap_pos
  refine (mul_le_mul_of_nonneg_right h.count (by positivity)).trans ?_
  have ht : R^(degree k+k+1) ≤ R^(threshold k) :=
    pow_le_pow_right₀ h.one (by unfold threshold;omega)
  have hm := div_le_div_of_nonneg_left hD.le (by positivity) ht
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hm hm)
    (by positivity : 0 ≤ cap*R^k)) (by positivity : 0 ≤ 2*R^(degree k))).trans_eq
    (by rw [pow_succ,pow_add];field_simp;ring)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def localize (M r : ℕ) (F : ℤ → ℂ) :=
  (∑ i ∈ range M, ∑ j ∈ range M, F ((i:ℤ)-j)*phase M (((j:ℤ)-i)*r))/(M:ℂ)^2

def combine (M : ℕ) (c : ℕ → ℝ) (F : ℤ → ℂ) :=
  ∑ r ∈ range M, (c r:ℂ)*localize M r F

def Nearby (M : ℕ) (F G : ℤ → ℂ) (D : ℝ) :=
  ∀ i ∈ range M, ∀ j ∈ range M, ‖F ((i:ℤ)-j) - G ((i:ℤ)-j)‖ ≤ D

variable {F G : ℤ → ℂ} {c : ℕ → ℝ}

lemma Nearby.local (h : Nearby M F G D) (hm : 0 < M) (r : ℕ) :
    ‖localize M r F - localize M r G‖ ≤ D := by
  have aux (H : ℤ → ℂ) : localize M r H = (∑ i ∈ range M, (∑ j ∈ range M,
      H ((i:ℤ)-j)*phase M (((j:ℤ)-i)*r))/(M:ℂ))/(M:ℂ) := by
    rw [localize,sq,← div_div,sum_div]
  rw [aux,aux]
  refine avg_lip hm _ _ ?_
  intro i hi
  refine avg_lip hm _ _ ?_
  intro j hj
  rw [← sub_mul,norm_mul,phase_norm,mul_one]
  exact h i hi j hj

lemma Nearby.total (h : Nearby M F G D) (hm : 0 < M)
    (hc : ∀ r ∈ range M, |c r| ≤ C) :
    ‖combine M c F - combine M c G‖ ≤ M*(C*D) := by
  rw [combine,combine,← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => C*D) ?_).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])
  intro r hr
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hc r hr) (h.local hm r) (norm_nonneg _) ((abs_nonneg _).trans (hc r hr))

lemma local_sum {f : ℕ → ℤ → ℂ} (M r : ℕ)
    (h : ∀ l, HasSum (fun n => f n l) (F l)) :
    HasSum (fun n => localize M r (f n)) (localize M r F) :=
  (hasSum_sum (s:=range M) (fun i _ => hasSum_sum (s:=range M) (fun j _ =>
    (h ((i:ℤ)-j)).mul_right (phase M (((j:ℤ)-i)*r))))).div_const _

lemma combine_sum {f : ℕ → ℤ → ℂ} (M : ℕ) (c : ℕ → ℝ)
    (h : ∀ l, HasSum (fun n => f n l) (F l)) :
    HasSum (fun n => combine M c (f n)) (combine M c F) :=
  hasSum_sum (s:=range M) fun r _ => (local_sum M r h).mul_left (c r:ℂ)

lemma combine_char (M : ℕ) (c : ℕ → ℝ) (x z : ℝ) :
    combine M c (fun l => (z:ℂ) * character l x) = ↑(z * interp M c x) := by
  rw [combine,interp,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [localize,mul_assoc,← mul_sum,Complex.ofReal_mul,fejer_expansion]
  ring

lemma cast_mode (n : ℕ) (X R : ℝ) (l : ℤ) :
    tone n (l/R/X) = character l (n/X/R) := by
  rw [tone,character]
  push_cast
  congr 1
  ring

def samples (k : ℕ) (a : ℕ → ℂ) (X R : ℝ) (d b : ℕ) (l : ℤ) :=
  mode k a X d b (l/R)

lemma Energy.interpolate (h : Energy k a B) (hx : 0 < X) (hd : 0 < d) (b M : ℕ) (R : ℝ) :
    (smoothAP k a X R M d b:ℂ) = combine M (table k R M) (samples k a X R d b) := by
  rw [smoothAP,Complex.ofReal_tsum]
  refine (HasSum.tsum_eq ((combine_sum (f:=fun n l => (tagged k a X d b n:ℂ) *
    tone n (l/R/X)) M (table k R M) (F:=samples k a X R d b)
    (fun l => h.mode_sum hx hd b (l/R))).congr_fun ?_))
  intro n
  simp only [cast_mode,combine_char,tagged,contribution,select,test]
  split <;> simp

end OGP.Model
end
end
