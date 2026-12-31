import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.ShortIntervals
-- SPDX-License-Identifier: Apache-2.0

/-! Control the shifts above the two-thirds power of the length by
the discrete spectra. For smaller shifts the ordinary dyadic bound suffices. -/

/-! ## Middle Weights -/

section
/-! Controlling the small arguments on the intermediate shift interval. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real

structure InnerRange (M f : ℝ) : Prop where
  left : M^(2/3:ℝ) ≤ f
  right : f ≤ M^(2:ℝ)

namespace InnerRange
variable {M f : ℝ} (r : InnerRange M f)
include r

theorem lower (hm : 1 ≤ M) : 1 ≤ f :=
  (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans r.left

theorem upper (hm : 1 ≤ M) : f ≤ M^2 := shift_le_sq hm (by norm_num) r.right

theorem unit_cost (hm : 1 ≤ M) : M*f^(0:ℝ) ≤ profile M f ^2 := by
  have hf := r.lower hm
  have h : M ≤ √(size M f) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (profile_weight hm (by positivity : 0 ≤ f))
  exact mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hf (by norm_num)) (by positivity) (by positivity)

theorem height_cost (hm : 1 ≤ M) : f*f^(0:ℝ) ≤ profile M f ^2 := by
  have hf := one_pos.trans_le (r.lower hm)
  have hp := one_pos.trans_le hm
  have c : f^(1/4:ℝ) ≤ M^(1/2:ℝ) := by
    apply (Real.rpow_le_rpow hf.le r.right (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
    rw [←Real.rpow_mul hp.le];norm_num
  have e : f*f^(0:ℝ) = f^(1/2:ℝ)*f^(1/4:ℝ)*f^(1/4:ℝ) := by
    conv_lhs => lhs;rw [←Real.rpow_one f]
    rw [←Real.rpow_add hf,←Real.rpow_add hf,←Real.rpow_add hf]
    norm_num
  have h : f^(1/2:ℝ)*M^(1/2:ℝ) ≤ √(size M f) := by
    rw [←Real.mul_rpow hf.le hp.le,←Real.sqrt_eq_rpow,mul_comm f M]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [e]
  apply le_trans _ (profile_weight hm hf.le)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left c (by positivity)).trans h) (by positivity)

theorem small_cost (hm : 1 ≤ M) : M*√(M/f)*f^(0:ℝ) ≤ profile M f ^2 := by
  have hp := one_pos.trans_le hm
  have hf := one_pos.trans_le (r.lower hm)
  have a : M^(1/6:ℝ) ≤ f^(1/2:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) r.left (by norm_num : (0:ℝ) ≤ 1/2))
    rw [←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (base_le_profile hm hf.le) 2)
  rw [Real.sqrt_eq_rpow,Real.div_rpow hp.le hf.le]
  have e : M * M^(1/2:ℝ) = (M^(2/3:ℝ))^2 * M^(1/6:ℝ) := by
    conv_lhs => lhs;rw [←Real.rpow_one M]
    rw [sq,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
    norm_num
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),e]
  calc
    _ ≤ (M^(2/3:ℝ))^2*f^(1/2:ℝ)*f^(0:ℝ) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.rpow_add hf];norm_num

theorem zero_cost (hm : 1 ≤ M) : max M f ≤ profile M f ^2 := by
  have hf := r.lower hm
  have a : 1 ≤ f^(0:ℝ) := Real.one_le_rpow hf (by norm_num)
  exact max_le ((le_mul_of_one_le_right (by positivity) a).trans (r.unit_cost hm))
    ((le_mul_of_one_le_right (by positivity) a).trans (r.height_cost hm))

theorem inverse_cost (hm : 1 ≤ M) {τ : ℝ} (ht : 0 < τ) (he : f ≤ 400*max M f*τ^2) :
    M*(1/τ)*f^(0:ℝ) ≤ 20*profile M f ^2 := by
  have hf := one_pos.trans_le (r.lower hm)
  have h : 1/τ ≤ 20*√(max M f/f) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),one_pow,div_le_iff₀ (by positivity)]
    field_simp
    linarith
  calc
    _ ≤ M*(20*√(max M f/f))*f^(0:ℝ) := by gcongr
    _ = 20*(M*√(max M f/f)*f^(0:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases max_choice M f with e|e
      · rw [e];exact r.small_cost hm
      · rw [e,div_self hf.ne',Real.sqrt_one,mul_one];exact r.unit_cost hm

set_option maxHeartbeats 800000 in
theorem multiplier_cost (hm : 1 ≤ M) {τ d T : ℝ} (ht : 0 < τ) (hl : 1 ≤ T)
    (hd : 0 ≤ d) (hd' : d ≤ f)
    (he : f ≤ 400*max M f*τ^2) (hb : τ^2*M ≤ 64*f*T^2) :
    M*(shortLoss τ)^2*((max 1 τ)^2*d^(0:ℝ)) ≤ 64*profile M f ^2*T^2 := by
  have hf := r.lower hm
  have hT := one_le_pow₀ (n:=2) hl
  apply le_trans (b:=M*(shortLoss τ)^2*((max 1 τ)^2*f^(0:ℝ)))
  · gcongr
  unfold shortLoss
  rcases le_total τ 1 with h|h
  · have z : 1 ≤ 1/√τ := (le_div_iff₀ (by positivity)).mpr
      (by rw [one_mul];exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    rw [max_eq_right z,max_eq_left h,one_pow,one_mul,div_pow,one_pow,Real.sq_sqrt ht.le]
    apply (r.inverse_cost hm ht he).trans
    nlinarith only [mul_le_mul_of_nonneg_left hT (sq_nonneg (profile M f)),sq_nonneg (profile M f)]
  · have z : 1/√τ ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [max_eq_left z,max_eq_right h,one_pow,mul_one]
    calc
      _ = τ^2*M*f^(0:ℝ) := by ring
      _ ≤ 64*f*T^2*f^(0:ℝ) := by gcongr
      _ = 64*(f*f^(0:ℝ))*T^2 := by ring
      _ ≤ _ := by have := r.height_cost hm;gcongr

end InnerRange
end UniformDivisor.Spectral
end
end

/-! ## Middle Band -/

section
/-! Physical scales for the nonzero low modes in the intermediate range. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem inner_axis {h g i : ℕ} {M : ℝ} (hm : 1 ≤ M) (hg : 0 < g)
    (hn : 1 ≤ weilDivisorLimit M h g) (hi : i ∈ radialScales (weilDivisorLimit M h g)) :
    ((g:ℝ)*(2:ℝ)^i)^2 ≤ 400*max M (h:ℝ) := by
  let N := weilDivisorLimit M h g
  have hm0 := one_pos.trans_le hm
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ 4*M+h := by positivity
  have a : (N:ℝ)*g ≤ 2*√(4*M+h) := (le_div_iff₀ hg0).mp
    (Nat.floor_le (show 0 ≤ 2*√(4*M+h)/(g:ℝ) by positivity))
  have b : (2:ℝ)^i ≤ 4*N := by
    have e := (box_scale_size hi).2
    push_cast at e
    change (2:ℝ)^i ≤ 2*((N:ℝ)+1) at e
    linarith
  have c : (g:ℝ)*(2:ℝ)^i ≤ 8*√(4*M+h) := by
    nlinarith only [a,mul_le_mul_of_nonneg_left b hg0.le]
  refine (pow_le_pow_left₀ (by positivity) c 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hp]
  linarith [le_max_left M (h:ℝ),le_max_right M (h:ℝ)]

structure InnerBand (M f g d A R T H K : ℝ) : Prop where
  base : 1 ≤ M
  shift : InnerRange M f
  divisor : 1 ≤ g
  other : 1 ≤ d
  product : g*d = f
  scale : 1 ≤ A
  radial : 1 ≤ R
  axis : (g*A)^2 ≤ 400*max M f
  lower : 1 ≤ T
  upper : T ≤ M
  row : 1 ≤ H
  col : 1 ≤ K
  u : H*M ≤ g*A*R*T
  v : K*R ≤ A*T

namespace InnerBand
variable {M f g d A R T H K τ : ℝ} (b : InnerBand M f g d A R T H K)
include b

theorem area : H*K*M ≤ g*A^2*T^2 := by
  apply le_of_mul_le_mul_right _ (one_pos.trans_le b.radial)
  have hr := b.radial
  have hk := b.col
  have hm := b.base
  have hu := b.u
  have hp := b.row
  nlinarith only [mul_le_mul hu b.v (show 0 ≤ K*R by positivity)
    ((show 0 ≤ H*M by positivity).trans hu)]


theorem square_limit : g*A^2 ≤ 400*max M f := by
  apply le_trans _ b.axis
  have hg := b.divisor
  nlinarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ g*A^2 by positivity)]

theorem length : H*K ≤ 400*M^3 := by
  have hm := b.base
  have ht := b.lower
  have he : g*A^2 ≤ 400*M^2 := b.square_limit.trans
    (mul_le_mul_of_nonneg_left (max_le (le_self_pow₀ hm (by decide)) (b.shift.upper hm)) (by norm_num))
  apply le_of_mul_le_mul_right _ (one_pos.trans_le hm)
  exact b.area.trans ((mul_le_mul he (pow_le_pow_left₀ (by positivity) b.upper 2)
    (sq_nonneg T) (by positivity)).trans_eq (by ring))

theorem pair_bound (ht : 0 < τ) (eq : τ^2*A^2 = (2*Real.pi)^2*d*H*K) :
    f ≤ 400*max M f*τ^2 ∧ τ^2*M ≤ 64*f*T^2 ∧ H*K ≤ 400*(max 1 τ)^2*T^2 := by
  have hm := b.base
  have hf := b.shift.lower hm
  have hg := b.divisor
  have hd := b.other
  have ha := b.scale
  have ht0 := b.lower
  have hH := b.row
  have hK := b.col
  have hk := one_le_mul_of_one_le_of_one_le hH hK
  have hmin : 1 ≤ (2*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (2*Real.pi-1)]
  have hmax : (2*Real.pi)^2 ≤ 64 := by nlinarith only [Real.pi_lt_four,Real.pi_pos]
  have lim : f*(H*K) ≤ 400*max M f*τ^2 := by
    calc
      _ ≤ (2*Real.pi)^2*(f*(H*K)) := le_mul_of_one_le_left (by positivity) hmin
      _ = g*(τ^2*A^2) := by rw [eq,←b.product];ring
      _ = g*A^2*τ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b.square_limit (sq_nonneg _)
  refine ⟨(le_mul_of_one_le_right (by positivity) hk).trans lim,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < A^2 by positivity)
    calc
      _ = (2*Real.pi)^2*d*(H*K*M) := by rw [mul_right_comm,eq];ring
      _ ≤ 64*d*(g*A^2*T^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmax (by positivity)) b.area (by positivity) (by positivity)
      _ = _ := by rw [←b.product];ring
  · have y1 : 1 ≤ (max 1 τ)^2 := one_le_pow₀ (le_max_left ..)
    rcases le_total M f with a|a
    · rw [max_eq_right a] at lim
      have e : H*K ≤ 400*τ^2 := by
        apply le_of_mul_le_mul_left _ (one_pos.trans_le hf)
        linarith only [lim]
      apply e.trans
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht0))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (le_max_right ..) _) (by norm_num)
    · have h := b.square_limit
      rw [max_eq_left a] at h
      have e : H*K ≤ 400*T^2 := by
        apply le_of_mul_le_mul_right _ (one_pos.trans_le hm)
        linarith only [b.area,mul_le_mul_of_nonneg_right h (sq_nonneg T)]
      exact e.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) y1) (sq_nonneg T))

theorem interval (ht : 0 < τ) (eq : τ^2*A^2 = (2*Real.pi)^2*d*H*K) :
    M*(shortLoss τ)^2*((max 1 τ)^2*d^(0:ℝ)) ≤ 64*profile M f ^2*T^2 ∧
    (max 1 τ)^2+4*K*H ≤ 1601*(max 1 τ)^2*T^2 ∧ max 1 τ ≤ 8*M^2 := by
  have hm := b.base
  have hf := b.shift.upper hm
  have hg := b.divisor
  have hd := b.other
  have ht' := b.lower
  obtain ⟨a,c,e⟩ := b.pair_bound ht eq
  have hd' : d ≤ f := (le_mul_of_one_le_left (by positivity) hg).trans b.product.le
  refine ⟨b.shift.multiplier_cost hm ht ht' (by positivity) hd' a c,?_,?_⟩
  · nlinarith only [e,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) ht') (sq_nonneg (max 1 τ))]
  · apply max_le (by nlinarith [one_le_pow₀ (n:=2) hm])
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ τ^2*M := le_mul_of_one_le_right (sq_nonneg _) hm
      _ ≤ _ := c
      _ ≤ 64*M^2*M^2 := mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num))
        (pow_le_pow_left₀ (by positivity) b.upper _) (sq_nonneg _) (by positivity)
      _ = _ := by ring

theorem losses {ν : ℝ} (hn : 0 ≤ ν) (hn' : ν ≤ 1) (ht : τ ≤ 8*M^2) (ht' : 0 ≤ τ) :
    ((d*H+1)*τ)^ν ≤ 4000*(M^ν)^7 ∧ ((K+1)*τ)^ν ≤ 4000*(M^ν)^7 := by
  have hm := b.base
  have hg := b.divisor
  have hd := b.other
  have hp := b.row
  have hk := b.col
  have hd' : d ≤ M^2 := (le_mul_of_one_le_left (by positivity) hg).trans (b.product.le.trans (b.shift.upper hm))
  have hr : d*H ≤ 400*M^5 := by
    have hh := (le_mul_of_one_le_right (show 0 ≤ H by positivity) hk).trans b.length
    exact (mul_le_mul hd' hh (by positivity) (by positivity)).trans_eq (by ring)
  have hq : K ≤ 400*M^5 := ((le_mul_of_one_le_left (by positivity) hp).trans b.length).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 3 ≤ 5)) (by norm_num))
  have step (X : ℝ) (h : X ≤ 400*M^5) (h0 : 0 ≤ X) : ((X+1)*τ)^ν ≤ 4000*(M^ν)^7 := by
    have hX : X+1 ≤ 500*M^5 := by linarith [one_le_pow₀ (n:=5) hm]
    have hc : (4000:ℝ)^ν ≤ 4000 := by simpa using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4000 by norm_num) hn'
    have e : (M^7:ℝ)^ν = (M^ν)^7 := by
      rw [← Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),mul_comm]
    calc
      _ ≤ (4000*M^7:ℝ)^ν := Real.rpow_le_rpow (by positivity)
        ((mul_le_mul hX ht ht' (by positivity)).trans_eq (by ring)) hn
      _ = 4000^ν*(M^ν)^7 := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4000) (by positivity),e]
      _ ≤ _ := by gcongr
  exact ⟨step _ hr (by positivity),step _ hq (by positivity)⟩

end InnerBand

end UniformDivisor.Spectral
end
end

/-! ## Middle Cost -/

section
/-! The cost of the two-sign formula restricted to the weak modes. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

set_option maxHeartbeats 850000 in
theorem inner_cost {M f g d A R T H K C D L P Q E F y w : ℝ}
    (b : InnerBand M f g d A R T H K)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L) (hy : 0 < y)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (h₁ : M*w^2*(y^2*d^(0:ℝ)) ≤ 64*profile M f ^2*T^2) (h₂ : y^2+4*K*H ≤ 1601*y^2*T^2)
    (hp : P ≤ L*T^7) (hq : Q ≤ L*T^7) (he : E ≤ 2*H) (hf : F ≤ 2*K) :
    (2/(g*R*A)) * (4*(D*T^8)*w/y * √(C*(y^2*d^(0:ℝ))*P*E) * √(C*(y^2+4*K*H)*Q*F))
    ≤ (8*D*C*L*√(64*1601*4)*profile M f*T^18)/(R*M) := by
  have hM := one_pos.trans_le b.base
  have hg := one_pos.trans_le b.divisor
  have hd0 := one_pos.trans_le b.other
  have hR := one_pos.trans_le b.radial
  have hA := one_pos.trans_le b.scale
  have ht := one_pos.trans_le b.lower
  have hh := one_pos.trans_le b.row
  have hk := one_pos.trans_le b.col
  have h₀ := b.shift.lower b.base
  have hb := (Real.rpow_pos_of_pos hM _).trans_le (base_le_profile b.base (by positivity : 0 ≤ f))
  have ha : H*K*M ≤ (g*A)^2*T^2 := by
    apply b.area.trans
    nlinarith only [mul_le_mul_of_nonneg_right b.divisor (by positivity : 0 ≤ g*A^2*T^2)]
  have hT : 0 ≤ C*(y^2+4*K*H)*Q*F := by positivity
  have sf : √(C*(y^2*d^(0:ℝ))*P*E) * √(C*(y^2+4*K*H)*Q*F)*(M*w) ≤
      C*L*√(64*1601*4)*g*A*profile M f*T^10*y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hT]
    calc
      _ ≤ (C*(y^2*d^(0:ℝ))*(L*T^7)*(2*H)) *
          (C*(1601*y^2*T^2)*(L*T^7)*(2*K))*(M*w)^2 := by gcongr
      _ = (C*L*T^8*y)^2*(1601*4)*((H*K*M)*(M*w^2*(y^2*d^(0:ℝ)))) := by ring
      _ ≤ (C*L*T^8*y)^2*(1601*4)*(((g*A)^2*T^2)*(64*profile M f ^2*T^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha h₁ (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 64*1601*4 by norm_num)];ring
  apply (le_div_iff₀ (by positivity : 0 < R*M)).mpr
  calc
    _ = (8*D*T^8/(g*A*y)) *
        (√(C*(y^2*d^(0:ℝ))*P*E)*√(C*(y^2+4*K*H)*Q*F)*(M*w)) := by field_simp;ring
    _ ≤ (8*D*T^8/(g*A*y)) * (C*L*√(64*1601*4)*g*A*profile M f*T^10*y) :=
      mul_le_mul_of_nonneg_left sf (by positivity)
    _ = _ := by field_simp

lemma InnerBand.oscillation {M f d A R T H K : ℝ} {g : ℕ}
    (b : InnerBand M f g d A R T H K)
    {s t : ℤ} (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    {p : ℝ × ℝ} (hr : p.1 ∈ Icc (R/2) (4*R)) (hx : p.2 ∈ Icc (M/2) (4*M)) :
    |lowU s t g A H p| ≤ 16*T ∧ |lowV t A K p| ≤ 16*T := by
  have hm := one_pos.trans_le b.base
  have hg := one_pos.trans_le b.divisor
  have hA := one_pos.trans_le b.scale
  have hR := one_pos.trans_le b.radial
  have hT := one_pos.trans_le b.lower
  have hH := one_pos.trans_le b.row
  have hK := one_pos.trans_le b.col
  have hp : 0 < p.1 := by linarith [hr.1]
  have hp' : 0 < p.2 := by linarith [hx.1]
  simp only [lowU,lowV,abs_div,abs_mul,abs_neg,real_sign hs,real_sign ht,abs_of_pos hg,
    abs_of_pos hA,abs_of_pos hH,abs_of_pos hK,abs_of_pos hp,abs_of_pos hp',one_mul]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [b.u,mul_le_mul_of_nonneg_left hx.2 hH.le,
      mul_le_mul_of_nonneg_right hr.1 (show 0 ≤ g*A*T by positivity),
      show 0 ≤ g*A*R*T by positivity]
  · rw [div_le_iff₀ hA]
    nlinarith only [b.v,mul_le_mul_of_nonneg_left hr.2 hK.le,show 0 ≤ A*T by positivity]

end UniformDivisor.Spectral
end
end

/-! ## Middle Cell -/

section
/-! Integration over one dyadic rectangle of low frequencies. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped ContDiff

set_option maxHeartbeats 1000000 in
theorem inner_cell (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {M R H K : ℝ} {W : ℝ → ℂ} {U V : Finset ℕ},
      BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ h g i : ℕ,
      InnerBand M h g ((h/g:ℕ):ℝ) (2^i) R (M^ν) H K →
      InBand U H → InBand V K →
      ‖∑ m ∈ U, ∑ n ∈ V, lowBlock W h g i M R (t*s*m) (t*n)‖ ≤ E*profile M h*(M^ν)^18 := by
  obtain ⟨C,hC,hess⟩ := power_hessian hmass hhol hn hn'
  obtain ⟨D,hD,mix⟩ := uniform_low_mixed
  let E := 8*D*C*4000*√(64*1601*4)
  have hE : 0 ≤ E := by unfold E;positivity
  refine ⟨16*E,by positivity,?_⟩
  intro M R H K W U V hW hw s t hs ht h g i b hu hv
  have hm := one_pos.trans_le b.base
  have hg : 0 < g := Nat.cast_pos.mp (one_pos.trans_le b.divisor)
  have hd : 0 < h/g := Nat.cast_pos.mp (one_pos.trans_le b.other)
  have ha := one_pos.trans_le b.scale
  have hr := one_pos.trans_le b.radial
  have hH := one_pos.trans_le b.row
  have hK := one_pos.trans_le b.col
  let τ := lowTau (h/g) H K (2^i)
  let y := max 1 τ
  have hp : 0 < τ := lowTau_pos hd hH hK ha
  have hyp : 0 < y := one_pos.trans_le (le_max_left ..)
  obtain ⟨hh,hk,hy⟩ := b.interval hp (lowTau_square ha hH hK)
  obtain ⟨loss₁,loss₂⟩ := b.losses hn.le (by linarith) hy hyp.le
  have hb : 0 ≤ profile M h := zero_le_one.trans (profile_ge b.base)
  rw [wholeGrid_integral hW s t hs ht h g i hg hm hr hu V]
  refine (box_integral hm hr (show 0 ≤ E*profile M h*(M^ν)^18 by positivity) _ ?_).trans_eq (by ring)
  intro p hpr hpx
  rw [grid_reduction hW s t ht h g i hg hd hm R p hpx hu hv,norm_mul]
  have hw' := outerWeight_bound (p:=p) (hw p.2) hg ha hr hpr.1
  obtain ⟨u,v⟩ := b.oscillation hs ht hpr hpx
  let L := modulusShift g (2^i) h p.2
  let F := lowWindowTest (clipShift L) (lowU s t g (2^i) H p) (lowV t (2^i) K p)
  have hgrid := hess hp s hs F H K (D*(M^ν)^8) (h/g) U V (fun _ => 1) (fun _ => 1) hd
    (by linarith [hu.lower]) hK (by positivity)
    (fun m h => ⟨hu.pos _ h,hu.upper _ h⟩) (fun n h => ⟨hv.pos _ h,hv.upper _ h⟩)
    (lowWindow_smooth (clipShift L) _ _) (lowWindow_support (clipShift L) _ _)
    (fun x z => (lowWindow_axes _ _ _ x z).1) (fun x z => (lowWindow_axes _ _ _ x z).2)
    (mix (L:=L) b.lower u v)
  exact (mul_le_mul hw' hgrid (norm_nonneg _) (by positivity)).trans
    (inner_cost b hC.le hD (by norm_num : (0:ℝ) ≤ 4000) hyp (by positivity) (by positivity)
      (energy_nonneg ..) (energy_nonneg ..) hh hk loss₁ loss₂ hu.energy hv.energy)

end UniformDivisor.Spectral
end
end

/-! ## Middle Grid -/

section
/-!
Signed frequency rectangles and the automatic transverse cutoff.
The dyadic partition uses part 063 of DeshouillersIwaniec1982AdditiveDivisor2over3
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

structure InnerGrid (M : ℝ) (h g i j : ℕ) (ν : ℝ) : Prop where
  base : 400 ≤ M
  large : InnerRange M h
  range : (h:ℝ) ≤ M^2
  div : g ∈ h.divisors
  count : 1 ≤ weilDivisorLimit M h g
  scale : (i,j) ∈ radialGrid (weilDivisorLimit M h g)
  pos : 0 < ν
  small : ν ≤ 1/2

namespace InnerGrid
variable {M ν : ℝ} {h g i j : ℕ} (r : InnerGrid M h g i j ν)
include r

theorem band {H K : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (u : H*M ≤ g*2^i*(2:ℝ)^j*M^ν) (v : K*2^j ≤ (2:ℝ)^i*M^ν) :
    InnerBand M h g ((h/g:ℕ):ℝ) (2^i) (2^j) (M^ν) H K := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hg := Nat.pos_of_mem_divisors r.div
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp r.div).2
  have dvd := Nat.dvd_of_mem_divisors r.div
  have hd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh dvd) hg
  exact ⟨hm,r.large,by exact_mod_cast hg,by exact_mod_cast hd,
    by exact_mod_cast Nat.mul_div_cancel' dvd,one_le_pow₀ (by norm_num),one_le_pow₀ (by norm_num),
    inner_axis hm hg r.count (Finset.mem_product.mp r.scale).1,
    Real.one_le_rpow hm r.pos.le,(by simpa using Real.rpow_le_rpow_of_exponent_le hm (show ν ≤ 1 by linarith [r.small])),hH,hK,u,v⟩

theorem cap {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (u : |(k:ℝ)| *M ≤ g*2^i*(2:ℝ)^j*M^ν) (v : |(l:ℝ)| *2^j ≤ (2:ℝ)^i*M^ν) :
    k.natAbs ≤ ⌊M^6⌋₊ ∧ l.natAbs ≤ ⌊M^6⌋₊ := by
  have hK : 1 ≤ |(k:ℝ)| := by rw [← abs_nat_cast];exact_mod_cast Int.natAbs_pos.mpr hk
  have hL : 1 ≤ |(l:ℝ)| := by rw [← abs_nat_cast];exact_mod_cast Int.natAbs_pos.mpr hl
  have hm : 1 ≤ M := by linarith [r.base]
  have a := (r.band hK hL u v).length
  have e : 400*M^3 ≤ M^6 := by
    have he : 400 ≤ M^3 := r.base.trans (le_self_pow₀ hm (by decide))
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M^3)).trans_eq (by ring)
  constructor
  · apply Nat.le_floor;rw [abs_nat_cast]
    exact (le_mul_of_one_le_right (abs_nonneg _) hL).trans (a.trans e)
  · apply Nat.le_floor;rw [abs_nat_cast]
    exact (le_mul_of_one_le_left (abs_nonneg _) hK).trans (a.trans e)

theorem transverse {k l : ℤ} (v : |(l:ℝ)| *2^j ≤ (2:ℝ)^i*M^ν) :
    l ∈ Finset.Icc (-⌊transverseCutoff M 1 (2^j) g i k⌋) ⌊transverseCutoff M 1 (2^j) g i k⌋ := by
  have hm : 1 ≤ M := by linarith [r.base]
  have ht : Real.pi*M^ν ≤ M := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hm r.small
    rw [←Real.sqrt_eq_rpow] at h1
    have h2 : 4 ≤ √M := Real.le_sqrt_of_sq_le (by linarith [r.base])
    have h3 := Real.mul_self_sqrt (show 0 ≤ M by positivity)
    exact (mul_le_mul Real.pi_lt_four.le h1 (by positivity) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq h3)
  have b : |(l:ℝ)| ≤ transverseCutoff M 1 (2^j) g i k := by
    apply le_max_of_le_right
    apply le_max_of_le_right
    rw [Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left v Real.pi_pos.le,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^i by positivity)]
  rw [Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg]
  exact ⟨(neg_le_abs _).trans b,(le_abs_self _).trans b⟩

end InnerGrid

set_option maxHeartbeats 700000 in
theorem inner_band (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : ℝ} {h g i j : ℕ} {W : ℝ → ℂ},
      InnerGrid M h g i j ν → BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ U V : Finset ℕ, U ⊆ Finset.Icc 1 ⌊M^6⌋₊ → V ⊆ Finset.Icc 1 ⌊M^6⌋₊ →
      (∀ m ∈ U, (m:ℝ)*M ≤ g*2^i*(2:ℝ)^j*M^ν) →
      (∀ n ∈ V, (n:ℝ)*2^j ≤ (2:ℝ)^i*M^ν) →
      ‖∑ m ∈ U, ∑ n ∈ V, lowBlock W h g i M (2^j) (t*s*m) (t*n)‖ ≤
        D*profile M h*(M^ν)^20 := by
  obtain ⟨E,hE,he⟩ := inner_cell hmass hhol hn hn'
  obtain ⟨L,hL,hl⟩ := band_labels_bound hn
  refine ⟨L^2*E,by positivity,?_⟩
  intro M h g i j W r hW hw s t hs ht U V hu hv u v
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 0 ≤ profile M h := zero_le_one.trans (profile_ge hm)
  let N := ⌊M^6⌋₊
  let T := M^ν
  have ht' : 0 < T := by dsimp [T];positivity
  let B := E*profile M h*T^18
  have hB : 0 ≤ B := by dsimp only [B];positivity
  let F (m n : ℕ) := lowBlock W h g i M (2^j) (t*s*m) (t*n)
  have cell (a c : ℕ × Bool) :
      ‖∑ m ∈ bandFiber U a, ∑ n ∈ bandFiber V c, F m n‖ ≤ B := by
    rcases (bandFiber U a).eq_empty_or_nonempty with hx|⟨m,hx⟩
    · simpa [hx] using hB
    rcases (bandFiber V c).eq_empty_or_nonempty with hy|⟨n,hy⟩
    · simpa [hy] using hB
    have x := band_interval a U (fun _ h => (Finset.mem_Icc.mp (hu h)).1)
    have y := band_interval c V (fun _ h => (Finset.mem_Icc.mp (hv h)).1)
    have lm := (one_le_div (one_pos.trans_le x.lower)).mp (x.bound m hx).1
    have ln := (one_le_div (one_pos.trans_le y.lower)).mp (y.bound n hy).1
    have b := r.band x.lower y.lower ((mul_le_mul_of_nonneg_right lm (by positivity)).trans
      (u _ (Finset.mem_filter.mp hx).1)) ((mul_le_mul_of_nonneg_right ln (by positivity)).trans
      (v _ (Finset.mem_filter.mp hy).1))
    exact he hW hw s t hs ht h g i b x y
  have hcard := hl M (by linarith [r.base])
  change ‖∑ m ∈ U,∑ n ∈ V,F m n‖ ≤ _
  rw [pair_partition F U V N (fun _ h => (Finset.mem_Icc.mp (hu h)).2)
    (fun _ h => (Finset.mem_Icc.mp (hv h)).2)]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le ..).trans
    (Finset.sum_le_sum (fun c _ => cell a c)))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hB) (by positivity)
    (by positivity)).trans_eq
  dsimp only [B,T];ring

set_option maxHeartbeats 750000 in
theorem inner_signed (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : ℝ} {h g i j : ℕ} {W : ℝ → ℂ},
      InnerGrid M h g i j ν → BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ S P : Finset ℤ, (∀ k ∈ S,k ≠ 0 ∧ |(k:ℝ)| * M ≤ g*2^i*(2:ℝ)^j*M^ν) →
      (∀ l ∈ P,l ≠ 0 ∧ |(l:ℝ)| * 2^j ≤ (2:ℝ)^i*M^ν) →
      ‖∑ k ∈ S, ∑ l ∈ P, lowBlock W h g i M (2^j) k l‖ ≤
        D*profile M h*(M^ν)^20 := by
  obtain ⟨D,hD,H⟩ := inner_band hmass hhol hn hn'
  refine ⟨4*D,by positivity,?_⟩
  intro M h g i j W r hW hw S P hu hv
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 0 ≤ profile M h := zero_le_one.trans (profile_ge hm)
  have h0 : 0 ≤ 4*D*profile M h*(M^ν)^20 := by positivity
  rcases S.eq_empty_or_nonempty with hx|⟨k,hk⟩
  · simpa [hx] using h0
  rcases P.eq_empty_or_nonempty with hy|⟨l,hl⟩
  · simpa [hy] using h0
  let N := ⌊M^6⌋₊
  have hu' (x : ℤ) (hx : x ∈ S) : x ≠ 0 ∧ x.natAbs ≤ N :=
    ⟨(hu _ hx).1,(r.cap (hu _ hx).1 (hv _ hl).1 (hu _ hx).2 (hv _ hl).2).1⟩
  have hv' (x : ℤ) (hx : x ∈ P) : x ≠ 0 ∧ x.natAbs ≤ N :=
    ⟨(hv _ hx).1,(r.cap (hu _ hk).1 (hv _ hx).1 (hu _ hk).2 (hv _ hx).2).2⟩
  rw [show 4*D*profile M h*(M^ν)^20=2*(2*(D*profile M h*(M^ν)^20)) by ring]
  apply signs_bound _ hu'
  intro a ha U hU u
  rw [Finset.sum_comm]
  apply signs_bound _ hv'
  intro t ht V hV v
  rw [Finset.sum_comm]
  have hs : t*a=1 ∨ t*a= -1 := by rcases ha with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num
  have e : t*(t*a)=a := by rw [←mul_assoc];rcases ht with rfl|rfl <;>simp
  have hu'' (m : ℕ) (hm : m ∈ U) : (m:ℝ)*M ≤ g*2^i*(2:ℝ)^j*M^ν := by
    simpa only [Int.cast_mul,Int.cast_natCast,abs_mul,real_sign ha,one_mul,Nat.abs_cast] using (hu _ (u m hm)).2
  have hv'' (n : ℕ) (hn : n ∈ V) : (n:ℝ)*2^j ≤ (2:ℝ)^i*M^ν := by
    simpa only [Int.cast_mul,Int.cast_natCast,abs_mul,real_sign ht,one_mul,Nat.abs_cast] using (hv _ (v n hn)).2
  simpa only [e] using H r hW hw (t*a) t hs ht U V hU hV hu'' hv''

end UniformDivisor.Spectral
end
end

/-! ## Middle Portion -/

section
/-! Sum over all low-frequency boxes with nonzero transverse index. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic
open Classical

theorem inner_combine {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {h : ℕ} {B : ℝ}, 400 ≤ M → InnerRange M h → (h:ℝ) ≤ M^2 →
    0 ≤ B → ∀ (F : ℕ → ℕ × ℕ → ℂ),
      (∀ g ∈ h.divisors, weilDivisorLimit M h g = 0 → ∀ s, F g s = 0) →
      (∀ g i j, InnerGrid M h g i j ν → ‖F g (i,j)‖ ≤ B) →
      ‖4*∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), F g s‖ ≤
        C*h.divisors.card*(M^ν)^2*B := by
  obtain ⟨G,hG,H⟩ := radial_grid_log_budget hn
  refine ⟨4*G,by positivity,?_⟩
  intro M h B hm hh hf hb F hz he
  have hm1 : 1 ≤ M := by linarith
  have total (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), F g s‖ ≤ G*(M^ν)^2*B := by
    have hc := H (weilDivisorLimit M h g) M hm1
      ((wide_limit hm1 hf (Nat.pos_of_mem_divisors hg)).trans (by linarith))
    by_cases hN : 1 ≤ weilDivisorLimit M h g
    · refine (norm_sum_le ..).trans ((Finset.sum_le_sum
        (fun s hs => he g s.1 s.2 ⟨hm,hh,hf,hg,hN,hs,hn,hn'⟩)).trans ?_)
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hb
    · simp only [hz g hg (by omega),Finset.sum_const_zero,norm_zero]
      positivity
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum total))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul];ring

theorem exact_inner_box {M ν : ℝ} {h g i j : ℕ} (r : InnerGrid M h g i j ν) (H : ℝ)
    (F : ℤ → ℤ → ℂ) :
    (∑ k ∈ boxFrequencies H, ∑ l ∈ weakCols M ν g i j k,F k l) =
      ∑ k ∈ lowRows M ν H g i j, ∑ l ∈ lowCols M ν i j,F k l := by
  have hg := Nat.pos_of_mem_divisors r.div
  have eq (k l : ℤ) : weakMode M (M^ν) g (i,j) k l ↔
      l ≠ 0 ∧ |(k:ℝ)| * M ≤ g*2^i*(2:ℝ)^j*M^ν ∧ |(l:ℝ)| * 2^j ≤ (2:ℝ)^i*M^ν := by
    simp only [weakMode,boxOscillation,max_le_iff,div_le_iff₀ (by positivity : 0 < (g:ℝ)*2^i*2^j),
      div_le_iff₀ (by positivity : 0 < (2:ℝ)^i),mul_comm (M^ν)]
  unfold lowRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split
  next hu =>
    have he : weakCols M ν g i j k = lowCols M ν i j := by
      ext l;rw [weakCols,Finset.mem_filter,eq,lowCols_mem]
      exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun h => ⟨r.transverse h.2,h.1,hu,h.2⟩⟩
    rw [he]
  next hu =>
    have he : weakCols M ν g i j k = ∅ := by
      exact Finset.eq_empty_of_forall_notMem (fun l hl => hu ((eq _ _).mp (Finset.mem_filter.mp hl).2).2.1)
    rw [he,Finset.sum_empty]

set_option maxHeartbeats 900000 in
theorem inner_weak (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ} {h : ℕ} {W : ℝ → ℂ}, 400 ≤ M → InnerRange M h → (h:ℝ) ≤ M^2 →
    BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) → ∀ Δ : ℝ,
    ‖modePortion W h M Δ 1 (weakMode M (M^ν))‖ ≤ C*h.divisors.card*profile M h*(M^ν)^22 := by
  obtain ⟨D,hD,H⟩ := inner_signed hmass hhol hn hn'
  obtain ⟨G,hG,sum⟩ := inner_combine hn hn'
  refine ⟨G*D,by positivity,?_⟩
  intro M h W hm hh hf hW hw Δ
  have hm1 : 1 ≤ M := by linarith
  have hb := zero_le_one.trans (profile_ge (f:=h) hm1)
  let F (g : ℕ) (s : ℕ × ℕ) := ∑ k ∈ boxFrequencies (gridCutoff M Δ 1 g s),
    (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ weakCols M ν g s.1 s.2 k,
      frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have hz (g : ℕ) (_ : g ∈ h.divisors) (h0 : weilDivisorLimit M h g = 0) (s : ℕ × ℕ) :
      F g s = 0 := by simp [F,frequencyBlock,h0]
  have b (g i j : ℕ) (r : InnerGrid M h g i j ν) : ‖F g (i,j)‖ ≤ D*profile M h*(M^ν)^20 := by
    let X := gridCutoff M Δ 1 g (i,j)
    have e := exact_inner_box r X (lowBlock W h g i M (2^j))
    dsimp only [F]
    simp only [Finset.mul_sum]
    change ‖∑ k ∈ boxFrequencies X, ∑ l ∈ weakCols M ν g i j k, lowBlock W h g i M (2^j) k l‖ ≤ _
    rw [e]
    exact H r hW hw (lowRows M ν X g i j) (lowCols M ν i j) (fun _ hk => ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1,
      (Finset.mem_filter.mp hk).2⟩) (fun _ hl => lowCols_mem.mp hl)
  exact (sum hm hh hf (show 0 ≤ D*profile M h*(M^ν)^20 by positivity) F hz b).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Low Zero Range -/

section
/-! A harmonic cost for the longitudinal modes with zero transverse frequency. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem harmonic_modes {M ν E : ℝ} (hm : 1 ≤ M) (hn : 0 < ν) (he : 0 ≤ E)
    (S : Finset ℤ) (F : ℤ → ℂ)
    (hs : ∀ k ∈ S, k ≠ 0 ∧ |(k:ℝ)| ≤ M^3) (hf : ∀ k ∈ S, ‖F k‖ ≤ E) :
    ‖∑ k ∈ S, (2*(Real.pi:ℂ)*I*k)⁻¹ * F k‖ ≤ 2*((3/ν+1)*M^ν*E) := by
  let N := ⌊M^3⌋₊
  have hm0 := one_pos.trans_le hm
  have hp (k : ℤ) (hk : k ∈ S) : k ≠ 0 ∧ k.natAbs ≤ N :=
    ⟨(hs _ hk).1,Nat.le_floor (by rw [abs_nat_cast]; exact (hs _ hk).2)⟩
  have hN : 1 ≤ N := Nat.le_floor (by simpa using one_le_pow₀ (n:=3) hm)
  have ho := InverseCompletion.sum_inv_Icc_le_log_add_one N hN
  have HN : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hx := Real.log_le_log HN (Nat.floor_le (show 0 ≤ M^3 by positivity))
  rw [Real.log_pow] at hx
  have hq : Real.log (N:ℝ)+1 ≤ (3/ν+1)*M^ν := by
    push_cast at hx
    rw [add_mul,one_mul,show 3/ν*M^ν=3*(M^ν/ν) by ring]
    linarith only [hx,Real.log_le_rpow_div hm0.le hn,Real.one_le_rpow hm hn.le]
  apply signs_bound _ hp
  intro t ht U hu hmem
  have ht' : ‖(t:ℂ)‖ = 1 := by rcases ht with rfl|rfl <;> norm_num
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ m ∈ U, (1/(m:ℝ))*E)
  · refine Finset.sum_le_sum fun m hm => ?_
    have hm' := (Finset.mem_Icc.mp (hu hm)).1
    rw [norm_mul,norm_inv,Int.cast_mul,Int.cast_natCast,norm_mul,norm_mul,norm_mul,norm_mul,
      Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      ht',Complex.norm_natCast,one_mul,mul_one,one_div]
    exact mul_le_mul (inv_anti₀ (by positivity) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by linarith [Real.pi_gt_three]))) (hf _ (hmem m hm)) (norm_nonneg _) (by positivity)
  · rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans (ho.trans hq)) he

namespace LowRange
variable {M ν : ℝ} {h g i j : ℕ} (r : LowRange M h g i j ν)
include r

theorem radius : (2:ℝ)^j ≤ 20*budget M h := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 1 ≤ budget M h := budget_ge hm
  have hg : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors r.div
  have hf : (h:ℝ) ≤ (budget M h)^2 := by
    have ht : √(h:ℝ) ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity,r.range⟩
    apply le_trans _ (budget_square (one_pos.trans_le hm) (Nat.cast_nonneg h)).2
    nlinarith only [ht,Real.mul_self_sqrt (Nat.cast_nonneg h),mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (h:ℝ))]
  have hj := grid_axis_large hm r.large (Nat.pos_of_mem_divisors r.div) r.count (Finset.mem_product.mp r.scale).2
  apply le_of_sq_le_sq _ (by positivity)
  exact ((pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hg) 2).trans hj).trans
    (by nlinarith only [hf])

theorem zero_cap (H : ℝ) (k : ℤ) (hk : k ∈ smallZeroFrequencies H M (M^ν) g (i,j)) :
    k ≠ 0 ∧ |(k:ℝ)| ≤ M^3 := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hM := one_pos.trans_le hm
  have hg := Nat.pos_of_mem_divisors r.div
  obtain ⟨hm0,hu⟩ := Finset.mem_filter.mp hk
  refine ⟨(Finset.mem_erase.mp hm0).1,?_⟩
  have u : |(k:ℝ)| * M/((g:ℝ)*2^i*2^j) ≤ M^ν := (le_max_left ..).trans hu
  have a := grid_axis_large hm r.large hg r.count (Finset.mem_product.mp r.scale).1
  have b := grid_axis_large hm r.large hg r.count (Finset.mem_product.mp r.scale).2
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have c : (g:ℝ)*2^i*2^j ≤ 400*h := by
    nlinarith only [a,b,sq_nonneg ((g:ℝ)*2^i-g*2^j),
      mul_le_mul_of_nonneg_right hg1 (show 0 ≤ (g:ℝ)*2^i*2^j by positivity)]
  have d : M^ν ≤ M := by simpa using Real.rpow_le_rpow_of_exponent_le hm (show ν ≤ 1 by linarith [r.small])
  apply le_of_mul_le_mul_right _ hM
  calc
    _ ≤ M^ν*((g:ℝ)*2^i*2^j) := (div_le_iff₀ (by positivity)).mp u
    _ ≤ M*(400*(h:ℝ)) := mul_le_mul d c (by positivity) hM.le
    _ ≤ M*(M*M^2) := mul_le_mul_of_nonneg_left (mul_le_mul r.base r.range (by positivity) hM.le) hM.le
    _ = _ := by ring

end LowRange
end UniformDivisor.Spectral
end
end

/-! ## Wide Zero -/

section
/-! Zero transverse frequency and the complete low-frequency estimate for M ≤ h ≤ M². -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped ContDiff

lemma LowRange.zero_powers {M ν : ℝ} {h g i j : ℕ}
    (r : LowRange M h g i j ν) {k : ℤ} (hk : |(k:ℝ)| ≤ M^3) :
    ((k*((h/g:ℕ):ℤ)).natAbs:ℝ)^(ν/2:ℝ) ≤ (M^ν)^3 ∧
      (weilDivisorLimit M h g:ℝ)^ν ≤ (M^ν)^2 := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hp := one_pos.trans_le hm
  have hg := Nat.pos_of_mem_divisors r.div
  have hn := r.pos
  have hd : ((h/g:ℕ):ℝ) ≤ M^2 := (show ((h/g:ℕ):ℝ) ≤ h by exact_mod_cast Nat.div_le_self h g).trans r.range
  have he : ((k*((h/g:ℕ):ℤ)).natAbs:ℝ) ≤ M^6 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,abs_nat_cast]
    refine (mul_le_mul hk hd (by positivity) (by positivity)).trans ?_
    rw [←pow_add];exact pow_le_pow_right₀ hm (by decide)
  have hN : (weilDivisorLimit M h g:ℝ) ≤ M^2 := (wide_limit hm r.range hg).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (show 6 ≤ M by linarith [r.base]) hp.le])
  constructor
  · refine (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ ν/2)).trans_eq ?_
    rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  · refine (Real.rpow_le_rpow (by positivity) hN hn.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le,mul_comm]

set_option maxHeartbeats 750000 in
theorem wide_zero {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ} {h : ℕ} {W : ℝ → ℂ}, 400 ≤ M → M ≤ h → (h:ℝ) ≤ M^2 →
    ContDiff ℝ 2 W → ∀ Δ : ℝ,
    ‖modePortion W h M Δ 1 (smallZeroMode M (M^ν))‖ ≤
      C*h.divisors.card*budget M h*(M^ν)^8*cutoffVariation W M := by
  obtain ⟨C,hC,H⟩ := weak_integrated_zero hn
  obtain ⟨G,hG,sum⟩ := grid_combine hn hn'
  refine ⟨G*2*(3/ν+1)*C*20,by positivity,?_⟩
  intro M h W hm hh hf hW Δ
  have h1 : 1 ≤ M := by linarith
  have hp := one_pos.trans_le h1
  have hb := zero_le_one.trans (budget_ge (f:=h) h1)
  have hw := cutoffVariation_nonneg W hp.le
  let E := C*(M^ν)^3*(M^ν)^2*(20*budget M h)*cutoffVariation W M
  have he : 0 ≤ E := by dsimp only [E];positivity
  let S (g : ℕ) (s : ℕ × ℕ) := smallZeroFrequencies (gridCutoff M Δ 1 g s) M (M^ν) g s
  let F (g : ℕ) (s : ℕ × ℕ) := ∑ k ∈ S g s,
    (2*(Real.pi:ℂ)*I*k)⁻¹ * frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0
  have hz (g : ℕ) (_ : g ∈ h.divisors) (h0 : weilDivisorLimit M h g = 0) (s : ℕ × ℕ) :
      F g s = 0 := by simp [F,frequencyBlock,h0]
  have b (g i j : ℕ) (r : LowRange M h g i j ν) : ‖F g (i,j)‖ ≤ 2*((3/ν+1)*M^ν*E) := by
    have hg := Nat.pos_of_mem_divisors r.div
    have h0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp r.div).2
    have hd := Nat.div_pos (Nat.le_of_dvd h0 (Nat.dvd_of_mem_divisors r.div)) hg
    refine harmonic_modes h1 hn he (S g (i,j))
      (fun k => frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k 0)
      (r.zero_cap (gridCutoff M Δ 1 g (i,j))) ?_
    intro k hk
    obtain ⟨h₀,hk'⟩ := r.zero_cap _ k hk
    have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero h₀ (Int.natCast_ne_zero.mpr hd.ne')
    apply (H W hW h g i _ k M (2^j) hg r.count hp (by positivity) kp).trans
    obtain ⟨a,c⟩ := r.zero_powers hk'
    dsimp only [E]
    have hr := r.radius
    gcongr
  rw [small_zero_eq]
  exact (sum hm hh hf (show 0 ≤ 2*((3/ν+1)*M^ν*E) by positivity) F hz b).trans_eq (by dsimp only [E];ring)

theorem wide_low {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M Δ : ℝ} {h : ℕ}, 400 ≤ M → M ≤ h → (h:ℝ) ≤ M^2 →
      1 ≤ Δ → Δ ≤ M → ‖low h M Δ ν‖ ≤ C*h.divisors.card*budget M h*M^(21*ν) := by
  obtain ⟨A,hA,a⟩ := wide_weak hn hn'
  obtain ⟨B,hB,b⟩ := wide_zero hn hn'
  obtain ⟨V,hV,v⟩ := sharpWindow_variation
  refine ⟨A+B*V,by positivity,?_⟩
  intro M Δ h hm hh hf hΔ hd
  have hm1 : 1 ≤ M := by linarith
  have hp := one_pos.trans_le hm1
  have dp := one_pos.trans_le hΔ
  have hb := zero_le_one.trans (budget_ge (f:=h) hm1)
  obtain ⟨hw,h1,hs,l,r⟩ := sharpWindow_data hp dp hd
  have hw' : BoxWeight M (sharpWindow M Δ) := ⟨hw,hs,l.eq_of_nhds,r.eq_of_nhds⟩
  have hV' := v hp dp hd
  have hg := cutoffVariation_nonneg (sharpWindow M Δ) hp.le
  have t := Real.one_le_rpow hm1 hn.le
  have ht := pow_le_pow_right₀ t (show 8 ≤ 21 by decide)
  have e : M^(21*ν) = (M^ν)^21 := by rw [←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  apply (norm_add_le ..).trans
  apply (add_le_add (a hm hh hf hw' h1 Δ) (b hm hh hf (hw.of_le (by decide)) Δ)).trans
  rw [e]
  apply le_trans (b:=A*h.divisors.card*budget M h*(M^ν)^21+B*h.divisors.card*budget M h*(M^ν)^21*V)
  · gcongr
  · exact le_of_eq (by ring)


theorem mixed_low {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ : ℝ), 400 ≤ M → 1 ≤ h → (h:ℝ) ≤ M^2 →
      1 ≤ Δ → Δ ≤ M → ‖low h M Δ ν‖ ≤ C*h.divisors.card*budget M h*M^(21*ν) := by
  obtain ⟨A,hA,a⟩ := low_bound hn hn'
  obtain ⟨B,hB,b⟩ := wide_low hn (by linarith)
  refine ⟨max A B,hA.trans (le_max_left ..),?_⟩
  intro h M Δ hm hh hf hd hΔ
  have hm1 : 1 ≤ M := by linarith
  have hb := zero_le_one.trans (budget_ge (f:=h) hm1)
  rcases le_total (h:ℝ) M with h₁|h₂
  · apply (a h M Δ hh h₁ hd hΔ).trans
    have he : M^(18*ν) ≤ M^(21*ν) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left A B) (Nat.cast_nonneg _)) hb) he (by positivity) (by positivity)
  · apply (b hm h₂ hf hd hΔ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right A B) (Nat.cast_nonneg _)) hb) (by positivity)

end UniformDivisor.Spectral
end
end

/-! ## Middle Zero -/

section
/-! Full estimate for the low modes on the intermediate interval. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped ContDiff

namespace InnerGrid
variable {M ν : ℝ} {h g i j : ℕ} (r : InnerGrid M h g i j ν)
include r

theorem radius : (2:ℝ)^j ≤ 20*profile M h := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 1 ≤ profile M h := profile_ge hm
  have hg : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors r.div
  have hf := r.large.zero_cost hm
  have hj := inner_axis hm (Nat.pos_of_mem_divisors r.div) r.count (Finset.mem_product.mp r.scale).2
  apply le_of_sq_le_sq _ (by positivity)
  exact ((pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hg) 2).trans hj).trans
    (by nlinarith only [hf])

theorem zero_cap (H : ℝ) (k : ℤ) (hk : k ∈ smallZeroFrequencies H M (M^ν) g (i,j)) :
    k ≠ 0 ∧ |(k:ℝ)| ≤ M^3 := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hM := one_pos.trans_le hm
  have hg := Nat.pos_of_mem_divisors r.div
  obtain ⟨hm0,hu⟩ := Finset.mem_filter.mp hk
  refine ⟨(Finset.mem_erase.mp hm0).1,?_⟩
  have u : |(k:ℝ)| * M/((g:ℝ)*2^i*2^j) ≤ M^ν := (le_max_left ..).trans hu
  have a := inner_axis hm hg r.count (Finset.mem_product.mp r.scale).1
  have b := inner_axis hm hg r.count (Finset.mem_product.mp r.scale).2
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have c : (g:ℝ)*2^i*2^j ≤ 400*max M (h:ℝ) := by
    nlinarith only [a,b,sq_nonneg ((g:ℝ)*2^i-g*2^j),
      mul_le_mul_of_nonneg_right hg1 (show 0 ≤ (g:ℝ)*2^i*2^j by positivity)]
  have d : M^ν ≤ M := by simpa using Real.rpow_le_rpow_of_exponent_le hm (show ν ≤ 1 by linarith [r.small])
  apply le_of_mul_le_mul_right _ hM
  calc
    _ ≤ M^ν*((g:ℝ)*2^i*2^j) := (div_le_iff₀ (by positivity)).mp u
    _ ≤ M*(400*max M (h:ℝ)) := mul_le_mul d c (by positivity) hM.le
    _ ≤ M*(M*M^2) := mul_le_mul_of_nonneg_left (mul_le_mul r.base (max_le (le_self_pow₀ hm (by decide)) r.range) (by positivity) hM.le) hM.le
    _ = _ := by ring

end InnerGrid

lemma InnerGrid.zero_powers {M ν : ℝ} {h g i j : ℕ}
    (r : InnerGrid M h g i j ν) {k : ℤ} (hk : |(k:ℝ)| ≤ M^3) :
    ((k*((h/g:ℕ):ℤ)).natAbs:ℝ)^(ν/2:ℝ) ≤ (M^ν)^3 ∧
      (weilDivisorLimit M h g:ℝ)^ν ≤ (M^ν)^2 := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hp := one_pos.trans_le hm
  have hg := Nat.pos_of_mem_divisors r.div
  have hn := r.pos
  have hd : ((h/g:ℕ):ℝ) ≤ M^2 := (show ((h/g:ℕ):ℝ) ≤ h by exact_mod_cast Nat.div_le_self h g).trans r.range
  have he : ((k*((h/g:ℕ):ℤ)).natAbs:ℝ) ≤ M^6 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,abs_nat_cast]
    refine (mul_le_mul hk hd (by positivity) (by positivity)).trans ?_
    rw [←pow_add];exact pow_le_pow_right₀ hm (by decide)
  have hN : (weilDivisorLimit M h g:ℝ) ≤ M^2 := (wide_limit hm r.range hg).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (show 6 ≤ M by linarith [r.base]) hp.le])
  constructor
  · refine (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ ν/2)).trans_eq ?_
    rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  · refine (Real.rpow_le_rpow (by positivity) hN hn.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le,mul_comm]

set_option maxHeartbeats 750000 in
theorem inner_zero {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ} {h : ℕ} {W : ℝ → ℂ}, 400 ≤ M → InnerRange M h → (h:ℝ) ≤ M^2 →
    ContDiff ℝ 2 W → ∀ Δ : ℝ,
    ‖modePortion W h M Δ 1 (smallZeroMode M (M^ν))‖ ≤
      C*h.divisors.card*profile M h*(M^ν)^8*cutoffVariation W M := by
  obtain ⟨C,hC,H⟩ := weak_integrated_zero hn
  obtain ⟨G,hG,sum⟩ := inner_combine hn hn'
  refine ⟨G*2*(3/ν+1)*C*20,by positivity,?_⟩
  intro M h W hm hh hf hW Δ
  have h1 : 1 ≤ M := by linarith
  have hp := one_pos.trans_le h1
  have hb := zero_le_one.trans (profile_ge (f:=h) h1)
  have hw := cutoffVariation_nonneg W hp.le
  let E := C*(M^ν)^3*(M^ν)^2*(20*profile M h)*cutoffVariation W M
  have he : 0 ≤ E := by dsimp only [E];positivity
  let S (g : ℕ) (s : ℕ × ℕ) := smallZeroFrequencies (gridCutoff M Δ 1 g s) M (M^ν) g s
  let F (g : ℕ) (s : ℕ × ℕ) := ∑ k ∈ S g s,
    (2*(Real.pi:ℂ)*I*k)⁻¹ * frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0
  have hz (g : ℕ) (_ : g ∈ h.divisors) (h0 : weilDivisorLimit M h g = 0) (s : ℕ × ℕ) :
      F g s = 0 := by simp [F,frequencyBlock,h0]
  have b (g i j : ℕ) (r : InnerGrid M h g i j ν) : ‖F g (i,j)‖ ≤ 2*((3/ν+1)*M^ν*E) := by
    have hg := Nat.pos_of_mem_divisors r.div
    have h0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp r.div).2
    have hd := Nat.div_pos (Nat.le_of_dvd h0 (Nat.dvd_of_mem_divisors r.div)) hg
    refine harmonic_modes h1 hn he (S g (i,j))
      (fun k => frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k 0)
      (r.zero_cap (gridCutoff M Δ 1 g (i,j))) ?_
    intro k hk
    obtain ⟨h₀,hk'⟩ := r.zero_cap _ k hk
    have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero h₀ (Int.natCast_ne_zero.mpr hd.ne')
    apply (H W hW h g i _ k M (2^j) hg r.count hp (by positivity) kp).trans
    obtain ⟨a,c⟩ := r.zero_powers hk'
    dsimp only [E]
    have hr := r.radius
    gcongr
  rw [small_zero_eq]
  exact (sum hm hh hf (show 0 ≤ 2*((3/ν+1)*M^ν*E) by positivity) F hz b).trans_eq (by dsimp only [E];ring)

theorem inner_low (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M Δ : ℝ} {h : ℕ}, 400 ≤ M → InnerRange M h → (h:ℝ) ≤ M^2 →
      1 ≤ Δ → Δ ≤ M → ‖low h M Δ ν‖ ≤ C*h.divisors.card*profile M h*M^(22*ν) := by
  obtain ⟨A,hA,a⟩ := inner_weak hmass hhol hn hn'
  obtain ⟨B,hB,b⟩ := inner_zero hn hn'
  obtain ⟨V,hV,v⟩ := sharpWindow_variation
  refine ⟨A+B*V,by positivity,?_⟩
  intro M Δ h hm hh hf hΔ hd
  have hm1 : 1 ≤ M := by linarith
  have hp := one_pos.trans_le hm1
  have dp := one_pos.trans_le hΔ
  have hb := zero_le_one.trans (profile_ge (f:=h) hm1)
  obtain ⟨hw,h1,hs,l,r⟩ := sharpWindow_data hp dp hd
  have hw' : BoxWeight M (sharpWindow M Δ) := ⟨hw,hs,l.eq_of_nhds,r.eq_of_nhds⟩
  have hV' := v hp dp hd
  have hg := cutoffVariation_nonneg (sharpWindow M Δ) hp.le
  have t := Real.one_le_rpow hm1 hn.le
  have ht := pow_le_pow_right₀ t (show 8 ≤ 22 by decide)
  have e : M^(22*ν) = (M^ν)^22 := by rw [←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  apply (norm_add_le ..).trans
  apply (add_le_add (a hm hh hf hw' h1 Δ) (b hm hh hf (hw.of_le (by decide)) Δ)).trans
  rw [e]
  apply le_trans (b:=A*h.divisors.card*profile M h*(M^ν)^22+B*h.divisors.card*profile M h*(M^ν)^22*V)
  · gcongr
  · exact le_of_eq (by ring)


end UniformDivisor.Spectral
end
end

/-! ## Small Shift -/

section
/-!
An unconditional uniform estimate for the sharp divisor correlation.
The error is O(max(X^(2/3), f^(1/4) X^(1/2)) X^δ) for all f ≤ X².
-/
noncomputable section
namespace UniformDivisor
open Real Set Filter Spectral

theorem residual_bound {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℝ in atTop, ∀ (f : ℕ) (Δ : ℝ),
    1 ≤ f → (f:ℝ) ≤ M^2 → budget M f*M^(2*ν) ≤ Δ → Δ ≤ M →
    ‖residual f M Δ‖ ≤ K*budget M f*M^(23*ν) := by
  obtain ⟨A,hA,a⟩ := split_modes hn
  obtain ⟨C,hC,c⟩ := mixed_low hn hn'
  obtain ⟨D,hD,d⟩ := high_bound hn hn'
  obtain ⟨G,hG,g⟩ := tau_bound hn
  refine ⟨1+(A+C+D)*G,by positivity,?_⟩
  filter_upwards [d,eventually_ge_atTop (400:ℝ)] with M H hbase
  have hm : 1 ≤ M := by linarith
  intro f Δ hf hu hd hu'
  have hm0 := one_pos.trans_le hm
  have hb : 1 ≤ budget M f := budget_ge hm
  have hb0 := one_pos.trans_le hb
  have hd1 := (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans (budget_width hm hn hd)
  have hτ := (g f hf).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hn.le) hG.le)
  rw [←Real.rpow_natCast_mul hm0.le,Nat.cast_ofNat] at hτ
  let Z := f.divisors.card * budget M f * M^(21*ν)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hZ' : Z ≤ G*budget M f*M^(23*ν) := by
    have id : M^(23*ν) = M^(2*ν) * M^(21*ν) := by rw [←Real.rpow_add hm0];congr 1;ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hb0.le)
      (Real.rpow_nonneg hm0.le (21*ν))).trans_eq (by rw [id];ring)
  have s : ‖residual f M Δ - (low f M Δ ν + high f M Δ ν)‖ ≤ A*Z := by
    apply (a f M Δ hu hd1 hu').trans
    have p : (f.divisors.card:ℝ) ≤ Z :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hb).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm (by positivity)))
    exact mul_le_mul_of_nonneg_left p hA
  have l : ‖low f M Δ ν‖ ≤ C*Z := (c f M Δ hbase hf hu hd1 hu').trans_eq (by unfold Z;ring)
  have t : ‖high f M Δ ν‖ ≤ D*Z := (H f Δ hu hd hu').trans_eq (by unfold Z;ring)
  have r := (norm_le_norm_sub_add (residual f M Δ) (low f M Δ ν + high f M Δ ν)).trans
    (add_le_add s ((norm_add_le ..).trans (add_le_add l t)))
  exact r.trans (by linarith only [mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ A+C+D),
                      show 0 ≤ budget M f*M^(23*ν) by positivity])

end UniformDivisor
end
end
